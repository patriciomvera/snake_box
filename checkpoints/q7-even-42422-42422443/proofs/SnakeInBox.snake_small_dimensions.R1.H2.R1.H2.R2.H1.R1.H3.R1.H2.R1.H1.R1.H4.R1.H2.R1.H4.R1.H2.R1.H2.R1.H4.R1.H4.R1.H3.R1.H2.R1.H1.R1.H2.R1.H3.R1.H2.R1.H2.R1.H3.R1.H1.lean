import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s25728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1098981670956892220) (lf 90117)) (node (lf 10773348923201055662114) (lf 9150593946049359642640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 47834057990151) (lf 9298276029010826690656) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131))) (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (node (lf 7315234859) (lf 1134999473395974184) (lf 7315234859) (lf 7315234859)) (node (lf 100948774286038799349235726) (lf 860288693830090772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 7305712370893166362636) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013756563) (lf 138549404860460) (lf 12013756563) (lf 12013756563)) (node (lf 16443138197) (lf 981897974504865836) (lf 16443138197) (lf 16443138197)) (node (lf 64327672045651) (lf 1062954526560845862) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 6789149506826970382372) (lf 16712114405) (lf 16712114405))) (node (node (lf 86322065875085) (lf 1117009268907638868) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 1135012667535753280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 122608163815484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 8707691958588081111082) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597579) (lf 3457359) (lf 9003002007648207601732) (lf 1597579)) (node (lf 127005875314855) (lf 8264979100320919928860) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047012361) (lf 1004411577682149384) (lf 7047012361) (lf 7047012361)) (node (lf 7852630117) (lf 7674611221371986198536) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 927848735286345744) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154436111) (lf 8265096200508301541416) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412365) (lf 122605479460884) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194347) (lf 7305793435686459179020) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220741) (lf 138549404860462) (lf 1220741) (lf 1220741)) (node (lf 1098981675520786580) (lf 1117024657037197356) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 134705007206611) (lf 105014769811498) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 7305712384087305895972) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939724) (lf 1135043458626453624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 981897974504865868) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767837) (lf 122608700686404) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 936842187961401386) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 1099008059235991656) (lf 13221568645)) (node (lf 7046766629) (lf 7896161312436369653788) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233316286277107722) (lf 1004396184787566604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 7453376393276635529224) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 5301985295) (lf 5301985295)) (node (lf 4362444817) (lf 123151745138732) (lf 4362444817) (lf 4362444817)) (node (lf 62128917192721) (lf 1004411579561197604) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175169744) (lf 909804097522712588) (lf 16175169744) (lf 16175169744))) (node (node (lf 10805747849) (lf 927848738507571264) (lf 10805747849) (lf 10805747849)) (node (lf 66524816023607) (lf 117653516156974) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839151175) (lf 1004423675128807474) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 8707745998485074772004) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237135) (lf 954842291477250064) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 1008926169741606988) (lf 1564855) (lf 1564855)) (node (lf 139103053717661) (lf 122609103339594) (lf 139103053717661) (lf 139103053717661)) (node (lf 3457297) (lf 8707709980683172020280) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 32438613270539) (lf 92364077367336) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132727140421) (lf 990896930777956364) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 7453223273088327909388) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817673) (lf 100066497314860) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282388627) (lf 954868679756480556) (lf 12282388627) (lf 12282388627)) (node (lf 102158438002440724053245970) (lf 860288695038050342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 7305712375291212873748) (lf 2007157) (lf 2007157))) (node (node (lf 12550627475) (lf 117660831105100) (lf 12550627475) (lf 12550627475)) (node (lf 2039993) (lf 9150449853951027707962) (lf 2039993) (lf 2039993)) (node (lf 794709) (lf 1004418177973239864) (lf 794709) (lf 794709)) (node (lf 68726792364093) (lf 828753597881057318) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319057) (lf 7896071233846752313360) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 8043744303011894837332) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 1062972122370768988) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309861) (lf 7674728343549600366652) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 891820485338775620) (lf 155659)) (node (lf 11342749829) (lf 7084306414808068325404) (lf 11342749829) (lf 11342749829)) (node (lf 1035941177349128326) (lf 1004379691844468744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892515) (lf 7231862342004387381256) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723179) (lf 864783492532666408) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967755) (lf 882810540257738772) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091627) (lf 7305739392490930634764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1243008891726479364) (lf 10939367470) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12416491669) (lf 981901273039798316) (lf 12416491669) (lf 12416491669)) (node (lf 64327135158293) (lf 1004400584847409194) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549845) (lf 7674593222366639472676) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730843) (lf 1080981571400237142) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 8855392024062220468288) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817045) (lf 1099000917242314812) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 846770195413827626) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3277139) (lf 8707773038774536716358) (lf 1089541)) (node (lf 8486322021408760414342) (lf 864776895462899740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 860229) (lf 1004423672310235144) (lf 860229) (lf 860229)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 1008913528579162128) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362461229) (lf 8855446054063609479208) (lf 4362461229) (lf 4362461229)) (node (lf 7583965263) (lf 1099000914557960212) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 8117450174931155845132) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 102265520750650) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 1116992771199516718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 1099000916034355242) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131113) (lf 9002839860469435924516) (lf 8121131113) (lf 8121131113))) (node (node (lf 221207) (lf 9150287701274697891856) (lf 221207) (lf 221207)) (node (lf 12953559197) (lf 1135020364117164108) (lf 12953559197) (lf 12953559197)) (node (lf 68725718556749) (lf 1099000917779185732) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969217) (lf 7231952437086679138354) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 7046897705) (lf 8043744272225569259548) (lf 7046897705) (lf 7046897705)) (node (lf 1053962173196812426) (lf 860290892316508172) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 8117477194329896861704) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 1116999920441557020) (lf 13892706443) (lf 13892706443)) (node (lf 7583834153) (lf 864791188308672556) (lf 7583834153) (lf 7583834153)) (node (lf 132506252353681) (lf 1004418176631062564) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986896947) (lf 8117504218126684389388) (lf 7986896947) (lf 7986896947))) (node (node (lf 87970997764232) (lf 981890282822516800) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953526455) (lf 1080977167783411758) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 1062972119552196658) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 8707755005684329529380) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826959) (lf 1116971880478507024) (lf 1826959) (lf 1826959)) (node (lf 106115557171361) (lf 1080987063388209228) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135030266232520860) (lf 1004418179583852624) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326229) (lf 7674728341350577111096) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907719) (lf 3228021) (lf 9731907719) (lf 9731907719)) (node (lf 90067113590792198824411146) (lf 981877083783659560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140365) (lf 1062954524816015372) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 8707601870102859120652) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233928) (lf 10939367468) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 102816619585683) (lf 1080969471201902636) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211795902611) (lf 1004410480183771174) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 846758100785922068) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698373275) (lf 136352529055820) (lf 14698373275) (lf 14698373275)) (node (lf 16711622825) (lf 9150539925943575281722) (lf 16711622825) (lf 16711622825)) (node (lf 1549304248956272724) (lf 1062954527768805432) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139105067180253) (lf 7453331373773036159014) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100813457) (lf 9298023783451228373008) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943859833552900) (lf 8265123246295321624660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 129757338239080) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162411) (lf 9002893916859104002108) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8117477227315245695044) (lf 1204357)) (node (lf 30239724216359) (lf 85767007600668) (lf 30239724216359) (lf 30239724216359)) (node (lf 581701) (lf 1004392885984198664) (lf 581701) (lf 581701)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851))) (node (node (lf 13624369291) (lf 756694357259911184) (lf 13624369291) (lf 13624369291)) (node (lf 7315234853) (lf 8265006128515753967656) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967695) (lf 909832138022010900) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957302051044) (lf 8707691942095406694412) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10182981046450943836164) (lf 116561319460910) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220133) (lf 1135023662652096556) (lf 16443220133) (lf 16443220133)) (node (lf 7852433477) (lf 882810541734133802) (lf 7852433477) (lf 7852433477)) (node (lf 7986667575) (lf 6789167521225479897124) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719763613) (lf 1080983770423492698) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 9298122889031309770816) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294605) (lf 1004413780731969604) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023647) (lf 7674728333653995716650) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1062958370959196230) (lf 2483134469)) (node (lf 31338833174565) (lf 954848888547278876) (lf 31338833174565) (lf 31338833174565)) (node (lf 663561) (lf 1098983321566609416) (lf 663561) (lf 663561)) (node (lf 15906676901) (lf 7453331357280361742344) (lf 15906676901) (lf 15906676901))) (node (node (lf 702640716170477700) (lf 89620667023388) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154452497) (lf 100059182383148) (lf 3154452497) (lf 3154452497)) (node (lf 62127843434513) (lf 1004396186398179364) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 7453376395475658784780) (lf 7584194665) (lf 7584194665))) (node (node (lf 1761431) (lf 963877535123947578) (lf 1761431) (lf 1761431)) (node (lf 135801968320663) (lf 927847081589604398) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 1004410480989077554) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 7674692301558441803812) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319063) (lf 7084306408210998558736) (lf 1319063) (lf 1319063)) (node (lf 1135012671898730652) (lf 1080980466318344268) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218715) (lf 1004423676470984774) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 7305793456577180106802) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 9298140883638609985564) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 891789696731439116) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 7231790286609372577804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 92369915854888) (lf 5435957261) (lf 5435957261)) (node (lf 11216124825265393434640) (lf 864793387331960876) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1080987069898670224) (lf 122606553202724) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846332147) (lf 8707809035685718540300) (lf 16846332147) (lf 16846332147))) (node (node (lf 101165808386184) (lf 1080969474624847936) (lf 101165808386184) (lf 101165808386184)) (node (lf 12416639145) (lf 1117024657037197358) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553853078) (lf 882810542673657912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 8707800041680603316260) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346525) (lf 954842291477266448) (lf 4362346525) (lf 4362346525)) (node (lf 106115624304800) (lf 1135039055815114828) (lf 106115624304800) (lf 106115624304800)) (node (lf 778331) (lf 1062972121565462608) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 891813888269008952) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266058326154) (lf 1134999473395957800) (lf 102266058326154) (lf 102266058326154)) (node (lf 59928551661581) (lf 860277698713649172) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 8707610877302113878028) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5570207763) (lf 116561319460908) (lf 5570207763) (lf 5570207763)) (node (lf 12416606373) (lf 116553870311468) (lf 12416606373) (lf 12416606373)) (node (lf 8929206032956583854226) (lf 1004413778718703654) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 8707745989688981749780) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 9298276008120105762874) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 882810542942093372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 909818391173873702) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 1080943082922934288) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 8265123247394833252438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 1099008066416705644) (lf 942181) (lf 942181)) (node (lf 3195187) (lf 8707755018878469062716) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 8707800059272789360708) (lf 1204359)) (node (lf 56628540203047) (lf 837755296490569756) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094343) (lf 860285394489851912) (lf 7047094343) (lf 7047094343)) (node (lf 7315726437) (lf 747672311913824264) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 837759150552727568) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538124849165) (lf 1008898681950797864) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 1004418175557320724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 7674692288364302270476) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 123158389325870) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520901284) (lf 1080983764853276716) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 51132995510293) (lf 1004413778987139114) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 7674611236765148987428) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730829) (lf 1117015865977405536) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 9298239982621621616704) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398229021) (lf 1004418178778546244) (lf 51133398229021) (lf 51133398229021)) (node (lf 1126035162746568894) (lf 7674737340853250474026) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8707854105766852788298) (lf 4630814725)) (node (lf 7046766631) (lf 1080949679992700956) (lf 7046766631) (lf 7046766631)) (node (lf 58829174317131) (lf 860277698176778252) (lf 58829174317131) (lf 58829174317131)) (node (lf 1099008066820014244) (lf 7305793433487435923464) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 85771370446980) (lf 878307490923020316) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583686673) (lf 113254932529196) (lf 7583686673) (lf 7583686673)) (node (lf 62128917192781) (lf 1004406082002976804) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 9002902897670079692812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 1080969471201902638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1004413779524010034) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712122552) (lf 7305793448880598712356) (lf 16712122552) (lf 16712122552))) (node (node (lf 1269911) (lf 79167924568080) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 1008923970718318668) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 1099000917913403462) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 7748524321546269409330) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 92919873962120) (lf 92362064101416) (lf 92919873962120) (lf 92919873962120)) (node (lf 42336231399437) (lf 1004413776973873164) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6789140486433576091660) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 1080956280485314600) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289668611578869858322) (lf 1080966172666970156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 63228026200147) (lf 1099000915631702052) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 1098955282677825548) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361555) (lf 1135014321366990912) (lf 10537361555) (lf 10537361555)) (node (lf 1581241) (lf 1008906378532192310) (lf 1581241) (lf 1581241)) (node (lf 8120885333) (lf 909832140437930040) (lf 8120885333) (lf 8120885333)) (node (lf 2072701) (lf 6936741474914936373286) (lf 2072701) (lf 2072701))) (node (node (lf 1319069) (lf 1116971880478523408) (lf 1319069) (lf 1319069)) (node (lf 614467) (lf 8855401038958056620110) (lf 614467) (lf 614467)) (node (lf 1827035) (lf 1062972121699680338) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 1098979471933636664) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 927833887449923624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 860280997248581652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 8117333081340843999244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 123158389325868) (lf 12013707411) (lf 12013707411)) (node (lf 12685041813) (lf 131948912148524) (lf 12685041813) (lf 12685041813)) (node (lf 5704933445) (lf 990896932522786854) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028069) (lf 8707809040083765051412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280084) (lf 963886881576763476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 981890277923455040) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 945860937725395004) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703804) (lf 7231952432688632627242) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400995) (lf 8855391997673941401616) (lf 1400995) (lf 1400995)) (node (lf 6912860231) (lf 9298239996915272777818) (lf 6912860231) (lf 6912860231)) (node (lf 1892581) (lf 7305541231908302716936) (lf 1892581) (lf 1892581)) (node (lf 3277113) (lf 936852083566051388) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 9003074060844199149628) (lf 155653)) (node (lf 88255274378863047984037892) (lf 9150666003643397701648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 9298276037806919712880) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898341) (lf 8855256902879259574312) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 1004403881905946644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630434348) (lf 7674647252368028483596) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161240211) (lf 102265520603182) (lf 14161240211) (lf 14161240211)) (node (lf 12685090981) (lf 1080977167783411756) (lf 12685090981) (lf 12685090981)) (node (lf 51132995624981) (lf 1098983323579875366) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 6936723459416915230756) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230805) (lf 1135023667417153620) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 8265069192104676802624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1062954528037240892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 7231970447087142141994) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1062957271447568452) (lf 1335443)) (node (lf 819747502366670982) (lf 8855274910680699322396) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 663621) (lf 1004413776705437704) (lf 663621) (lf 663621)) (node (lf 7315693637) (lf 765686710423339016) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 954870333050617872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 9150539916047970631720) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 1062954525352886292) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 7453367388276404027404) (lf 16175194343) (lf 16175194343))) (node (node (lf 1745045) (lf 107214598144054) (lf 1745045) (lf 1745045)) (node (lf 1499191) (lf 1135039055815114796) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 122606955855914) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 6936804524210208047140) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 6198808649475800924176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 1008919572671742028) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057741) (lf 1062957277017636932) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 8707800044979138199594) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 8043735265026314502172) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173398212802) (lf 860285394758287372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 7674737322161552801800) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 9731956875) (lf 9731956875)) (node (lf 7583834157) (lf 131948911902764) (lf 7583834157) (lf 7583834157)) (node (lf 132506252353743) (lf 909832139095752740) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 8707773006888699510796) (lf 1990771) (lf 1990771))) (node (node (lf 12416360585) (lf 954868685058244672) (lf 12416360585) (lf 12416360585)) (node (lf 66524279136297) (lf 119852807847982) (lf 66524279136297) (lf 66524279136297)) (node (lf 7986667603) (lf 105015306682418) (lf 7986667603) (lf 7986667603)) (node (lf 8255135803) (lf 7453376408669798318116) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 963849490866208784) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 1080983764853276748) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520916) (lf 1062972121162809418) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178773) (lf 9002857885863061717048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 58827831877675) (lf 927833887449907240) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 1004423672578670604) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 7674584201973245181964) (lf 16846266603) (lf 16846266603))) (node (node (lf 720655664502898824) (lf 102265520603180) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308953267) (lf 963875879145439276) (lf 16308953267) (lf 16308953267)) (node (lf 102158438020455122562727954) (lf 1004403883113906214) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 7748434233061047418900) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111123) (lf 119859854393420) (lf 14698111123) (lf 14698111123)) (node (lf 12953526441) (lf 981886979388571706) (lf 12953526441) (lf 12953526441)) (node (lf 8120967253) (lf 1004423675531460664) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 8707691956389057855526) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1581217) (lf 8265006115321614434320) (lf 1581217) (lf 1581217)) (node (lf 1728707) (lf 8265105231896812109908) (lf 1728707) (lf 1728707)) (node (lf 123709890896033) (lf 1098999268176199772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326245) (lf 7748515319844572790844) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 8707755023276515573828) (lf 77978150488493595035746308)) (node (lf 15369314469) (lf 8855193845887406506012) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575395639430) (lf 860268901815189512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 107215269134371) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 7600923341861002149928) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 1004410478975811604) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091621) (lf 7453313345080875483148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981046450943836164) (lf 13086851118) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443187365) (lf 1008922871206674476) (lf 16443187365) (lf 16443187365)) (node (lf 6241820741) (lf 860288695306485802) (lf 6241820741) (lf 6241820741)) (node (lf 9298276040563618513108) (lf 747687705076613156) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506840682645) (lf 1117010368419266646) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 9150539929242110165056) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817037) (lf 891820491177246788) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056415) (lf 8707709972986590625834) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3293523) (lf 9002920943954426413126) (lf 872488965)) (node (lf 1035927981061849222) (lf 8265006121918684200988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565257) (lf 105012488110088) (lf 565257) (lf 565257)) (node (lf 6778560549) (lf 828737105206640648) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 1080971122617221136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3154485265) (lf 9150593959243499175976) (lf 3154485265) (lf 3154485265)) (node (lf 5436465169) (lf 860278799299035172) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913796814) (lf 882782499758440460) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237139) (lf 107214866579514) (lf 1237139) (lf 1237139)) (node (lf 101717107957927) (lf 864793387331960878) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 860288695843356722) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 7231970443788607258660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 9297861653864642740240) (lf 221199) (lf 221199)) (node (lf 16980123837) (lf 963886874261880908) (lf 16980123837) (lf 16980123837)) (node (lf 51132995575837) (lf 1004413780866187334) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657838145) (lf 7231970451485188653106) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 8265105201110486532124) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478159274122) (lf 1004406080392364044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 909801898499457032) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 1135014318951071772) (lf 13892706439) (lf 13892706439)) (node (lf 7583637521) (lf 954863182198259756) (lf 7583637521) (lf 7583637521)) (node (lf 131956429430990) (lf 990896932388569124) (lf 131956429430990) (lf 131956429430990)) (node (lf 8255332403) (lf 936825695286984716) (lf 8255332403) (lf 8255332403))) (node (node (lf 101165808402580) (lf 981891934036115520) (lf 101165808402580) (lf 101165808402580)) (node (lf 12416639145) (lf 1080980466318344238) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 1098983324385181746) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 7748542328248197529636) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627507527822) (lf 1134986279256424464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 1117015860944044108) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135028616763703452) (lf 1004423677142073424) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3391773) (lf 882806689014251576) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532267570048622626) (lf 1008898681950535720) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928820162573) (lf 1062972117002059788) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 9002749775282748817420) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155217544) (lf 13086851116) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 133603213631667) (lf 1116998268757737516) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 891817740720455718) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 7453367392674450538516) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286173) (lf 138546787221539) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1062972119954849848) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 7674692302657953431590) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15101075617) (lf 927820693310636048) (lf 15101075617) (lf 15101075617)) (node (lf 125358554259650) (lf 9150566961834990714964) (lf 125358554259650) (lf 125358554259650)) (node (lf 123709957996704) (lf 134153237332072) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244331) (lf 7453376421863937851452) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 909834883848290372) (lf 1335429)) (node (lf 30239321546759) (lf 1008892084880769052) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047012421) (lf 860278797419986952) (lf 7047012421) (lf 7047012421)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 89619861700624) (lf 13624500363) (lf 13624500363)) (node (lf 4094009357) (lf 8855301938875533361192) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 1004413777510744084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554573168874) (lf 7231970430594467725324) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1243039678521843716) (lf 117660831105070) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16443220117) (lf 1008923970718318636) (lf 16443220117) (lf 16443220117)) (node (lf 5704818709) (lf 1004410480452206634) (lf 5704818709) (lf 5704818709)) (node (lf 16712130803) (lf 6936741473815424745508) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386137229) (lf 1117012567442522202) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 8855446067257749012544) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 936856487451033668) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 882798992432857130) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8707800062571324244042) (lf 4630618117)) (node (lf 57727112241189) (lf 963856087936237596) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094281) (lf 1099000913752653832) (lf 7047094281) (lf 7047094281)) (node (lf 16443547845) (lf 7674692286165279014920) (lf 16443547845) (lf 16443547845))) (node (node (lf 702640716170477700) (lf 107212853067804) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583686697) (lf 102258474074156) (lf 7583686697) (lf 7583686697)) (node (lf 6510223437) (lf 860285396368900132) (lf 6510223437) (lf 6510223437)) (node (lf 7584194641) (lf 7748524300655548481548) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 954868679756480558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 891817741525762098) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712122612) (lf 846766896878944292) (lf 16712122612) (lf 16712122612))) (node (node (lf 1319055) (lf 8264898028930557345808) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 1117009263874179148) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 108864469794886) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293443) (lf 7748515314347014651954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 9150593952646429409308) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921869) (lf 891817738975625228) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161833) (lf 7674512144379207122956) (lf 7584161833) (lf 7584161833))) (node (node (lf 82209907356971112272592904) (lf 864783498371137576) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 102259682132012) (lf 1466419) (lf 1466419)) (node (lf 131956429430928) (lf 1062954526426628132) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662547) (lf 9002956940865608237068) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 1080971125838446656) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297257) (lf 7822257256844736544822) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798001593970114710) (lf 1004410481391730744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 1062939679261524004) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830173) (lf 963849490866225168) (lf 6509830173) (lf 6509830173)) (node (lf 106115624272032) (lf 1135043453861691468) (lf 106115624272032) (lf 106115624272032)) (node (lf 778327) (lf 1004423677276291154) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 8707773031077955321912) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11342520453) (lf 3449251) (lf 11342520453) (lf 11342520453)) (node (lf 128655344099490) (lf 837761893560336424) (lf 128655344099490) (lf 128655344099490)) (node (lf 59929625468941) (lf 1004392886789505044) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662989) (lf 6936741460621285212172) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5570453523) (lf 117660831105068) (lf 5570453523) (lf 5570453523)) (node (lf 12416606357) (lf 117653516156972) (lf 12416606357) (lf 12416606357)) (node (lf 8929206034056095482002) (lf 936853736994242598) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 9002893894868871446548) (lf 16712114419) (lf 16712114419))) (node (node (lf 51131384569877) (lf 1008919579315667022) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 927847081589702720) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 1004410481660166204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 936839988938145830) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 417827) (lf 7896134284241535614992) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 8855446079352376918102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 6051162634893771505672) (lf 942183) (lf 942183)) (node (lf 3227955) (lf 7748542341442337062972) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 8707809066472044118084) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 864776894657445916) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436399625) (lf 882810539452432392) (lf 5436399625) (lf 5436399625)) (node (lf 7852597349) (lf 6936741458422261956616) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 864780748316999696) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723173) (lf 1080956277062467624) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 990896931314827284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 7748479264659274694668) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 131952334995502) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675520901268) (lf 1080987063388209196) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 64327672045589) (lf 945860936517435434) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 765702103586127908) (lf 16577880279) (lf 16577880279))) (node (node (lf 6936696433977169445004) (lf 1135030264486920288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 9298276011418640646208) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605853) (lf 990899682979577924) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 891806191687614506) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1062960569982451786) (lf 9463472261)) (node (lf 57727112241161) (lf 1116978477548535836) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 860278797688422412) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455))) (node (node (lf 85771571798148) (lf 107212853313564) (lf 85771571798148) (lf 85771571798148)) (node (lf 4362444841) (lf 116553870065708) (lf 4362444841) (lf 4362444841)) (node (lf 53331750395921) (lf 882810541331480612) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990160) (lf 7674755338759085572108) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429905047) (lf 105564055633984) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1116998268757737518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 936853737799548978) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712106168) (lf 7453367401470543560740) (lf 16712106168) (lf 16712106168))) (node (node (lf 1269903) (lf 837748699420786704) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 1080981565829988428) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 1004417079669555274) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293453) (lf 9002902918560800620594) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 819747494782402600) (lf 101166412513416) (lf 101166412513416)) (node (lf 59929625469003) (lf 1004417075508805644) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 6936714439023520940044) (lf 7315742795) (lf 7315742795))) (node (node (lf 88520417976457) (lf 1116985077504344104) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 1116994970222805036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033483997203) (lf 860280998456541222) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 6567779561946705330196) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537361547) (lf 113262784528460) (lf 10537361547) (lf 10537361547)) (node (lf 16711688377) (lf 9150566945342316298294) (lf 16711688377) (lf 16711688377)) (node (lf 794711) (lf 1004413779926663224) (lf 794711) (lf 794711)) (node (lf 68727329366109) (lf 8707628905994274553894) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813393) (lf 7084387473004291375120) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 8855446074954330406990) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 9003074058645175894072) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 3020251173) (lf 1008898681950552104) (lf 3020251173) (lf 3020251173)) (node (lf 1695823) (lf 1004396185324437524) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 765688909446594572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161191059) (lf 131952334995500) (lf 14161191059) (lf 14161191059)) (node (lf 16443220147) (lf 136347495530540) (lf 16443220147) (lf 16443220147)) (node (lf 7852433491) (lf 1004423674323501094) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028053) (lf 9002956945263654748180) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 981901280086278228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 1008911876090331200) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 1004418178241675324) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054572732) (lf 7305739408983605051434) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1466531) (lf 8265105194513416765456) (lf 1466531) (lf 1466531)) (node (lf 5302181895) (lf 9298276025712291807322) (lf 5302181895) (lf 5302181895)) (node (lf 1925349) (lf 7674476113383164837896) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 8707800054874742849596) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7453376426261984362564) (lf 286725)) (node (lf 10773348921001831055364) (lf 756690502258327580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575865442498) (lf 107764958093380) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990887) (lf 6789140484234552836104) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 7084387486198430908456) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 860290892853379092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 6936804511016068513804) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161436819) (lf 105564055535662) (lf 14161436819) (lf 14161436819)) (node (lf 12685090965) (lf 1117005965339246636) (lf 12685090965) (lf 12685090965)) (node (lf 64327135158341) (lf 1099000915765919782) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 7231871364596804927524) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186381) (lf 981902379597906006) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 9150512907644345892928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1062972120223285308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 7305757423382114566186) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3539279) (lf 8117477228414757322822) (lf 1597587)) (node (lf 1035927981128999074) (lf 9150422815860589019164) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7047094341) (lf 1004418174752014344) (lf 7047094341) (lf 7047094341)) (node (lf 7315693605) (lf 8707628889501600137224) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 8265105207707556298792) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523155985) (lf 1062972117538930708) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 7674728317161321299980) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474325) (lf 864793393975787578) (lf 14295474325) (lf 14295474325)) (node (lf 31339772796967) (lf 1135043453861691436) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 1062954526829281322) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 828752498369429540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615890572) (lf 702640709660016656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 1080977167783411788) (lf 16980091067) (lf 16980091067)) (node (lf 53332555702301) (lf 1062972120760156228) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034753) (lf 1062942977796407338) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 8265096193911231774748) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 860288693293219852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 891787499989942280) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 9731956871) (lf 9731956871)) (node (lf 7583670289) (lf 136347495284780) (lf 7583670289) (lf 7583670289)) (node (lf 123709085573265) (lf 1004413778584485924) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679251) (lf 9002920912068589207564) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416458889) (lf 954870336271843392) (lf 12416458889) (lf 12416458889)) (node (lf 66524816023593) (lf 123151745384494) (lf 66524816023593) (lf 66524816023593)) (node (lf 5839151127) (lf 122607492726834) (lf 5839151127) (lf 5839151127)) (node (lf 16980599027) (lf 7674737337554715590692) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826967) (lf 1008885487811002384) (lf 1826967) (lf 1826967)) (node (lf 4362575929) (lf 1117012562409111628) (lf 4362575929) (lf 4362575929)) (node (lf 1008927827197329564) (lf 1098989372571549770) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277077) (lf 7305793459875714990136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 32438747488267) (lf 954855485616783400) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535388872717) (lf 105012756545548) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8117306059743079727116) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 105564055535660) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550824083) (lf 981890277923356716) (lf 12550824083) (lf 12550824083)) (node (lf 120410953392339) (lf 860290894061338662) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 7231970434992514236436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12550627467) (lf 123158389325900) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184553) (lf 1008908577555447866) (lf 136902151184553) (lf 136902151184553)) (node (lf 991317) (lf 105015709335608) (lf 991317) (lf 991317)) (node (lf 114852675792889672121417788) (lf 9002839861568947552294) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1843361) (lf 8855301925681393827856) (lf 1843361) (lf 1843361)) (node (lf 1613893) (lf 8855401042256591503444) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 1099000919389798492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162407) (lf 882808888037507132) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 7674755369545411149892) (lf 1106053)) (node (lf 1026913085091496068) (lf 85764994334748) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 1004384089891045384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 13624270987) (lf 13624270987)) (node (lf 4094009381) (lf 7822284270745919422504) (lf 4094009381) (lf 4094009381)) (node (lf 131405666967751) (lf 891817739512496148) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063399416036) (lf 7674674273965792755724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1243039678521843730) (lf 113260637044782) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16443187349) (lf 1080980466318344236) (lf 16443187349) (lf 16443187349)) (node (lf 7852499029) (lf 860290894329774122) (lf 7852499029) (lf 7852499029)) (node (lf 8121147479) (lf 8707610890496253411364) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638221) (lf 1135024766928781398) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 8855401031261475225664) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 1004411581708681284) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 9002857878166480322602) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 936857581124190278) (lf 2483101701)) (node (lf 1384489) (lf 8855301932278463594524) (lf 1384489) (lf 1384489)) (node (lf 7046995977) (lf 122604674154504) (lf 7046995977) (lf 7046995977)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720907) (lf 1134996725959720976) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583686701) (lf 9150666016837537234984) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192783) (lf 1004393987374891044) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 8707745985290935238668) (lf 1974385) (lf 1974385))) (node (node (lf 1237127) (lf 927843788759089210) (lf 1237127) (lf 1237127)) (node (lf 135802102669479) (lf 954865381221548078) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 860290894866645042) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131065) (lf 7305757420083579682852) (lf 8121131065) (lf 8121131065))) (node (node (lf 86441664369572614215221262) (lf 756683905188560912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472861) (lf 981901273039798348) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718491165) (lf 1004417079401119814) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 7748479285549995622450) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335525) (lf 8265123215508996046876) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921925) (lf 882810539720867852) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720617126) (lf 936823496263729160) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 92369915838504) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 1080963973643681836) (lf 7583834129) (lf 7583834129)) (node (lf 123159329751184) (lf 1004423674189283364) (lf 123159329751184) (lf 123159329751184)) (node (lf 7718199347) (lf 8707800028486463782924) (lf 7718199347) (lf 7718199347))) (node (node (lf 101165137297544) (lf 1008911880586788928) (lf 101165137297544) (lf 101165137297544)) (node (lf 1515703) (lf 1080981565829988398) (lf 1515703) (lf 1515703)) (node (lf 999917328870719638) (lf 860290895269298232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 909817291662245924) (lf 16846315739) (lf 16846315739))) (node (node (lf 1318945) (lf 837748699420803088) (lf 1318945) (lf 1318945)) (node (lf 106115624304824) (lf 1135030259721961548) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135030266232471708) (lf 114362027933776) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3473693) (lf 8707746009480191049784) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11342520455) (lf 3309941) (lf 11342520455) (lf 11342520455)) (node (lf 90068884478223274941366282) (lf 1080956277062205480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468997) (lf 1098983321835044876) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 6936723446222775697420) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 113260637044780) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1135012667535654956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 1004411579695415334) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936103172250566740) (lf 7748515297854340235284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 33537319477269) (lf 138551552344140) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 1098983324787834936) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067049149) (lf 882796793409601574) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 303139) (lf 963849490866470928) (lf 303139) (lf 303139)) (node (lf 116561454579844) (lf 9298140914424935563348) (lf 116561454579844) (lf 116561454579844)) (node (lf 843877) (lf 134155384815720) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 7674737350748855124028) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8707773037675025088580) (lf 1597573)) (node (lf 56628540153895) (lf 1080949679992438812) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294601) (lf 1004393985495842824) (lf 4765294601) (lf 4765294601)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 89619861717008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315365933) (lf 9150449844055423057960) (lf 7315365933) (lf 7315365933)) (node (lf 8191291231262545068174) (lf 936853735786283028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371817700) (lf 7305757406889440149516) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10537312403) (lf 119857706909742) (lf 10537312403) (lf 10537312403)) (node (lf 16443023509) (lf 1080981565829988396) (lf 16443023509) (lf 16443023509)) (node (lf 7852433429) (lf 891817740988891178) (lf 7852433429) (lf 7852433429)) (node (lf 16712130791) (lf 7231889378995314442276) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 9298167925027583557696) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398294557) (lf 1004417079266902084) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 8707746001783609655338) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 8707809069770579001418) (lf 2483200005)) (node (lf 3825541159) (lf 981870486714155036) (lf 3825541159) (lf 3825541159)) (node (lf 860169) (lf 860268902083624972) (lf 860169) (lf 860169)) (node (lf 16443547813) (lf 846751503716155400) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174300680324) (lf 837759151358033948) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362461201) (lf 105557411610668) (lf 4362461201) (lf 4362461201)) (node (lf 7583965261) (lf 860288694903832612) (lf 7583965261) (lf 7583965261)) (node (lf 7584161873) (lf 891789699013197836) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 963875879145439278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 1004411580500721714) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708437688) (lf 8707709969688055742500) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1564833) (lf 8855193839290336739344) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 1135023662652096588) (lf 532543) (lf 532543)) (node (lf 139103053766869) (lf 122608834904134) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326211) (lf 9002893911361545863218) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 9298167905236374257692) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458688581) (lf 1004411577950584844) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121032745) (lf 6125057699778824273932) (lf 8121032745) (lf 8121032745))) (node (node (lf 79724190736521) (lf 954870334661230632) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284424723) (lf 954865381221548076) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 1062972118612672548) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 8707854071681992327180) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 1116999922857476160) (lf 6107144219) (lf 6107144219)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 6510272597) (lf 891817741928415288) (lf 6510272597) (lf 6510272597)) (node (lf 16846119099) (lf 1098968476817358884) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346513) (lf 1008885487811018768) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 7896161339924160348238) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 115461539561554) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 936849884542795832) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (node (lf 128654337392778) (lf 864783491727212584) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939109294114947140) (lf 860278798225293332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 7231889365801174908940) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 119857706909740) (lf 10134659219) (lf 10134659219)) (node (lf 16443187379) (lf 119852807847980) (lf 16443187379) (lf 16443187379)) (node (lf 1744981) (lf 945860936248999974) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 936830093333495828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51131384569869) (lf 1080977173353726030) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 954868679756578880) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 1004411581171810364) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 6936777505910978658346) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351843) (lf 8265069165716397735952) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187)) (node (lf 3309875) (lf 909830485801779260) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 9002956971651933814852) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 85767007617052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860231) (lf 1004410478170505224) (lf 860231) (lf 860231)) (node (lf 7047258181) (lf 7231889363602151653384) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 878307490117713936) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 8265069178910537269288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1004423673115541524) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 846753702739410956) (lf 7584210991) (lf 7584210991))) (node (node (lf 1286293) (lf 131954482479150) (lf 1286293) (lf 1286293)) (node (lf 1098979476094877844) (lf 1117015860944044076) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327135043605) (lf 1004418177033715754) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8707628904894762926116) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117288054694580748428) (lf 1117024657037197347) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11658900736126696767532) (lf 954876376337989708) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 53332555767885) (lf 1004423676336767044) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 8707755008982864412714) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 945870277937086544) (lf 10000343173)) (node (lf 3825541157) (lf 1134992876326453276) (lf 3825541157) (lf 3825541157)) (node (lf 58829979639883) (lf 1004393985764278284) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 882780300735184904) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 3154255887) (lf 3154255887)) (node (lf 3020234769) (lf 117653515911212) (lf 3020234769) (lf 3020234769)) (node (lf 7584096337) (lf 1004410480049553444) (lf 7584096337) (lf 7584096337)) (node (lf 16175186156) (lf 7748542315054057996300) (lf 16175186156) (lf 16175186156))) (node (node (lf 10134659209) (lf 107215269232704) (lf 10134659209) (lf 10134659209)) (node (lf 1515577) (lf 1135012667535654958) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 945860937054306354) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056315) (lf 7674728330355460833316) (lf 2056315) (lf 2056315))) (node (node (lf 1564827) (lf 864770297587662864) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 1117010363385823308) (lf 1581247) (lf 1581247)) (node (lf 123709890928797) (lf 1004418179181199434) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326221) (lf 9002956961756329164850) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 101166412497032) (lf 837761893560320040) (lf 101166412497032) (lf 101166412497032)) (node (lf 51132458688525) (lf 945860934504169484) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 7231862344203410636812) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697043081) (lf 10939121708) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920815357025861650) (lf 105558217064492) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 63228026216531) (lf 860285396503117862) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 8707601874500905631764) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550643867) (lf 116553870311459) (lf 12550643867) (lf 12550643867)) (node (lf 1515689) (lf 8265006138411358617658) (lf 1515689) (lf 1515689)) (node (lf 8120967255) (lf 936853738202202168) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 6936804525309719674918) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12953329821) (lf 864770298393133072) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 9150593980134220103758) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 7305793462074738245692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3416479) (lf 5033271307) (lf 5033271307)) (node (lf 4094009387) (lf 1080956277062221864) (lf 4094009387) (lf 4094009387)) (node (lf 44535523139655) (lf 860285395295158292) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630988) (lf 8707628891700623392780) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 131948912074796) (lf 12013723795) (lf 12013723795)) (node (lf 12013838485) (lf 138546787221548) (lf 12013838485) (lf 12013838485)) (node (lf 5704933397) (lf 105014501376038) (lf 5704933397) (lf 5704933397)) (node (lf 16980582645) (lf 9003001981259928535060) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127663780156267462668) (lf 1008922877850550356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 1080969471202000960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 1004423675799896124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548160517701820) (lf 7674674290458467172394) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351717) (lf 8855401004873196158992) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 9150666047623862812768) (lf 5839052807) (lf 5839052807)) (node (lf 1990885) (lf 630578721601978376) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 9002956967253887303740) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 7674737355146901635140) (lf 548869)) (node (lf 10773348923200854310916) (lf 756690502392545308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 963883583311200390) (lf 860264503768612872) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892547) (lf 6936714436824497684488) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 8855274917277769089064) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300615) (lf 1004406080929234964) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623227781164) (lf 7231952416195958210572) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1220629) (lf 107215269134382) (lf 1220629) (lf 1220629)) (node (lf 16443220153) (lf 963886874261880876) (lf 16443220153) (lf 16443220153)) (node (lf 46734814781461) (lf 860285396771553322) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 7453232293481722200100) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572230797) (lf 1008923977362178134) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 7896161332227578953792) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1098983325056270396) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 7674692304856976687146) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 909835983359918150) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 9297996768450533867548) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436383241) (lf 990896930509520904) (lf 5436383241) (lf 5436383241)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136398098442) (lf 981891930814890000) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154485289) (lf 9150548923247225389096) (lf 3154485289) (lf 3154485289)) (node (lf 6510223439) (lf 1098983322371915796) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 7748515293456293724172) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 954863182198259758) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1098983323848310826) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 8707691955289546227748) (lf 2039929) (lf 2039929))) (node (node (lf 270363) (lf 7084252365015470014480) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 1117005965339246668) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 1098986074036666436) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 1098971775352242218) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 3825541129) (lf 9150539909450900865052) (lf 3825541129) (lf 3825541129)) (node (lf 1053955576127045770) (lf 1004403881369075724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 8707754990291166740488) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 1080971123422527516) (lf 13892722831) (lf 13892722831)) (node (lf 4362412049) (lf 138546786975788) (lf 4362412049) (lf 4362412049)) (node (lf 132505178595473) (lf 945860936114782244) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 7748569336651822268428) (lf 7852679219) (lf 7852679219))) (node (node (lf 828750302433935496) (lf 963877535526600768) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1405189058262908968) (lf 131948912148526) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 135804116164807) (lf 1062954527366152242) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 891802893152731172) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564815) (lf 1080943082922672144) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 1135026961187029068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9298167940976811344028) (lf 1099000918181838922) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293461) (lf 7453367412465659838520) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 963862685005742120) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625501773) (lf 122604942589964) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726059) (lf 738667311682322444) (lf 15906726059) (lf 15906726059))) (node (node (lf 936836693155233932) (lf 107215269134380) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16308986035) (lf 1008911876090232876) (lf 16308986035) (lf 16308986035)) (node (lf 133605092925651) (lf 882810541465698342) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681428) (lf 7748479269057321205780) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698111115) (lf 131954482479180) (lf 14698111115) (lf 14698111115)) (node (lf 16711688377) (lf 1116994970222952506) (lf 16711688377) (lf 16711688377)) (node (lf 991329) (lf 122607895380024) (lf 991329) (lf 991329)) (node (lf 139105067245805) (lf 7231970444888118886438) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12953329809) (lf 9150449830861283524624) (lf 12953329809) (lf 12953329809)) (node (lf 5704884293) (lf 9150548947436481200212) (lf 5704884293) (lf 5704884293)) (node (lf 123709958095008) (lf 129755190755432) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211559) (lf 8707746011679214305340) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7748542345840383574084) (lf 1138821)) (node (lf 1368103) (lf 864776894657429532) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 860277697908342792) (lf 5436399685) (lf 5436399685)) (node (lf 1925283) (lf 738665112659066888) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 7896071247040891846696) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 1004411578487455764) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416036) (lf 828739304229896204) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1243039678052057092) (lf 116553870237742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12684927125) (lf 1117009263874179116) (lf 12684927125) (lf 12684927125)) (node (lf 6241820693) (lf 1004406082405629994) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 9002758795676143108132) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 1008926176385433690) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 9150548936441364922432) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 909834889686761540) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 7305793452179133595690) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3293529) (lf 8707854103567829532742) (lf 1409392645)) (node (lf 2751782949) (lf 9150449837458353291292) (lf 2751782949) (lf 2751782949)) (node (lf 860241) (lf 1062972116733624328) (lf 860241) (lf 860241)) (node (lf 15906676933) (lf 7231970428395444469768) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 89620667007004) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461225) (lf 9298239969427482083368) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412305) (lf 860280998322323492) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 9002893890470824935436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1499287) (lf 954870335869190202) (lf 1499287) (lf 1499287)) (node (lf 135801968418983) (lf 105558217064494) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206549) (lf 882810542271004722) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121032761) (lf 7453331372673524531236) (lf 8121032761) (lf 8121032761))) (node (node (lf 1319067) (lf 756683905322778640) (lf 1319067) (lf 1319067)) (node (lf 16980091037) (lf 1008922871206674508) (lf 16980091037) (lf 16980091037)) (node (lf 123709890978005) (lf 1004418178912763974) (lf 123709890978005) (lf 123709890978005)) (node (lf 3219847) (lf 846774593460338738) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 9150566931048665137180) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132727140427) (lf 1004410478438940684) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121098345) (lf 1062924286098735112) (lf 8121098345) (lf 8121098345))) (node (node (lf 1140957193) (lf 107213658357800) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161132335144) (lf 1116992771199516716) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 131955422773392) (lf 105014367158308) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 9002947933666353479692) (lf 16577896691) (lf 16577896691))) (node (node (lf 101165808402568) (lf 1008913531800387648) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115288719529) (lf 1080987063388209198) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 1004406083345154104) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 936838889426518052) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214830097) (lf 864770297587679248) (lf 2214830097) (lf 2214830097)) (node (lf 869299194305118368) (lf 1117024657037197388) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 794719) (lf 122609505992784) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 7674737348549831868472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907717) (lf 3342709) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 1116985074618040360) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 1099000914021089292) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 747674510937079820) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 116559171977260) (lf 3422724115) (lf 3422724115)) (node (lf 12685090995) (lf 113254932774956) (lf 12685090995) (lf 12685090995)) (node (lf 8929188018558074372242) (lf 909832139229970470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 8117450179329202356244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537050976269) (lf 954876383787122766) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 9150666026733141884986) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 1099000916973879352) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664527069) (lf 891803992664358950) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 1008885487811264528) (lf 319523) (lf 319523)) (node (lf 125357547602052) (lf 9150593983432754987092) (lf 125357547602052) (lf 125357547602052)) (node (lf 876645) (lf 1099008064269221996) (lf 876645) (lf 876645)) (node (lf 3162419) (lf 891816087292264508) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 936856481612562500) (lf 1138823)) (node (lf 30239724199943) (lf 1116978477548273692) (lf 30239724199943) (lf 30239724199943)) (node (lf 663623) (lf 860280996443275272) (lf 663623) (lf 663623)) (node (lf 1876069) (lf 6936723444023752441864) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 107212047761424) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 9298023796645367906344) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125297806) (lf 1004417076045676564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554573168868) (lf 7453331359479384997900) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1220755) (lf 123156241842222) (lf 1220755) (lf 1220755)) (node (lf 846777896962130068) (lf 1117010363385823276) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 64327672045637) (lf 1004411579963850794) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 7305676355290286866468) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730837) (lf 1080987068958376032) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 9150666030031676768320) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605901) (lf 945863686705791044) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 9002893906963499352106) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9002956974950468698186) (lf 4630683653)) (node (lf 2751782921) (lf 1008892084881031196) (lf 2751782921) (lf 2751782921)) (node (lf 50033081294923) (lf 1004384090159480844) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 8707709954294892953608) (lf 15369543845) (lf 15369543845))) (node (node (lf 85771571798154) (lf 864780749122306076) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583834159) (lf 5100650540) (lf 7583834159) (lf 7583834159)) (node (lf 5436448785) (lf 860290893927120932) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184976) (lf 8707754992490189996044) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 1008911876090232878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 909832140035276850) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708437688) (lf 9002857874867945439268) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1826977) (lf 9297915697060171284496) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 981902372551442508) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 1062972120894373958) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178765) (lf 7453376416366379712562) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513444) (lf 9150666010240467468316) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928551710789) (lf 909832137485139980) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 6272631652368769122316) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 114908697059469) (lf 1008898686447255592) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225878470707) (lf 981886979388424236) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618231379) (lf 1098983323445657636) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 1062926485121990668) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 12953526441) (lf 9298023804341949300790) (lf 12953526441) (lf 12953526441)) (node (lf 712789) (lf 1004411580903374904) (lf 712789) (lf 712789)) (node (lf 9298289549712696230074) (lf 9003074047650059616292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6510092321) (lf 1080943082922688528) (lf 6510092321) (lf 6510092321)) (node (lf 565315) (lf 8265105228598277226574) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 122609640210514) (lf 1843423) (lf 1843423)) (node (lf 3522847) (lf 1062950674377801784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 92364077383720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344237589254090412032012) (lf 1004393986301149204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 7305676342096147333132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 123156241842220) (lf 10403094675) (lf 10403094675)) (node (lf 12685041829) (lf 123151745384492) (lf 12685041829) (lf 12685041829)) (node (lf 6241820755) (lf 1004418176765280294) (lf 6241820755) (lf 6241820755)) (node (lf 16980549875) (lf 8707800032884510294036) (lf 16980549875) (lf 16980549875))) (node (node (lf 85837127537679366701088780) (lf 1135020368882270286) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001394393267) (lf 963875879145537600) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 1004413780195098684) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054703836) (lf 6936804527508742930474) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 5839118407) (lf 9298167939321234718810) (lf 5839118407) (lf 5839118407)) (node (lf 106994141370981130044981282) (lf 6936606350433440595976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 8707773033276978577468) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 8707854102468317904964) (lf 1335435)) (node (lf 100616656707719) (lf 837755297698627612) (lf 100616656707719) (lf 100616656707719)) (node (lf 581641) (lf 891817738707189768) (lf 581641) (lf 581641)) (node (lf 7047258149) (lf 7305676339897124077576) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 107212048007184) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 8855364989270316662824) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 105013293416468) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 8707709956493916209164) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295474325) (lf 136352529055790) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675118133396) (lf 1135030259721961516) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510330785989) (lf 1004423674591936554) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 7231925407792333471780) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 1117024662070427760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11658900734477227884572) (lf 963883575726948428) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 68725987057749) (lf 107764958167108) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 9002902914162754109482) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 1062964968028962898) (lf 11074084997)) (node (lf 2751766537) (lf 9150512887853136592924) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 860280996711710732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 8707745983091911983112) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301739535) (lf 954870333855924252) (lf 5301739535) (lf 5301739535)) (node (lf 7583670313) (lf 119852807602220) (lf 7583670313) (lf 7583670313)) (node (lf 6510223377) (lf 891817740586237988) (lf 6510223377) (lf 6510223377)) (node (lf 16175186128) (lf 8117477196528920117260) (lf 16175186128) (lf 16175186128))) (node (node (lf 12416376969) (lf 927847087293972544) (lf 12416376969) (lf 12416376969)) (node (lf 35737953558569) (lf 113254932774958) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 990896933328093234) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 882795693897973796) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826971) (lf 79169937834000) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 1135024762163740748) (lf 1564859) (lf 1564859)) (node (lf 139103322218653) (lf 1004423676739420234) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375377) (lf 846777891995222072) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 32438747504683) (lf 864783491727196200) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 1004418175020449804) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 7305649320498383061004) (lf 7181262891) (lf 7181262891))) (node (node (lf 114909770817677) (lf 13086605356) (lf 114909770817677) (lf 114909770817677)) (node (lf 12550856883) (lf 927847081589604396) (lf 12550856883) (lf 12550856883)) (node (lf 50033618214931) (lf 1004400584578973734) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 7231925398996240449556) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698127515) (lf 116561319460940) (lf 14698127515) (lf 14698127515)) (node (lf 16711622825) (lf 8855301948771138011194) (lf 16711622825) (lf 16711622825)) (node (lf 991319) (lf 945860937456959544) (lf 991319) (lf 991319)) (node (lf 68727329235005) (lf 7305739406784581795878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15100813469) (lf 7822284257551779889168) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 9150666037728258162766) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 122610311299164) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 7453367414664683094076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2885902347) (lf 3473789) (lf 2885902347) (lf 2885902347)) (node (lf 3020251149) (lf 1116985074618056744) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929465414) (lf 1004400583371014164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630956) (lf 7231925394598193938444) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161207443) (lf 136350381572140) (lf 14161207443) (lf 14161207443)) (node (lf 16443138213) (lf 954876376337989676) (lf 16443138213) (lf 16443138213)) (node (lf 51132995625029) (lf 122606687420454) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 1062930883168501780) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663781805736230924) (lf 1080980471888609364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 1116998268757835840) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 105015977771068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139544861982818492) (lf 828755796904312874) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10773096719422698307588) (lf 8855446040869469945872) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 9298240000213807661152) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 8707493781512778776584) (lf 1876163) (lf 1876163)) (node (lf 3277117) (lf 1062952873401057340) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p25728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8485050a387c2428a853c6df214d425e1f09096a0db0f5c83650738c4a41ca1f7c1df07dd41f602d907ca12b0edc84a500d87c240320d2c3dd0349417e1ee905ea0b318dc82c449b8bba126a138c1f904e109d60fc827484e707e4139457d8bb215f21f6c3dd07d90fce1ee83f287d70f741f5444b87c2112a222c3e10889110e1f08442892b177424a44938bba124a24cc5dd09310cd61e0833486730f0419c433b87820cea275c3e309d50e161df838486ff0efc1bf437d877e0df2114c1f7045108960fb8224845707dc11544f387c613ca276c3e309d9088e0fb822288170f7c20545538bb6154a2a8c5db0aa1153e2ed854e86670f04199433787820cda176c1fb05d909e60fc8278881b0f7c206440987be1022202c3df0809101e1ef8406888f0f84223444987c21122278c3e309e1152e2ed854a8a9b176c2a643cd877a0f321e5c3bd0795179e2eb85e68b0b17642c245818bb216022bfc5d90afd160e2ec85828bcb175c2f245e98bae17a287dc3df21f90d561aa90faa22318c485250d787c6435a13bc1f904ed42ce0ee90b2a0cb176c8325071878241c2887c04b10ed21ce43386e88fa71f4c0d647f790e61fda884d1090dd144360f080e8a21705740cd5109902621b2883c1dd07a144160f183d0a2071f1c43651018c5e0fca87fc6890d16185287ec0650c96103287dc3c10e3204bc19b50f98b76179a87bc2bd057e2792776c4fb0a2a144477650f58e9216e43bd44ef87c613ba879c1d10716054c0bc50f182ce030c0e5484583a621140bc87d190161f42877d0ef135a0b0c4da50ef85820b3453650ed83c2051a875c74b06fd0fc602083f0a1d31a8c3508614a1cf0f040978332a17718dc85d501d9de613f480e44ef8dbe13ba517c3e307ba14e2512cadb145e28941c48a16a1cb07940a544ef820a13ba5b0cb6114a6167451d4b618b4216ac5e54adb96c22bac1c58adaa1c7175c8714381877e0e02871c1e50bcd43860db81c5028d437e86981d90372067a86ed0d521b1436e66684f71991436602c8228a1af17642ed84eaa1ab1924322879885b707cc16d50d383b2051a5b4c2b916752d861c7839516c1291e5238b6907162e2a868c3e301f613ba867c74b070143365bf8a3b07162d9a76ac3e309dd22ae3c9879111550f3e1de81e307560f3a1c1c3bf07053afe1df874b070509de336809304ed1fa614587e89d533afc8668ea908ae3b52866cebf219a115475650cd88b63afe7618ebf08da3a8a865c7870e712f465e18bd10b1a2f22864c1310a9d431e22e8459203d4316019862307d11fa623886230cba0f5c0f8807b006609bc3f483e8902720e440950c3835e06e40a750c1a0c2043a3e3c8390f8d42fe1eb846f02e241b484990bd902a1f2640087c8a177013405d50b98c0618143ab4fd38c963f4a85bc3bd03d60f3a85ac1eb07a142ce1d683d0a1631e841e350af83ce0f42856c6210eba1a12855c6250cba07c403d907304da214c3ec47ef87be17742ed840c8cf3020413645eb90ea1fba075c0eb0cee19e45e640eb95ee19d458f40e581d606cc07241518bae07ac2f5414d829a06c40a850a9824614f2853c10509e50ca61dc8328a14b011405d50a381121112850c15f02b6111284fc5db0d2e009c0ac81ca82ef173c2f08177213320f43e5c87d0f9540ce0f187478262053a106c7470e8a185205dc1f5041902de05b800f0175089e0fb8226a01b02242234fd383ee3f4a75dcebb203242648064ebb9d76116422b8ecc9d7740cc2388ebaa13b0ef41e9509b82aa15ca84cc45f08ae3a9284bc089089121064048843108103d602180f5004d42563a1815706dd0fbe2eb85bd0bcd069602583ee8347068c0d781a4a12714740778110840b187c102509183c2053a847c161004d423606e80b2a11707b43ec8204a1131d2c3cc508783da0812842c8570fb9420e3ad84730d0942063ba8692a0ff090413d8202a0fb17fc2fc8408a0f71d6c28d86eaa0e707b40189072a0f307640a5507781ba02d283ac80f10af21c442b506f8eba1baa3f4d06f0fd141ce14e8206a0e31c8c09d8336a0df21d440641418042003c1f7413d828204f40e5506d8c4e00dc28e83e8a0d71424834c0f10221419e3148206a0cb1c8c09d854ea0c70444830c7df0f8b21743e2505f808e0fba82ed05d05220a3c6ff505d9be60a5c708505b810e02c2343c5d70bd51a0e34385ef0d0503de32d845b0d0903d607b80f5039541663178f52a0af1524392505587ba18bc1f7443f800e000421f44978bba125a40bc875102d21de1ee905490a721d43f448298262072a3d8c7b110511ebe3d788528fe30f7431b83ee887f196c21f47e78fce21dc3f850558c6614c41f9505387ba0fba3f2c8750fc91fae43887ea8f83218c3e04697826a04e401346938d2e17ec3495051826e04cc013504f825a04ac01343d1877a0f427e9c06504513f363fd888510f101c60358071004d39f6148828f04f639f27e3cfcd1fa611c47e34fcd88be11647e6504d87c20f748268ff708e23f7a826c45f08b23f9a48ec61b0e561b92455c1830316072a101c1ed0405225e44b891d056a22aa4fac9f5209712d425e84a9174527d625b8bc9097e27c225bc4b3096e127c4fa4897856e0b3444b504980ba01840e55047856e0b344ec5045808e0fca821c1d7078d) (q (ReplayFast.packedGroup 6 0xbb40828cf4a3db09ec66d51eb8e5a1ba28f2d1d31956081c0ff8629047a340c1868ce0a3af474c655829b0506475a8ecc4c701d146de1df83bd15a2477c8db51d3a3a633841df8793077a33f48f28c75062a0c3c681873519ca1cac8ec51e9878a33928f3d1e705520b0403a89d8a3cf2b1403a82b51391479608391d32365478e4f382ab167547860e181b5028d477e1df91c2a3bb01348edc63707e5476608e8a24a3a7071c0da81bd06060c2c178830919ca340c66e8c7523a630ec0cd816f23b2339c85d82531826038c14980cf134947660b786c701de0f5c28e88390f861f142f5881105ba21c41b691d79a02475466d51d386ba474a8eac3bf1051474e1858d03060633943c68797222233f435e8d010ef21ac43ae8295164547461a091cca39f440c08751cd821e440c37451cb8d621a028e4c07b0151471e03a8369212147161b48738a387021c13851c1806a46fe0879061210d46f63c98738a3771e4c39b51b99a020a7461d51b786da336a8dac04120a546ce0e181b5029546c61b091af8246052a8d6c3c100b2088a8a5c4c30d0d420e26390828dbb1b748a551ab8e821d928d4c03503fd469e0f484c90bd146960f484c90d0d468e333868ca29f03048a751a18f1e1af28cfc6fb0e6d467606180c5004d466e0ad8159233301bc0348026a32f054c3a0836e86e30e6c12f8370a32b0e6c1c98ad8a327079c84e519186b64272702ce05049608fc7924e059c56090470248838726220a8c7d051004e0b8419b518d85ca0e0207ac08703f203d2820c087017103ae82080eb1635462e14b82911ccd46267a9828f1dad41060758bff0cf62f227edcfdb1fae1cb48204fdb8e521cbc7ed51878276154a81ccea910ea404423890388207040c07f81ca94a3168c2d2858b14a14616897812f05f2052a8c1c1e706b242728c0c00d002e02e25efc3a9220d2f3e1df815d03952e160ae83829403279c2578b8493ef047c0a444c1979e2ff2258c4b117fa280c2578bde896327dc26084b117b927de50084ad13ed44ae1c4825f225545fe04391578cce09d21d3c3a722ad45f625e8bcf979e12845ef44e589ca153a8bdc66b04f145e639f8764a2db45b40bc48838cea220a529d17914a616b45e551798b4e168c51d5177904220fa84ac7fb212945d609d8550a1571e7c855457f87c60f842bf51738f6a20928b8c163039545be3e8817aa2db1f3c3fe488382a61d04441817a90931ebc42441df83be17a28b5c04721d545361df914ca2d306ec074516780820fb28b2c6470815458e419883ca2c31f3c404515f80b2009a36cc6d90e49427e057909ea2bb05640ad8026a2b704c42a851599066207a8abc15d1d7d45563de885aa2a71c6c3cc5151886e453e34f8482a29b1d3c1c0914b8db21e628a4c6c7108d451e0ec814ea28b1d242d8877ca287169c3cf85e086e3054c3a083709053199c139411b8bb620a208ac11b022a009a8a0c823109944fe0e08146a27b1d0c21b8572a277414419c51398182121289bc49d0bc944d63aa858486c7078c1b1909ca26716142c184e50b9944c603a81e101c544be0978336a22f19d43ce85ad02aa1cfc21b8765222e15ca896c7cb0fa5220e3b287d18fa2220a895c1570e860dc2894c12f0671449e02c8226a24b1e7c2d1867b215742ac2f051238c5e0faa890c1df0b7e17a288fc1df0d0d44760af8582a2371a6c24151198c96102a88bc801110144560ec811f0339444e2df90c6908321042f05101825e052a87cc15302f543de01d90f1811202e286ec1e90d0d431e0ef85e6a18b015403b47bf903a1efa85fc7c10f9942c60e0814ea1571d94428883c83d70ef40f5405783ba427202ac05500ae072a3d9c7b30fa9426e0f1909ca12706b442650838d4a126283fc73f10c141ee35286bea0cf07dc86e417783a605da80eceed2039410e310907a911318a483748878c42420a442c5d721f121f615d90f690f71764878487588be431a438c47121890ed61da90b090d70a748554863806e42fa33cc65f0cf121862e8909a908700d4833420583da081241cc037212520de30f907e85b307cc16c41ff83da07fa135c1f104d509be0f8826e84db07c413645e18b9e178210dc1ef043508760f7821c840307b4100426983e209a2103c1ed040d0b760f982dc90170ed482143c7876a0f1a1f4c3d707d113861ed84e08adf17442b745738ba215ca241c5d509051ed640587b4835b210c0d647cf90861f3a411c8431045200642188368017200400547e390021f8a3dec8010f791ece41c87b2905f20e441747bb90721eea415c8391055217643188609043218c410485190fa21ea419c87d1065206e43e881a90632214418481d910a20723fdc8850ff5213e42e886a8fff21743ff47f990ba1fe23f6c8710fd9211e43a88468f5b21d43d6482790ea209a3c2c8870f09213644487848bef21342fb484b909617da424c8490bed211e42385f68faf21442fb47d5909e17da0d6c7d503591ed63eb81ac80171ed400547b38f66002a3d6c7ad00150ede025852d07e50dbe1db836e86e30edc1b845718ba215c2240c5d5090111fe2ea847e890b1754242444187b21102271c3db09c543ae1ee910087e30efc87543d387ba0fc20f5c1eb07a543660fb90d8a08b0f7482250c98bb64322867c3bf219d43f61ac83cea143) (ReplayFast.packedGroup 6 0xb44167821b009e03341a0807706ba3542029cd031a22012c31f823303de1ab435a827b053e364c10e867901ba014c6c78d8b090e133a680c7d90fca3134025863f0466014410e8d011b46340c68ac29f1a21340e1df86671861340602582330c7e019c3ed87af0fbe213c67581c3036a22246d3830105ea051a444d1f31b2e1cac3628d5105de0bcc6b88c890a122222443c65d110d33f62b6844099f300741764cf38402421434040f78152166c07b4cef85560b0459c4c57987e306462b4ceb8d62195a673c0f1021d33966b683011a551b5607883bf078247cc17686d51bb532ce07780f1196647cc6634ce180f601f46888c191b1d3376301869499b7003405d4c27877e0f04609c273182609c2133ca59056a297a025c2670096309a65fcd11050635c2655c6030d21314e1df83c101f20bb2615c62d0ede1c2a613cc271856367a618c08704f130ae65584111b65029603d80a4984f32ac214841d1b1530661df82768097099c02583c10bf208ac02c8cab1831307e32e88469833306420f84351b65306660f841d1855303e00883f29817147c2f34c078f5a422a142c56d1469012e13383eb0096414a0ffc0ef021d012e27a8cab077e0f04006800f002200a40258041009a011c111822b045a180c302827905da301c0ff8db31a2a323465f8d330c3e0a1407790c1040507fe0ff8c9f0842302a0ffc3bf07820bb413c84f5083e303c60b8c2b18320a1430f80ef03fe1f843ef87c7109e04440b88c270a5630c436391c8980f31946298421180d32ae1e08c758c9601941154c3b98761cbc3968dea987735943948d6c9827180c00b822a8c2f199484b43ed89ea0fca133c61718ea099c673910f1a0647bc8e98cab19fa187c1f68cf90a1a1ca4374886f0fc630ec0168c130246459a61dd1d31956187c120908684cf0fb467c861718ea099c8e98cab0f1a0efc0de803923ae11b423784551a0230ec67786650086022484b82790b02336c8f98cdd04f647943ef87ff19d602cc0b5819319ca0f141b68ce1073e0c343af8d0299d70fb467c91d708aa33bc2378c3b08da3404332846119e640342438ceb01ba105460951d787da33e430b8c7504ce475c28b91e8a3af474c65580390c56185c63a826707d2205440887e3109e421c10391d719ca0c141898ce11a060d148f786e887db0fb467e51e99a060c3418991e919c1480e3f087bb01510fb630b8c750852339c025852d07d947d602583ec8c2f185c8fa9206a403016c20551f58c2e13d42898ce723db18cc1f54cf58d6219fa30bd1f523a632ac01a8cf519f2430430b51b98d860b7230bd1b923a632ac01a82070c2e18ac67391b523d946e68e98cab077e0ef48eb91b919ca336c14382851a0230ec8fec77523c306641d84cf5a3a632ac01a826703da4784681862919ea48044214cf5a3c2340c8f791d3195618a48fa80350fc21f7c3e3884f19e947868fa91d3195600d48f090c123db304c8e98cab23da08fc8d451e1a3a632ac01a826723c2339c31591fd0fc2081c900c2bb210d47f68e98cab0c5647d401a87c7102604441f4817308da339468087712401478631991b484cf474c6558cfd0c3e47b4901803523ea081c3f087c7021e480c13391fc99eb044437587592401099e8e98cab19fa187c8f69203006a081c3ef884f23c233d4672826715a306641df83bd0ee60ec2133d1d3195633f430f91ed240600d410387e10f8e47d4902811123fa47b4902920323ea474c655803519fa187c10387e10f8e04441338ce715a2481e28a8d02a40b099c6738c3b23a632ac67e861f23da480c01a82070fbe213c0b88cf915a2478668191ef23931ca428a86e895a333d46729203060e18cc29583d323c1099e61d920519b633d467291d3195633f430f91ed240600d410387dd10ae1f843dd87c723ea0efc1de8ab515a2099c9038d01239211bc22c8cf919de1dd433283b10d2a05ac31681110a3a340a8e4d1d3195633f430f91ed240600d410387e10f761f7442b8cf519ca481466d83bf077a2b4455a8267240e3404409906d2392340c0b587710761481e1df83bd08e21a148fd91c8a40b33d467291d3195633f430f91ed240600d410387dd10ae1f843dd83bf077a475413982711a02196403c847101521a148fdc16b0eb20ec28dbc471239533d61de9203020e06d40de838719ea066c61d816f23da283a67accf519ba47b48db4cf5a3e633d48fd91d3195633f430f91ed240600d410387e10f8e47d461d816f021147ee9028d0323a632ac67e861f23da480c01a82070fc21f1c8fa91fb0222141c2818ce723ee33e28fdd2051a06474c6558cfd0c3e47b49018035040e1f840b98cf923f6141c67391f78c6647da902c38723a632ac67e861f23da480c01a82070fbe213c3f087c7020e0efc1de86e123de0c7c8f98cf520d61424375839315a1480e67e8c7524060c34681872923da4814901835f077a2baa902d1ed077a297c67e91d3048232aa901cce123a632ac67e824323da0ef452f91d304ad47b68e991ed1955478608391e0a3db47b48dcd1d31956477c8ea91b8a40305ac1df83bd02e60ec467251ffa36a05228fec50f19f147ee3e391f523a632ac8fcc035021d47de2959044a3df1b1c8f78cdca3eb03c40778cf519ba47ce1df83c123e3041436f82eca3df0efc1e086c30d8a))) (q (q (ReplayFast.packedGroup 6 0xa6c6d987d90fc21f7c3ee87db10a617ac3e388570f5e01fc68885810bf6182c385822f0e4e367c31f8cea80ff1ffc077804b06da197403f82d904d6084408442a39a0618b4688828306da03bc02583bf045e0a7c8d48a730fb20d7c2f591b90e1509be644804b077e06d40de875904de368c681876f1a22366c0cf836d02e60a7c50c426f806a3014312829b1b661f643ef87dd10a617ac3ff885700fe34442c086590cfe05b63588d9e80ff03bc02583b306da1974135826f05ba0e741cf82d90cfe0a94151807f0d921b2c3d4816d064e424a004c00918fa09a4415851300960a7c55d482b807218ac6d987e11026341c2898c191a060fa469b84571a8d09a614191df1a0d002601c862b1b661f7442b87d90bd6214c415851300120a0c8ef8c788013002463c8c191a0616046488ca30cb2115c8e58c9e80130db4434826b04d217d400482dc90d30a7c02548598c5a199434a4109877e0ef4084839906ba2a12415c62b0072012c41587ed105b03bc860482b80960efc8ef8c7906da0a7c59647d596d62db42c78a268cf3213c42c45f7997610a46674289843617cc16d40818e120ec2029c053111230e40408cd705ea0bec65a8cb723be1b54657408180a6222461c808123be32ba118c81320d9020602991f31112331c3628231187232ec282808118a631c41df83c105da0044076801d006e17dc33c8cd30c2e15ac271882d0f920a2233cc05323e6222466386c5046230e465d85050102314c63883bf07820bb400880ed003a19e43758759077a291c8218cbe8bef331c28286c51986197c2fb80370f8a043a2fbc3d7009607bc64285f68cf300dc282886d0f8e0a26088816b017102068f98cc70a0a1b1430585fd0b0232bc1448cd30cf220ac3758867104e138c2b590971986020432f856d0faa332c34a877504fa32da415c60b0bfa1d6434a4679a3e632cc63882f305f232d465b860b0b0232bc66385050cf11f564298581195e20ac02542898c16160465791f3198e1414362804b0cba1f540048cb318e20be465b875d05121bac433885310570a7c13647d58c161604657865d23e6331c28286c5190231c417c8cb70eba0a2437587d510d220ac42b84e315b642b2640c60b23e6331c28286c5190221b437587591a1932063628c809a1b0efc1de875d0eb632fe65b91e119951f561eb804b03de1f54642c63f199d3206283882b1026138c8368adb8ad6115c84b8cc29113222417e823123e6012c0f782f705e22b6c6428d511902357c6228d4d07ae147436280f123be291c685886710da197441388471026138431d864120da14fc6aa846308ae10146ae84871ab1321656d82f711120bfc17e823123e632146268d7123be1b546884c85997e30d464291df0daa31e265fc66f0f1a1de465f8d0d01e2147401b8d1b189134361de91df1ad234343ae83c5052a2bb26b4c0f10d8a147401b804b077a0a0414f8d6923a22ad26b4c3c11561346e8e78a46997f31746bc91df0daa346a56dc2f105ee0bfc6368d871ada477c36a8d2691130bfc0298cbf11122b6c63482f11ad20bdc6c191df0daa349256dc23115b6365c1788c449b2f0bdc62491d50daa30fa672c7350e56289256dd1d50dc247cc1df8793077a0bf417b82f119ca31e468d8d0b1a1a00dc6cb906b0e6a34843958ada9b2f1b1428e87c710da1ba43958d2099cb1b8402583bf077a33946408d4d0a3a09f414f8abb156a2acc29d838d07162b1c2e08a0c99cb444436a804b038606d414f81470dc21e4c1de87351afe1cac8f38b3a9113368c8ea8d1105ee0bc46b88d510dab012c1de88888463014c02583bd0462189c3108cbb1b460bdc17891d51ae235444448d108463014c11886230daa32fe02583bd19ae37bc17b82f123aa361c6b68d27111309f444446d58c3a0bfc667423199760bfc6d34053a3e6012c029862b0c5218946268d971b4e368c17a82fb0602340c6a88d711912344411880350daa0a0c8d487e10f8e0b3e27e810e80a732fc167805323e6012c64f8dd51bd608bc01c8ce49bd747cc6ea850701e200e40258deb05ea34ac6b24de3807236ce6d990869bb7007400880b49b8b005c05a4db3845e012a6c9c3e91b1741d43404d2b846246fa36ac0ed0da934063ba869499cb306c8434cbf80a6367a60dc50901e24302523c5090d8a41ba167c05318a6182c17982f9059e31346a88d710b02344414185811a2235c402583bd11130a7c1e28ab4859f012c01c82cf10de1f8c3f6c22f210d0b3e1798c530d860c048f982cf18ba31b4622850523d50b3e17c82f318a6182c18091f305a20b3c2c08deb0fda1cb468547ed8fda1cb46a647ed9aca19e602583bd078a0a7c0918b328b030efc61842cfa3e60c04168803905f20bcc629860b0d86012c3c681bd059e08c484387e110260fa43748d870cf216046f1909708aa371233cc19502460efc3c983bd0e6e291a168c51109f2376a167c2f318a61b0c1698ce50dd20bcc8f982d319ca14146af42058e561ba2029c429189a012c1198053040a080401a8c8923be0be465f4053989a1f643ef87dd0fb6214c3f2884f0fda1ebc6808c1b00a6368c3588da3009618fc11981fd041e1e5c1de86571112369c17d82f51ae2354435e8257078a2a4a029c03b009618fc1198d031a22014c32b804b0c7e08cc13d829f043a) (ReplayFast.packedGroup 6 0x180c00b844a944f11bc1f44a19a2061baa4f6c125033d22261108614895f1c243c583af0ef5129625781c5036e12948d748698bb617645db858d177d12be2eb85db0bb212bc4448ddf10d22fc42c88bb890d3377c2ed85d90b3a16245db485990b212f44344889895e12942eb85d90b8617144448da1121e459c870490f8f160edc0cb910f0c5e1de2444c8890bb2175c2e285c31ace176c0db81950fd6065c6338dd71b020f2c2828ded0ede37a423883c516ed12be25281c5036e12bc6d09167029d12be4878dc10bb612bc5d5490f8bb2176c5f085dd17aa10dc5d5488994323282252c8890f2a129435f890f144e36844f685db0bba2bcc52380dd185a10546da90fb080e33fc00b8b4122ae0a7c6914a4798ce0a3c1498cd1060636024fdc9f30d79243e4878dc113f63684513c9f313d927ee22c844d18ce373c06e842b185927ce0e481b70c5e46d482f80e293db1e5435e490f8bb217742218445095e17ec00790531b4112962eb85dd094a13346e744af8bb21774851867f18ce11c46f444a58bae176c2ee84a513f627b425089f2894b176c2ee84a5095e12ec5cf44a58bae176c2ee8bd7094a2ee2444c90f0bae176c2ee8a2717ae2ee42518888944f243c25e85d70bba222250cc51d0a0e37b43f98dd6921f175c2ed85dd17e62f645dd84a11113132c6e748698bba176c5ec85d7094e2fca42cc5d70bb617745eb84a917e5210e2ed85d90d861b1462f882d81f613ca415c62318cd1ffe3b785c28fd7176c2ec87ea8fe71b4c86b47ed833617123f5c0fb09d91f9e1f190a68d97065c2e346c986460b6a340cc5521f630f233fc5d90bba199422146418bae17643ba85c28c47176c2ee842d0826302462a85ef80b6101a2becafd15ee163457a44e58cb6188c6c9448783c646421d9c1f703ea095a1cfc06522310e761d290ce863f14941e942d98c36472216ac36b04f10a9603e845d19f9098e14c826284d713542c3826a85471dd4134429b8c520a6490182068513177c2e642878e9215f2135c57d0ada11745d642698cce1a52132c6670d21098e0b79063040d08a623586af0d01086e2e1815f0b9908663ef884f2391085e1958228842b430483942138f92043a108c7070ef10446048809307050206391918680ff007405c40098bee014c00484f5042200e43158081063e084c6218c35189201fc07782070fb21f843ee87e30bd61f1c42b811102e6086463082dd0a421b3462e4213807218ac6d987e10f8e084c10a8429193d085627a81fe842718ac01c84f503861e4c1de8c7d1a5a09a46d987e10fbe1f1c40987ff07d21c0c3848213042a05cc1c9838b1a7e2e6c290854f0abe2e4210ac26318f9084e6968c7d09ea0efc0da81bd042604441cf80f11a7a14840cf8d3f0bce168c510421389ea05cc69f852119ce34f2040c211001217dc0298215063a18ac01c82170c5600e427a821b0fc2204c1f4808115a2326c109845505363242040c03904361f843e383bf077a098c0b5808084c713d4089421b8c56378a10bc4f50096310c61a8c4501de34aa10ac5f7001213d40298217188630d413286c701de085402542178bee08440048053042e0c1c29e83bf077a47f210bd1df0c5600e41eb84f5009607bc0e18793060e085c63e8c791946329c143865d0d8e081c3ec87e1108e204c31d864107d232342318457192a32440448487088a13942024217860e477c27a82170c5600e410d8263105a081a131d1df04f6349210dc62b007220b41488206842f18ac01c84f5009607bc6838d471a960a1c4218c1b0fc234f440983e908da118c22b8d3f1a7634dc2ba90a3090e10446994213993611b46514211801213d42fb8053009634bc6268c8904260c946a8821101de012c1838da70d8e085611782a4842334bc0258c89042603bc01a8d71042a36cc2f785f10c4a368c6818d1105060db48d482dd04221fcc3f5826a842b34bc64480ef006a13d48604213809608bc01a80ef0096085c10d40098bee002410a821284c318a4363908705b617ac3ec421b84c21f6484385f10bda0b6c3f3821a84c31f942f58288842f477c68a4213989a477c68880531a5e322407782d5042e46cc15182d9060e369c314890f077e2cb401a804b15760a94131826104250b668ef82d790d23442152c0350c520a9484342a3a3be0a8c68842179912070c0da8515042d0b560e181b50d8e085e6d383070295085600485f700a6070c0da8217186a052c289821504cb0c1c636421580a6310c077862b00720b54025421383de084c10a87b2842f085c28582170a26326c5688511194d085e8ef821718f2477c68380ef0c5600e402582651a160c1c69382d58d8e1fb4152c3bf077a1f843ef87c7109e04448fd86ea84cb012c1e083bd064a2c9c5aa82a91595085e10b84291a85085e13d82a300960efc56a8abb05aa0994315803907ae07bc1088217180d0a8e1df83c116a62c9c12f8aca85371dc442c426f81e61b342714009801235c42148d7e80130024626842918c908661b68c57187e03bc1eb83c1077a05cc1c9838b18c209bc634876f16ae2cf416b821884df115c32d86848433012c0f783bf0432085c3eb87ad0cb201e413c407f85060a6c61f91d518d100262fb8053001201fa084d1df1a2101fe64480351a5e30140258317063e09bc1518da30c4a)) (q (ReplayFast.packedGroup 6 0x324c0ce80f700fa117427a82a5104e1424639861f006209bc3f087bb102602a41f481751916321c29282fb193203cc63f45098e060c441858c87190605d43978a16854b1c0c03e845d0bb21edc3ec826f18e60c441858c87190605d405480331916149464c856d0e5e293a137c61f0062081a07bc00b01ee0a4c64340f786220a3c63940f38ada09ba03dc47300660fa44068815101e205c3de885701ed002e08584f50a6214a4284851d00f607c41528dd31b7e36741ed865f0c3a00cc22c83e9101a205441383011a8203cc36684e10016211c2a0804f0dd718ec3f78db0854b042c27a85310a52142428e807b03e20a946de8d910c3a00cc23783e9101a205441386eb0bea1ec41808d388f6314a46de83db09ea176c2ee80f309c2002c2a0804f080e36aa375c82707b601ec0f883011a7203cc36684e10016211c2a0804f0c761fbc6d542a58cbe0a946cc856d0dd50a9632f845d0c3a00cc1f4880d102a205c3f182a5062a20dc664451d9a26346468e8d1f0c3a00cc2b686cb101a209c13783011a111426294853109ea142428e86271b3236446ce856d0cb61bae15288190f6209bc1808d308c4f10a40854621853a0c5466240f780fa196c152844101ee0a7418a8cc881ef01f407b451d8216370c6f08dd91b4a11642b6861d00660fa4406882704de0c046a445098c5a042c28485310a52025c2ed81b7037e17640d084291b3236446ce8d730ada05d45248703172114263b882688a0317642ee90a289db175c2ec876f0b9112968fb85d7036e06fc2ec910f0fd910fe3b985c287ff13344fd84ca87fb016c3f7410b8a12175c2ec843f0216170c2e2890f07fd0a163c585d70bb2170c2e281990ef1042e21f83fd1bae0a146f6810b0cde221c6e0878b0bb2377c3bb85010ada1d6c5f6443f87fa375c1428ded021619bc4438dc1094a1e2c2eb87910bb21ccc1ff852d1bbe1ddc2b6875b17f615745fb43ff87fa375c25281c5036e05242a081ff1b690ff608582851bda18841ee88871b82196c1ec84a5038a176c0db85d9214e149c6a28ca103e61b1c07783fd09ea147c6ef814908b6410c0ff886710da36d440b88470f8e0ffc21f810e87fb17642ed84ed21ae17f46074285850a375c29287f2850b12940e281b70a8236d40ff910f029107fe2ed85dd0bdd042e6f4810b18ce07fc31683fd20be36820ffc1ff1bbe0a14284cda107fb2c9c2088db487cb17e466e42859bd20edc43141ff8216319c6f481ff1b42084e317905e83ff161c10988871b820f9422a81231b4237b427a85db0bb2328429d803720da0f8c85388151a8a1f240ff42138216319c6f485db0bb2084c6eb83e3214e1fac27690d70fe6351465080110032181436185fd1bda1fbc6da82851bbe146c4438dc1094a17741f98da108aa0fdc5ce42858bae17648b585090b8617146d0875902d6189c37591031071084e0858c671bd2175c2ec82131bda1b141428ddf22d6170c2e28da10eb205ac0ca86270a0a328401b8a1902250a161098ded110e3704252856d0a022cb2109cde9110e370425285d70bb2084c6ef856d09ee156c5f442138bae17643ff410b9bd2221c6e085d9042614746ef845d050a368408587f31bae15b427f8bac82170a146d08033110e370428e8ddf00fa0f6425285db0bb213d43dc8dd707c6429c2948d45194207cc077817102161f0c3d68b2707fa36d23dcc51d050a048c26a8534850b12940e285db036e177414285250a62375c0a485410bde36d2142c51d0c5a221c6e08ddf08ba025c2ed81b7037e17641f9910f002232840ce84ed02e20a146eb451d8bae17643b7851d1b4214ac2e1451d8ede12945ab85211bae15045938db485331dbc2eb85d90a5e170a109cde91bda1ee46ef82130a3a1fac6eb83b71b4214144438dc117723344314803105321b2a1dbc62f076d1b2e22c83e8853300c431487eb1bae1b142eb85d9102a20443f1884f040e1bac14c87590d9636025dcc7eb1bae1b144438dc10bae176402490eb1b42116401986270a0a0fa4408884f0dd61d6408e85c6965b175c2ec8be90f221ccc2ae8bea8a3b048c109cded0bb61764650802f165a142428e8bb907c6429c28f8d451b4203bc109906c9773147429c8863838a06dc431451d812e175c0db81bf0bb21714320819a8a13176c2ec84f50a3a14246d08dd721d600442764b2d910e37040e281b708b23684431c62f23fd1ee66f688871b8201f422e8bb910c62eec650817101521ee43e28b2c977300bc0198ca117723682431cded10c62eee5dc8bbb1bae048c3f54bbb8b0e135429988871b8237b46d0851717752ee64438dc108ba12942938dd70ada2ee25ddc78b04d52ee62eb87910bb21ccc5e085d90aba2f125c8c5d70bb229342ae8a4e8a4f149c3f548639942218c6d08b91051e3342431c51b02e2221c6e0845d10c641b46a288150fce1f248348dd6972307140db90bb06ba052a596c02f02e2146c0894887965a2ddc6eb428b8516221a5bbc5db0bb217742228443003a182c2794213842620525b5c30f0ef92d5e2eb85d90b852d5629685c496a717642ee80930cda112a5a0c7730b8d2cb62528541148e36d2593c5db0bba10ac203805b18592bce02687f095b70ebc3bc4ad18bb217742228443001e17ec1f947e78bb617643f34a478bb617642ee8405080e) (ReplayFast.packedGroup 6 0x1f8440987e30062187c0f68de11bb236dc51383db0c7a36943eb85310d8a37c2005c7950d7a042c005852d0f2a1af4085802b0fba215c147861f0bae17642ee84430cb2132c3ca86bd012e042c0e485d7036e177407389f51ba246dc6ca400b80561f7442b87e10f760a3c018861f0bae17642ee84450b8a170c221807902d61d6432c80a3019a03442688cf51ba1001608585d70bb2002c137800503da187c0188029051e00ac3f087bb0532080c6e1821d0b8a1e2c03e8b570ef205ac05484a5102108762eb85d91031080e08581ed0c3e00c4147802b0fb61ebc12086b10476137c10e82031b8d0a6629684291b22369411dc45f0cb601f43e4823b09ea14b429786848053042c01483b70f92175c2ec82990c8217140b5862700561f6414780310c3e07b42ec85dd1b2236641528da91ae60f6403e86c5108e0a6c21d8439160100a61db810b0c3e14bc01486ad048200ac3ed87af08520a946d482038e52195a014c3b7085200a2015c0310c3e0a3c12082028053175c2ee842f000f132c6ca4005801609bc2728033000a0edc43183b710da203a002c10b0f2a1af401980290f921ef40028cc9110e3662002c02b0c3200cc0038001000a176c6c882a50cb6117c35882972396215440b884708821b1426e84d91b5214bc5f2402b805614b48ee8c1103fe107466047bd921e3352272c00b04de042c27287bd19aa0124214890f9b4a221e29691da90e70c3c6c247bd801609bc2eb85d90f7a21cc1498cb9032e1dd42e448738f1606fc18782fd070220a4149827f1a1d218e65e830f052635ca416c4cb1b751ef600587bd0dc209bc08581b70f2220b44368459198a0c3c1e88d770612356c39a886290db0edc0db8cbd061e0f441878d730dc2042c3c883090e6a354c431c3c50e562baa416c10b0f7a1b843c887290e662bea3dec00b04de139441687bc90b7336441cc30f1b1120b631383b7101f0a646d447bd99aa0c546f844e584de002c08587950cde1af43de880f09ea14b42978dc71b52117c358829709c9203e3e4882d0d62203a416ccc9062a3772407c5db0bb20a5c5868b1509ae2c623dec7950cde1af4085800b04de1f2440782970f7a36f466280490d62476c6c8850516191ef608586190cb6117c41687bd10b6472a416c45f00fa175c2ec80a902d6171240cc1970b89203e085800b04de14b440c8297101d206632d84291b21203e005826f0a5a13d408586190f92203c6de8d9107b61ac42388d8b10e1203e3c886e1001609bc399852d0f2a19bc35e810b0f920f6422f84290c32366415286c50e52472c3588855133a211a342c3d90fb21f8440986cb1b3236a415286c5108d08ee2eb85d90fc21f743dd885701521a140b587590b8d0876407852f0f9236f43f08813043a12946c8421d87b613e443840518c7e014411d821c902b0c3c3bc481188b23692407c1970bae17642978b408fff187c30e861b197a0c546d447ed9bba1cac6b047c98a461faa3dcc65f108d1eb631f863d195a43ec660426f8016324c3d6826e8f6f07cc42386cd0d8e32642908ca88f630bdc1888c7f195207cc8a447ad8f5a322c209810a8f5b0ffc3d6443f8bae1764295843f09490ffe3ca85d70bba0ffa3d6cc9708a611f42eb85db0bba2e7c5d185411932155428f8b9c8cfb1ac433e46c38bb61774216840700b63032137cc8f038a06dc0ff81488017025c0db81bf001609bc64e8c93033a1b0a375c5db0bba18fc31e8c7721f6323a361c45d1952042c2eb87910e661ca431085959476163c5e5451d886a107460681ff191d09be00580f704de14742ca845d0a4e1e442ec87330d861bac2b684f717d51bae6ee850d17651b0e2eb86211796047c2c78a3a8c4317645e2459581ee002c137851d08ba149c08587290bae17646ee856d1782176c2ec855d176d14a6394872f1add14760858435083a308c0ff8daa89bf176c2ee863f0c7a33c487d8daa880345cc241433b89be10043d642a58bb6177431f863d19d243ec6c6426f81ee002c08587910e66189c6c88da90a1a1ca4152851d19d209bc67481c50bb61e442ec8beb132614cc8538d310676050c5ad83251aa509be31f81ef0e52143430d83d90ada36643f5826b04de1b0c21e451d8bb6177487d8509883a363221ec84710e50a96085843518390a762ed85dd1a0a43ec6dc426f8bae177421e8bdd0b1e047c51f426b8bb6176441640f7821610d461481ff083a36c203dc1ed03e6333417e8d40809f176c2ee863f0c7a33ec87d8db08017042c00580f7221e09bc03d8d9d08b200cc085861d0fe6374c03e83d90bb617642ee826b17562eb45ce895d07d2137426f843d101a1eb4423804f08021baa135c7f309f2374a0bac0e309a101ee137878b053a1874135850b00f503ce2eb85d90b2a03ca03dc45d0fe6025c03d81751bb109ae27f826a853b11743f980970f16175c0db81bf0bb236642b6826b1782167c2d08bc7146a06843b88da515ea0c5414e8cbc84df1fcc04b8dbd1b7e364423784ff04de370c0bac5d7036e06fc2ec8bad175e16342c78bb502ea28c2137c7f31b7a36fc6c884ff08de188457841758ee2068207bc7f3012e06dc0df85d9193a324c0ce8c990ada03dc27b8a4281ef324c64e87f3193215b422e878b04d6175c2ec80f38b422f02005c097021606dc0df800b193a)))) (q (q (ReplayFast.packedGroup 6 0xa948fb829c840718fc31e826f040a07bc10e804d02ea090c05180050392010c2f685f30bae176421482a50a02137c43b829d0406219c43788270fc6421c00184e30ada013c0ca8b5484df08740518527047710a415242299a6a43ec66f421d838a06dc083814a840b176c2ee8cf721f636ba101c5ed0be608120f8c5db0bba308487d8c1483df176c2ee8d5721f6338a0e4c5db0bba1a020d0c25121b1065e30585fd0d2905d62ed85dd0f5903460438274815320ac62740a38a3a042a03cc5d90bba0224225404d821600a402680450fe201e2014c04d008a00a40fe810b0bae06dc0df87910bb21f240ca80a30cfe0edc18784ed05fa0c242e285c901721ffc39a839d079613d43ac8017010e14a4512885b1af6343c6bb86c50dda0f6c0f8865f10ce211c31d863d0fde35d2051c029009a06543c585d70bb217142e4852f102901ee3ca85d70bba1af4265404d805200140858c3701460c54637810b009a31543e48c5f0bb61e4439987290a8213ec5f3404d80f631ac08580a90bba176c87d8c3d014618643e48c5f07b6210c27d804d10ce034439486e481a3175c2ec87590eba171c0cb8c4a809b18fc0f78619108e013432d8c4116a63162051c52d0c46313a03dc82b076e313a026c1f10c32307a014c78b005201345b5804d0052028c03d40a9862a31ba051c315014637c46f287611071028e051875b0ebe21ca051cde10eba0c3c6be407d8ada356a03dc04d00521e5435e810b0f220c541848735036e427403d86b11be235ac3958b2505862e6a03dc07d0bae17645fc807b17fd01f66f08de51ac61ac43958c0280f7162c5e8404d80520014085878b0bb617642ee8c370dd6329464e8619009a32a43bb875b2146324c1ec865b08b625ac4b68bc70ada32648538c7f0d8e212c42b867c809b00a40028c37193a32942ee85d92146324c22d878b0bae06dc0df83110616067c643877d07961d842be8b81072a28f2014c00502161e2c0db81bf0bb200a461b8c9d008a185c649807b05fe0c441858c7f0702067c6438c83079602e40268087193231ec2b6836d04fa2b5a03dc0050052176461b861719260f64888822d008a327408586eb0c621e44654861b00f60bdc1818c7f19061cd40f986c70e5601f41d7869302ea1a5203ec72b0c360f6437585d701722d845298087123a31ec3dc886680f700140148ca9186e011464e878b036e06fc0cf8c870172021c63d8383014601f463f40298f160c3c03d80a9062a1dec014830f02161e4433f8d771b8e1d7c18487351ab61cac5e9402980f60c3c085878b036e06fc3c882fd06120e041e587350052312c0d08c6f188e1cac86640298f220c2439a830f0f161dec054807b0c6207f408585d70bb200a434a857d0c16199c13580d110b609f469440d18bb2145c068872b0fda353c2b6875f178d03462eb85d9178a16540928bb2815301ec187810b0f1606fc3c88d7d062a0bf4184877b1bca0e0439a8d630e562d9c57d839117a501ee187863102161e2c05483d901a2318c027807b22220c5417e8309045a1dec6f28d411ac61a4c34a861b0d8e1cac0bac6ad0cb2212432b40d1862a0c3c3c5877b0152115408587910bb20c2439a8029189e312c6378c470a4e1d7c3958c5f0ada2fea014c6310d2a199c014916b13e6049405b40a98cfe0c3c085878b0bae1e442ec8dbf1aee0c54184877b1b8e1cd46ad875f0e5630042c58bfa814732a4085878b036e06fc3c882f705e2067c643838319060f2c672407d8f16175c0db81bf0bb20e1c3af836d033e1dec3ea404d8fe61c0c3978a2480530c3c0df878b0706042c3c88d131b3a35cc18a82fd061236a439a877b1a62354c3af836d0e562dc2002c0050cfe00a403e800502161e2c3c8804d19521ccc39480a3193a1ddc239875b17a5028e654872916a631ec32e81f10dd618641f080a909ea028c28f8c9907b61b1421e40a389ea176c2ec8c8b0a720f5c43890a7101a1edc63f404d800a00a4085804d015214ac03c404d801600a4639807d000a2d4c63d865d02161bac30c83e10bb617640268c99214e1fcc63f84f50a4a322c1eb88710fd220341b680a2809b00a40058c730c6a13540688535009a414a068c029000a042c054cad100f301e464540a38f62321a014c07d001600145a9810b015232c40148ccd085232f42938cc921b603440518cd881a3186439486c5051619e40684029805210a465e40a9821601f400285d90bba02a431384450886005c30187ef0a1103463ad86e48153025c085879101462b44296873301a2379423980a91bca175c0df8621222a1652068c0a315a2025c08580a90f22028c399878b0a5a1ddc31b810b0f2a1af40e485d7036e177406891b502e903460e485d7036e177407384b11b961d6c3588c0281530c2429440a38a622b4203ec10b000a291c20e8db680f31b0c2098c8e805314b4568400b800a19fc085802b0fba215c147861f000a2d4c3ca85d70bba1af40058c7b194a197411484cb192d002e3ca86bd0216002c01487eb00561f7442b87e110260a3c018861f0bb2177456884430cb201e46f08dd91b4a13fc5134079a39611c42398d9c805300ac3ee88570fb20a3c018861f03da176c2ec85dd16ee11142218079002e196430187ef00521ac48e58b1516322c0c47e84731ba60cec6d8402989ea) (q (ReplayFast.packedGroup 6 0x8e4125857d1ece3dac22b84711ed21654736457d95f218dc2be84b71c5d15f62fd845708e215f42e38df709ee104c74a45c7896e165471844b78f121e5425b4595891240322bec5f9224e38ca27fc7890c6a1de42fd857d09fe0a4c13e84e5057e08e4125852585e214942ca8e7118623d6a2cac27d0f121e5425884b71c4913962ca84e509db0bc429244e58f1213b40ae84e48b2b16545578391150d165616184ed220e2a5c1c88a848afb1e2431a877909fe15f428bc517088115f63c486350ef213fc329857b8f1229c42958a5d09ca1356538852b14ba06bc0ae83d109a914ae1c6839314be441c50244ff9ff618dc7f3842d082613fc71b452980b61022293ca6d09bf08e412584df1e1914963c48381035e05741e8851d05762e641cd8a2c8a3b2abc1cb8a928a2f17ec17884aa8a13110417a84aa8a03140414a82931cd1140672d82971e6913fe7f884f7891a41f2258c5fb0bf212c2276c2c3058a13b41e881e7136e0e6c4d144ed952e0e6c50444e39cd23b74271816f14091396178838089c7441c52f90ef071a03848858a5c89bf17e48938e1089bb076c07144d594e228141cc8a5e897f0b1c57444b7869a0a62220cb2315b211041c6910715d10dfe3c4811104ea0dfa258c227002e09d2255c78906fe0e04047827486570cac14c44a587a2441c22082cb03ce26944dd8393139512160d78380888328548ca8b22887b10f414a827d1f4510f67fd82811f0d10ee3128cf2842b00c410a44398f121afa0d0c0370341106e8c5918887fb0d348c24299a35a419a142c29905090fb601a908687d300cc36543db877e42221ecc0c122a10f5e0ab913c81e716ac079431f8c660c7a19dc393232d0c360e99142861707943a342db8f56202a014c10700510b560639082859f0d5c1d842a583ee07e414ecfa1053e3dca14dc28d04f63e1a14cc2b105562332145c28b05520abc466428b91a60a9c472428591220a9c44942839c0a08f41248e0e84df1c8c8ba426b8bc245dc242426383b227da130c063080d09463218408848b017c0e54243896e090c4f784ab1745090e25f84a713d508a603387350c6a08661238e04842f090c10b82290842086210bc243042e38ec20c8e3c8487091411482430431091610b8e38848708a421990068433086480b4229884e08a211dc413084a3d12114c42d082a40b210cc4330836402210bc2171c9a104c7214217884a103c72242058bba031c0e542038d7e0964351822a84031a9c30a41f1812215ec22441ed8f121dda0e4c1e110f646642ec917082eb07a426480e682871c0c39d40a588a211f45d2407b8bb617642d2858f176d01e62eb85db0bb228cc524858b1495013e8b582848017002c21a81f0809b18cc822402fa0c247e2005c1ff001635d403c8cc1085e36b4027804d0c0617e42ec85dd0286033406e81c9000a0a3c017802b0fc21eec03d8771088646d41348dab1b1a345c22c80a4828707fc2178dad0bae1774266400b83fe01e40058cc080f307fc100400b809a17e400581c9007610a48298d8c8017013c02686050c3e002c03c803504c613d43f984fd040901e62ed85d901da03c42798204809f0134303829d00f207fc02740798bb6176436286c7040a429c101404f840233040f68ced00b20a7430d804d0c12181c3028603009e050c10b80050146072401e826b00f208146d583db108e197c68b8087004e03b407c81750405085e1008cc1053a00d430d82410432421a0f7c3af016d050e30d88672392219c3ec861b009a17e40518241007a421c01c8d8d028607bc39583ed0dd10806676804d0bf2043e127803f017501361fe8ced021e080c3f38217040a07bc1008cc1009a093c17f829d0e5608a485d8d8c84531b14078861d006e141c8e64201821e080c10b81ef0486187c0f687e7040a0f6c1fe804f048a345c11481c90a0236ac32f823b01460c0414e86c5108e0be43ec8d7505060802114c10f0406085c0f782430c3e1f9c102800b006208a2122c10f0406085c0f782430c3e1f9c10283fd19da01640fb823b000a028c0e4803d01f2021c01383dd1b1a00e484387e11026091427c83e8848b2d4c6d5844d08aa36b46d881950076021c846423b821e080c3f38205042e07bc01a82430c3e08a684387e1043b1f1c0f9c0f1059d068628386ca821f0ff46768059038a1e44169810f066e08aa0bacb531b560f6404385eb03e6211c16e865905a9043e1fe8ced034208740878cc106160a7430d8ced0d8e05d42f588672391043e10e80ef064633b430f80350482421c13087d90fc20a742f587c702ea1b3410287f309ea043a10ec1430145080e2ed85dd045105d6191832b1a6a03bc16d404f8c7a18fc10e829d0e521e44399804f040608ec02680a302ea0d740918143154609140f8423b8c7a18fc101863b020e07140db814906ba0d340ff90d919d9085e0ff8ced04a2016410b421d8c7a18fc10e82050fe6149411d421d809e080c31e863f0bda17cc31d830b061a0bd40ba86eb006a03c408787c30f8a17ac3ef9087048a07c40ff8ced1a6a1b240d0404f8c7a18fc27a804f053a1fcc10e820509f20a92027c63d0c7e13ec2868515040a013c3e480a2843b13d431e863f0fe6081427e84f7000a013c8fb81c8840718f431f821d000a07241378205040613dc27c84fb009e) (ReplayFast.packedGroup 6 0x3cfc3598f4f09ee18862088f468be7188412e8639088217cc358872d1ea917ce82c872b1ead110603a8440890b0adc56243fd8be602ac30b861d0c3e1214328836b03c21e3c792834307f917ce52f836b0c2e1874055861f03c212143c7864f1e4a0d041fec3fd0be5188679386b11e49187e3c787010e6d186e30d8a628c3b0d641ae85948c370fdc533461988423d2230bc0ab0c2e0c0c84d46178c2e2ba4105857a8c2f0dfc84d820b0b2917ce56482c914b516562ca82b7059229622caca5f05662ad2292c34521362ba227fc5f309cb070407144d581d2031c355448595d60b24537444195d60b344e4437f860602aa16ec2dd05720adc4de42dd956a0b344dc4231833202da067c78f0e6502ae067848501560a0414a82970bf63a740688f888157033c24280ab079a08c416e8ae91e660f1479242dd9e6602ac1e687891e4a0f1416e821115d90b7679283c5079a1352118c3cd0f121e3c31a87790e6a08c45748b2316420b741e2875d1fb10b767df8345041629b2118c3cd0462082c27242318cea082c1bf40ab8f1202ac31a8f33052a08c416e8ae907a2441c0d78a15088213fc8ca42dd8c6a3ccc16e84418e0e2c8a16ec7890eb20e642208525142908c605582310b2a18cc31a8f3f1e660a5438382dd1ccd165605582310c6a1acc7a78f33052a18cc79f85fb0b2a3d3422b870715f917ce2fd85f90f2e0cac10286aa846308c41ab86351e6619d414a85ed95ba137e15b8ab6846318d47998675052a44141bf40ab8f121de4118835d09bd029e2158e0c800302ac00080a689bf0a5426f857b220a2ba226fd105052a137c272423184623cca2f5c2c1057a2a4a276c42b1c0d139653884e5059242bc57644df8cea0dfa1b5c36b137a0b244d6437f95ba0b24530436b85960b3452f42318f121de4105823085bb11c457e42318c6e17ec18484df052e0a541408e9d20023f947748f8918620bc41b58faf06fe1b1c0778ff505ba115c11844dfa20a13b426f45c782ba0e02276c4ed0af729b4295c2af158513b61648a710cea2982272ca710596272a26fcae915da135633a8adc890b033c7ff84d5090a0f342fd84df052609f476b80d11f49137e7eb83c50f1e1cd47ed8aea89ab18d47a94485819e12141058f52896310ac7a044858f121de40678fff0bf6121413e84b10a561402258c27d052617ec2728ed71f4a0afc2768c30890b033c7ff84851ea5129641f885d0d6d12163c48779090a2c8c22082f1070206bc0ae83d1142a0e6457444858af61e2416482b305e22ad41e88485094912ae22c903a846308c43fa40cf8bf6033c26a84ab052a0a04258863509bd15f679880dd1c0d12c626a80cf09560a0414a85fb0f121de425884df8a02034478944b184161e3c39a8281052a1ac41e684df04922a4c55683410e562a0c7c6812f09620ce226fc281052a1ac47bb84b11eba08e42e344ab8d620f3457484df0c6a15f479185eb04ba095c02c85f9095608aa2f5c635079a2ba42be8f230f121e5453682391c0a3c0414c84ab8bf61c1c22082df095515f631a824914da0974293c0750a3b271c284c2b51585137e35883cd15d21e243c787790e6a2c8c59084df078a11043ae83991e5228541058b8514da12c411c8f6489bf1ac432a8a6d04163cdc3958f2289ab17ec26a84df0c6a3cd4280827d0a55137e26a80cf079a1e3c39a84df1e6a3c9c7ab83c50e56138e2718b9689bf082c26f827d0f121de41e685270a3a092428484b11f01149e1e6851785860ab415f8a7489bf1e3c39a83cd20063f0439582490416137a271c2c3055a2cea26fcaad05862a5226ac0cf079a1e3c26a8f351e4e0f1439c872f15d51356105878f0c6a1cd43c48779079a137c27184d50a123f6c5374509847209247b144d58c6a1e3c39a84df0f121de42ff84b1070605940b084d50492092c716803f22bd138e22084e30ca20b2457544e394be29c41c68a5c89bf400c7e0872b049229ba25bc0870169033e1ae80ce865706bc0dd80e282230e0c5c281650171033e25b80cf0d62044411c824b06560a541408f0309623c4a195c5fb09be0cac2fd87070a110cae3c487950ef22c8c220875d1e1e384c19584aa89bf17e478191271c0d04462fd87890a2e29b454d87790a020a5414086331e563c4c22b846318623cbc0888f30819f12dc26f80cf0d6a138c293452b81a23c72067c4e3019d14960ae84ff85ea0e02271c4b71e6a09f478e85fb01a21402067c7890422033a244c0dd02df00ec05a41118f1212240888446819f12dc79a878914e213542958a5d07020bd425b8f3509aa1e24538852b14ba0e0c1c08f510c720bcc0678e1109c601042f540cf94e23cd426a87890a5629741c184ff1cd205bc06789ac82df39a479a8edd02de28140ed819a89ff17ec06844b78f1218dc31a8779096e1ad427f85170472092c2f6857d0a4917b657c82bb057a2df485789f08a4b17e42318e2f224e3d9a28bc5c714d913fe25b86b50f1218d43bc85fb09fe17b411c824b0a2e0a4c13e85248a2f1e2431a87790a2d17b62728a6c89ff18dc2128fe6896f1e2431a877909fe1ac425b857d852a145a25bc4ff0d621e2431a87790afa0a5c14085c70472092c25b8f6b1c2e39b47ac803f0bd7021c83b44b7896212dc70d45c7953619ec557457d8d6218dc2fd8af914da))) (q (q (ReplayFast.packedGroup 6 0x2cfa2cec59d0b3e2bf2423c08b04e908ee3eb823b04f63e82422c845108e0aa41538a96908f2cf415d8a80908b2b1c53882af15d90f5e1eb915907b120e614888389087127c54448418e7e05543b187d18fa205e241fcb31093e20aa41ccfa304f63d4240bca79093e29da101c0e50406205c006801703b602e240ac839054e205241ccb37057629ea415cb2f057629da40cc6c10c5a1cca40bc0e9018a080a40ac2a915211ffe3ff82bb054e2cea3ffca7f05522a523f9c7f30ffe0abc55c849f156d204e5378aeb055e2b12408cac1055e2b9a407c241045e38621b5c36b14d51fd625987f4901b3f547e784131f91202e31e852904b11ffe56f849f15b91fce531849f14c1092e12587f28feb129c57747f39e9e08bc7b9424b848208e47844237849608dc11f8f0a8fe309ec71244d59cfa13523f7c9e30fdb0aa44ea45b98b7244723f5cadd056a2ada3f4cae7056a2b023dfc7bf01a51f7613382bd058f0b1c15d82a7139d0b1e4de82af13710af613389ad135e0aa44d8426784ce0af416382b11569099e13382c1055629d23edcfa1085a3e42055c0ab0f7b0d6484d475f908a1782293cecb0e563b3a055c17f0156149c03a8616847708ec7a745278ebe2ba429380aa8ebf05fc3de875e8faf08ec13d87d59f32104c7c847c586d21cd211dc23b1e791ef603a80aa8d8f159c57b46ab85be0e72284c1d3071e43e216dc7ab10820b6a0d3cf9304f63cfa055c17f01561b2a0c3c50915d102ae2fc80ab0c5a17ec355863104ba096406387970f120d440f0913104561a4c006801700c202e4102863b030e1dea055c601034e02ac03a86010d8d1eee26290dc8f732c442d18af08b2b165439946f98e021cca342c41d2015187e7e38e911d0e115c745434f95ce0adc56040ab8156069c37c85fb0c3e39f430b8685069d187e3d789c715860ad430f47b782760ce23d8cdf51cee108473d47af86c61d7a3d6cfa51f2a104c7ce47619dae3ab42098eb68ebf185c16e475d9dae37fc2108eb68dff0d5c12e46f98d962f7c05b46cb8c2e1b2a366cfa51c4a10b47ca46cb85ba147457446c986ba0972363c1a7015607f412e835d034d1b0e8c1817e8d0b0e8413943b583a20e641da41ed8df207b22cac6ff15c10ff607183fd01c915ee26580e6834f069c0bf444188823892295c4111c8d05fe1bf817e8a2f05548b79178897f124472384111c7d1246215841f201511067ce84211f490dce2158fe682ff05fc0d3d183059505fe1b985950a5505f60be81a702fd0dce16591830b2a29b2108c78904210dae2d18a60869f0a34148828f1d3d0c362d3830d213205fa165c5eb059629b44e382b1158508a62bd836b14da12fc4e340ab8a2e0d8c28b8685069e08a4055849104161b0c03584d50bf617e412b841b04e608ac1b990710816110233cc3730639124634286c301ba145c114820b0bf619e406884908d87185c11442c585860b144ef407182c201c228bc34f2136145a35ac249046a3c2a342c34f0452426c1bf867d8416097230bc6c30c2d197632e8e2b0472385232ec24b046e3d8227bcf530d96384226ac67d0d91110620e865c869f0d3c220807509a9124621786b4888302ac1a78441045213dc18186850f2e1e5401d8145027e133c24881cb0ca30214328444189aa02ac11483630606110430b461d852e397226ac22901560d3c18184d509ee187406e86858cba107420d465d9cbe0a5c7a4461d845217ae363865c8af715ec43e82c3058a26c226ac4d52306145e1bf822889ab02ac1148303088219721e4cf51052e398a053c0a70862108c70440a7814e3cf21bfc5170bd50d3e1a7837f04520f2412c85fb0bf2135431e836501a21c1a27fc4211cbd13562fd80e50cf20344218868487930d3c1bf8229015617ec2fc86cd0d5617ac1e484ff0c3a1352383c41b086a417235ac6b51ea517ae2f58a93055229f2375c065044d1b9670082391c1d1b361a782292306145a365c42d1e811876068848d06c90d3e055822906fe18741ab837f015608a41a786168c3b19741a7c34f08810d96342861d05023c6c2108f16869f0ab416285fb0bf21e5c3ca86c307921b1c1b2834f04b218f4355822b13b2124430e800d002e0184327918b0ca2072a364cf1d04fe39a2363c2bf055a0b144d746c3855a0b1416189ce8d6b0a0478d46b3875202da342ce110d030a04701467d852e0a0472b46799ea2197c14b80d11cc5197e7a882811e31197632e89b5054e275a32ec2ab057a29f230bccef13ca0aa44eb45eb85760a9c59c457b8bd621f44da45258a4a1ad43598efe8a4b3bdc3588ef487fb07a426542298c2e0ff42bd85250452187e1b18ae8845308a4293852594da187c5908525164229b432a8f248cb71e3c39c422984ba29b41148b210a4a3812114c78f04520a0a295c52b15d115ee1ac835d07fa2ba41fe857a8caf3d4c7a484131e8119460c280b08597194415982cb1371194e262815089ab17ec2fc84d48ca326b415c8a588883194435984408ca33d4c35a8f508c83190470484111c15190620f842b1e7118fe09f85508c7b123403284088c7702140c280b88c4b079434345218a42432230ecf530c323842220c6b11e9d0ff630e909b0c3a185c22083fc8c4701d416e45f38aae2c3a242c48515d5110612e861f0be618cc220864f1ea6) (ReplayFast.packedGroup 6 0xb1c0c382ab05521a8c05586a11136227430a878f0ac6277c101855d13c1060641c807503c20d74351812d8ffa097412d82090456005c09681470302031489841818f2e1e5406b81cb030202e23fec07506ba44340e090908fe706bc8b447af8d421a52387c70f0966129c5b9470f9706127c5bd4699929e24f4250894085370a6c798827d1e311a1e2df91a68a1316ec8d343718b4e0dc434387fd052e1f3c284468787360dc47e691aa8cfb19f44ec82c1167519f615582a913cd171e1ab83cc8b2b0a0473d454b81561aa21a7c0b509a90bae1408f12857b0e8c15e42e785de0bdc12e42bd85ce171a0c3c18710920d3c35186a1030e02ac3c784870a96165417582bc8b2b061c243834f0fba46942b085948c7b4694535454b8fe6152a1a7c1870f1e121c8e2817e8487190c31e41878f5e061c3de84e70cfa204a0c3c7af069e02ac34c87bd0486079444285e70d0e16bc0c391a510aa157c4214187893a2b0c0bf8ae9030e2c8c58c8af907761e944e385d10e7e20e42628acd16061c3c8a083d884871ebc055878f107e1a84351824290ab1a8c352878f040604c432f855121d2006e00d840890872b8c4e182b5157920fe3de87af069e05fc0c3867d138d0d460978351225e051c17e825c8cfb01d433e483980ea04bc1a890908487159c12182030be51ebe1a787e910722c8442187ae90731fa441f91a51072159435647eb8fd626fa421c8390fd120fe1a78565161920e61ac81ea8fd31fa458e8561161d1fa62b287e89033045c0a3481183ee07d412a47f38fe618543fac28b11b91fce46f82af119d1fa62b38b0a8f5f469427346f195fe2bc421b8b08857b0af453246ad95c22aec15a89c08c47429405d803f01c90af615e8ae08c37059413a45ed838203a2273c61b15d51216273854e869f1e3c356881902fe471440c87af069e0784356817f0c4602ac3c784850c9e1bc444285e70fe620442f686751c9e10ac2af90230fea147c86446f1903212142b287e8869f20641a786ad02fe188c33ec35d0cf90d3e40c87e9069e1ebc356817f10721bc42ab87f4907320643f48563090920668c187ae902f1bf439b48118cc21a3a19ac1f703f60cd2406c66901a1202e3c48ada8feb2af415b8ae28fe72bb415b8ac68fdf0cec1c9815322d91fa655d82b715c11aa6330869084031aa410047af8d5a1ebc16547d785ce0e023e2cef909f23bc23d6c015004202e237cd15b0a520c2a378c131238d19f6091814c8cf71e3c1af86f30e69152e47288e70c2904e62a7854b0272102232fc3e307be152a32bc357079d17ce47b88f90c2914862b38b2085c70b8c19b42eb8de209aa141c2eb0701099e1218b1d0ab62c5a121c5670abe2c4a10cc2190abe17ca10ccb070aca2c5a101c4e7219107b610c8282815702ac133849d03da1b0410186a50c4a090a0f6c1ed04ce02ac352852105760aa440b4521815607b43de86a504ce20fc1538843151507b6133849d03da1ef405585210d82080c31285268a43099c3de80ab0d4a1fca15ec2af1575099e0f687bd01560af413388550a41099e13382bd05520b043de87dd041602ac3de81ed0fde0794343878f0fba47144ec86a50bf2202c8ad86398abe274a15ec2bd10aa02ac15e81ed0f7a46942cac81114d50af63de87dd041602ac133878f0f7a1f740f68527238a186c15e86c10d4a17e4405915b0b29186e4e482b5158916562ca855f1385165615a855f1579149e3f489c486d720e432f426784ce21541b580ab04ce07b43de8521a34a20521b5c0ab04ce07b43de91a515cd099e3de836b04ce1e3c29091c523c514863de81ed06d60b1c0f285210a4e27a4442856513bd149e3de81ed058e07941558b3d110a1594599452181561ef40f6836b058e07943c7852713ba19ec15e85e70b2a15942af89df0a4227822cac26706ba3f6a293c0ab0f7a0dac13386a50bf617e41558b2f013a19ec29386330c5a18d4360880b0ec2195c068827b0f59149e1b587bd015607b416382ab165e19ec04e82670d4a17ec2fc878f06ba082c33e825700da14a4115912f05be09cc59583911fb602ac0f2862f0d721f5c2f4880d0a4e08c47fc42c78fde0aac59b426784ce0b1c4d8436b8f7a02ac0f68ae7137a099c0f285f90f1e0dac31a835d0cfa095c036822b025e44bc180814a86d707942fc835d041619f412b806d045604bc15e8639235e459a15ec1e50d721a1a0f6c0ab0d4a07b43fa81ed093a159c3de80ab0d4a1e3c15e86c10c5a080c3e28a00857b02ac35287bd03da215c24e85670f1e20643ff41ed8ace1ef40f682bd045a0dac3ff42bd857a21540f685950552159c1b58a7e857b07b42ca82a90582159c3de878f057a47144ec45958b2a21543de856706d62a522cac1ed0ace1ef43c782bd0b2a0aac8e289e68b2b1e3c8e28b3a83db159c3de81ed045a204c1b5c78f0df109ae1b0873483db216c42a80ab0ace216c43186a50b2a075c3d585df0f7a1a643c78a631026030430d826b0b0e0dac538868b03d9218e3c78ac514b20da403a87350c6a097242dc5950ace1ef43c782bd10b60ad48e289c890b71e3c8e28ac48b2b159c3de8aeb0f1e15842ca48498f1e47123fac7f50552212242bc4a715bd186e1fa915b0c35215603a867d86ba19f2101c0750c621ae4101884b86a20972424c4a70966)) (q (ReplayFast.packedGroup 6 0x201c029402b94a635c48ea82d71a22012c1e08a5504fe2ac401583031aa20bdc527402b9ae2475416b8d1104fe33845298d9f0096083c65d825700560c1c3ec87df1b4e214c427826d0bea0c1416c8c8894ab012c1078a5500120c1412b4a5580a634bc6cf804b07821e4c18183111aa21cd46d383250e562ca2529c04b1b3e08e48ea82d71a22294c6269111197609ec52c4a538096367c11c91d505ae344413f8a58949f0c9469747c58f8a144c27e901a9497415435e47a789721e9a01bc039006e3b6a0b3d0e90d7d058e0b38162944700ec5114a49a2de1d8a523c1e70795290e316869482d305a43aa838094830d9c1e64a3f8c02184c385416382c6009a519c36102991d460b491348e9b1d343a8861494571a9424b4a27818e12620d2c1a50a6d288e04480269443021c0134a198106022424b4a0381f6009a500c71721911e9e3d385e085b7075c16d49ff87821c643cc49fd89921afa4dbc065136d1dfe1d7877e93f71c5c39a49f981561afa4fbc013003e02d24fad049045527c67c78f93084238724dbc64b0811154638f855086f70dec8bd46d18db61b5c3cc45538e361e6436d85528d9f1b443678798919f1c54389861491230d6c02b46efa1fe1c4c377873490cb1c5c399483f898641ea403c09703351a0e1d690ae80031a0c8aa80009003131c83d47f78dde1cca369c19d012e002234dc3a317090b16438856505891a3e202883f0b2f191c3cc4507845e08f47b04147825e051a241c6d309d50b1644882c5059a233a162cae1058a2e2200dc60900350ca62ab89808353198c3474113900e200c3fb87fb03520ca2086c62b0a0e03c48e040038226000c08641ab886e1a6c3ce86750b2e1cfc35b88651002208c2b981ab0905216e07880ef1f651f463e8885a936326dc4d849efa09e07224f5ca7f056e2a524c9c74b1325121638d848493cf079444247b78d3e44e2027d1f7009d0af63a782bc8b731d242dc46eb8e461eda2eac64b0dd510062ea8400902f205c096448d891a0942235c7750ede0c82164c2c9056e29da228cebb089b1134231846b08a23a8a2f4c1e90bd1279601f89d08e1f1c3c11d44539312264426b897e889b1134229846520291136756844d1d8527664ec9007083a405a4ecc429082240b224fc9d92096127c2538ba493c7016c12849e1827e072a4efc4110852108c81649dda03a3bb428984f91df52766825849f1791275e1578b46881f103c2128fee893f412c259849f17b5275631791b480ff016403f49d38b3216945f442339ece3cac1198fe493a318c405d49cf8d7203924e5c5650abe2902322c645044926de4db82af05922d3a4d8c9b1152112963d384a50bc1271e52f8a6f0682296a4e1c4a317b926ee0f0880f89ca0522372cf2b08b23cba1a2c1e707560f2a11bc237101e1b921a1c34506862b2203fc645044d0046008807e90570aa453c470f902a1c3c25982a9105526e62af856512f123f63c788fd025926de5c982b3166d26c655482b714f51bde2f687f301d2081402f42118f121de410886f721d1204e409855f0ace2a924d7c5bb0bd123f637e873291af235c25e88d88fb71f6c70e8e23084a38823edc7db086623f2213c4271c6a38bc2128e32884f109c219842d1fc1109e7f284271ff10bd617a877890f71b7c43d49ad81ba1b021e4c3c905223b3414783c89347163c5d6499d83ea08240134993874a0e0a444c889142a0e24511496b8026007c05c495d8606096a48ec20b0d21243e6fe8eab082a3ad247ec4271f25205e3c7881691130e541c58ad885c70d2c19a813b0f6e0b8c444461b87e2186c86747d18fa20e341cc8a208fa32db41c58a54820b041429c47658e82054c1b7c7d10ec902560dc81c1012a413a0d4c1a906dd21d6754903910ea11cc237901491f319d48d548dfa0be210a467c2b5169522464ef89f9056e2742443c25d04ae01b4115487da17e034a43dc10509e121de43d887d13a521ce43b887290f7221c15c82b5171921de43d82cd10ed221e59a82cd169921ce43989fe90fb278415b89fc90f72e4c15a8b4e90e321c443d8b97056a2d4243dd04716d121c64388a0290ef0ae459b487393aa0adc4f14871a08e279a436c0fb0a6501c60b2807090cf07a406384c501cd218e3d283c690b728ac5ae83931729215e38486f709d52156384877a892b031c24a4843908610a421a8e2e90873f942158e34907f190c20244e58362139241cc941093e24f22f6c1b10bd920663f8881913311fc62b387f09033156c4c547f18abe261a186c1d306191be63cb87890f2a1be21a8c0850106072a096c351025a1b0e3de87dc80bf017c20446558caa2a4a1a8c351025a469436146698fe23842220c66904e90d961b2827b052211021a8c12d030e460c1a887fe90272aac2ad8aa68c7f14a431f4351830e159c40a4181811e072a096c181030e0d8c09686168407080c2af85571715080e5c78565170d04b63c7807503c20d441ae820302591be686a822a8c73413c40c80268407191412d418186c6061c10181810cfa1be41b1881305820aa431c48139026157c59a48138556157c4f046f98d461a943c7835d0df11ff61488f8a8407061c1b181810cfa080c2b387fc82b7076408e835d21be067c039806d02b2056c01381f503f60c5a3fec9d505820b1a101c1870552) (ReplayFast.packedGroup 6 0x15942ab89991402261a164c15f0afd0a9644e88e70556241a14ec1d9023a067a128c45912bd092e2fc8605005505660ac8119033d07760ee83a9033d08be33c83208393159c537410d821a2aac2b28aa0821b159c2b08aa282071da43cc40e181c21b0a07dd14b0a5103d626386c081cf1dac1f240e181c203ec073810301ea05fc3298ac1057e2d3a081c0e102fe039c15382b301f603843298b1b01eb159c07380e1081a03d45a882a7164103d620680e7057e0acc56240e781c2103408180e101f6039c2628567155229ec1568a6a81cf03ec06380e1157a0784206805b07be039c07a840b0c86125c51186090c06078406380e708921d5c1de804b0b0229d44f58655053e348207ac1e101f6031c07380e101ea1e3c3c98497023605fc882818521ed040e53f8aad055a29ba07ac13103c203ec06380e701c22af403781ff00b60f7c08180f50c0205fc1de8a828207040c54984b50591040e0f080c7077a04c4073835102a201bc46b89ee81eb04c40f080fb018e039c070806f081a07fc02d83df01ea0ef41a890c90206009c46c88db11a2193c15240f583c203ec06380e701c22af420685d503fe016c1ef8a9314ea27ac32a82c9236a0a746e6901722fe429451080f50a4a118c0868f4e81f7038455e806f081a175402d83df003617bc20485f90c8e072406c919d045e03ec4f58565219213a454640fb8bde016c20486470392006c0e381bb03fe04c403781e101f60d640a5422f80de02ec12590c909d20f4c56141c980b6102432382510bde006c0708abd081a17540ff83df045e07242bd83f50ace2e5c1598b3a87eb17e403783f4839307240bf457b8bf201bc4d883f581760d64283422f80b6102432385ef04a2006c0708abd03c210340ff83f507be08bc0e4806f03c20ef409890c90206009c1a8857a83930ef40f090b50bce07243b68798845f2a4c53a89eb151619543d1869d09521edc40e885f0d6e15942b38a8d1362221454b86750591038655e840d03fe016c1ef89e3158e036426384c920fa006c2f784090c8e08bc0708a90845f18141de91050f3207243b5802a81c3016c56384c7081217bc00d907d236a278c55e840d0baa0f7c35e860309922794070881515cd0726098806f03c21e6408d81c921722b2484740e1898e037454d8aa70a0e159c5bf822f08b203845524a919522159c54a4abd957a2b5c4f189fc95af0f0c0bf4ad39bce11c46324abd87862b4c55e83c3102a0abc5604ad38786103456982bb055e159c562422f809608e411789e5199d2b4e20685670ffe29ba4f5c9eb15592b4606384c701cd2b3609891ae95070d444f7c027020643223abc06f13dd112e89985c88073169c0e990aa806700e473080331e7500e601880391d45038606c80e1027e072408d809108951966323871724011036206865901c246440bf46b588520002283c5070d6a2a0a2bbc5770ead2a6e566822f15352b3673782411ca9103602d8659098e10341b087389593046c3cc816521711966563865902fd2b1e35f89e38d4a278a561c423154d198633086630f31288e01d801d003e288a55ec81514d526ae1ca89aa950b0d3484d4a2380b60f7c0138a231509118e81f8463207928860818a2101cd1436779850d1ddd1036323871708192aee18882530e752ac6188873a944307e402d83df007628822bac5cd0b9215d429c4aa7954e3c1411c8f3e954f09041178f6c954b2a94120822f1ee12a967a682391e0d2a6e11c8e6695130b848384a858106125a541c5071e0208e47924a79825a1afa283c2410a0d29b63c786be94cb0a7c1b68ab294c7199448e4a618e2e1ce252cc0c70d4a131c24b41ab894606aa32ac64f0ca929561c3828d0a01294e0c386bc8c6b18d405d466d8cda09d2527c5411f6128fe27d8fb49407054c1c9817a8a2f166c28b4051853e01424ebc5db22a523e636e82ec90d718c412e437586ea0bb2429c00f20a9201e1d781db033d1f5e01e8a028f1b162c21b85e122c615ca3a7c74f0fad19660f391908beb1e7447c43cb86ae0f2a28ec1b903350606138808b0301137e37e873a88773f947f084191fb90bd630786010d290b261648a89165e0acc5be42c98592275c54d42f3947e0c6216ccadd09be2be216bc1c1029503ee32f854f039603ec8ce427789f21444769416d8c1a17fc346410986a61ce2015d0e90d7900060158da300020a5c14081091899000602580011aa208d40158da305b209dc16b816d14b109de1df827723be363c22f8c4c85b300046a8804b046a2984179816d805600046a8816d05b2012c0e383c115620c946978053012e44c2179c02b000235440b682d9038e0b5c8ef913085b31e5c1de82dd0d7a14720b6c04b077e0f041de8ab515920b5c192827304e234bc3058cf880030efc0158da305b209dc8ef8c4d1b1e117c179816d000235c415782b704e60a5c32c8303087632ea0b6c02b1b4605b41de802b1b460b648ef8c4d052e1e5c35e8ae880030a5c15b82b515a60e2c1c6800085e700ac6d182d923be313414b83bf04ee363c22f8ab685b300ac6d18d1105ae0a0416c8d71060a0b646b88da3060632ec435800885b30efc55983bd156a1e341c3838d06da2b1c17a8d2e80570efc0da81bd077a00ac1c391d51a220b5c13e86d5156a2acc6a8836d071634bc506826d85e6))))) (q (q (q (ReplayFast.packedGroup 6 0x53a13bc3dd07c609dc75384fb1d5d0dbe1288037004a16ec200808084a300dc01281a108f20f6422c825112d21c0c2d785bb07ba0f8c29c810706de0d6e1ad809886df258c0aa896d0e7e161c0e887a106de0a5c475425187b211ac12881a088d70f8c2524037881a00941f18037092a11ac0d0847907b211644af84a5867613e42888fad1dce0c047fe446b82d60f841f184a51302290404c838b08d624ba252c16b07c20f8c2aa8999148202641c5846b126912561e9897888d71d442e2433b87ba0f8c27e85131fc500de206858707c20f8c01b846b130e26140e987510b6a24c44c6874106761e7c1c987ef0ff6041c43c8a2f0dc21d8a235c037004a156c2354493a01e1504802447f87be0f841f18f430a823d2a1ecc3dd07be0f8c1ec446b87ba0f7c1f083e3131e1d442da893512ca266c1c981a108f211641eccfe30a823f7201bc40d004a00dc2358999130e25cc48c8a4101320f6423c847f056e265a23fc3df05aa22a404d896487b30f741f1839907b2266a235c037081a0094235855b12e211ee48983e108f6229452c82b7131111ee15a891288f30f7c1f18e950a823a6a235c55b08c70264520898a88030e644d0870302460d8419043e98ba206b43e9884d1066118a01bc56b02d6103401285870b9203044cc898712ca00dc13cca41013100de21b81a10c2217fc3068607006d06861ef83e107c63fac2a08ff281830f741f180c107b225a2060c1d302aa12840d0809904f22904060898a8343128421b81d302aa1eac2f0883b10620fa440e81a087d30f741f1898b07b31bec23b42798132290448f41a18ae615bc3c1854108fd030621b83bb07b21a7c060881f080220cc2a2856e82f30e544794081a16a026201bc3950be500c61f083e321e600c44988751130900c60e8815502f1009601284790062048c17c840d12f200dc1ef83e107c6157c2088fb71e423ee47408fbb0c561b1488483e8806f0f741ef83e3149e3eca012c031145e009418e847911e20d641ae809905762352012ca2f08f200843068025074a09e40d0402585de184401283e107c600dc1ef83e3010204bc4bc814b03ca07ce2ad897c83430bbc23584d511e100de17687510746172a018c47906260c1c17d83dd07c611ec01b854103423c7c73f8edf1f5200c442d81f30f86209c27085f1047a47020d0c47b082200de1ee83df07c23edc7d88f211dc23a0401b862b034242f40f9447b87ba0f7c1f18fb308223ee223cc3e308f213e4289847b06260bec771447b88f2144427c83dd07c6277417c8fbc88f30f741f1847913ba0be41ee83e3147e3eca23cc3dd07c60c4c17d8edf09fa3eca23bc1230a7111d60ae837c82fb05f40e7887c87ab0f8c1ee82a5824614d2084c71902110a1e34e890a83d31e1c39b41a386220c540d140d38b160f5a04cc52501a6256404f894b054a24f40f483df07c20f5414380d312b2027c4a582a5127a241c1ef83e1093a1324262895312821a74060843707b2207c40e881b10be11dc45c859901321604337878108ea1adc1f38413128a16ec8124477850e034c4ac85ff0c1a16fc3488652850f034c4ac82a5120e025c143868712a60ab4473428781a6256404f894b127a22e42cc80d312b2027c4a582a5127a07a41ef83e1050e0f5624a89af12820f544a2428781a6256404f894b054a24f4483849d098a25041ec8437103e206c23c84770cde0f9c14385bb1289118e2a1857081a7034c29243f5823a066a069c0d311720b244a5893d07ea16f44a2846307f625041eac43707a9118e06988b907ea16f449e875912a605b433a894501a622e41ee83e307f304743e243f581a6431c45c40d38eb216cc1ef80d307f2118c1fa82d512a5118e4a781d30f3e24f42d6890707c20f8c4a086990bc220ec41e881d0f9621441ec914f12961d444938a0308be118a1fcc0d3129e074c3cf893d0b5a05ac3ac802107ba00541f083e3113a02cc25d88750bc2172441e87510f9615ec49343f581a6253c0e9879f127a16b40b58759120e0f741ef83e107c61a7433a84b90f4e129441e885108c6249c3a885c9205e104c80f40d3920e0f7c1f083e301a60e4c493875107ea25041fd895305720fe444e43f5929624f42d6890708f610dc83f8835104220e41ec40d3927a05ac01083dd002a0f841fa895301a611448d280b281a7241c1fd8941018224f42d6816b00420f7400a83df07c20f8c24e84c9113a02cc0e7809b10ea15fc21b894b0ea216bc49389450af60f9c3e68ea10f82107c06943fb87be0f8435284c309250fd648383df07c20ae444e83f512820fe6262849487eb241c33a869d0f3a16b41f083e3222e128c4a58751124e17d4440887f104621743db841d0d6d0f5649e894107ba0f7c1f083e307e90a1e1ee83df07c2194c2f49011204a037420a8e48813f16c4143409991160f541ee83df07c20f8c32985bb0b6225144a583e7086e401480a900f1d460fec1fc86710ce6136426d809f01321eca329c3dd07c221d449e45d5816213521adc35b216d0a1e1f083e3050d16ce2ff860d0d29160688d915910c115fe1ee83df07c23ac475184131d810fd61f3900507ee0fd44a3457b8136280a164c5b3059114964a785250ace2552292c55b0892251a231c3932355112638b865e881b0f7c1f183f5826215321e9c3e30ac2) (q (ReplayFast.packedGroup 6 0xed2019c44d006205ec18c803307f2027c25584370aae030645187bb12dd00ce226803102f60c641b785ff0c1a0f741ef83e1006611fc06083d908a60284346876f0c561d6404f84ab040e1f7c42784590abe1044376902a88b3114c1f083e309ae144481b444d806205ec18c85bb07f305b41dac3dd07be0fe4226845308be0ed42a08ea088af25dc33a897488a70f741ef83e107c6124a226c47108ae03021fcc3df07b20f0c22c84111d6d0f0e1ee83df07c6406c2a0900a871b0f741ef84290d090c661ee83df07c20fec8d288a10aae0fdc45185af114e10dc18c436f86de469444785bd0aae228a1b7c47902da0dbc27088cb118e223c2d786750f7609dc1ec843711790dbe2de82c90956155c0b6853f1146260c3dd84a508d505ee018853f07ba0f7c1b7838d078605ec2ab846307f611e41fc816d0a8211342de8453130611ac33a8459201511e688985bb09c1118e4b785bd11790fe61fc85bd089b231c15c88b287f305b429f83dd07c6260c4bf846b0cea11e20bdc3b507ba0f7c0bd43c380620f741ef809b076a05ee2a0817a876b0f741ef83e31d661044753438d8b5e155c4b783fb12220ae44bf436f8062161c1f083e306de1d442d7809f0592138404d81cf017e174c1ef83e30aae0fdc49789831d6631440a9857b0a8a44b21b7c031043609dc21b83dd07be0f841fb8319a00a10a48134277918616f4255421b87ba0f7c04d83f702f73a842148eb481830f7c1f083e31d62150475e4031881a0f741f083e3006225e40bd898701822304164898512c208541fd8971086e0f9c80784fd023a3baa10ad113131a25841ee83e3131205b433a83f8818305ec4c3803112f200941698565131603040f9c1f3234a22944b0809b07ce08520f9c96112f218942ff860d07ce07cc3dd8971042a086c826838d0d1a10dc04f8984843725e42b2898b07ba0f8c10d89dd060a1cea10dc98912f20f741f183130ee626340b686750f8908561ee83e304ee3a4c753831309fa39420f9c36f099d05ee018856112f103061c38a4101320e644c686fd06c20c62018c03101820cec4c58819131a1e6c1c3858707ba0f841f185bd0b5e23044b089850e7e05540bb88a5039e026c28b8a490cde1b843968539060a187a0bbc961131a0f741f091a5131205b488b8451098a25c2060c3870b0e0f741f083e30ee61dd42e085bb0b6a14e44608987130a258408381d302aa11343af87ab07560262018c03101320094169803782460d6418b403192c200dc46080c1131605dc4c6839903a213d4012858707c20f8c01889850ea216bc49889870e8211ec4b884a1224a23ca018c39903a21e941698031076a0cf43968841020e0c5a018c155073207441ee83e1101220143e78851006205ec8bc80ef042a1b920bbc0c10b762062060c037118200942c383df07c21c9c08f809903e626342dd85b5130e26144b080c10f5625c40bb88a5018e23f424d41f385a60e641ee83e30e0614e418c8107067a00c48b083b4823f0f0c3938462806f16f42a18818804b00942068037023e23040f985bd1032150c0f9c1f3131a086c1fa889101320e5c47943f59372262a10dc97903e6263430885ff07ba0f8c10d898b0e161b8c7fe84f91fd1086e520809912c225e41c6821b0592261421b89710f760fec44b438d87ba0f841f1838c843707640f9821b07e907ce2e081f312f10e367f984f91fbd07ce08e9113130e158c4c583dd07c61bf44ee411f806e00941ad81f3071a047c45d85c112d9047e01b802506b607cc1c6811f118a0cec2ae88c8823f009401b835b03e60e3426c875909ea047c2928a2f0e0625a226cc38d1176161c0ec85b7023e25944b18a2f03361e7c39f86e102ba1d8c495909510f10e364b2855512bd07ce012803706b60f841f181a103e6136427a85550ab2170c4cc899b0ea229041c6893489b307cc012803706b6068426d85250a3a260c26c89808a3b009401b835b0342136c0f985250ad6268408f81d9033606e40ae814b0a3a24e22b5c025006e0d6c26d8543824a1c0c51745258aba25f44cd811f03b2066c0dc815d029624d428ec359071b0e3404c41f3804a00dc1ad84db0b820f4c0f944db918a15542ae88bf067623221adc35b09b6444c270c557117d136e1ad84db0aae260a26dc55f09b625a445d81e506c2047428e90e489b70d6c30885ff07ba0f8c26d88c913021c2c08e89dc89b70d6c0d0855709b3290404c839711e112ae2ab897a894b0f741f1843712de25d426b86751da211e622c901a88d70f741f083e307b219d42298ebd08e2403a1ecc3df07c20f8c1ec435b8b7a0d6a1ecd0350a8240a21adc33b0abe232219dc3dd07c61c0c23b4037806e157c19d41a1834211e422c83d8867700dc206802506761fc20bbc5b5130a05542c3809b097605dc0838709145d0cee19d898d0b7626e219dc3dd07be0f843ac8961067622948d2898902da19d4327902309561d8219dc33b04a2258219dc39b11e5094604d83dd07be3a542088e92806f103401283e1006e09444c5833b12f216ec2d78961131a26141ad836f12e210dc88b8e971312026c8d288a486df1eec1fd8913114a0ae44c4435b87320d6a19dc33b02f20d6a19dc3dd07c60cec2358fe31f563b9427d83011fd1094601b802504a20dbc85a8099072a155c478440189ca) (ReplayFast.packedGroup 6 0xa92093c1ab02ae049c85786570509049e09381538516055a093c2c911ee0b2417585cf03f607e40d583f102ae0eec0fb88e5115e077c0eb87ab02a63d647ba82a1024e06b440483c7067a0c9412888e085d70b240fd81f903560fc447142c983f607e40d583f105d607e40fa82c9071e3c4c4b581ce85930b240ab90af055222da164c1ab003e004c05882c9062e43f445b4317871e07ca164c2a902ad0ae60ab82a90556226a0d5c157050e0ae412f81ab03f20bd41648f8a85730ae4179c28705d700dc0ab82cd85522492164c1f903ea0a1c0d5815704be0a4478942b9857207ec0fc837d02ba25aa15cc1ab03e60a1a0d5c2b9050e00dc0fd81f9072e0e6c0d58475116d0ae61438157006e0aa44ab428785720d7414342b987660a1a152c15703ea07dc0fc8f13053e3c0a14ec35d062d0a1e01b87f484f3079c1e54037948200da13bc0b103e500de0fd81f506b243f401b82f284a307ec0fb90e6843707d400f81f900261752093c1fb03ee049c19388e106960cca10ac3af0539081e44d8899071622320efc1df115e0e2c47141df87120e5445a41ab91ca255c1c88924833323ec4a88389126d055e3de890511ba055c161891a82af0664484815711ba1ef448281f503f20b0426a889505ea1dd48d38917035622c405085a51cf209ec73241ab91ba07d40fc819909aa055c1d782f48333077c0ab81ab11ba1ef448281f5003e07dc0fc896b13ee06648d38917040e0b6c15d833d11a209541d7848905ea0daa103c15712d606644fb91a7122e242400f860f0b46162c49089151002111c2dc41df9212055c24e820712d627dc0cc81df122e128410d42079212081c10a89170976128444a821b9002243210ac15705ea1dd489b420791ba07d40fc84d482af06ac46e81f903e6055c103827b0ff9081e0fa81f905d63cd20f9c1f503f2073c72d827f1e25073e13d828f1ce5055e300860f02ae1a420d5c8dd0f7a24141c48397120606ac49041578f7a24140fd801f0c1e073c458890905ea27dc30d86871002240c48b890d088e1eac0eb84a10b7224540ab87430f19073e0b5896a835707ec0fc83a507e106861d6877c82f72f2c5d384ad098105e61c0837d0cd603420b6c35700ad055606391d8823f1ae436740c1802a070406480cb029e1f5c0a540b39c52104c715409f885a3e6a04cc4650a0a3b12040c7870ef500ce25080d2804b23f435e4021825a1af200ac40d00660cec012801521c625f42ab80208067008404f801507a900c62c781d30f3e2102012c55b004300541ee83e300420a944bc4021802a15848718986802b1034018855b002a10341034015804a00cc8d280150102026200ac021002a16f40594099881a05ec0184081881a00c42ab8033234a0fec012809700420054059816b0332063c2de82c9223e0f4413b84631146127404c8437017e0fdc0ea8453090210ac3df4033881a00c41ef80810066027c2dd816d0abe267c4d0867507860e342089030813f157c194403381021034018802500420f7400a83df006616ec2d785bd02da02cc86e87bb01ba030404f899513220fdc33a84911c8d03060b683dd07be115c1e184910a55027e1ef83e1086e114c1fb8154806702042068031004a025c2c38021002a0f7c1f08625006602cc27080cd01ba121c04c81d1023e25fc06087a907ee027c255843708a605562158e40813f0f841f18751013e24bc4418982823f10342ab80308067103401885570102444c0b6840d00620b240b582770e4e25fc4c18675071a06ac01980c08103020420680310aae0cec4af408192d210342af803180621eb40124031810200940cc80310132047c40c4081804a06640408031804a025c2c3803102f2048c19d85bb0b5e28bc2de898b131a261437088c10f4a055439f81d1073229220bcc3f50062009401086250f5a06542448a3280631fc44c5833b0929009620680250bbe00c440c417783b2066c0dc814a80630cec012803102f210340bb41798aaa15744c0417792f2158c4c54031804a177c224855b09290096018802512ca05dc0188025081a261c2ff860d03e505de0188025081a261c1ee83e312ca0ed43b78476804b16f42dd85af02f2009420690b5118226344b0898501320e640bb8251114900960d0802482f300940bc81a187ba0f8c188847682f316ec0bc81a10676157c4b4417986b607940bc896d07320f4404c417986b607942ff860d076a1a341fd831907a2086c04c839912ed00c60188179039e085413c895f0342157c4c08a4101320e544784279839e05e42ff860d12be34041da4215839e05e42ff860d117e444c4af81f38d2a0ed20e7c55702f310344bc85651316073c46081f3081a0e1c0bc8278839f0f741ef83e1059208544c2896107f60f9c4b88437200a1074809403187a625f2012c1cf0062009429f820790320f4c19d897c839f156c018412986c2141a05ec42f201100ce16682b90132121c48f4025806200940198557017a16ec4af40bd85a6157c2e9858702f616f42d788bb12d2258c4b683550c4a1cfc491849d07721c4405e889f234a1eec4b3895b050e1e741fb87851042081a05ec12907721cfc0aa81cf06de256c1fd890b12ce1a7405e879d07d10dbe0e78129077205542e980bf07ee1ed441282078f6e242a0bdc55712bd00ce01880330cde))) (q (q (ReplayFast.packedGroup 6 0x17642ee80eb17a200b433b8bc7175212b46e4858f09a203741318a3c805b2bd42c68afc8053001c0028587036e06fc2ec801f033e00a40168dd9009a376400285870f161ddc6ee875b0a362ed2026c5d9000a00b41888cc900a214640268d9880a317642ee82910de100a600f85d90bba428c00285870f16175c6de8503175a2bc45d78bb10b1a2ed40d082c316e9001e2c3878b0d26001c3bd83af005100b62b68503175900a600580070b0e176c2ec801109e614dc00fc0050bb2007c01485a1134500a651a85891461002e30585fd0d21001e34985d90bba428c00285870f16176c0db81bf0c5a1dc4348819f0c16199c008838309e6028c0038d771a3205cc014400780161e2c0df8383000a001c2b6858f1a3a00a650f8a1104be2872005c78b037e0e0c00285d9146a2bd45b18b4302e6097c6874007800a175c2ec8bc1146e15b40b98d7a800b00a400285d70bba002c2278455000e00b4014800b000a175c2ee84cb08ba113c1ba402d805200142eb85dd09960d6a014c5d90bba19fc0798442801700142eb85dd00163644230882c801700142eb85dd09960d6c6dd821308d23162002c7950d7a1e5435f800b0bba176400284430bae00a41b88d908053002c2ee85d9000a110c08585d708de316426680dd085a308a005c45508ba113c00285870f2a1af408585d70bba02a46278d95099a037460e800b197a00a431881bf0d2a201c2ed85dd2302101c016400b81ba3074005917f1a2500b62108d8c801700b441b84210fb2014400540a98bae1774109837118b500160a080050152113c22e84551b2a0dd61098c5a8153050433280051b7611a462c846104263642002c1410cca180c0548375000a36aa1bac5db0bba10121b7c00d1b8900160a086030c1e182c13b86650152199c68c8005021617ec82f84131b2100162c385d7036e06fc2ec8c59000a09fc0838171033a294450940a98282175c2ee845d06de02a41b8c9f309990dbe0a0821306dd01463f2805086df042c30184550bae176c2ee8405099a363406e842118390d6e1ad846708b636ea1adcdc3089e37420a0c5fb0c1e182c01540f38bf617642ee90a3088a05040798da508e6313a079c46d08de31aa00fc5d70bb2007c5228a370b22293200fc5d70bb203cc00f8bae86ab01ec03c42db80ea1cec12e831502990ae6047814513c1086e2d182da83571c0437981f282af1afc33d82508133004c04c8157115a0eac15c41578132055c15582b5002606ac47240998132055c10d82ab056a0d5210dc01304360ea415c421b8eb2224c17a821a835b06b447f435586c6239215cc2b911250cee2088eb4866706f40da86d2848b018c12243298e120eac3bd4093812619b2193c0cb004d0c961a6910086331e3c39a43178a464342125c6430b2d005600a824a85e700543a6402b802a00aa0b1c01502c5059e00a816685d7005484f42e3802a4572166c0150ddd0b2600a88ce856f005489d4211802a084204ac01501290a9600a82e2854300544ce4071802a01c214ec0150c71056e00a815a84030054100428b802a466a143c01523390a1600a918e822b005408a4277802a43fa128c01521d1083600a820c840f005482841fb802a413a0fcc0150d2d009e00a802683e7005430a41df851e0a4475641ad8ace23da0d5c3ab12010666080837481a71c4c3fb4099850a055a01bc08706f500ce1c9876480471e7c1b8401f8b56274a009c157006e0a1c01180130356007c30782ab055242cc44d81ad129a200449d8447127e16e401989488047008c0cc88fa8047008c0fc8157006e097c0fa8f130c02183c34887fc806f07ec0fc81ab07e20bca011c01303f607e40d583f10046034c24e912103be00dc1c480991002081a01bc1f30046004c0d580d3093a448401b894d12762004250893e840f24cc49684a1125107ce857802283bf23a400981ab01a6127489088f7004612e425088fb100223b20ccc01303be06aa069c1ab0332034c00981df82ae42cc15b88e48333034c156815681a7008c0fd81f903560fc40ef80d3215e0662069c023002607ec0fc81ab07e2055c00f860f0d0e200434184470b720b340ab83891276253449f80d31291077e011801303f607e40d583f102ae007c30788e311f61a1c40088f711da111c47485b901a623d2093c0c7092d026649b8929097224ca01bc951127612e44a640238132049c01b83890046233201bc127006e008c46941ad8356004c0ab801f0c1e4484261893b093a111c49f85b912920f5c2c883ef1285049e09382b102ad049e01b809911360e24449409983f607e40d583f1113200dc15089248047004c0fd81f5023a0a72009c023002606b4457402383f607e40d583f1002600dc0ef88b680270a2c0fd81f903560fc400f801304a2008c449820704ed008e128812703f607e40d583f102ae184c0118601003e183c009896b03e6238c47288e903be219c4768447054a14248d384c911de0fcc2c385b108a223d4278876f086e0f5c7ef80991fe50a9647481fb03f206ac1f888e302ae1804307869111f6451425188f50b320f5a0f9c1ab12d609440fd81f907e20c5c49281df03e50a2e09390b505150a8615a81568517055c15a80cd03f607e40d583f1124a007c00980b1062e2392128d0b5024d06b64b581f2824f049c143827d04f6) (ReplayFast.packedGroup 6 0xd9c0b7825d04ae0164084d0cb021201ec115416f86520f141e691e304fa0a3403e872f1e3503ce0a480b480fb004c0b7866706b6024c17280f314b2291c0b7866704e6455c047808b051a0a4c8bf91d50652004c096817504ae399c4db8e5f04aa1a5403e874b00f609da12ac62f082639720bac12d02ea0a4c1e2828d002620543ff82550d2a02a403e82770c921c7c54d835081e70b94523816f0cce09cc8ab801706fe0ba4349874b0d2217e4055825701e608aa174c2e5148e05bc8bf866705260ca41e2828d09c6095434842e582de199c1399157011e4754009836705ca0dc409682e90e961a2c12b807d06eb01ec0f9437180260d6e39c873b0c5a0b22141c0130f1202ac12882830df10ba61e6816f0cce45fc1498329078a0a348f18e670e56290c73542e5879a185a12ac62d1cce1cac735416f94aa20340b7835b06cd05be52a808704e20344301828d052a05bc0fd82551c220b9402384b085cb295417280c500c2078405180b885cb004c013822b02c20ba40bc41fb810e09c4009803b00d601c4172817882df2954043816f03f50b96172802683f72954043827101a2180c14a828d19a6004c12a837106ea02c40fd815d21a6071408a4375801a010c0a3822a86e32954043827101a2180c0d7817903b2416c00682df04550d9e1e687dc86b7291c35e837e86530ca4146827d052a0a4c7888f2722fe39621aac2e300990d462ad8a8e867b28241548a06847b0ca411e82491e650ca6791827b05220a3c7bb8fc122fe3a12183c099016207ec83c402f805e46a217dd15b04cd0b36438855f10ed0aee31483ec81231c5c09c408d8122023407542b9894e2d2214cc2f30b0509ae0b28161004d098e3e885671449097e2a491648497082c34a4245836644fa10ac3c1025e01320ffc1ff097a12a44d98a27153907fe55489b5094e289c54f41dd869a451a0e8c1e5039704c40a541c580c2017402641bf807e18d20dbc78f0c8e049c2044005800a092a0d0c0050571047e002811e830300143304103800a040a0bdc005030105ce00288f882e300142a94149800a0d420a0c0050da104f600286ce824b0014347410b800a27d207bc005218903ce00289fe81d7001409e40a9800a0f6a052c0050db9028e0028bce80fb00148a64055800a015203dc00521a901e60028298809f00143cc404d800a072a014c6fd0e721e1c38a82cd0ef1007e002824508110016014800513aa00a41ff800503fe042c00f841d1b59007e014801f0f221ccc3ca83ff0d76042c2eb85dd009a1abc6f8872902f645f44e1404d8052001400f87910e661e541ff86bb021607fc2eb85dd09821ca46dc8df1014a371c5bb88590a823772016c55b17cd007e0168028800b01e403d80051866189c8f68c1c800b07140db8149009a3044314807b000a03dc3e48c250d8a13ec00f86e910de1f8c014804d1822001407b804f076e30248398c2e803f001407b87c9184a13ec00f407b800a03dc0e281b70c4e3074296814880f310d408540518e9e07ca026caf30053042c2148028805b001421f80f6805310742ed85dd1b1a10d42f78c1c803f175c2ed8567000f157c5f14005800a161c3c581c50bae06dc0df800715ee01343f3801f005a0e1c014839d095e0ca43848b65146e2dec03c805123622f2a03cc5d70f2201e41358bca80f307442eb85d91782218c40187fb22562d12014c0070bae0014016801f15ee00a409283a916f601e41ae82bb153101460e285d70f220cf41a0833716b100b600f8587036e06fc01689ed005100b63c58854803f161c0df801f042a00b2026c5870f1606fc02680510ef61c2410a801e80a301341d7801f024601342c383af003e1c2429b404d800e175c00285d91782161c0e281b7037e1e442ee8029005a04940ee819f033a2dec851853705f61c0c1838bcb066e2d641a0807d1ac1001e0028587037e1764028804d00a2001c03d87950bae17740518075099a1afa051c1c504c501ee0288587037e445400381c504c61e5403d80dd0d7d01ee01d8dc500ed01e60e281b70295013610a804c80a301442ad807880a3156c03d402d800a175c2ec804d17822f342c98bae800f00b408e8006809b01342cf8589178d01365da858d175900b60038123003d001e0028587036e06fc003819d005a01345088a39005200141aa801f0f220b0c51480510aba28ea028c367233d01362c381bf036e001c0ce85d9000a00b42c78bc315ea00a400f878b05860ca45bc402d8b0e06fc0db8007033a00a405180050bae2bdc5e48a3702e605c462583ab015100a600285d70bb200a45e68bc10b3628da014c051147a163451a40078146001c2ec80050b0e175c0df8029009a2f440168bcd15ee2f042cd8a3703ba02a61618b7a805b161c0038029009a00144348791005a1574054858d04d62f4a054c7910bb209ac5e240518b1e169c5e3402d8bb617642418703005901363c585db0bb2215c3bb402d8bb6156c2b38bbc8053001c2ec85dd2146161c3c58029009a370c02885d90bba428c00281c50bae03ac5e8802d0cee2f1c5d4858f095a28f40798dba809b001c014804d000a07142eb85d90bba15b45e18bc117422bd425680a9178e169c33b8a351ba203ce26880dd04c502a62c3878b00a101362c3878b1bb20134028c7090eed013600281c50bae)) (q (ReplayFast.packedGroup 6 0x31c13e807d0416004c109917f0fb6094c1e6801d0c2d031e00c829504fa01f4104820b018e06dc06e905f04b60bc4366808704e205e40ae80b8836f031c14a827d00fa06dc0388fa5087a10945798f9480e301ac009808701a209c43358071071d06de0638019052a09f403e825b0fe60bc40bc8e251f4a10cc21e40c78032031c06e814986ba096a088c1f904c1031e03e820b002600748bf821304f209f403e82090416031c1298149078a1aa448e86930c0619943318127022214a41269121093e06da126c0b9010a0ba20dbc7d51f4105660db873882933de47bf84251ef9031e8bf821304f2006413e807d04b6027c3f982f10586076c48e80e90c06031c02f4019852a01f4105824d049e00640a483cd0c2e1b0482f84bf04861af20a4c01900fa093c12682950412082c0098159041e012c82f80df029212fa0acc07d049e01940abcaf3042d0196126820b18ea0e7c4db806520e21c8c15286a714320b84150401980fa093c126827d0416004c109917f00320f3430b809f18ea0e7c32589b720e21a941974019a2fe084c03e824f04fa082c0098019003a131c4db809f93e2055c04f8e1e82af104c20a8e2280c3083c025820b0206060402786950e8a07ca00ec15714f1006603e8213049e08242a5891d0c06199400e80d701be0064030414998ea0e7c032828480c301f448e8603041e012c127824d0302040c03091472301040e107804b054208ac1988148803b0ed410b812700bd0066107804b0026007400c801105c60564194864902060f921bdcaf302df0dec1b9829702de3a721e5cdff1dae10b475643c79dae37fc2168af31d590f0e82a8842877706ac1648734877301f41058264876b125c4db821687670a047c443ad950e29f45058aa900462aba1cdc0d10cd60e3a1cbcfc30e523efa1c8c9db072227a21c9c18102061a52155c2c105562cac1c88b3c871f0a848c68270871b3e241408ffe870738dc1408e1a87033e0c1408fe686fb0e0c3a9805086f738dc14b8df682f3021c0bc8270816302140584375873a1a521b8ce1b04fe37da161c37d05d20b0c444436786321af2172c6312345084600982110d790a0e8ab866704e6005c047869505061a248ab8273002e023c05486ab0c9208aa14dc29b05820aac59e839b14350a6e172829a865f083c02580a5065e06040f943518112111c05c860321420ca2142c7230276052414242e985d20ab41a842e985d228b21a8cb2b071e286a194c20f00960134103810a85d30e6c1c78b991d7e2d7a028c01304160142172c39713550a6e4d3839b13d10a3610689d6823f18b408f869484ab076408d423d93ae09da08fc68b023e1d9c1ba41cf81ba210a0b7c42d1d2501f60b7807d0a02073c11e827d052a3c7406885fb20be13da11ec16f00fa140479a82811e2603442fd81cf09da08f20e7c16f00fa14040e7827d052a3c740688603101a024c7a9838101ba049c7a8852908323d220e7c16f00fa140479a82811e260344301880d01263ccc0e780dd024e3cc429484191e59073e0b7807d0a023cd414083811e2506862fc860502cd01f60b7807d039e06848bf82130bee0a340a284ed04fa0b920a2c489028a04fc0a441a182de09540d0829b04fa0a4c72b8df322ae10b400790551cb90a6e0b78e5b1c0e09fc2168f131e56214c8ab41a182de01f414d827d0526395c61c81a0853705bc03e8cb71cb609fc78981a1a2ae022c0d041cf82de073c8bf821305360a342128f3304fa3c6a146cf2b04fa3c520e7c16f039e095679982931ccd073e0b781cf052610bc73141cf82de10bc798416f839e05bc148827b051a09547c58fff01a2021c2fd905f1fce10b42448e3684ab09ec146917f05d1073e146828f05223a7c1a881ce83f73a4c2148e9c82df44140b78291051a07ec12a809322fe20340688ffb1ffe049c3018433083238dc2948ff084ab05bc148827b051a0dec7c541fb82de09ec14686cb0d8245fc1bd416f851a0a3c74e842f1d3101f60b7836701a217ec12a807d03f608f682f8f2a83f7095403e84ed02de024c03e82551e5e0ca4523823d06ce203406880dd024e180c798852903f63cb21b3c16f04aa14048ab800f00fa3ccc82a84291e5509560b7836701a217ec03e829104aa45fc71b8fff085a417c7f3425585220ca4523816f012601f411e836722fe203406880dd1fee049c3018ffb0a523fc40fdc47d03f609521b3c29100fa0a3c74f807d02de0d468ab800f1d3a41542148e9286530ca412e8366865305bc1c083cd00fa0d440b783290a02199c1b8867d0e5e3cca1a8c16f06a20e0601d84b686a301f40b78291051e0f341948e9f0cce0dc433e872f1d3909564158a8a82df0d4403e8f1304fe396c1408f3504263cac276807d06a23c4c13f8e5b02de037479882811e6a084c2118f2a82df05bc12e835100fa05bc799825700b2171c03e8351196e09540b7437b8536084c2118f8286a301f413d82e99f1209ec0e782911f16084c2148f8284ab0ca4084872f0cf905be03e816f1e2601f413f8e5b05023cd41b38f3304263cac212842d0af905be148807d04f63e2c0e783671f12084c7c18425085a3e1c06e8e1a80fb0a3413e8295052601f478e8e5702de084c78a825501ba0b962158e0284ab084c78a84231e3105d60d5831882df09f4146807d195e) (ReplayFast.packedGroup 6 0x46441819181002202e409681eb050e022407484cb093631d412d90a50bf240cc20540938bf210240fd403780ca00dc37f85ea806f019400c83ab0d26029c01b80ad04e2028a01bc0a701260b8403283bd03ce027c24e86930032460407584c5024e00dc051c0a3052104ce0e2822281d700641c39181044608dc1d682ad14e6281c53d8a8114ee1d040e99124814f09f403240a3886a10ac0d3409f85c2029c37b827b0c0603443ed40938dfe01960328af306fe212c04940658126185c03284e506fe028c035c1f500320b9c1a5820b04b60cdc838821f044202c4205806b020609fc333809e8147024c032837f04b2097405182cb0d25024e0758af30c2e0194195837f04b231d403182a9012609741af812d09360ff2075c06506fe03ac06fc0df00320e94181825b18ea01ac081827f1052027a075c37f00ca037c30b801901d6040c63a895c820712fc14b806a81d70cac840863105ca0c3c08183b105ce03aa081c1db0339037e12c8c7500f9019616b8af300320b5c022863b03520f0416b804503ea185c1bf801900ca037c1558137027604cc1038087020607ec1cf895c82070f0431886910696180c0c0810304b501960d482d706fe085c1a5806504b506a616b8af3003206a416b837f0c2e01144ae8019041e31d4025821701be0b0c0fd808701a209c4301837902150b0e107804b0ed618ec16142d786fe096412e834b05ad0b2e165801885af31d4170821305ae0d92170c641011e09ec8bf809e8353185c1bf801905c207d402282e70606096c107869300960b8c838839f15e600640fd8217010e06a410382aa85c70dfc00c82e10c2e0c0c12d8693008a07d45798c75003207ec10b808701a206a415480df0c060ca2170c37f04ba0d2c1bf82590d2631d41b2808f05af034402385fb20a50b2e3b582bc858701ec08542bd841e012c1968353025a013a148c66905221a02154cc2703660aa2155c0df01ae0132154c8470c06042a142c95d04b10a0604f827f00d5018e140828f04fe018c14284211c050a96058804e85371e1c1bb8336852b46d412640cf8356033a149c41b20ba0a4c210875d0522397a149c28f052e12fc85d841b0c324172142ce5f04fe3c5a141c9d504990a063d8827b00c613fc6f9427d8742006213cc9d70e3e07ca12fc529049b0934147824f849e3a8420e8eaa849f10a419d424d849a3ce420e8f3e849b10a431041b780ea00640db86c8842318bc13441fb813e0a0425f41f9808a12da0efc30f0a79073e0d982d6836f0c0c187814c83530de40c283b083433a1c13f8f7882df3dfc13f8e8e82bb144c28a850f2041049e002840881d70e141d281a881631c8438e81f281530c4c39d40a5808e4102051c41b20ba10b40ef861d09ed023e3208291097d022e398804e80fb1904147806b921e10d420e8df880c73c6c13f8e6680c3013c1c280a50e4901561bc804c80a31dac027401980c601f400c805500a200fc05d80ab0d79015600c806080a3018c03e801921760144035807102dd0146031807d003242ec028805500e303442fd90a480c701f400c89d1001e279488890bb22ae028c13e829300e1018616590af06fd015614a82930795014613e82950d990076031825e8033007403e801900a22bcc0fd82971ffe10a47f34051803a0a5400c82931dae01f457984291d59007600c801d00a2015403e820920aa10a40304051803209f400e82931cf601f41049055085239d200ec07d003a094c105801322ae199c04782730162171c028835b0cfa022c17f837481170e5c397872d2001014600c807d22ae023c00e80b123aa022c07580c70cce09cc02885c70c2e1a8c049825300260a6c3a580a900520684002871f0cfa126c26689e704060e544e540c783b2066a058c075003b006403e80b1003a01f410483c2803b006403e820904fa0a4c0639157011e0072063cdf51cf610b482a8e7481630dec03e829505260f1a051c37100aa10b403040719bea39d42168e7a803b01f400e83b880c33a4c13f8f8280ab3a7413f8f88803b082c14188290cce096c34a82f10739006603e82090416004c00c801d00e2018482f8055035e06e40dd80b1010a0b8c051805b04e2031a02ac01d00e201f403085c70c2e05e4105905f0032057402a8127010e0e6a0bcc7970d79057603e820b003a01c4104905f0032076482d8127871a10a41c040c7871a0e04063841305023fc2038c01d003201f403080dd00e210f41c6842515e60e02035c38307020dcc21683b280c3006403e820b11bd007600c807d0412082c109801d00c2185c0358253024e1ae405b80b5002e04740ec815b0296070c1c9825f02b305247f2841d1fb9052620884291fdd049e10981271fca10bc7f041278852108c7fc406b84260064421406182da02da00ec2130032073c00e402b802e018200ec07d0416004c00e801904260524015806b00fa094c1058a6302b204b41098149024e32ac29441498876103c7fc84131fd9031e7c48f8308263e12015c213084e006603e820b0026031c2e386170032084414d8179057a00aa00cc07d0416057482f80c70b8e185c04b820922fe1ae405b80b51bb60214041801904a604740ec815b042a05240bc876f0636014c0b9417985560e441548389139905261be83a707c9006600c814882bb031c2e386170d82)))) (q (q (q (ReplayFast.packedGroup 6 0x121c096849922fe084c4f2823b019a008200fc0090022037400b80e105aa469400f848714f100860ff82bf054e0ae45a7401f802e00244f28011042645fc070870e8023005c36180170012006400f81e10022135420d802106fe0ef421783c901b2008c09f805502f5008e00b802123260dfa010c01f0d7a0044004801701c202ac14a4011801201bc00f801701c2006418181bf217602ec2fd802106fe121c1d0834503d60ea4139803700fa00440118249010d0086004806f002e02ec05586bd003f005c00489e501c20a0a00bc009002e007c0328020803f00e400c8009002e0c4412983670041005e0db8019002e07bc0db8009002e0064118805f00e20d8c33e801f042608c401d8651016e02d41f2818d0326020c10a8333028a221a038c019001206dc00b805f025a00ec118825306220c3c31883630cfa30ec183808300e2007e2f2801e80e308c401d8651016e0f948638255240201c202fcabb00c9005e0db80990072023c00b86bd0156027c09640178072023c0db8099001200643b8868b0ed61a248da801700be02540968093049902561648732802f002401c808f0d1646d400c876b0ee206dc04c8253157604b41d583a50cfa20a461d8093002e1cb4008409380b600ae015804e811f00e4047802110921af2010c0210071007e2b3801e811f0d8c049808f036e00e4004867d0ace007c0f2914b07ca275412f4093811e0024032c35f00b3095c02c8064811f0d8c00c8009007e2aec318830f04a606dc04c867d0ace007c0f2814b04d21a54332809480fb0044395801680e31a542668665093501ae05682f505d5017e8ea805e80cb095c031c7390f26042202fc05f04f617da02fccaf051e30fa011cbfd14ae2dbc601802316a1011e8f8853a807306dc1b186ca802f005c01c84131db209fc7d340399f2e09fc75740179d7209fc7cf4011834205bc2098e8904fe3dea007c2f7070a05940b082a08013004400780090132006400b805f002a1af405583030d420eea00bc011001e1b0400486bd0d42011c00b83650072123200bc011001e1b0440684410526005c24640478022003c35e86a10f12002404c80150d8209640238243002e09d41b2405f8022003c010404784b2097415e822a8073003400b8275069d003e004800f0d8500ae002840b0e3609da007c00f001202640088019050a083c025802b060618c401c876b0d1201ec1dd812d009e02c457980de807300ac104863100320a14107804b001e4154125826903020a0400e806b18e900ae00c800f04ba0d2c01583a5008d00ae12e8019050a0d2c63a807d001f002400c81ef001e0c44181802b063204b2015c019001207bc0078045050a026405b8ddb07ca02d40c6802a803f0b1c16087ec801f006400480b707ca06340c280628013004400781db00320e8c0048179003e13940bd84d5061e0c0c869401f802200243608179001e00641d18bdf03b6055405680af030a0aac138801f03ea2bcc08881fa803f1b240a9811106c90026007801907460ebc00881db02aa002427280a709ba05ec1f2805f00fa2bcc14040098032003c1d781db002202b4057818507ca0bd4004830313a2096c19480d70071002600c800f075e0f940c98185012e00440ed81550426002400f82e0807300e435f4063850a0974107834b0096042a01cc9f90f5d003e00c800f00721394383830f060643b201cc011001e03d40329181007242ec0388093214900e600886c1230200e424686bc80730d94052808e801f019400880190072039426380a700c642ec4e8800d001e455c140812701ce1022031c039014e004407284c7139e019400c80a307560e943b5868902a609cc02780630c8e08f409240a38072029c00880e5098e0cac1f280a303ce007c03e40a7836a071c07140a3802200e407284c7065600641d883e5077e01f40f0801e80fb018c108807c8073460c8bf80652222004400c9181007223f43b586bf01a2084c00085f704f6305c2168d20807346048bf8065222219bc008801907620f9442283bf044e08dc19e803901460e1417782f9014e03468888011098e084c09382e0814f17b487640a3a22200440d7815504261024170403980320e1c39e8439093a132401c8814813f034c128406580320044142820f03ee027c025806511fa1af43b5868b0d1201ec02780b1045600348c0905501bd027e00c82850022027c07284e50656131c4db80a30d922bcc08140a380320e9414282e707ca028c115834b04ba0a6c12586670709028e00c8285136e003400b905522ae0a0204fc019050a00448c0809f01ea26dc051834b04ba0c441b38020814700648c0809f050a08ac2fc860320be03440fd409f874a0a14173917f07ca08ac1a5825d008a092c31d8663070901961d882cf232500460088a8500c9004603280110bd60d5c37f825b03d631d426981568023019400c83ab0d260e8400883bd03ce0394272832b040a05ec26a830303d6132a043c2ad14fd011e12c8c751826018a01bc0370b2a3b5a01bc27f052e3e92008c06500321acc03280110692464a008c019013e00dc579801900ca0ea401b821303ce011c1de905f0c7625ac00880b90bf20a1c04380e906ca127400f84c5003201941d483a107561bfc0754037803200dc04fc6b300c900de00c8037008a01940f381f50752) (ReplayFast.packedGroup 6 0x46d44dd41538012139a079c0b7031e03ca053c0a70b522c7a094c0090d5900a60048a0d05622812009c013005103ee0f280fa80bf198c094401b8036017a030c3bf00c1047e0fb811e82a3264c1764149827e126a0a3c09b02f904860b18120828b191c36c41438a6613cc436853c827f06ec0d9819a826704cc09f8429086a38ea09fc133202e10ac726413781920c9a03ec20100f901c60388172826b15942ab8bf480fb100c03e41338862108c2178e3c809b062c0c1804c82531da436d8576824f04c42a787870f1e008a092c7870f1e1e4c0114007803e001a07bc0f70b9904861798584822f271404d8a12821b47c43aa887a816302c4894410b95962c3c1a08ae0820b00243f540178106005a07ec25b006102ce00783b0815b283c04d89bc810b1bd438281f280f302cc03c8e26806302b407e80310022026408291bd0e76196c865873906b618b409e87150e2e199434490c3029a438c2978085023a172a082c03101fa00240f5830b2186053408581e5029e085441f85e704c20edc08281ed14be29bc52d834101c5041602489d081fb0334056c03103d605fa054c0ad138d00ce4db81048063053408380fd022e19bc84d810d0e761b84054800914d6297c3d581d709be29c408e8a050732169c018803314d20c040b48a5c822f0434243811702fd046e21a8e38803b007424d4117a3421ce4086411180221332086c14d01fa048c086410b836642c207ec14d01fa0534091810980121fa2082c6eb080a0984323833881570f9c0554103802202da080c04f000a1c9207ec73b062a07b207cc6ed0be21b9a059c42b0165006600c80aa81a306e406840f78322062402640f5802205fa038c0fd00e103ae37d873a81d303e408240e587821c640c040e381c63f2c2088fd081c710742148fc481bf0f0415240db81c2022206cc3cf0d25035e29e85390b5e13ca052c4f50149005600880990029035603786be81a306c40cd402986be00a2060c1b30181033e3239056819b002452940bd80120b7205dc12f03b902e63458689002202640f9407b841e01ea057c0cd15d5006628580188157057428640198a22006204fc5390a7a16dc2794087863a066419040858b0a0c5c14c407f866a0ada03cc41f1f8901c6080804c800f001c5f740558262456c3c98086805b024c225853c803f15842b3802c802b02f435e401183c2007c0048055002a01d4038801f002a01d440881e10021005600a80090c7a002400a8055039101c626480ae80ab007c16d91a5003e00540048a6b0ab6298453340258d160a3413b4021841e012c0fb8020804709e4027401f86c20054004835d14de159c31e4015803e07841168025002a07b40118055234204bc0a382fd066d00560128015069a0156116822500aa088a00ac34d004a08b47e9820f009607dc00a81e1003e05540048645044a04cc11189fd0bf206ec1958085001a0d4482f80b90c76057c85780d50c82090406b823f01b610dc7254025802a078400f822d001208dc06884c9015e0094037c009030d009635e822d003e08dc18481e12222203a00ac02503ee007c116836103da0054011d1110045009600f823703ea0d84055801f046e08b406f86bd004713944e8804921d9007e00f822d0012008c0fb91ad00fe27f435f86bd098e1a2c344811f136e0254012406983ee1e1c0588078804b099c17d878704f1008e116801f004a0024283813f06c246943f48267090a06b403486bd004609da034c78f13c60bea012c9e50049007e116801f00fe08b400f86bd07ca449a032c7e9159a099a00fc009030e01c4037822d001227f400f80cf0a0e131c4f280650175007e03880690f7a007a034c9fd00121e4c0bc86bf04ce131c1f2863e803f27f4038806f045a002400f89e5017603d4032d1a120fa0bea00fc9fd00e20024133801f045a008e070807c803f0784034806f00e2002413380230fd204fc31f8409234229b400f80d913aa0bd40268065004e0a2c0b28263029208ca011c09f15a2008c07a407181c61a843518361063201c428340e3845a1af44f2812881bf08b435e9111046d036e57282af157d035e56f82af157103563638afa81a7029c58540d18d82444407240cf845a1b0428386310c45033650b8399164903161b081428187048408b8026817b1a8435180ce815f1d1c13340ad86862bac19f8ace81571a84351817480f7012c03d40a78b3a1ee2052c4ef13b9028e316870a813f100c16a405f880a017c38b81810355024e29e8539031215e42e4408f827a1c2a044c9d913be105c05e408782e215440f9407d8e3e193200fc135003d0196037811b0f7a0192038c1f5035501ae1d882df07090196034828b04d60ec200ac01523421af439a86a10355017e0f489fb024901562fc8cda8073048c8fa40218442008201bc63720bd008e06a80db05aa2964900806b21e10086344868b041a0a9200fc4e90a99004688680c501860044122401982ba3bf200bc08909350046090829c801300640048017002200ec00f87dd0ca20ef40f180f6803f004400b800901ba007c4d6837f02a2005c0048011003e26b41bf802101ba038406a8487025a126400c83a12386127c1b54021802e0024008801f135a0dfc00c83032325007e004801101ba005c00f837f02a2002400880dd002e038406a801f06fe)) (q (ReplayFast.packedGroup 6 0x8c00680af01ba30ac0d18017041202d2006c04f0ef643d400e800d023a0342006c04f003a0264006848b03e20134063400d809e0b2406f802301ca0034024805f0291039607288ab023204da072c13f00a6051424d401da12e011400e80d8819b1da40ad8057812a044200dc095218e00dc02b85bd0c4a133c00d80cc80af015c01b883f0d950236095808d083e107471e408d82364022016c13103b20294016874680030004046405f8002017a012c00100490016000800481bb000406e40d9800203ca026c0010099035e000812680e30004038405180020142011c0010045023e000808e80570004015408b8002022a069c001023d02fe0008392817300040c040b180020502057c0010279013e000804e815704740bb40a980321a52052c00103b20d5203bc7bd00122b7403b82b50012034c4df407780122ada020c04100ed025e116809080e7025411685072176025c11a822d00e603840714097845a01cc04b80e11eda10447b7409784720924116807301c2107404a8f5e80e7025c1248072812f025c70c823500e5025e1238073812a1972029c0950635012e036807304d50006029803700021e5c1de804b012e08a2025c053014a00dc1de836900960b12029c0a5006e00040da8793077a02a41b4804b10e20b342b390c9181621ca025c0010096083c029825900821e5c52540a9806e0542052c037038606d40a780530002012c1078797077a095c11489d50d79025e89186bc80a72bcc000c6b5014a35fc1df804b000220a405281b5037a0ef469080090daa0a7c6b28ab515660db41c58d4304da00a2000c04b077e000404b91c300a600246908a651a8500060548ad3000102a61de80d3077a0412013c06d00e6009a052c0a506260294054830f199d02a605280090096083c1e083bd03fa0c1412b8d65237602a2053c35d04ad02960e181b50296025601b814c80ef016c03b40358fc200d410e401d8f1e0072042c54f0a9a191c204407b80760da403b404795e604ca009c01315e61a2c8da8011029a0972009c011008e1dd42dd80130cae019a03ac25700f6221a023c35d00ea1d143a587670ed61a2c00880990d120254091804680eb1c2403a81df0ef501d605286b90d161a24008809904ae083c03d804b017202140a08074814b1a243458a7900220264164919e814700dc05b409f806e1b2a04ac1f3044202c2049c0450641024601b86c2803f00dc269401b8022024400886250bc602540cb83e522461ae400c809307261a5400d81290fba15940a983690e2e007a049c3bd0125006e8918011003602460a681ea8037130c0088009013e028c0a6809101ca006c07181290fba221c2ab831115c60f140ac409f8022027c43281290aca054a04fc0090022086439d83690fb9025631285e30d72004404c868b0ede1a243b485bb0b621dd41f5809507a2027c05280230201029600082d10251027e35c8011013e02e40498140813f1a2434586b90022026430284eb0046024e000812907ce041203ac1a50a65019e00481530ace149a030c0d90d95017e0118004807b01d435e401d8382007200cc037029a00f40f5803700321b2a01ec0370032134a016c03d0295006600c811d003218c40ab81550c5a1a2c00887bd024604a439d8067020e00242b280290022127405789c915f62c942d5809b028e0c3405f8b1d09862c1200cc62f0c5a006429c863102ae1cec34586b90bfa17e4190831d01d247cc052802d05be017c0278723013e1ef41d8402d8642024c18e853d0a7247c411783a306ee15d40168060814b0c74074853d0bfa035c2f181ca803318c40ab81550c5a1cec345862f063a0064004832115f62c3c4ee80a523e6029c137813b20fa123c26180f70155029e008832123e20e840a9401982ae18b4318862f0d160c740aa8009014e2774052810b23e20434117869b03a2173400c410b8e760572053c62d02ae002431886b90d16127418e8321070e004433789c116222bc40af810b05be2b543a0812903d642740538b0b039a42aa085c62d00122c1c3868c3b0c620c841c382d30e7617f42fc87251596013c39e837715aa1ef40858ae102260754431415f8c5a055c0048af10d162c44318849d06420e1c0aa873b02be1ef439d810b15c2086c0e88b0a82bf00240aec26f20fa130c3f44157802205320aac25d006104d603786bd0d9504464f2803081ff04442654029806e00a450789a5056a2832014c363141a281401482b3142a00444d24077806e01da00fced521a203fc0a54007800e007c09a4151877a1f72012c6b9004904ae214842b025505361ae83590fb9017e29e805f0a7104ae2088e4481eb03d425984b5163503d657b84bd15f1034e008800905b101e62a386470dae1c9203ac7890ef100de01b8075230603d201bc15d006207840a7812f0e8e053401b825b04ba0c3c18a85c718ea1cec018825d23ba210c03c83c50405029e05380d2800b001420541018012086206ec767020100de091812b02a201d406e803701b505460ae814c808f011c18d412b8256464c1ac812b82ae048c4dd4037806e2bcc0ae815502460c8418e91b50bfa004403a81e1064a052c09582ed074205fa01bc151006e0574018815d04b905460f0815d0801002e349800b04ca05420aec35906ba03d20abc07501e90556298863320be) (ReplayFast.packedGroup 5 0x4515401598ea004c04a825b0022026400e86030cca14a400a8a6d008600ea00ac09504ae0074579825b0c0603ec29486650cc61a240098a61000a005405589e300b6004401f86310132123c027804d024217240048025011e0c5429a4025a1521fa200ec013012a096c4f18257002218c404c812501ae007405881f3080603fc05f90e2803b025412b80110132096c4f1805b087200ac1254013812a004404c825b00b6102c301835b080e20fc1f2800f8026001a002c00f012a00c4020800500b9003e002800f073e01f453690c8801f029c002800f13c6016c0088099012a18c4087843914da00ac00e83e500ad003e0028095008e0972002c095001e0094002839f04b5001690080e700090096007809500c20e7c2f7800500e620fc8658812801f01fc35c800f00a201e200ec01d2191003e04a8723001e31d412d400f8e3e004404c871b004a02a4333809514c21c8c06785470f0e016c0228c7504ae003c1b1802d076101fe0708060803b151c05c807f012a007203fc09500a2278c07e407d8a8e26dc352805100f21afa038c09513aa01f48914061812a00c201cc039006e01c480c809501aa0182038c66f202e1b04038407d802600c203dc0c3039d0166302822100b101e605c80a8800b016c00240718d620024031406783c60192031c09500c62c6c0f5809e80c71484062856116190056081801b0022040c048801502da019a02fc01b016d0166304805880bb036c09940598bf201f202bd201073e03f2014c029139202844d44053801203d2026c78f00f2126a024c767009d00a604d809d00510116247804880870304515401784ba2bcc0464015802e005201ec5330162050a01dc1390a9e0704515400d801a1c2437e91130211003608e803721661b2c01d85c10086444c1d78045007a013400686be809b010c40b4045875e0c8201dc0450075003600680fe808b0ebc0ad404386ba00ee04a803b075e02aa01dc03b075e010c0228095064100ee04a811d00760ebc01b8053064244443bf880b03f2063c1d38071075e0c84888877f006e070406c403b875e00dc04c804d037606cc0e0803b069a015c06c819e80af020c1d78195022a020402e807e807700ec05d404d875e0d3402680430125013601b8099009a04bc052404d806e0dba024c085080d008e344835a802f005c011862d002202643798166802f1ef400b80110fb9005e00880b706de1ae40248045016a025439c806304b6196400d801701fd0126008836f0046012403d805880931ae412c825d01a6198c04540238022053439d401d8496095a006c0cd00ae1a24345801101321a9402782c901be))) (q (q (ReplayFast.packedGroup 4 0x25c0078e6305761f843e3851523f203bc741800302d61f7c427882f006a3b1c75280f90eb21d6c764851f09de14fc1448568801700e472980071d9e025c0078e63057600d476387e10f8e14548fc80ef1d061b7c07687df0ff23a9404a80010c5e3a3439683470646021c005400f95e63a92003cea515e6398c01c8e53001e3a9401c8e53000e13d48f6400f81e23b1c0078dfb086a3b2a007c31f1d49001e04b8009005d00163498001800a004c00b80710022026404a80230d121a2c26186a500020154007804f017e01243a4803d000d003e00b8689000a000400880990d16004c3528055012a008c261800f006201a400a400f802e1a2434580110132001400080130d4a015404a80230986003a00bc0130d4a000400b849b019603240088099012a01ea00bc0050cca02a200ac0731025004e0098005800a00044ea8088802700140008011012a1ae44ea8019002603fc0f5805f049e006c05f8787000201dc0488009012a038c0088099015a0f140ac82a30eea0ec4036804b016601ac03a4013a1c603fa002c001012a005c03040018122025400a80330d4a001437587230002008403c4005873e004a000c095002a00cc00280110132016483290710dbe00040f986650085000604a8a8920ca004404c86310c5a21ac06080270642) (ReplayFast.packedGroup 2 0x7c39c8717073e022431780eb07d5001e0038256802700dc0144011806e04d2007c037022d001e0078095079a00dc00386ca801f003c1b08ab0801f02540038009006e018c05e81eb00cd002e00086bc800f00048d086bd0e7204b2001cecb0852001c76780030e523b2a001c00b1d9a00e472980071d9e)) (q (ReplayFast.packedGroup 1 0xc0f281e300020042001c06f0016002404f81eb090e0192000c005000200340038053003e028c03b80090006003c2b38012800f025404880070002) (ReplayFast.packedGroup 0 0x9106ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25728 : (runProg 6 (evenMask 217) (s25728,get4 s25728 0) p25728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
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
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h86 h87 h88 h90 h100 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7731 u116 116),(R u1 Z4 1)⟩,⟨(R Z886 u26 26),Z4899,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1783,Z5871,Z1783,Z1783⟩,⟨(R u113 Z2529 113),Z6748,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),(R Z5221 u87 87),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1999,Z6122,Z1999,Z1999⟩,⟨Z2776,Z6962,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z449 65),(R Z4310 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),(R Z5392 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2142,Z6286,Z2142,Z2142⟩,⟨(R u90 Z3006 90),Z7176,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z702,Z4668,Z702,Z702⟩,⟨Z1496,(R Z5724 u102 102),Z1496,Z1496⟩,⟨Z2344,(R Z6524 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7432,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7765,(R u65 Z30 65)⟩,⟨Z952,Z5134,Z952,Z952⟩,⟨(R u36 Z1828 36),Z5996,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2546 49),Z6786,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z267,Z4020,Z267,Z267⟩,⟨(R u24 Z1135 24),Z5294,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2032,(R Z6160 u116 116),Z2032,Z2032⟩,⟨(R u127 Z2834 127),Z6992,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4366 u87 87),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1340 90),(R Z5415 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2168,(R Z6338 u116 116),Z2168,Z2168⟩,⟨(R u127 Z3062 127),Z7218,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z721,Z4732,Z721,Z721⟩,⟨(R u90 Z1527 90),(R Z5791 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2361,(R Z6560 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3268 63),(R Z7471 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7852 u116 116),(R u65 Z65 65)⟩,⟨(R u24 Z983 24),Z5172,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1896,Z6044,Z1896,Z1896⟩,⟨(R u49 Z2610 49),Z6848,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),(R (R Z5323 u86 86) u87 87),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2050,Z6200,Z2050,Z2050⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z7013 u116 116),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z602 76),Z4524,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1401,(R (R Z5475 u87 87) u102 102),Z1401,Z1401⟩,⟨(R u44 Z2191 44),Z6436,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),Z7255,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4792 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2393,(R Z6620 u116 116),Z2393,Z2393⟩,⟨Z3395,Z7641,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,(R (R Z5199 u86 86) u102 102),Z1031,Z1031⟩,⟨Z1935,Z6086,Z1935,Z1935⟩,⟨(R u113 Z2727 113),Z6909,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z397,(R Z4262 u86 86),Z397,Z397⟩,⟨(R u90 Z1264 90),(R Z5366 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2107,Z6246,Z2107,Z2107⟩,⟨Z2965,Z7098,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z656 79),(R Z4600 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5661,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6472,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3197,(R Z7340 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4853,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5838,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z6696,Z2478,Z2478⟩,⟨Z3495,Z7690,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7738 u116 116),(R u1 Z12 1)⟩,⟨(R u90 Z904 90),Z5062,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1814 u100 100),Z5956,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2533 113),Z6754,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1085,(R Z5259 u102 102),Z1085,Z1085⟩,⟨Z2006,Z6130,Z2006,Z2006⟩,⟨Z2781,Z6973,Z2781,Z2781⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4334 u87 87) u102 102),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1328 90),(R Z5398 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2146,Z6300,Z2146,Z2146⟩,⟨(R u90 Z3010 90),Z7181,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z707,Z4684,Z707,Z707⟩,⟨Z1502,Z5735,Z1502,Z1502⟩,⟨Z2349,Z6532,Z2349,Z2349⟩,⟨(R u127 Z3254 127),(R Z7441 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z7774,Z35⟩,⟨Z967,(R Z5139 u102 102),Z967,Z967⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6016,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2550 49),Z6820,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z272,Z4036,Z272,Z272⟩,⟨(R u24 Z1184 24),Z5307,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u36 Z2036 36),Z6168,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2849 127),Z6997,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4478 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1364,(R Z5441 u87 87),Z1364,Z1364⟩,⟨Z2172,Z6348,Z2172,Z2172⟩,⟨(R u44 Z3085 44),Z7237,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z731 15),Z4766,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1538 90),(R Z5795 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2365,Z6568,Z2365,Z2365⟩,⟨(R u63 Z3273 63),Z7568,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z988 24),Z5178,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1922 u102 102),Z6058,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),Z6859,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4184,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1200 24),(R Z5341 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2076,Z6212,Z2076,Z2076⟩,⟨(R u49 Z2927 49),Z7018,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4534,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u90 Z1421 90),(R Z5485 u87 87),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z7263,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4797 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1644,(R Z5811 u102 102),Z1644,Z1644⟩,⟨(R Z2398 u102 102),Z6632,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3420,Z7645,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3845,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1044,(R Z5203 u86 86),Z1044,Z1044⟩,⟨Z1939,Z6094,Z1939,Z1939⟩,⟨(R u113 Z2739 113),Z6915,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4278 u86 86) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1273,(R Z5370 u86 86),Z1273,Z1273⟩,⟨Z2113,Z6256,Z2113,Z2113⟩,⟨(R Z2989 u26 26),(R Z7125 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4616 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u76 Z1440 76),Z5691,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6486,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3211,Z7345,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z793 79),Z4858,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1737,Z5843,Z1737,Z1737⟩,⟨(R Z2504 u128 128),(R Z6704 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3517,Z7696,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7744,(R u65 Z21 65)⟩,⟨Z922,(R (R Z5079 u86 86) u102 102),Z922,Z922⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5964,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2537 113),Z6762,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3982,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1089 24),Z5264,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2013,Z6138,Z2013,Z2013⟩,⟨(R (R Z2802 u86 86) u102 102),Z6980,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4344 u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1332 90),(R Z5402 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2150 44),Z6310,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3037 63),Z7190,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z713,Z4700,Z713,Z713⟩,⟨Z1509,Z5742,Z1509,Z1509⟩,⟨Z2353,Z6540,Z2353,Z2353⟩,⟨(R u127 Z3258 127),Z7446,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7794 u116 116),(R u1 Z41 1)⟩,⟨Z972,(R Z5158 u102 102),Z972,Z972⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6026,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2574 113),Z6831,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4130 u87 87),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1188 24),(R (R Z5314 u86 86) u87 87),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2040,Z6176,Z2040,Z2040⟩,⟨(R u24 Z2872 24),Z7001,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4492,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1387,(R Z5456 u87 87),Z1387,Z1387⟩,⟨Z2182,Z6412,Z2182,Z2182⟩,⟨Z3101,Z7241,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z743 79),Z4773,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1550 u86 86),(R Z5799 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2377,Z6588,Z2377,Z2377⟩,⟨Z3324,Z7588,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,Z5186,Z1004,Z1004⟩,⟨Z1927,Z6065,Z1927,Z1927⟩,⟨Z2665,Z6891,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z369 24),(R Z4194 u87 87),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1205 24),(R Z5352 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2080 u102 102),(R Z6224 u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2943 113),Z7025,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4542,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5506 u87 87),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2240 u108 108),Z6454,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z7276,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4806 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5815 u102 102),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6648,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,(R Z7657 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5207 u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨Z2756,Z6930,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z415 1),(R Z4288 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1316 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2134,Z6264,Z2134,Z2134⟩,⟨Z2994,Z7135,Z2994,Z2994⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨Z1471,Z5707,Z1471,Z1471⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨Z3221,(R Z7374 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4873 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u100 100),Z5853,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2511 49),Z6712,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3555,Z7703,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,Z7752,(R u65 Z25 65)⟩,⟨Z935,(R Z5090 u87 87),Z935,Z935⟩,⟨(R u36 Z1824 36),Z5978,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2542 49),(R Z6776 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z256,Z4002,Z256,Z256⟩,⟨Z1093,(R Z5281 u102 102),Z1093,Z1093⟩,⟨Z2028,Z6148,Z2028,Z2028⟩,⟨Z2806,Z6985,Z2806,Z2806⟩⟩,⟨⟨(R u90 Z491 90),(R Z4356 u87 87),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1336 90),(R Z5409 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2154,Z6320,Z2154,Z2154⟩,⟨(R u127 Z3051 127),Z7195,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z717,Z4716,Z717,Z717⟩,⟨Z1516,Z5751,Z1516,Z1516⟩,⟨Z2357,Z6548,Z2357,Z2357⟩,⟨(R (R u127 Z3263 127) u128 128),Z7454,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7813,(R u1 Z45 1)⟩,⟨(R u24 Z977 24),(R Z5162 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1874,Z6034,Z1874,Z1874⟩,⟨(R Z2593 u116 116),Z6839,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4148,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1192 24),(R (R Z5319 u86 86) u87 87),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2044,Z6192,Z2044,Z2044⟩,⟨Z2888,Z7008,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z556 79),Z4508,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,(R Z5461 u87 87),Z1392,Z1392⟩,⟨(R Z2186 u108 108),Z6420,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7248,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4784 u86 86) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z6600,Z2384,Z2384⟩,⟨Z3376,Z7599,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5193 u86 86) u87 87),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1931,Z6072,Z1931,Z1931⟩,⟨Z2700,Z6905,Z2700,Z2700⟩⟩,⟨⟨Z386,Z4242,Z386,Z386⟩,⟨(R Z1256 u26 26),(R Z5360 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2089,Z6232,Z2089,Z2089⟩,⟨(R u113 Z2953 113),(R Z7035 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4552,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5621 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u44 Z2245 44),Z6462,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3177,Z7296,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4811 u87 87),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5825,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6668,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,(R Z7686 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R Z1075 u87 87),(R Z5214 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1948,Z6110,Z1948,Z1948⟩,⟨Z2769,Z6942,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R Z4300 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1320 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2138 44),Z6278,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3002,Z7161,Z3002,Z3002⟩⟩,⟨⟨Z694,Z4652,Z694,Z694⟩,⟨Z1481,(R Z5720 u102 102),Z1481,Z1481⟩,⟨Z2328,Z6510,Z2328,Z2328⟩,⟨(R Z3225 u128 128),Z7424,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4886,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1771 36),Z5867,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2525 113),Z6722,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3585,(R Z7715 u116 116),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7732,(R u1 Z5 1)⟩,⟨Z887,Z4901,Z887,Z887⟩,⟨Z1808,Z5872,Z1808,Z1808⟩,⟨(R u113 Z2530 113),Z6749,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1081,Z5244,Z1081,Z1081⟩,⟨Z2001,Z6124,Z2001,Z2001⟩,⟨Z2777,Z6964,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z450 65),(R Z4322 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1325 90),(R Z5394 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2143,Z6290,Z2143,Z2143⟩,⟨(R u90 Z3007 90),Z7177,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z704,Z4672,Z704,Z704⟩,⟨Z1497,Z5728,Z1497,Z1497⟩,⟨Z2345,Z6526,Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7434,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7766 u116 116),(R u65 Z31 65)⟩,⟨(R Z964 u87 87),Z5135,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6000,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2547 49),(R Z6790 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z268,Z4024,Z268,Z268⟩,⟨Z1141,Z5296,Z1141,Z1141⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u127 Z2837 127),Z6993,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4436 u102 102),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1341,(R Z5416 u86 86),Z1341,Z1341⟩,⟨Z2169,(R Z6340 u116 116),Z2169,Z2169⟩,⟨(R u127 Z3063 127),Z7227,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z722,Z4751,Z722,Z722⟩,⟨(R u90 Z1532 90),(R Z5792 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2362,Z6562,Z2362,Z2362⟩,⟨(R u63 Z3269 63),Z7472,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z985,Z5173,Z985,Z985⟩,⟨(R Z1918 u102 102),Z6050,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),Z6849,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4172,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1197 24),(R (R Z5324 u86 86) u87 87),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2064,Z6202,Z2064,Z2064⟩,⟨Z2912,Z7014,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z605 76),Z4526,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1403,(R (R Z5476 u87 87) u102 102),Z1403,Z1403⟩,⟨(R u44 Z2192 44),(R Z6438 u116 116),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3140 63),Z7257,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4793 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,(R Z5808 u102 102),Z1606,Z1606⟩,⟨(R Z2395 u102 102),Z6624,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3412,Z7642,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1032,(R Z5200 u86 86),Z1032,Z1032⟩,⟨Z1936,Z6088,Z1936,Z1936⟩,⟨(R u113 Z2731 113),Z6910,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4266 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1265 90),(R Z5367 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2108,Z6248,Z2108,Z2108⟩,⟨Z2977,Z7101,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z657 79),(R Z4604 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u76 Z1437 76),(R Z5675 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u44 Z2254 44),Z6480,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,Z7341,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4855,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5839,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2495,Z6698,Z2495,Z2495⟩,⟨Z3496,Z7691,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7739,(R u1 Z18 1)⟩,⟨(R u90 Z905 90),Z5070,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1815 u100 100),Z5958,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2534 113),Z6755,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3930,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,Z5260,Z1086,Z1086⟩,⟨Z2007,Z6132,Z2007,Z2007⟩,⟨Z2790,Z6974,Z2790,Z2790⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4336 u87 87) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 Z1329 90),(R Z5399 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2147 44),Z6302,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3012,(R Z7185 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z710,Z4688,Z710,Z710⟩,⟨Z1503,Z5736,Z1503,Z1503⟩,⟨Z2350,Z6534,Z2350,Z2350⟩,⟨(R u127 Z3255 127),Z7442,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,Z7775,(R u1 Z36 1)⟩,⟨(R Z969 u87 87),Z5144,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6018 u116 116),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2551 49),(R Z6826 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z273,Z4040,Z273,Z273⟩,⟨(R u24 Z1185 24),Z5308,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u36 Z2037 36),Z6170,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2855 u87 87),(R Z6998 u116 116),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4480 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1369,(R Z5443 u87 87),Z1369,Z1369⟩,⟨Z2179,Z6402,Z2179,Z2179⟩,⟨Z3086,Z7238,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),Z4767,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u90 Z1539 90),(R Z5796 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2366,Z6572,Z2366,Z2366⟩,⟨(R u63 Z3274 63),Z7578,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z989 24),Z5179,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1923,Z6060,Z1923,Z1923⟩,⟨(R u113 Z2636 113),(R Z6860 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4188,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),(R Z5345 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6218,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2930 49),(R Z7019 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4536,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 Z1422 90),(R Z5491 u87 87),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2236 u108 108),Z6446,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),Z7266,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4798 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),(R Z5812 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2399 u102 102),Z6640,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3452,(R Z7649 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3847,Z173,Z173⟩,⟨Z1045,(R Z5204 u86 86),Z1045,Z1045⟩,⟨Z1940,Z6096,Z1940,Z1940⟩,⟨(R u113 Z2744 113),Z6916,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4280 u86 86) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1274,(R Z5371 u86 86),Z1274,Z1274⟩,⟨Z2130,Z6258,Z2130,Z2130⟩,⟨(R Z2990 u26 26),Z7129,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z671,(R Z4617 u102 102),Z671,Z671⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨Z2295,Z6488,Z2295,Z2295⟩,⟨Z3212,Z7346,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z794 79),(R Z4868 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5845,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6706 u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3521,Z7697,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7745 u116 116),(R u65 Z22 65)⟩,⟨Z925,(R Z5084 u86 86),Z925,Z925⟩,⟨(R u36 Z1821 36),Z5966,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2538 113),Z6763,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3986 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1090 24),Z5265,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2024,Z6140,Z2024,Z2024⟩,⟨(R (R Z2803 u86 86) u102 102),Z6982,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4348 u87 87),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1333 90),(R Z5404 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2151 44),Z6312,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3045 127),Z7191,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z714,Z4704,Z714,Z714⟩,⟨Z1510,Z5747,Z1510,Z1510⟩,⟨Z2354,Z6542,Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R Z7450 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7801,(R u1 Z42 1)⟩,⟨Z974,(R Z5159 u102 102),Z974,Z974⟩,⟨(R u36 Z1837 36),Z6028,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2575 113),Z6832,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4132 u87 87),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1189 24),(R (R Z5315 u86 86) u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u36 Z2041 36),Z6182,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u24 Z2875 24),Z7003,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z550 79),Z4498,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R Z5457 u87 87),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6414,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7245 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z744 79),Z4780,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1553,(R Z5800 u102 102),Z1553,Z1553⟩,⟨Z2378,(R Z6590 u116 116),Z2378,Z2378⟩,⟨Z3325,Z7591,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1010,Z5188,Z1010,Z1010⟩,⟨Z1928,Z6066,Z1928,Z1928⟩,⟨(R u36 Z2666 36),Z6894,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z375,Z4210,Z375,Z375⟩,⟨Z1235,(R (R Z5354 u86 86) u102 102),Z1235,Z1235⟩,⟨(R (R Z2082 u100 100) u102 102),Z6226,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),Z7026,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4544,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1429,Z5591,Z1429,Z1429⟩,⟨Z2241,Z6456,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z7290 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4807 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5816 u102 102),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6660,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3462,Z7665,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3861,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5210 u87 87),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z1944,Z6104,Z1944,Z1944⟩,⟨Z2765,Z6935,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),(R (R Z5384 u86 86) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2135,Z6266,Z2135,Z2135⟩,⟨(R u90 Z2995 90),Z7136,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z690,Z4636,Z690,Z690⟩,⟨Z1478,(R Z5717 u102 102),Z1478,Z1478⟩,⟨Z2319,Z6496,Z2319,Z2319⟩,⟨Z3222,(R Z7380 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4877,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1763 u102 102),Z5857,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2515 49),Z6714,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3557,Z7706,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7757,(R u65 Z26 65)⟩,⟨Z939,(R Z5091 u87 87),Z939,Z939⟩,⟨(R u36 Z1825 36),Z5990,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2543 49),Z6782,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z262,Z4006,Z262,Z262⟩,⟨Z1094,(R Z5282 u102 102),Z1094,Z1094⟩,⟨Z2029,Z6154,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6986,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4358 u87 87),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u90 Z1337 90),(R Z5412 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2155,Z6326,Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z7199 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z718,Z4720,Z718,Z718⟩,⟨Z1520,Z5752,Z1520,Z1520⟩,⟨Z2358,Z6554,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7458 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7815 u116 116),(R u65 Z62 65)⟩,⟨Z980,(R Z5163 u102 102),Z980,Z980⟩,⟨Z1879,Z6038,Z1879,Z1879⟩,⟨Z2594,Z6841,Z2594,Z2594⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4156 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1193 24),(R (R Z5320 u86 86) u87 87),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2045,Z6194,Z2045,Z2045⟩,⟨(R (R Z2906 u116 116) u128 128),Z7009,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4518 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,(R Z5462 u87 87),Z1393,Z1393⟩,⟨Z2187,Z6422,Z2187,Z2187⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7249,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4787 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5804 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z6604,Z2386,Z2386⟩,⟨Z3378,Z7604,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5195 u86 86),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1932,Z6076,Z1932,Z1932⟩,⟨(R u49 Z2706 49),Z6906,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z390,Z4246,Z390,Z390⟩,⟨(R Z1259 u26 26),(R Z5361 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2090,Z6234,Z2090,Z2090⟩,⟨(R u113 Z2955 113),Z7040,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4592 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1433 90),Z5645,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6464,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3194,Z7305,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z786 79),Z4838,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5832,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,Z7687,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),(R Z5218 u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1977,Z6112,Z1977,Z1977⟩,⟨Z2773,(R Z6943 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),(R Z4302 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1321 90),(R (R Z5388 u86 86) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2139 44),Z6280,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3003,Z7162,Z3003,Z3003⟩⟩,⟨⟨Z695,Z4656,Z695,Z695⟩,⟨Z1482,(R Z5721 u102 102),Z1482,Z1482⟩,⟨Z2330,Z6512,Z2330,Z2330⟩,⟨(R Z3226 u128 128),Z7425,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4890,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1772 36),Z5868,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2526 113),Z6724,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3589,Z7716,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7733,(R u1 Z6 1)⟩,⟨(R Z888 u26 26),(R Z5057 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1812 u100 100),Z5915,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2531 113),Z6752,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z2002,Z6126,Z2002,Z2002⟩,⟨Z2778,Z6971,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),(R Z4326 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1326 90),(R Z5395 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2144,Z6292,Z2144,Z2144⟩,⟨Z3008,Z7178,Z3008,Z3008⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1499,Z5730,Z1499,Z1499⟩,⟨Z2347,Z6528,Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7435,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7772,(R u65 Z32 65)⟩,⟨(R Z965 u87 87),Z5136,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u36 Z1830 36),Z6008,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2548 49),Z6791,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨Z1142,Z5299,Z1142,Z1142⟩,⟨Z2034,Z6164,Z2034,Z2034⟩,⟨(R u127 Z2840 127),Z6994,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4470,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1343,(R Z5417 u86 86),Z1343,Z1343⟩,⟨Z2170,Z6342,Z2170,Z2170⟩,⟨Z3068,(R Z7235 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z723,(R Z4752 u86 86),Z723,Z723⟩,⟨(R u90 Z1533 90),(R Z5793 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2363,Z6564,Z2363,Z2363⟩,⟨(R u63 Z3271 63),(R Z7486 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5174,Z986,Z986⟩,⟨(R Z1919 u102 102),Z6054,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6853 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1198 24),(R (R Z5325 u86 86) u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2065,Z6204,Z2065,Z2065⟩,⟨(R u49 Z2920 49),Z7015,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z608 76),Z4528,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1412,(R (R Z5477 u87 87) u102 102),Z1412,Z1412⟩,⟨(R u44 Z2193 44),(R Z6440 u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3151 127),Z7258,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4795 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u24 Z1617 24),(R Z5809 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2396 u102 102),Z6626,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3417,Z7643,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R Z5201 u86 86),Z1037,Z1037⟩,⟨Z1937,(R Z6090 u116 116),Z1937,Z1937⟩,⟨(R u113 Z2732 113),Z6913,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4270 u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5368 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2110,Z6250,Z2110,Z2110⟩,⟨Z2986,Z7118,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z658 79),(R Z4608 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1438,(R Z5676 u102 102),Z1438,Z1438⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6482 u116 116),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3201,Z7342,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4856,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1712,Z5840,Z1712,Z1712⟩,⟨(R (R Z2501 u108 108) u128 128),Z6700,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3498,(R Z7694 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7741,(R u65 Z19 65)⟩,⟨(R Z913 u86 86),(R (R Z5073 u86 86) u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1817,Z5960,Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z6757,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1087 24),Z5261,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2009,Z6134,Z2009,Z2009⟩,⟨(R Z2800 u102 102),Z6975,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4338 u87 87),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1330 90),(R Z5400 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2148 44),Z6306,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3024 63),Z7186,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z711,Z4692,Z711,Z711⟩,⟨Z1504,Z5740,Z1504,Z1504⟩,⟨Z2351,Z6536,Z2351,Z2351⟩,⟨(R u127 Z3256 127),Z7443,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R Z7779 u116 116),(R u1 Z38 1)⟩,⟨Z970,Z5145,Z970,Z970⟩,⟨(R u36 Z1834 36),(R Z6020 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2572 113),Z6827,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z275,Z4046,Z275,Z275⟩,⟨(R u24 Z1186 24),Z5310,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2038,Z6172,Z2038,Z2038⟩,⟨Z2859,Z6999,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4482,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,(R Z5447 u87 87),Z1376,Z1376⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,⟨(R u44 Z3087 44),Z7239,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4768 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1542,(R Z5797 u102 102),Z1542,Z1542⟩,⟨Z2368,Z6576,Z2368,Z2368⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z5183,Z998,Z998⟩,⟨Z1925,Z6062,Z1925,Z1925⟩,⟨(R Z2645 u116 116),(R Z6866 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z353,(R Z4190 u86 86),Z353,Z353⟩,⟨(R u24 Z1202 24),(R Z5349 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6220,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),Z7020,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4538,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5496 u87 87),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2237 u108 108),Z6450,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7269 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z758,(R Z4801 u87 87),Z758,Z758⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5813 u102 102),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2400 u102 102),(R Z6642 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3455,Z7650,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3848,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1046,(R Z5205 u86 86),Z1046,Z1046⟩,⟨Z1941,Z6098,Z1941,Z1941⟩,⟨(R u113 Z2745 113),Z6921,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,(R Z4282 u86 86),Z406,Z406⟩,⟨Z1287,(R Z5372 u86 86),Z1287,Z1287⟩,⟨Z2131,Z6260,Z2131,Z2131⟩,⟨(R Z2991 u26 26),Z7131,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z683,(R Z4620 u102 102),Z683,Z683⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨Z2300,Z6490,Z2300,Z2300⟩,⟨Z3213,(R Z7359 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4870 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5846,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),(R Z6708 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3547,Z7698,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7746,(R u65 Z23 65)⟩,⟨Z926,(R Z5085 u86 86),Z926,Z926⟩,⟨(R u36 Z1822 36),Z5968,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2540 113),Z6767,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z244,(R Z3990 u87 87),Z244,Z244⟩,⟨(R u24 Z1091 24),Z5266,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2025,Z6142,Z2025,Z2025⟩,⟨(R (R Z2804 u86 86) u102 102),Z6983,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4350 u87 87),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 Z1334 90),(R Z5405 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2152 44),Z6314,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3049 127),Z7192,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨Z1514,Z5749,Z1514,Z1514⟩,⟨Z2355,Z6544,Z2355,Z2355⟩,⟨(R u127 Z3260 127),Z7451,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,Z7806,(R u1 Z43 1)⟩,⟨(R u24 Z975 24),(R Z5160 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6030,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2576 113),(R Z6836 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4142,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R (R Z5316 u86 86) u87 87),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u36 Z2042 36),Z6186,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u24 Z2878 24),(R Z7006 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,(R Z5458 u87 87),Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z6416,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7246,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4781,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5801 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2380,(R Z6592 u116 116),Z2380,Z2380⟩,⟨Z3327,Z7596,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1017 u88 88),Z5189,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1929,Z6068,Z1929,Z1929⟩,⟨(R u36 Z2667 36),Z6901,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z380,Z4228,Z380,Z380⟩,⟨Z1247,(R Z5356 u86 86),Z1247,Z1247⟩,⟨Z2083,Z6228,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z7032,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4548,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1430 76),Z5601,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u44 Z2243 44),Z6458,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3166 127),(R Z7291 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4809 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6662 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,(R Z7670 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3866,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5211 u87 87),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z1945,Z6106,Z1945,Z1945⟩,⟨Z2767,Z6936,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨Z2997,(R Z7155 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨Z1479,(R Z5718 u102 102),Z1479,Z1479⟩,⟨Z2326,Z6500,Z2326,Z2326⟩,⟨Z3223,Z7412,Z3223,Z3223⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4879,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6716,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3560,(R Z7709 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7758,(R u65 Z28 65)⟩,⟨Z940,(R (R Z5093 u87 87) u102 102),Z940,Z940⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5992,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2544 49),Z6783,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z263,Z4008,Z263,Z263⟩,⟨Z1095,Z5288,Z1095,Z1095⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨(R u63 Z2815 63),(R Z6989 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4360 u87 87),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1338 90),(R Z5413 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2156,Z6328,Z2156,Z2156⟩,⟨(R u127 Z3057 127),Z7200,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z719,Z4721,Z719,Z719⟩,⟨(R Z1522 u26 26),(R Z5789 u102 102),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2359,Z6556,Z2359,Z2359⟩,⟨(R u63 Z3266 63),Z7459,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z7820 u116 116),(R u65 Z63 65)⟩,⟨(R u24 Z981 24),(R Z5164 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1885,Z6040,Z1885,Z1885⟩,⟨(R u49 Z2597 49),(R Z6845 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1194 24),(R (R Z5321 u86 86) u87 87),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u36 Z2047 36),Z6196,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z7010,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4520 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1394,(R Z5463 u87 87),Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z6426,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3124,Z7250,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z749 79),(R Z4788 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2387,Z6608,Z2387,Z2387⟩,⟨Z3380,Z7622,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5196 u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1933,Z6078,Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6907,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z392,(R (R Z4254 u86 86) u87 87),Z392,Z392⟩,⟨(R Z1260 u26 26),(R (R Z5364 u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2095,Z6242,Z2095,Z2095⟩,⟨(R u113 Z2956 113),Z7051,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4593 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5659,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u44 Z2248 44),Z6466,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,Z7332,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z787 79),(R Z4850 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5833,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3875,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),(R Z5219 u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1978,Z6118,Z1978,Z1978⟩,⟨Z2774,Z6944,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),(R Z4303 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1322 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2140 44),(R Z6282 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z3004 90),Z7169,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z696,Z4660,Z696,Z696⟩,⟨Z1494,(R Z5722 u102 102),Z1494,Z1494⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨(R Z3227 u128 128),Z7427,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z864,Z4891,Z864,Z864⟩,⟨(R u36 Z1774 36),Z5869,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2527 113),(R Z6728 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3595,Z7722,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z7734,(R u1 Z7 1)⟩,⟨(R Z889 u26 26),(R Z5058 u87 87),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1813 u100 100),Z5954,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2532 113),Z6753,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1083,Z5255,Z1083,Z1083⟩,⟨Z2004,Z6128,Z2004,Z2004⟩,⟨Z2779,Z6972,Z2779,Z2779⟩⟩,⟨⟨Z459,(R Z4328 u87 87),Z459,Z459⟩,⟨(R u90 Z1327 90),(R Z5397 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2145,Z6298,Z2145,Z2145⟩,⟨(R u90 Z3009 90),Z7180,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z706,Z4680,Z706,Z706⟩,⟨Z1500,Z5732,Z1500,Z1500⟩,⟨Z2348,Z6530,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z7437,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R Z7773 u116 116),(R u65 Z34 65)⟩,⟨(R Z966 u87 87),Z5137,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u36 Z1831 36),Z6014,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2549 49),Z6819,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z271,Z4032,Z271,Z271⟩,⟨(R u24 Z1183 24),Z5301,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u36 Z2035 36),Z6166,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2846 127),Z6995,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨Z1355,(R Z5436 u87 87),Z1355,Z1355⟩,⟨Z2171,Z6346,Z2171,Z2171⟩,⟨Z3071,Z7236,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z726 15),Z4757,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,(R Z5794 u102 102),Z1536,Z1536⟩,⟨Z2364,Z6566,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7487 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z987 24),Z5176,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1920 u102 102),Z6056,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),Z6854,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4180,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1199 24),(R (R Z5326 u86 86) u87 87),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2066,Z6210,Z2066,Z2066⟩,⟨(R u49 Z2921 49),Z7016,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z612 76),Z4532,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5478 u87 87) u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2229,Z6442,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7262 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4796 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1629,(R Z5810 u102 102),Z1629,Z1629⟩,⟨Z2397,Z6628,Z2397,Z2397⟩,⟨Z3418,Z7644,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1038,(R Z5202 u86 86),Z1038,Z1038⟩,⟨Z1938,(R Z6092 u116 116),Z1938,Z1938⟩,⟨(R u113 Z2733 113),(R Z6914 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4272 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),(R Z5369 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2112,Z6254,Z2112,Z2112⟩,⟨(R Z2988 u26 26),Z7122,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4612 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u76 Z1439 76),(R Z5678 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6484 u116 116),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3208,Z7343,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z792 79),Z4857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1723 36),Z5841,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6702 u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3500,Z7695,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7742,(R u65 Z20 65)⟩,⟨Z917,(R Z5077 u86 86),Z917,Z917⟩,⟨(R u36 Z1819 36),Z5962,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2536 113),(R Z6761 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),Z5262,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2010,Z6136,Z2010,Z2010⟩,⟨(R Z2801 u86 86),(R Z6979 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4343 u87 87),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1331 90),(R Z5401 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2149 44),Z6308,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3025 63),Z7187,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z712,Z4696,Z712,Z712⟩,⟨Z1508,Z5741,Z1508,Z1508⟩,⟨Z2352,Z6538,Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z7444,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3730,Z7792,(R u1 Z40 1)⟩,⟨(R u24 Z971 24),Z5146,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6024,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2573 113),Z6829,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z284,(R Z4126 u86 86),Z284,Z284⟩,⟨(R u24 Z1187 24),Z5311,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2039,Z6174,Z2039,Z2039⟩,⟨Z2871,Z7000,Z2871,Z2871⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4488,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,(R (R Z5455 u87 87) u102 102),Z1382,Z1382⟩,⟨Z2181,Z6410,Z2181,Z2181⟩,⟨(R u44 Z3091 44),Z7240,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4769 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u90 Z1545 90),(R Z5798 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2375,Z6580,Z2375,Z2375⟩,⟨Z3320,(R Z7585 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z999,Z5185,Z999,Z999⟩,⟨Z1926,Z6064,Z1926,Z1926⟩,⟨(R u36 Z2664 36),(R Z6881 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4192 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1204 24),(R Z5350 u86 86),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6222 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),Z7021,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4540,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1425,(R Z5503 u87 87),Z1425,Z1425⟩,⟨(R Z2238 u108 108),Z6452,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7275 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4802 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1655 u128 128),(R Z5814 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6644 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3456,Z7653,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3849,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1048,(R Z5206 u86 86),Z1048,Z1048⟩,⟨Z1942,Z6100,Z1942,Z1942⟩,⟨Z2753,(R Z6929 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z414 1),(R Z4286 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1315 90),(R (R Z5382 u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2133,Z6262,Z2133,Z2133⟩,⟨Z2992,Z7133,Z2992,Z2992⟩⟩,⟨⟨Z688,Z4624,Z688,Z688⟩,⟨Z1470,Z5705,Z1470,Z1470⟩,⟨Z2317,Z6492,Z2317,Z2317⟩,⟨Z3220,(R Z7367 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4872 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5848,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),Z6710,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3553,(R Z7702 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7751 u116 116),(R u65 Z24 65)⟩,⟨Z934,(R Z5086 u86 86),Z934,Z934⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5970,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2541,Z6768,Z2541,Z2541⟩⟩,⟨⟨Z247,(R Z3992 u87 87),Z247,Z247⟩,⟨(R u24 Z1092 24),Z5267,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2027,Z6144,Z2027,Z2027⟩,⟨(R (R Z2805 u86 86) u102 102),Z6984,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4354 u87 87),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1335 90),(R Z5406 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2153,Z6316,Z2153,Z2153⟩,⟨(R u127 Z3050 127),Z7193,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z716,Z4712,Z716,Z716⟩,⟨Z1515,Z5750,Z1515,Z1515⟩,⟨Z2356,Z6546,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z7452,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7807,(R u1 Z44 1)⟩,⟨(R u24 Z976 24),(R Z5161 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1873,Z6032,Z1873,Z1873⟩,⟨(R u113 Z2577 113),Z6837,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4146,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R (R (R Z5318 u86 86) u87 87) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u36 Z2043 36),Z6190,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2880,Z7007,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z555 79),Z4502,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,(R Z5460 u87 87),Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6418,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7247,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4783,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,Z6596,Z2381,Z2381⟩,⟨Z3372,Z7597,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5190,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1930,Z6070,Z1930,Z1930⟩,⟨Z2669,Z6902,Z2669,Z2669⟩⟩,⟨⟨Z383,Z4238,Z383,Z383⟩,⟨Z1248,(R Z5358 u86 86),Z1248,Z1248⟩,⟨Z2084,Z6230,Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z7034 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1431 90),Z5607,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6460,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3175,Z7292,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z768 15),(R Z4810 u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5824,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3467,(R Z7685 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1074 u86 86),(R (R Z5213 u87 87) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1946,Z6108,Z1946,Z1946⟩,⟨Z2768,Z6937,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),(R Z4298 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1319 90),(R (R Z5386 u86 86) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2137 44),Z6272,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z2998 90),Z7156,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z693,Z4648,Z693,Z693⟩,⟨Z1480,(R Z5719 u102 102),Z1480,Z1480⟩,⟨Z2327,Z6504,Z2327,Z2327⟩,⟨(R Z3224 u128 128),Z7423,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4881,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1770 36),Z5865,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,Z7710,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,Z7764,(R u65 Z29 65)⟩,⟨Z951,(R Z5129 u102 102),Z951,Z951⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5994,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2545 49),Z6784,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z265,(R Z4016 u102 102),Z265,Z265⟩,⟨(R u24 Z1130 24),Z5289,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u36 Z2031 36),(R Z6158 u116 116),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2826 63),Z6990,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4364 u87 87),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 Z1339 90),(R Z5414 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2167,Z6336,Z2167,Z2167⟩,⟨(R u127 Z3061 127),Z7217,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,Z4724,Z720,Z720⟩,⟨(R Z1525 u26 26),(R Z5790 u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2360,(R Z6558 u116 116),Z2360,Z2360⟩,⟨(R u63 Z3267 63),Z7460,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R Z7840 u116 116),(R u65 Z64 65)⟩,⟨(R u24 Z982 24),Z5170,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1894,Z6042,Z1894,Z1894⟩,⟨(R u49 Z2598 49),Z6846,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4164,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1195 24),(R (R Z5322 u86 86) u87 87),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u36 Z2048 36),Z6198,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z7012,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z599 76),Z4522,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1399,(R (R Z5473 u87 87) u102 102),Z1399,Z1399⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7254 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4790 u86 86) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2390,Z6616,Z2390,Z2390⟩,⟨Z3392,(R Z7640 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,(R Z5197 u86 86),Z1025,Z1025⟩,⟨Z1934,Z6080,Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z6908,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z394,(R (R Z4256 u86 86) u87 87),Z394,Z394⟩,⟨(R u90 Z1262 90),(R Z5365 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2096,Z6244,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z7097,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4596 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1435 90),Z5660,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6470,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3196,Z7334,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z788 79),Z4852,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5835,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,(R Z6692 u116 116),Z2454,Z2454⟩,⟨Z3493,Z7689,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3877,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1079 24),(R Z5220 u87 87),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1998,Z6120,Z1998,Z1998⟩,⟨Z2775,Z6961,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),(R Z4306 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1323 90),(R Z5390 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2141,(R Z6284 u116 116),Z2141,Z2141⟩,⟨Z3005,(R Z7170 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z697,Z4664,Z697,Z697⟩,⟨Z1495,(R Z5723 u102 102),Z1495,Z1495⟩,⟨Z2343,(R Z6522 u116 116),Z2343,Z2343⟩,⟨(R Z3229 u128 128),(R Z7431 u116 116),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R Z885 u26 26),Z4898,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1782,Z5870,Z1782,Z1782⟩,⟨(R u113 Z2528 113),Z6729,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3602,(R Z7730 u116 116),Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25728 ok25728)
