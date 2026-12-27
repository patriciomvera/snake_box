import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s27681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971122617221136) (lf 8117459212916736180292) (lf 57349)) (node (lf 12684992683) (lf 819749701456150572) (lf 12684992683) (lf 12684992683)) (node (lf 103367511432038939215151174) (lf 122607492530226) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 9003074038853966594068) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1384585) (lf 963877534318641198) (lf 1384585) (lf 1384585)) (node (lf 828762948696850582) (lf 1008900880974118956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826911) (lf 111057050402890) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 972888576092618788) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 1080981569252753494) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 1008926169741606996) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 846751500763168776) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 846770195413827626) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 927820693713305616) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 1004423673115541524) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 7231871355800711905300) (lf 7584194641) (lf 7584194641)) (node (lf 3309923) (lf 882806687403638840) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597579) (lf 107212853379100) (lf 9002983993249698086980) (lf 1597579)) (node (lf 3154485265) (lf 1008901985317683246) (lf 3154485265) (lf 3154485265)) (node (lf 66526963769429) (lf 1004423675531460664) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250203) (lf 972870983906312228) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187973) (lf 1080963977066709046) (lf 1187973) (lf 1187973)) (node (lf 16711622825) (lf 8265069182209072152622) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564942040) (lf 118753631862864) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105593) (lf 118754235842596) (lf 2105593) (lf 2105593))) (node (node (lf 14563844233) (lf 1135030262339436640) (lf 14563844233) (lf 14563844233)) (node (lf 12027736546106338197510) (lf 9298167937122211463254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 9002812823478508863496) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 828760193340211250) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912193109418018) (lf 9298167898639304491024) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1513271052884099088) (lf 111057050353700) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 8707664924895688933396) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 990893079265935416) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 107214867333178) (lf 9002956974950468698186) (lf 1105927)) (node (lf 1089973376418857106) (lf 963883581229940814) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104575551798932480008470554) (lf 1062972120223285308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792886373586534460) (lf 1098976173398310948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745222791) (lf 1116999922454822970) (lf 11745222791) (lf 11745222791)) (node (lf 4094124077) (lf 8265069188806141919290) (lf 4094124077) (lf 4094124077)) (node (lf 1876163) (lf 1062972121699680338) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 828753597881057318) (lf 3227925) (lf 3227925))) (node (node (lf 14698127515) (lf 783718703803252752) (lf 14698127515) (lf 14698127515)) (node (lf 118760544960648) (lf 1004400582565707784) (lf 118760544960648) (lf 118760544960648)) (node (lf 13429788193594314358828) (lf 8117414143935113560072) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195219) (lf 882803390479368242) (lf 3195219) (lf 3195219))) (node (node (lf 12349415590) (lf 774704903452196892) (lf 12349415590) (lf 12349415590)) (node (lf 981902380672499858) (lf 1004403883113906214) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355885498596) (lf 7969840197942238478356) (lf 136355885498596) (lf 136355885498596)) (node (lf 3408255) (lf 7748515319844572790844) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1188959098322862084) (lf 963877534184423468) (lf 9003002015344788996178) (lf 1188959098322862084)) (node (lf 7852204069) (lf 1135026964140097626) (lf 7852204069) (lf 7852204069)) (node (lf 68725987057749) (lf 1062957271447494724) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 990895278289027108) (lf 1056887) (lf 1056887))) (node (node (lf 12013707411) (lf 1135020366734786638) (lf 12013707411) (lf 12013707411)) (node (lf 16980091037) (lf 8265105228598277226574) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 134148204068959) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 91266445082662) (lf 3162407) (lf 3162407))) (node (node (lf 12684861589) (lf 9297933711458680799248) (lf 12684861589) (lf 12684861589)) (node (lf 129207314800843) (lf 122605478903828) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1098953083654569992) (lf 16175194343) (lf 16175194343)) (node (lf 3539291) (lf 9002983983354093436978) (lf 3539291) (lf 3539291))) (node (node (lf 129205167022219) (lf 8265069172313467502620) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133264076821) (lf 1004410480452206634) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 9002920916466635718676) (lf 2039929) (lf 2039929)) (node (lf 878297594512916496) (lf 103361072988220) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 90119) (lf 1135014318145765392) (lf 9002920942854914785348) (lf 90119)) (node (lf 129754989961386) (lf 963864889532268588) (lf 129754989961386) (lf 129754989961386)) (node (lf 135804250415303) (lf 97863514972210) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410180837560) (lf 882796790993436708) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1171595) (lf 1116999921649516590) (lf 1171595) (lf 1171595)) (node (lf 1107986125593821334) (lf 8265105209906579554348) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 972888576562495562) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 115454224498724) (lf 8658067577) (lf 8658067577))) (node (node (lf 1761431) (lf 1135024766928781398) (lf 1761431) (lf 1761431)) (node (lf 1728707) (lf 1080987063388209236) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1062924286098178056) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 882798992432857130) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 963849490866536464) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 1062972117538930708) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 8707628896098669903892) (lf 140753663541484) (lf 140753663541484)) (node (lf 3228009) (lf 882806689014251576) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409359877) (lf 981891931620196380) (lf 1098986069003403332) (lf 1409359877)) (node (lf 167133283991596) (lf 837769597523804214) (lf 167133283991596) (lf 167133283991596)) (node (lf 15101272279) (lf 1099000916973879352) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 1098971775351734308) (lf 2072701) (lf 2072701))) (node (node (lf 1417349) (lf 1135014320695902262) (lf 1417349) (lf 1417349)) (node (lf 94905178124558541550665754) (lf 1135002771931168814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 6980100176) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1062970465587003428) (lf 3162371) (lf 3162371))) (node (node (lf 118757323341960) (lf 1135039058432458864) (lf 118757323341960) (lf 118757323341960)) (node (lf 13893165191) (lf 9150593986731289870426) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 828737103596027912) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 9002839868166017318962) (lf 3244363) (lf 3244363))) (node (node (lf 96218610196615) (lf 774711505353801756) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 122609640030244) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 7305739396888977145876) (lf 2007157) (lf 2007157)) (node (lf 3506553) (lf 7969939296925250109496) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4764803079) (lf 123158389915744) (lf 1098993765584617552) (lf 4764803079)) (node (lf 3825623061) (lf 117659019165780) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675210) (lf 909834883244310596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 101160438923300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 113260637093966) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 8855401027962940342330) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 118754235899992) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 846767994779959334) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 92368641097744) (lf 14698111115) (lf 14698111115)) (node (lf 50033081278475) (lf 1004413776705437704) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 882780299124572168) (lf 16980517101) (lf 16980517101)) (node (lf 3359063) (lf 8117459203021131530290) (lf 3359063) (lf 3359063))) (node (node (lf 1400875) (lf 8855211860285916020764) (lf 1400875) (lf 1400875)) (node (lf 51133264076883) (lf 1004413778718703654) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 9002857866071852417044) (lf 8121147479) (lf 8121147479)) (node (lf 107212852977692) (lf 891816085681651772) (lf 107212852977692) (lf 107212852977692)))) (node (node (node (lf 145136608681988) (lf 1080958479508570156) (lf 1062968266563846232) (lf 145136608681988)) (node (lf 7852236821) (lf 1117024660258488432) (lf 7852236821) (lf 7852236821)) (node (lf 12839492374438441861204) (lf 909835982755938374) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007711) (lf 909834881834975268) (lf 1007711) (lf 1007711))) (node (node (lf 12013756563) (lf 119857706909780) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 8265123242996786741326) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 666607514057605128) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8707836071577133973542) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873428) (lf 6863008529720864587792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663173) (lf 1004403881905946644) (lf 1663173) (lf 1663173)) (node (lf 16040943791) (lf 828743699055018004) (lf 16040943791) (lf 16040943791)) (node (lf 3277149) (lf 1098976173398753330) (lf 3277149) (lf 3277149))) (node (node (lf 8633913990596238000266) (lf 1080949679992766492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 1004421475568648234) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 7969939277134040809492) (lf 66528305946681) (lf 66528305946681)) (node (lf 878304191582781456) (lf 8707809062073997606972) (lf 878304191582781456) (lf 878304191582781456))))) (node (node (node (node (lf 1204357) (lf 878296495806578716) (lf 1062957271447371844) (lf 1204357)) (node (lf 131403384971431) (lf 1116987276863143980) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 1099000916571226162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332443) (lf 990883183660941348) (lf 8255332443) (lf 8255332443))) (node (node (lf 11476787339) (lf 878304194132918326) (lf 11476787339) (lf 11476787339)) (node (lf 1515703) (lf 9298167914032467279916) (lf 1515703) (lf 1515703)) (node (lf 1827023) (lf 111057654505546) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 129749620490276) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259480481796) (lf 1135039055815114836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 6936741458422261956616) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227973) (lf 8117513241818613563434) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 1116971880478834704) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 122606955348004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181843692) (lf 7231925398996240449556) (lf 17181843692) (lf 17181843692)) (node (lf 3178861) (lf 7969885253729721565240) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 1116999920441557020) (lf 8117513257211776352326) (lf 4630683653)) (node (lf 3959873587) (lf 1008906383364194358) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 1004413780195098684) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 891810587452260388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154255887) (lf 107214866645050) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393259) (lf 9298276001523035996206) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 134148203995216) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 1099008059235991588) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 6346382602065745772560) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 9298276037806919712880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 828737105206640648) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490127) (lf 7969840214434912895026) (lf 3490127) (lf 3490127))) (node (node (lf 100617059360903) (lf 92369446404124) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 6980100132) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131093) (lf 7969822183543728963604) (lf 8121131093) (lf 8121131093)) (node (lf 3375485) (lf 8117540271112959230008) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208302727) (lf 138549740724348) (lf 120953259130960) (lf 11208302727)) (node (lf 7852236851) (lf 136350717116500) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956382669815962) (lf 945863680263340100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 1062950674377408548) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9731956873) (lf 981897979403911246) (lf 9731956873) (lf 9731956873)) (node (lf 68723570745373) (lf 9298239979323086733370) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 1099000919121363032) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 846767996390572070) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569877) (lf 1080956279210246160) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328513094792527882) (lf 1004421473286946824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 972852292208951304) (lf 15906676909) (lf 15906676909)) (node (lf 3539287) (lf 909824988243640370) (lf 3539287) (lf 3539287))) (node (node (lf 58827026554891) (lf 7895990175650529263644) (lf 58827026554891) (lf 58827026554891)) (node (lf 51132995625029) (lf 1004423674323501094) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 7748515297854340235284) (lf 16712130775) (lf 16712130775)) (node (lf 119857706909763) (lf 7748542341442337062972) (lf 119857706909763) (lf 119857706909763)))) (node (node (node (lf 11342520455) (lf 1135014320024813612) (lf 1098999263142936668) (lf 11342520455)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 1004418178912763974) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 990899676335603748) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 131952334995540) (lf 1220629) (lf 1220629)) (node (lf 17181409464) (lf 8855446074954330406990) (lf 17181409464) (lf 17181409464)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3326257) (lf 8707664936990316838954) (lf 3326257) (lf 3326257))) (node (node (lf 221207) (lf 8855256889685120040976) (lf 221207) (lf 221207)) (node (lf 15906611397) (lf 1004410478975811604) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 909808493555646484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440993) (lf 7453331383668640809016) (lf 3440993) (lf 3440993))) (node (node (lf 4094009387) (lf 8265123215508996046876) (lf 4094009387) (lf 4094009387)) (node (lf 102762974726248130400632900) (lf 1004403883919212594) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950812216) (lf 8117540251321749930004) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 107212048072720) (lf 9002983988851651575868) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 945863680867319876) (lf 1204359)) (node (lf 130853629149350) (lf 927837192024866862) (lf 130853629149350) (lf 130853629149350)) (node (lf 1777753) (lf 1004413779926663224) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 882798990016725028) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624500363) (lf 107214598209590) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 8264979110216524578862) (lf 16711622839) (lf 16711622839)) (node (lf 106389051217826615441096736) (lf 1098989367538212938) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050849) (lf 115455700910116) (lf 17249050849) (lf 17249050849))) (node (node (lf 14563860629) (lf 1080987066810892384) (lf 14563860629) (lf 14563860629)) (node (lf 1613957) (lf 9150566962934502342742) (lf 1613957) (lf 1613957)) (node (lf 7315742795) (lf 801715505831755784) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 9003001993354556440618) (lf 3162439) (lf 3162439))) (node (node (lf 1400995) (lf 8855401004873196158992) (lf 1400995) (lf 1400995)) (node (lf 62127843434513) (lf 122608163455012) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 7748434233061047418900) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 909828286778523704) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 107213927809068) (lf 9003074066341757288518) (lf 13221568645)) (node (lf 133603213598867) (lf 1008908582387449914) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 1004421476776607804) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 972875381952888868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745239183) (lf 981891933633462330) (lf 11745239183) (lf 11745239183)) (node (lf 1126003273486450842) (lf 8855401025763917086774) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106994141370981130044981282) (lf 1004423677276291154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7305712385186817523750) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 702640712344371216) (lf 6107389979) (lf 6107389979)) (node (lf 14564237449) (lf 1004384089891045384) (lf 14564237449) (lf 14564237449)) (node (lf 110016824881924623630630956) (lf 7453331357280361742344) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260753) (lf 9002857882564526833714) (lf 3260753) (lf 3260753))) (node (node (lf 8486285992611741450374) (lf 1134999475544096796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361377491) (lf 134148203995172) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 7231970434992514236436) (lf 139104933028069) (lf 139104933028069)) (node (lf 3506557) (lf 1062950674377801784) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208417415) (lf 878301994438541356) (lf 134148204068944) (lf 11208417415)) (node (lf 4094107685) (lf 1117010366607327318) (lf 4094107685) (lf 4094107685)) (node (lf 53332555816989) (lf 990899676537126980) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 909830483788398628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5570207763) (lf 1080977167783411747) (lf 5570207763) (lf 5570207763)) (node (lf 103916399599773) (lf 1080977167783460942) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315726437) (lf 1062972122370768988) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 882796793409601574) (lf 3227941) (lf 3227941))) (node (node (lf 10478164998020038606868) (lf 7600833256674315042832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15772278987) (lf 1062924286098661384) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 7969939270536971042824) (lf 7584211023) (lf 7584211023)) (node (lf 3277145) (lf 97863514849330) (lf 3277145) (lf 3277145))) (node (node (lf 96218878664843) (lf 9297942725255005323292) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 1099000915765919782) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8707745989688981749780) (lf 16577781975) (lf 16577781975)) (node (lf 92369916657680) (lf 8707773033276978577468) (lf 92369916657680) (lf 92369916657680)))) (node (node (node (lf 11342520453) (lf 878304193596047406) (lf 11342520453) (lf 11342520453)) (node (lf 93696104730989123407855638) (lf 8043708252224643252268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 122608834904134) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 108857020432420) (lf 2056439) (lf 2056439))) (node (node (lf 10537312389) (lf 138551552344148) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 981902372551442516) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 9002677715489687502856) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 7231970447087142141994) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614215221262) (lf 8264979093723850162192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129757137682628) (lf 81370236452884) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211049) (lf 990873288056274964) (lf 7584211049) (lf 7584211049)) (node (lf 3539297) (lf 8117414170323392626744) (lf 3539297) (lf 3539297))) (node (node (lf 4094009381) (lf 9298167905236374257692) (lf 4094009381) (lf 4094009381)) (node (lf 48934106587207) (lf 1004410480989077554) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 990873288862040084) (lf 136905775554777) (lf 136905775554777)) (node (lf 981891930814890000) (lf 1062952873401057340) (lf 981891930814890000) (lf 981891930814890000)))))) (node (node (node (node (node (lf 90117) (lf 1116982327450206224) (lf 9002902928456405270596) (lf 90117)) (node (lf 130304812884139) (lf 837764099965665324) (lf 130304812884139) (lf 130304812884139)) (node (lf 103367511432038939215151126) (lf 1004418177570586674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 765703198936973348) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1138699) (lf 981891932828155950) (lf 1138699) (lf 1138699)) (node (lf 1107986675685277862) (lf 1080958476085788716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 794719) (lf 122609103142986) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 111057654333476) (lf 1958111) (lf 1958111))) (node (node (lf 1237139) (lf 1080981571400237142) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 1080983764853276756) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 882780298319003656) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 8707709972986590625834) (lf 3440955) (lf 3440955))) (node (node (lf 1826967) (lf 7896134284241535614992) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 81370840555540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 7748380189865518874644) (lf 7584161873) (lf 7584161873)) (node (lf 3342691) (lf 7748515317645549535288) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335443) (lf 963859940924637212) (lf 8707854102468317904964) (lf 1335443)) (node (lf 7583686701) (lf 1080959579355742254) (lf 7583686701) (lf 7583686701)) (node (lf 12691900407449987498068) (lf 101162049855544) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846250171) (lf 990885382684229668) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286289) (lf 1080971125167358006) (lf 1286289) (lf 1286289)) (node (lf 1531963) (lf 1008901980485746734) (lf 1531963) (lf 1531963)) (node (lf 123709958095064) (lf 122610042732624) (lf 123709958095064) (lf 123709958095064)) (node (lf 17248952545) (lf 1062968266563715108) (lf 17248952545) (lf 17248952545))) (node (node (lf 14564139157) (lf 1135030264486920288) (lf 14564139157) (lf 14564139157)) (node (lf 12027736550504384708614) (lf 9150666042126304673878) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 6936804508817045258248) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 7748461271151486107698) (lf 3342663) (lf 3342663))) (node (node (lf 10847144907794593103878) (lf 9150666003643397701648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513271053890756624) (lf 122609103093796) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880243) (lf 9002812830075578630164) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 101162049732664) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1006706695) (lf 117660831776854) (lf 8117540281008563880010) (lf 1006706695)) (node (lf 8929061901273685835922) (lf 1008919577503727694) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1099000917242314812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 846777889042399268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 4094124061) (lf 1008908577555513402) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 1099000918718709842) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8707691956389057855526) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 819747500822282256) (lf 12550627475) (lf 12550627475)) (node (lf 14497136776) (lf 1004406080123928584) (lf 14497136776) (lf 14497136776)) (node (lf 16980484331) (lf 846751503716155400) (lf 16980484331) (lf 16980484331)) (node (lf 3227987) (lf 8707746006181656166450) (lf 3227987) (lf 3227987))) (node (node (lf 11342758024) (lf 7895981168451274506268) (lf 11342758024) (lf 11342758024)) (node (lf 1089988771729391762) (lf 1004406082137194534) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138554908754148) (lf 8117414150532183326740) (lf 138554908754148) (lf 138554908754148)) (node (lf 3441023) (lf 882808888037507132) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1188959098322862084) (lf 981891932693938220) (lf 9003074072938827055186) (lf 1188959098322862084)) (node (lf 7852204053) (lf 1080987067146436704) (lf 7852204053) (lf 7852204053)) (node (lf 53332555767837) (lf 1062972120760156228) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 103361072824356) (lf 1056863) (lf 1056863))) (node (node (lf 14161191059) (lf 1135020368882270286) (lf 14161191059) (lf 14161191059)) (node (lf 139100905906333) (lf 8855401038958056620110) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 134155384815720) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 1062940778772955174) (lf 3227943) (lf 3227943))) (node (node (lf 14832345237) (lf 6862972500923845558288) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478159274122) (lf 1004393986301149204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 747678904554389524) (lf 16175194319) (lf 16175194319)) (node (lf 3178845) (lf 990889781536456754) (lf 3178845) (lf 3178845))) (node (node (lf 6862972516324592599178) (lf 963856087936303132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610181) (lf 1004411579963850794) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440164409) (lf 81370840432660) (lf 66528440164409) (lf 66528440164409)) (node (lf 819744752043212816) (lf 1062952873400860732) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369916755996) (lf 945863679390908484) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 981879288041783340) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 122607492726834) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 91264834125860) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 8265123224305089069100) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 1004421477716131914) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 118753162035236) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 1117015860944044116) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1098953083654012936) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 8707746001783609655338) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 981863889644453904) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 1099000914557960212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175186156) (lf 9002776801278559600660) (lf 16175186156) (lf 16175186156)) (node (lf 3260777) (lf 8707746009480191049784) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2483101701) (lf 1008913529384468508) (lf 9003074065242245660740) (lf 2483101701)) (node (lf 1369155862459154448) (lf 100066833104950) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 15101272279) (lf 1004410481660166204) (lf 15101272279) (lf 15101272279)) (node (lf 68727732084845) (lf 828760191729549348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1417373) (lf 927843788759089210) (lf 1417373) (lf 1417373)) (node (lf 94905178124558541550600218) (lf 9150593962542034059310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 14966128720) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1098999263142838308) (lf 3187075) (lf 3187075))) (node (node (lf 118759605059732) (lf 1135039060579942512) (lf 118759605059732) (lf 118759605059732)) (node (lf 15503909063) (lf 9298167939321234718810) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 7748461248061741924360) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 7231970451485188653106) (lf 3342667) (lf 3342667))) (node (node (lf 127005338443943) (lf 783718704608559132) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026216531) (lf 122610042732580) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415253) (lf 7453313349478921994260) (lf 68727329415253) (lf 68727329415253)) (node (lf 3539321) (lf 8117513249515194957880) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4765048839) (lf 131952670957680) (lf 118754235842640) (lf 4765048839)) (node (lf 7852204083) (lf 119858042454100) (lf 7852204083) (lf 7852204083)) (node (lf 8191345281055680184474) (lf 1004413780731969604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719037) (lf 945857082320945188) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 44531361898505) (lf 113262784577614) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 122610042863704) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 7748479278952925855782) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 963862688898400272) (lf 14698373275) (lf 14698373275)) (node (lf 58829979607051) (lf 74773166686216) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091565) (lf 7748515291257270468616) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408215) (lf 8707755013380910923826) (lf 3408215) (lf 3408215))) (node (node (lf 32438747504683) (lf 9150359765465805717532) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972369477) (lf 122606687223846) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447)) (node (lf 107214866432035) (lf 7969885255928744820796) (lf 107214866432035) (lf 107214866432035)))) (node (node (node (lf 9731907719) (lf 1080971124496269356) (lf 1098997064119681112) (lf 9731907719)) (node (lf 7852040213) (lf 1135039058768003184) (lf 7852040213) (lf 7852040213)) (node (lf 12839366271999406669852) (lf 1004413780866187334) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007679) (lf 107757508788260) (lf 1007679) (lf 1007679))) (node (node (lf 14161240211) (lf 119859854393428) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 8855419053356566134862) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 6272559592575707807752) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 9002983976757023670310) (lf 3326251) (lf 3326251))) (node (node (lf 270363) (lf 819734302656217104) (lf 270363) (lf 270363)) (node (lf 15906611403) (lf 846758100181942292) (lf 15906611403) (lf 15906611403)) (node (lf 16040911055) (lf 846758097832935444) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 9003074055346641010738) (lf 3318163) (lf 3318163))) (node (node (lf 8633913991695749628042) (lf 1134992876326518812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 1004423674591936554) (lf 51132995510293) (lf 51132995510293)) (node (lf 66527500640313) (lf 8117513229723985657876) (lf 66527500640313) (lf 66527500640313)) (node (lf 927831143100301328) (lf 9002956967253887303740) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1098986069003206724) (lf 1335429)) (node (lf 131403384971407) (lf 1135001675372658732) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 1004406083345154104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 1062940778772611108) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624270987) (lf 927841589735833654) (lf 13624270987) (lf 13624270987)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 122609103339594) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 134148203872292) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 1135043453861691476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 8707628889501600137224) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3260741) (lf 8117540263416377835562) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 1134986279256752144) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 122607492284452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771)) (node (lf 3195245) (lf 891813888269008952) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630814725) (lf 1134996726765027356) (lf 9002956972751445442630) (lf 4630814725)) (node (lf 102816619585683) (lf 1080963977402253366) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950553) (lf 103360469008444) (lf 16711950553) (lf 16711950553)) (node (lf 68727329235005) (lf 909824986230177828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5301739535) (lf 963872585778118714) (lf 5301739535) (lf 5301739535)) (node (lf 102816351084699) (lf 8855274924974350483510) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 134155384815696) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 6936741474914936373286) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 6420169578360718196752) (lf 3959660571) (lf 3959660571)) (node (lf 14564253893) (lf 122606687084582) (lf 14564253893) (lf 14564253893)) (node (lf 62129722662957) (lf 8707691939896383438856) (lf 62129722662957) (lf 62129722662957)) (node (lf 3178833) (lf 8117414167024857743410) (lf 3178833) (lf 3178833))) (node (node (lf 127005338427527) (lf 1008898685977493532) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438002440724053245970) (lf 14966128676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566549) (lf 828743702276407316) (lf 8389566549) (lf 8389566549)) (node (lf 3391869) (lf 972878681561825336) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355786375) (lf 138551552704636) (lf 1062970465587003472) (lf 13355786375)) (node (lf 3422855189) (lf 138549740404820) (lf 3422855189) (lf 3422855189)) (node (lf 1810525) (lf 1004418178778546244) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 1098979471933243428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731948680) (lf 981897981551394894) (lf 9731948680) (lf 9731948680)) (node (lf 12685107373) (lf 963883575726997582) (lf 12685107373) (lf 12685107373)) (node (lf 1990819) (lf 120953259155548) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 8707709970787567370278) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875818004) (lf 1116985076229275664) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12175328519691862294538) (lf 1004423672310235144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 74773770665992) (lf 16980484269) (lf 16980484269)) (node (lf 3178841) (lf 9002920932959310135346) (lf 3178841) (lf 3178841))) (node (node (lf 90068884478223274941366282) (lf 8264925057125391384604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 91266445205542) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 7969876226739257507860) (lf 16712130743) (lf 16712130743)) (node (lf 123158389325859) (lf 7969903270327254335548) (lf 123158389325859) (lf 123158389325859)))) (node (node (node (lf 9731907717) (lf 819750800632234030) (lf 9003074078436385194076) (lf 9731907717)) (node (lf 31339772796967) (lf 9150368781461153497132) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1004421477447696454) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 107759119400996) (lf 2105591) (lf 2105591))) (node (node (lf 5704491029) (lf 131954482479188) (lf 5704491029) (lf 5704491029)) (node (lf 17181409464) (lf 9150593980134220103758) (lf 17181409464) (lf 17181409464)) (node (lf 134156258156740) (lf 7231790284410349322248) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375413) (lf 6936804527508742930474) (lf 3375413) (lf 3375413))) (node (node (lf 221199) (lf 9297978747454954586128) (lf 221199) (lf 221199)) (node (lf 1810629) (lf 1004411578487455764) (lf 1810629) (lf 1810629)) (node (lf 1974385) (lf 81369229459476) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 846777890384609336) (lf 3473761) (lf 3473761))) (node (node (lf 7315234859) (lf 8855419025868775440412) (lf 7315234859) (lf 7315234859)) (node (lf 102762089264516544363790356) (lf 846774592856358962) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643491687329514818043960) (lf 972858890352525332) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 963859940119330832) (lf 990895279094595644) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 1597575) (lf 878304192388087836) (lf 8707809066472044118084) (lf 1597575)) (node (lf 130853629149326) (lf 95668786593838) (lf 130853629149326) (lf 130853629149326)) (node (lf 53332287348821) (lf 101161445752888) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 909820588183601188) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187979) (lf 963877534855512118) (lf 1187979) (lf 1187979)) (node (lf 1515689) (lf 8855274920576303972398) (lf 1515689) (lf 1515689)) (node (lf 106390194929471084095537184) (lf 1099000918181838922) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105597) (lf 1062964968028782628) (lf 2105597) (lf 2105597))) (node (node (lf 12416376969) (lf 1080987068958376032) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 9298140915524447191126) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 8117369107938839773192) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 1062942977796407338) (lf 3211591) (lf 3211591))) (node (node (lf 1466531) (lf 9298140877041540218896) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 107758515421220) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 7969795161945964691476) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 8707773031077955321912) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1220741) (lf 95668787241006) (lf 1098989367538090058) (lf 1220741)) (node (lf 837769598262853778) (lf 1080966176425508922) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978123) (lf 1004423675799896124) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 990889780730806308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892722831) (lf 1008913531397734458) (lf 13892722831) (lf 13892722831)) (node (lf 1126003273486385306) (lf 8855446061760190873654) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892581) (lf 115455701016658) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 801731998506172454) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 9150287701274697891856) (lf 10537361555) (lf 10537361555)) (node (lf 14497136836) (lf 122604673597448) (lf 14497136836) (lf 14497136836)) (node (lf 13429734148749317144620) (lf 846751502105542664) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293521) (lf 882803388868755506) (lf 3293521) (lf 3293521))) (node (node (lf 8486322021408760414342) (lf 6420241642551826022428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410953375891) (lf 134155384815652) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 7305757411287486660628) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539325) (lf 9003074058645175894072) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355901063) (lf 878304193461829676) (lf 1099008059235991632) (lf 13355901063)) (node (lf 4094107669) (lf 1008926174573494362) (lf 4094107669) (lf 4094107669)) (node (lf 68725718605909) (lf 1004423676336767044) (lf 68725718605909) (lf 68725718605909)) (node (lf 9335178535360133824700) (lf 103359462211620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5570453523) (lf 1080977171206242382) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 1117005965339295822) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 1099000919389798492) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 8707745999584586399782) (lf 3260709) (lf 3260709))) (node (node (lf 10478164998020239958036) (lf 8264916043329066860560) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 13893197963) (lf 1062972116733624328) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 9002956938666584981512) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 1062947375842721842) (lf 3359067) (lf 3359067))) (node (node (lf 129204361732267) (lf 8855256896282189807644) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 1004403883382341674) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 9002893894868871446548) (lf 16577781943) (lf 16577781943)) (node (lf 107213659176976) (lf 9002920938456868274236) (lf 107213659176976) (lf 107213659176976)))) (node (node (node (lf 11342585993) (lf 927848737299611694) (lf 11342585993) (lf 11342585993)) (node (lf 101717107957927) (lf 8265069181109560524844) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 1062958370959122502) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 1062958370958917668) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 981902379597906006) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 1008923970718318676) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 765686706262540296) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 7305757423382114566186) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 8855274904083629555728) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 122605479264276) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 81370840072212) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162467) (lf 846777891995222072) (lf 3162467) (lf 3162467))) (node (node (lf 7315234853) (lf 9150666010240467468316) (lf 7315234853) (lf 7315234853)) (node (lf 65426781003847) (lf 1004411580500721714) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283609) (lf 9003001981259928535060) (lf 141303956283609) (lf 141303956283609)) (node (lf 1008895936393117712) (lf 9003074060844199149628) (lf 1008895936393117712) (lf 1008895936393117712)))))) (node (node (node (node (node (lf 286725) (lf 1116999919636250640) (lf 7969903274725300846660) (lf 286725)) (node (lf 15906218155) (lf 927836092513239084) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215052822) (lf 1004421476105519154) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521802424) (lf 828753594659684388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5033385995) (lf 1008913530592428078) (lf 5033385995) (lf 5033385995)) (node (lf 1107986675685277846) (lf 1116987273641623596) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778331) (lf 945866978798223434) (lf 778331) (lf 778331)) (node (lf 1153058960071049438) (lf 1062960569982205988) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1237127) (lf 1117010368419266646) (lf 1237127) (lf 1237127)) (node (lf 1630403) (lf 1117012562409111636) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 74772159692808) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 7453367404769078444074) (lf 3506491) (lf 3506491))) (node (node (lf 1826959) (lf 8855364976076177129488) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 122605479460884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 9002758786880050085908) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3178857) (lf 7969876246530466807864) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597587) (lf 963877533110681628) (lf 9003002007648207601732) (lf 1597587)) (node (lf 7583686673) (lf 1116988376374771758) (lf 7583686673) (lf 7583686673)) (node (lf 1549291054346977364) (lf 122607895380024) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846119099) (lf 93465468026916) (lf 16846119099) (lf 16846119099))) (node (node (lf 1417361) (lf 1116999922186387510) (lf 1417361) (lf 1417361)) (node (lf 33539064487979) (lf 1080959575597416494) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668572) (lf 120952655151184) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105585) (lf 1098997064119549988) (lf 2105585) (lf 2105585))) (node (node (lf 14564139145) (lf 1117024659922944112) (lf 14564139145) (lf 14564139145)) (node (lf 14430101703) (lf 9298239994716249522262) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 7231952413996934955016) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 828760194950823986) (lf 3162443) (lf 3162443))) (node (node (lf 10847144912192639614982) (lf 9298239956233342550032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 6375997476) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 6936804515414115024916) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 1062950674377605176) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1543577607) (lf 119859855032410) (lf 9002983996548232970314) (lf 1543577607)) (node (lf 4094107699) (lf 1080977171541786702) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357895706) (lf 891820484734795844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 891813885987192868) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13892968591) (lf 1135014320964337722) (lf 13892968591) (lf 13892968591)) (node (lf 8389107771) (lf 1080966172667183162) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 990910671653404760) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 7231970444888118886438) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 837761899331797008) (lf 14698111123) (lf 14698111123)) (node (lf 14497120392) (lf 1004410478170505224) (lf 14497120392) (lf 14497120392)) (node (lf 15906726061) (lf 8707709954294892953608) (lf 15906726061) (lf 15906726061)) (node (lf 3277139) (lf 9002893911361545863218) (lf 3277139) (lf 3277139))) (node (node (lf 101166412513416) (lf 8043555121041219354652) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970752647314) (lf 1004410480183771174) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105316) (lf 846758100785922068) (lf 138555110105316) (lf 138555110105316)) (node (lf 3506559) (lf 8707746011679214305340) (lf 3506559) (lf 3506559)))) (node (node (node (lf 145136138895364) (lf 1008900885470511148) (lf 8707854113463434182744) (lf 145136138895364)) (node (lf 4093943829) (lf 1117015864165466208) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057693) (lf 1098986069003329604) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 1062952873400696868) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 117658683621460) (lf 12013723795) (lf 12013723795)) (node (lf 1135011022429847708) (lf 9150548944137946316878) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 1099008059235991647) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1098969576328790054) (lf 3309863) (lf 3309863))) (node (node (lf 121508719730837) (lf 783705505637187600) (lf 121508719730837) (lf 121508719730837)) (node (lf 14832722117) (lf 1004396185324437524) (lf 14832722117) (lf 14832722117)) (node (lf 16175194287) (lf 765693303332306964) (lf 16175194287) (lf 16175194287)) (node (lf 3195229) (lf 9003001997752602951730) (lf 3195229) (lf 3195229))) (node (node (lf 8633913991695816810658) (lf 981870486714220572) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972254741) (lf 1004413778987139114) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 1062930883168305172) (lf 66528306077785) (lf 66528306077785)) (node (lf 878301992559493136) (lf 1098981670956695612) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1106053) (lf 107213659275292) (lf 972885277557784644) (lf 1106053)) (node (lf 3154468903) (lf 1008900885806055468) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 1062947375842844722) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 945847186716147748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1400971) (lf 1135014320159031342) (lf 1400971) (lf 1400971)) (node (lf 8120639543) (lf 9298140892434703007788) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 990902975072010314) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 120952453726244) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 1459221260487139394) (lf 1135030259721961556) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 6936723444023752441864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 972870983906623530) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 1008885487811330064) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 122606686879780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 6789203541226405904404) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309929) (lf 9002893914660080746552) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 1080953531236483100) (lf 1098987168514834502) (lf 4630585349)) (node (lf 167133283991568) (lf 963870387090407478) (lf 167133283991568) (lf 167133283991568)) (node (lf 16711885015) (lf 1004411581171810364) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019261) (lf 846774590507466788) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 774704907479498884) (lf 927848738104918074) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 103916399648939) (lf 9298167915131978907694) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 129749620613200) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 129749620686884) (lf 3219847) (lf 3219847))) (node (node (lf 118759605059720) (lf 1135043458626453624) (lf 118759605059720) (lf 118759605059720)) (node (lf 14430036103) (lf 9150666047623862812768) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 7969822176946659196936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 846774591849726002) (lf 3359055) (lf 3359055))) (node (node (lf 100616656707719) (lf 819747501627588636) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 120952655151140) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 828743700665794580) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 8707809059874974351416) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 131954482937968) (lf 1062968266563715152) (lf 9597689991)) (node (lf 4094058533) (lf 123156577386580) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956933029675162) (lf 107758515519556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 972878680487821348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 44532435656713) (lf 963883580894396494) (lf 44532435656713) (lf 44532435656713)) (node (lf 8389107757) (lf 8855446063959214129210) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1062968266563772504) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 7969840207837843128358) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 981877087407915024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063694914) (lf 122604673957896) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177901) (lf 7969876220142187741192) (lf 16175177901) (lf 16175177901)) (node (lf 3424599) (lf 9002902918560800620594) (lf 3424599) (lf 3424599))) (node (node (lf 25841543503883) (lf 9297933718055750565916) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327403610195) (lf 1004418176765280294) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 7453367392674450538516) (lf 7986667575) (lf 7986667575)) (node (lf 13086916643) (lf 891816087292264508) (lf 13086916643) (lf 13086916643)))) (node (node (node (lf 11342520455) (lf 1116987276527599660) (lf 9003074076237361938520) (lf 11342520455)) (node (lf 11363716799950966112292) (lf 1135043456814514296) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12839492372788973043740) (lf 108858027147334) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974959) (lf 945863679390810148) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 123156241842260) (lf 14161436819) (lf 14161436819)) (node (lf 17248526521) (lf 9150566958536455831630) (lf 17248526521) (lf 17248526521)) (node (lf 16443613413) (lf 6567707497755597504520) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 6789203553321033809962) (lf 3211569) (lf 3211569))) (node (node (lf 270359) (lf 7896026197850478526480) (lf 270359) (lf 270359)) (node (lf 1810635) (lf 1004406080929234964) (lf 1810635) (lf 1810635)) (node (lf 16040911023) (lf 882786895388770324) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 7231970454783723536440) (lf 3375457) (lf 3375457))) (node (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 122606955855914) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943320) (lf 945837292588253204) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 927848735286345744) (lf 972880880585080892) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 7969939303522319876164) (lf 1597573)) (node (lf 131403384938639) (lf 819750800967778350) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 1004410481391730744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 1098969576328445988) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476885643) (lf 927848737836482614) (lf 11476885643) (lf 11476885643)) (node (lf 12416639145) (lf 8264961095818015064110) (lf 12416639145) (lf 12416639145)) (node (lf 53332555800657) (lf 1062960569982378058) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 972892974139195428) (lf 17249050873) (lf 17249050873))) (node (node (lf 10134659209) (lf 1135026963804553306) (lf 10134659209) (lf 10134659209)) (node (lf 11953940565910645915652) (lf 8265123247394833252438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 6936777487219280986120) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293509) (lf 8707836073776157229098) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 8043744265628499492880) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 122607894986788) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 7453286327881157722132) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 8707755016679445807160) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122437) (lf 1135014318951071772) (lf 9002983994349209714758) (lf 1122437)) (node (lf 133603213631667) (lf 1135007172930797622) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843417) (lf 122608163618876) (lf 1843417) (lf 1843417)) (node (lf 68726792364093) (lf 97861903990820) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956875) (lf 963877535123947578) (lf 9731956875) (lf 9731956875)) (node (lf 846779546229620890) (lf 1008906378532257846) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843811) (lf 972892974609006674) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 8707628905994274553894) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 6715317483540607893520) (lf 6107144219) (lf 6107144219)) (node (lf 13356277897) (lf 122608834625599) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930605) (lf 7231970428395444469768) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211601) (lf 846774593460338738) (lf 3211601) (lf 3211601))) (node (node (lf 6715398561535624495238) (lf 1080956280015552540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020455122562727954) (lf 129749620613156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 8707691946493453205524) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3416479) (lf 8707836081472738623544) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 783720904101576748) (lf 1098999263142838352) (lf 11208351879)) (node (lf 7852154917) (lf 1008923975550238806) (lf 7852154917) (lf 7852154917)) (node (lf 53332555817045) (lf 972885278027612228) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345131228) (lf 882808885621522468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1204243) (lf 1008919577168183374) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 981897974504915022) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 122610311299164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 882796791798988838) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 1134999474738790416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 74773770788872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298240007368016167084) (lf 1062924286098538504) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211609) (lf 945853783786258482) (lf 3211609) (lf 3211609))) (node (node (lf 90068884532266470469812234) (lf 8855220867485170778140) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 122606687420454) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 8117450179329202356244) (lf 16577880279) (lf 16577880279)) (node (lf 734172510832263184) (lf 8117477222917199183932) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 11342520453) (lf 878301994572759086) (lf 1099008059235991656) (lf 11342520453)) (node (lf 93694038668630720082395158) (lf 9297942734051098345516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853149) (lf 1004423676470984774) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 1062957271447273508) (lf 2105583) (lf 2105583))) (node (node (lf 10182981046450943836164) (lf 136352529055828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2097340) (lf 9298167932724164952142) (lf 2097340) (lf 2097340)) (node (lf 1892455) (lf 666607518621007880) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 7453313361573549899818) (lf 3424565) (lf 3424565))) (node (node (lf 778267) (lf 837748701165731856) (lf 778267) (lf 778267)) (node (lf 1941701) (lf 909808494965243924) (lf 1941701) (lf 1941701)) (node (lf 62129856946281) (lf 945837291111481364) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 7748479288848530505784) (lf 3490145) (lf 3490145))) (node (node (lf 59926403964965) (lf 9298140883638609985564) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632852) (lf 1004406082942500914) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 8707836061681529323540) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 963877532305375248) (lf 8707854098070271393852) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1204363) (lf 927848736091652124) (lf 9002956971651933814852) (lf 1204363)) (node (lf 130853629116558) (lf 963865989043896366) (lf 130853629116558) (lf 130853629116558)) (node (lf 66526426882133) (lf 122607895183416) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 93463857414180) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286283) (lf 981891933365026870) (lf 1286283) (lf 1286283)) (node (lf 16711622825) (lf 9150422825756193669166) (lf 16711622825) (lf 16711622825)) (node (lf 106390194929471084095471648) (lf 115455096930384) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018097) (lf 1098993765584617508) (lf 17249018097) (lf 17249018097))) (node (node (lf 14564139159) (lf 1117015863829921888) (lf 14564139159) (lf 14564139159)) (node (lf 12027736550504854511682) (lf 8855446079352376918102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255266891) (lf 801715507442368520) (lf 8255266891) (lf 8255266891)) (node (lf 3227975) (lf 9003074050948594499626) (lf 3227975) (lf 3227975))) (node (node (lf 10773348923200854310916) (lf 8855446040869469945872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1513271053890756686) (lf 122608700391460) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 8117369114535909539860) (lf 16846332147) (lf 16846332147)) (node (lf 3482023) (lf 945857082321141816) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 107214598897718) (lf 7969939306820854759498) (lf 1613957)) (node (lf 1089973376620322978) (lf 1116994973444538426) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626072694859) (lf 122608163815484) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 97863514603556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222795) (lf 1080966176089964602) (lf 11745222795) (lf 11745222795)) (node (lf 1126002723126591642) (lf 9150666024534118629430) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 122609640210514) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9002812839971183280166) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 9297861653864642740240) (lf 10537361547) (lf 10537361547)) (node (lf 118760544960648) (lf 1004393985495842824) (lf 118760544960648) (lf 118760544960648)) (node (lf 13429788193594314407980) (lf 7748479262460251439112) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342673) (lf 7969876243231931924530) (lf 3342673) (lf 3342673))) (node (node (lf 8486322024707295297670) (lf 6715389547731715719196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 1004396186532397094) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 7453331363877431509012) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3359103) (lf 7305793462074738245692) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13356032135) (lf 927836092177694764) (lf 8117540285406610391122) (lf 13356032135)) (node (lf 7852236857) (lf 1080983768611553370) (lf 7852236857) (lf 7852236857)) (node (lf 51133398294557) (lf 107759119622212) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872510601273245884) (lf 945859281344233508) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10134659219) (lf 1080977173353726030) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 1135020364117213262) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 129749620686943) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861))) (node (node (lf 10537361557) (lf 8855211853688846254096) (lf 10537361557) (lf 10537361557)) (node (lf 15772377291) (lf 1099000913752653832) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 9002983960264349253640) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 1098976173398556722) (lf 3391835) (lf 3391835))) (node (node (lf 102815948431499) (lf 8855274910680699322396) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133264076869) (lf 1004406082405629994) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 9002902902068126203924) (lf 16577650871) (lf 16577650871)) (node (lf 774708755769425936) (lf 972880879511273532) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 1187977) (lf 95668451049518) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 8855364991469339918380) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 1062972120894373958) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 1098987168514752548) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 1008923975214694486) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1080981565829988436) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 801715503818375176) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 7453331375972059414570) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 9150422809263519252496) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 1004418175557320724) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194665) (lf 1062930883167944724) (lf 7584194665) (lf 7584194665)) (node (lf 3195235) (lf 8707709980683172020280) (lf 3195235) (lf 3195235))) (node (node (lf 7315365933) (lf 9298239962830412316700) (lf 7315365933) (lf 7315365933)) (node (lf 47834326425623) (lf 1004413779524010034) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 1062930883168501780) (lf 141303956283577) (lf 141303956283577)) (node (lf 1008913528579162128) (lf 891820483728162884) (lf 1008913528579162128) (lf 1008913528579162128)))))) (node (node (node (node (node (lf 548869) (lf 1134996725959720976) (lf 8117477227315245695044) (lf 548869)) (node (lf 15906349229) (lf 94569274966060) (lf 15906349229) (lf 15906349229)) (node (lf 119311441748167) (lf 1004423675128807474) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 846767993437601828) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5033517067) (lf 1116988376039227438) (lf 5033517067) (lf 5033517067)) (node (lf 1107986675685179542) (lf 1135001672419541036) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778327) (lf 1004418179181199434) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 1098989367538040868) (lf 2105473) (lf 2105473))) (node (node (lf 1499287) (lf 1135024764781297750) (lf 1499287) (lf 1499287)) (node (lf 1663171) (lf 1135026961187029076) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 74773770305544) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 882798990822244394) (lf 3522875) (lf 3522875))) (node (node (lf 122056126677134) (lf 9150512881256066826256) (lf 122056126677134) (lf 122056126677134)) (node (lf 113813078204559) (lf 1062930883168428052) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 7231889370199221420052) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 8117450199120411656248) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7158066364012550996100) (lf 981874339434151964) (lf 1062957271447568452) (lf 7158066364012550996100)) (node (lf 7583670289) (lf 1135002774884286510) (lf 7583670289) (lf 7583670289)) (node (lf 1549304248956297300) (lf 1062972119954849848) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 9298289549712696230074) (lf 1062942977795899428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286277) (lf 1135007172595253302) (lf 1286277) (lf 1286277)) (node (lf 94905178124558541550665770) (lf 1116988373153251374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752589668568) (lf 122610311200848) (lf 140752589668568) (lf 140752589668568)) (node (lf 2105569) (lf 120953259130916) (lf 2105569) (lf 2105569))) (node (node (lf 101165137297544) (lf 1117024662070427760) (lf 101165137297544) (lf 101165137297544)) (node (lf 15503843527) (lf 8855446081551400173658) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 7453313342881852227592) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 8707691962986127622194) (lf 3195211) (lf 3195211))) (node (node (lf 100617059377319) (lf 9298275985030361579536) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 14965932068) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 7231952420594004721684) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 1098979471933440056) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 123156577935456) (lf 9003002010946742485066) (lf 2617319431)) (node (lf 3825623077) (lf 1117005968560816206) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 1004411581708681284) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 909828284765110308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7600842263877932630150) (lf 113255335444515) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860077) (lf 8265105217603160948794) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 1004423677678944344) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 7453331373773036159014) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 927833891879370768) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1004411577682149384) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 9002857859474782650376) (lf 16175177957) (lf 16175177957)) (node (lf 3424597) (lf 891810588123512882) (lf 3424597) (lf 3424597))) (node (node (lf 12349415560) (lf 8264916049926136627228) (lf 12349415560) (lf 12349415560)) (node (lf 8929206034056095482002) (lf 1004411579695415334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 8707709960891962720276) (lf 2023543) (lf 2023543)) (node (lf 3539327) (lf 9002893916859104002108) (lf 3539327) (lf 3539327)))) (node (node (node (lf 145136608681990) (lf 1008913530458210348) (lf 9003002018643323879512) (lf 145136608681990)) (node (lf 7852236837) (lf 1135030262674980960) (lf 7852236837) (lf 7852236837)) (node (lf 68725718556701) (lf 1099000917779185732) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 1098981670956531748) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 117660831105108) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 9298122896727891165262) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1099008066416705644) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9002956955159259398182) (lf 3326247) (lf 3326247))) (node (node (lf 14832607389) (lf 8264925050528321617936) (lf 14832607389) (lf 14832607389)) (node (lf 15906463941) (lf 1004400583371014164) (lf 15906463941) (lf 15906463941)) (node (lf 16040943823) (lf 801722100888141844) (lf 16040943823) (lf 16040943823)) (node (lf 3244381) (lf 1062947375842918450) (lf 3244381) (lf 3244381))) (node (node (lf 8633859947400709554314) (lf 1008892084881096732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 93464864358442) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 1098959680724140052) (lf 66528306077753) (lf 66528306077753)) (node (lf 837759150552727568) (lf 945859282820808764) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1138821) (lf 774708756574732316) (lf 107759119499332) (lf 1138821)) (node (lf 96218744414351) (lf 1080958479844114476) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 1062972119552196658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 972868784883023908) (lf 8389615675) (lf 8389615675))) (node (node (lf 1663115) (lf 837769597188259894) (lf 1663115) (lf 1663115)) (node (lf 12416639145) (lf 8855446056262632734764) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 1004423676739420234) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 6979977252) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 1080983768276009050) (lf 12282159239) (lf 12282159239)) (node (lf 1459212463387459588) (lf 1117024657037197396) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621357445551800420) (lf 6789167505832317108232) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195205) (lf 1062942977796210730) (lf 3195205) (lf 3195205))) (node (node (lf 303139) (lf 1080943082922999824) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 93464864047140) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843694) (lf 6936777493816350752788) (lf 17181843694) (lf 17181843694)) (node (lf 3342697) (lf 891813886658396216) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 1080971123422527516) (lf 7969939304621831503942) (lf 2483200005)) (node (lf 1466419) (lf 981884785599922230) (lf 1466419) (lf 1466419)) (node (lf 1777879) (lf 909830485197799484) (lf 1777879) (lf 1777879)) (node (lf 68727329366109) (lf 882803388063301668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171471) (lf 102265520816186) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 9150666020136072118318) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 129757338239056) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 134148204068900) (lf 3252619) (lf 3252619))) (node (node (lf 118759605043336) (lf 756690508969115664) (lf 118759605043336) (lf 118759605043336)) (node (lf 127008023109831) (lf 9298240000213807661152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 8117396129536604045320) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 7748479285549995622450) (lf 3457359) (lf 3457359))) (node (node (lf 127005875314855) (lf 837761900137103388) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 122610311200804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 7748461254658811691028) (lf 8389599349) (lf 8389599349)) (node (lf 3219847) (lf 9002956965054864048184) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 136350717116483) (lf 1098997064119550032) (lf 10134560903)) (node (lf 4094058517) (lf 131952670539860) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029609626) (lf 122608700489796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 101162049536036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5435957257) (lf 963883583041880142) (lf 5435957257) (lf 5435957257)) (node (lf 8389107741) (lf 9150666026733141884986) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 1062972122102333528) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8117414160427787976742) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 1008898685172187152) (lf 1286173) (lf 1286173)) (node (lf 12175256455500754599946) (lf 1004418174752014344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 9002893888271801679880) (lf 16980484325) (lf 16980484325)) (node (lf 3490135) (lf 8117477217419641045042) (lf 3490135) (lf 3490135))) (node (node (lf 58827026571307) (lf 783712102706954268) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972369429) (lf 1004421475300212774) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 882786896194338836) (lf 16712130791) (lf 16712130791)) (node (lf 117658683621443) (lf 8707755018878469062716) (lf 117658683621443) (lf 117658683621443)))) (node (node (node (lf 1122439) (lf 1116999921515298860) (lf 1062970465587101788) (lf 1122439)) (node (lf 11363716799950966112276) (lf 783720898799976492) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 15101305051) (lf 122608834707526) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 972885277557686308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 123158389325908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1540280) (lf 9298140911126400680014) (lf 1540280) (lf 1540280)) (node (lf 15906676933) (lf 6789068426640514777096) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 7231925411090868355114) (lf 3244337) (lf 3244337))) (node (node (lf 778273) (lf 8264961079325340647440) (lf 778273) (lf 778273)) (node (lf 1941707) (lf 882786897200971796) (lf 1941707) (lf 1941707)) (node (lf 16040714415) (lf 891794094777729044) (lf 16040714415) (lf 16040714415)) (node (lf 3408225) (lf 7305757431078695960632) (lf 3408225) (lf 3408225))) (node (node (lf 3020251173) (lf 8265105201110486532124) (lf 3020251173) (lf 3020251173)) (node (lf 64327135043605) (lf 1099000916034355242) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 9002956945263654748180) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 89619862028304) (lf 8707836083671761879100) (lf 89619862028304) (lf 89619862028304))))) (node (node (node (node (lf 1138823) (lf 878301993364799516) (lf 8117513256112264724548) (lf 1138823)) (node (lf 96218677297294) (lf 837765199477293102) (lf 96218677297294) (lf 96218677297294)) (node (lf 9076798001593970114710) (lf 1004411580903374904) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 846770192460890148) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624369291) (lf 100066497560630) (lf 13624369291) (lf 13624369291)) (node (lf 136901614297257) (lf 837765193840148526) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471084095537232) (lf 1062972121162809418) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050865) (lf 990907372917112868) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416376981) (lf 1135026965952036954) (lf 12416376981) (lf 12416376981)) (node (lf 1876165) (lf 8855419057754612645974) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 7231925392399170682888) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 9002983978956046925866) (lf 3342661) (lf 3342661))) (node (node (lf 1368227) (lf 8265105194513416765456) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 103360468844580) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 801722102901522452) (lf 7852679219) (lf 7852679219)) (node (lf 3342701) (lf 7969903268128231079992) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10000343173) (lf 94569275613228) (lf 9003002008747719229510) (lf 10000343173)) (node (lf 133602945163411) (lf 102265856360506) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040025) (lf 1004418178241675324) (lf 2040025) (lf 2040025)) (node (lf 114852675792889672658419804) (lf 945853783786012708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731956871) (lf 981886984287633466) (lf 9731956871) (lf 9731956871)) (node (lf 1126003273486450858) (lf 8265105215404137693238) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942187) (lf 1004421478253002834) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 7231925408891845099558) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 6862891436130552741904) (lf 3959644179) (lf 3959644179)) (node (lf 14564253833) (lf 14966128703) (lf 14564253833) (lf 14564253833)) (node (lf 13429788193594314408036) (lf 7305757404690416893960) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244369) (lf 8707709977384637136946) (lf 3244369) (lf 3244369))) (node (node (lf 8486322024707362447522) (lf 1116985077034582044) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222074355730) (lf 129757338239012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 9002839851673342902292) (lf 139104933028083) (lf 139104933028083)) (node (lf 3441021) (lf 9002983986652628320312) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355835527) (lf 878297596391964716) (lf 129749620686928) (lf 13355835527)) (node (lf 7852154901) (lf 1080981569588297814) (lf 7852154901) (lf 7852154901)) (node (lf 68725987057755) (lf 1004421477313478724) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 891816085010481188) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3422724115) (lf 1008919579315667022) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 1008919572671791182) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 1062970465587028060) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 7748515307749944885286) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020239958042) (lf 6420241635954756255760) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14698537163) (lf 122604674154504) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1098953083654373384) (lf 1957999) (lf 1957999)) (node (lf 3227993) (lf 972875381953134642) (lf 3227993) (lf 3227993))) (node (node (lf 102816082665643) (lf 9150368772665060474908) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 1062972118746890278) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 882786897804951572) (lf 16577880247) (lf 16577880247)) (node (lf 878287698908119056) (lf 909830485801779260) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1122437) (lf 837765199141748782) (lf 1122437) (lf 1122437)) (node (lf 93696104730989123407855654) (lf 9297978762848117375020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766813) (lf 108858631249990) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 1098986069003108388) (lf 2105567) (lf 2105567))) (node (node (lf 10537312403) (lf 138549404860500) (lf 10537312403) (lf 10537312403)) (node (lf 2097336) (lf 9150666037728258162766) (lf 2097336) (lf 2097336)) (node (lf 7986815079) (lf 8707529810309797806088) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 7969822195638356869162) (lf 3359031) (lf 3359031))) (node (node (lf 778263) (lf 7896044212248988041232) (lf 778263) (lf 778263)) (node (lf 1941725) (lf 1004413777510744084) (lf 1941725) (lf 1941725)) (node (lf 7584211053) (lf 972858889278357524) (lf 7584211053) (lf 7584211053)) (node (lf 3514795) (lf 7969840217733447778360) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723179) (lf 8855446047466539712540) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 9002983966861419020308) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 981874338628845584) (lf 9003002003250161090620) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 1335435) (lf 89620667334684) (lf 8117540277710028996676) (lf 1335435)) (node (lf 1071952929991475342) (lf 981880387553411118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526963769431) (lf 1004418177973239864) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 945849385739436068) (lf 16846315707) (lf 16846315707))) (node (node (lf 1417355) (lf 1008913531129298998) (lf 1417355) (lf 1417355)) (node (lf 2039993) (lf 9297996778346138517550) (lf 2039993) (lf 2039993)) (node (lf 106390194929471083827036192) (lf 122609640030288) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018081) (lf 990910671452045348) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416360585) (lf 1117015865977405536) (lf 12416360585) (lf 12416360585)) (node (lf 12027664488512300269574) (lf 9150593984532266614870) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 8707664918298619166728) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 6936804531906789441586) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 9150593946049359642640) (lf 1368103) (lf 1368103)) (node (lf 1513262256791076880) (lf 122608834625572) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 801722104512135188) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 972878680488017976) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221666949) (lf 102265857007674) (lf 8117513259410799607882) (lf 13221666949)) (node (lf 1089971177395601554) (lf 1135009371954053178) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961290) (lf 1062952873400983612) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 1062947375842476068) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13892706443) (lf 1080971125435793466) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 9298239977124063477814) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1062964968028889170) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 828753596270444582) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 774711504548495376) (lf 12550643867) (lf 12550643867)) (node (lf 13289160840) (lf 1004396184519131144) (lf 13289160840) (lf 13289160840)) (node (lf 13429788191944845590572) (lf 7969840191345168711688) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162451) (lf 8117450195821876772914) (lf 3162451) (lf 3162451))) (node (node (lf 101716168335497) (lf 7600833263271384809500) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970954113218) (lf 1004400584578973734) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110105330) (lf 846758099175309332) (lf 138555110105330) (lf 138555110105330)) (node (lf 3383707) (lf 882808886426894396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 107213927120940) (lf 9002984000946279481426) (lf 1122313)) (node (lf 3825508373) (lf 1117012565630582874) (lf 3825508373) (lf 3825508373)) (node (lf 68725718605853) (lf 122608700686404) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 972880879511109668) (lf 1056891) (lf 1056891))) (node (node (lf 10403094675) (lf 1117005970372755534) (lf 10403094675) (lf 10403094675)) (node (lf 16980091053) (lf 8043744299713359953998) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 129757338239080) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 972868784883367974) (lf 3326245) (lf 3326245))) (node (node (lf 12684861595) (lf 9150359758868735950864) (lf 12684861595) (lf 12684861595)) (node (lf 14698504331) (lf 81370236092436) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 1062924286098735112) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 972875383026942002) (lf 3490139) (lf 3490139))) (node (node (lf 102816082649227) (lf 8043708243428550230044) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672078421) (lf 882798991828877354) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 909808495569223700) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 878296495001272336) (lf 990895278289190972) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 11342585993) (lf 107214061338670) (lf 11342585993) (lf 11342585993)) (node (lf 135802102669479) (lf 981879282807242796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 1099000917913403462) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 111056043720740) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 1008923977362178134) (lf 3691175955) (lf 3691175955)) (node (lf 614467) (lf 1135024762163740756) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 828737101985251336) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 846770193803214890) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 9297996761853464100880) (lf 1826971) (lf 1826971)) (node (lf 61028331806795) (lf 1004421474092253204) (lf 61028331806795) (lf 61028331806795)) (node (lf 8657969261) (lf 1098959680723779604) (lf 8657969261) (lf 8657969261)) (node (lf 3228003) (lf 9002857885863061717048) (lf 3228003) (lf 3228003))) (node (node (lf 59927477723173) (lf 783720904437121068) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426780905495) (lf 97862910869554) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 1098959680724336660) (lf 136905641107641) (lf 136905641107641)) (node (lf 1080953530431176720) (lf 7969885260326791331908) (lf 1080953530431176720) (lf 1080953530431176720)))))))
set_option maxRecDepth 524288 in
private def p27681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ce06081b2878f169c1e350c585f64312861c19b218543c617390f0a1d30bf4874439389220e4a0f1c19903c5079e0cc81e683cb06640f24449891a11221b1c30706c517160cd85c4871b12441c6438b89220e2a1c8c49107210efe18483be8377065c0dd41b7832e06da0dec197037907a60cc81e88477066c11d423f833608fa1e0c309078106d60cb81b4882f123c20b4415891e1052209c48f0825090e0cd8242847b066c11e4241833609020f5c19903d50cc61828330878b0c241e2440f891e103a208c48f082111462468450889b1234226444b891a112a227c48d089d128e24584a28943122c25044a5891612928c5c3052315461e14c9186a30310bc8c05159861245628a4c1992291430624790c0a1db066c8765193836a06ec281821aa323038c85b91392219463e01883128e9f1ddc3a746f98f4e1be26c2c07d21fd360e6c18d84a31b1a1410a8186a31701742848330a313030405e802686270bec18951878ba64616083828483bb051c0ee4ed79dae0f341f383e31ba13b5e76b83db07ae374a76bcde907de40521e1c3090785360e8c28d8307de3b5a8c2c3db07ae36028c1c0b9217546060848ee6a2ff0f6c80b517d8d22121c8bc83a70eb61d743df87b50eda1d2c894816d080545ee348842108c645b40c5877902aa1b2e38586caa2f304e430983a70885454e8a98e6d1ada0f54738449f8906127a8bbc421083a29528bac107050145ce0c5846322e3120c34891290bda45be3b887a58f4e1e928b6c4830316118c24d516b9bb640841e7901ca2d337ec81283d920c10f0e2d383c29dcf123c2ec832b082936166c28ee707b23b728b3cb8b19860f646334feb9b923fac1ec8fc6878703b41e15165826a0e9c22046eb8e121baa8b1c183024d458607183c4a2bf455c8ad515da2ba0f441e48e6ea2bb3a541ee8e6ca2b701440dd5159891a123c1df51578a0e140c34251558612038c1e15153a2a635d41e88d78a2a70fac1ec8e96a2a31a6c179514f86120f0a8a6c4f900921444032914b8f1a1af63b586bca007400c804837d2025186e30d82baa29314ac04c81e8a28f1a242d7863aa28b08648a1c56d0ad21352187c2fb061d129e35184a6a2831a9c17b513f89ba0c4a89ec6790ce2181a89dc68b0c7544e60848412a26f16742d082bca26b05ec09441d58326021c0ea431589c60c5238ac76b0e2944ce0bd812ca263066c08280e50376131c11f512f89da19442de512d8ca616fa362c7090d8942662849098a25703cc0aa41b38cf606cc10f51298842126a893c6a705e9449617091238d360bd2890c4830d260e6c24e511f85f6138c188511d8dd21b5288dc3050922123c19851198d4e14f288bc08703a5445688a84e909ca40aa88ace7509c239da1e3c0ed078d09e61748278a22700b4188806122231ae4387510f805a0c42886c30500ae031419850f7860a124487b8bca846f009c08582370509442e24781112213009c09d8186a20f054c882c76f22071ed43645101821204b230bc6170c2a135287fc0b901a506e60cb81b8a133065c84c50fd8d420a4c17b50fb860a034c02b80bb066143e609a8444871f1244062838ea1ef017419847758eee1dd287ac03b216e009a879c107052204b2878c61302720aa2877c48d0c4a1a12876c5a701da08fa875c59b09aa173c2e050e989fe012c19150e780c6439636b86b98f5e1ae2871c5650b191e5607086098076058407d46058c1219cc30246af8d5e1e5429d50e183de067286fc57d0a7543762bd90db8a3214ea86cc161216e034405650d7815a05740c350d5855e061a869c3110a7e434638890cf8f421e52866c15f030d432e2be850ea19317740898284a18f04540c350c589ce00c41f78314a18716943128240a18317740898412a17f062c0bc849b0d9a1efc3b646c38f321b0a85ec5630b1942ee2b2821c8a830234056453d8916129a255c541095614f22c8c117030d162e2c586750b2142e6257850ea16f037c06e8186a16707cc85650a78a221b8685986e0871f15bc1c7465d892215bc1c9465b8cb619c432e508d83364232003c0070006429a373c491071d1ad635a86e68e4b1b94390c76b0e411c663d687248d571aac38c50b5800a000427d81a2a1671eb43c250b186ea3a42374c7ad0dd142be38d8726a15b0014001851b03a542ae08481868e8b146c28c8f048d631ac43a250a9800e00043c3c4f906411ab635687868e371ab438d50a78a320d42852c7290f421d0a851c7250f5a1e42850c7ad0dc1427e27d8510a13b038c07d4111821a0444013410b821e042c013509b820a040c013509980ba06ea84bc48d06ae0e3a84ac2d505e9424e37f87bf0f611716070823e8b7f171425f85be9f533ea41e483dd1f053ea67c283d11f5142462c185811f71423607085a1047d422e083812c833b063c0ce4235832e131c11a81bca113422c8469088a1034204848824504b238d2848cf2d048e396a846d08d1cce091c79c41dd8ce2077415d508ba116097412282591c81423e338813f0571423612582611c594226844908ba11609441338e2aa117394c1268f28a113390c78f82551efd421e2c085831ff142162c085831ecd420e7bd857b1ef942067908e49049a3dca83fc67720fb015402c8186a0f700ec07d507987960f746f5507789a613440388079004d) (ReplayFast.packedGroup 6 0x62c8f082cf24690e0e0c680b30706127a93fc047005a0194888830ea4fb052c312844ca46f1a3491b527b816a02dc01352798266183c154527785ba0bd283fc67520fe08723b9c29d0ee549d610e91cd0cea4252939c46502ad49c637c87028e031c043de526f88ca294a8dcc4eb06251e6e8b986408ee71a8417b466d859246e22c2c7710ee61e943cd85f50cda161287ac08d033243d2936c45f08ba2c328cfc18b026a11648cf849aa4d749ac7dc85e920e949ae2f285eb1f7549a629a8640a4cf044c20b52658b9217c2075c0eb01ce061a931c13f030d498609f82baa4bf050457bc35d089d2b6e56d83971321261e4c38b2d13460e5c57b4987930e0e6c1cc8af2930f267c1ca8986a4bb15bc0628390a45b0404916525b866a071a92cc08d24ad480e9018310a4af14940f3461b85b6186a92ac5a10b81494e09a845d2255494608085cd02f21bec13c41b1818206c410e524f806a02b2926c2050575492e27685bca493011c0d2522f8ade48ba923c21703020a22922c52903d1490e306863ca18719e48618284a47b118491e438387061cbe3978772a1e308c4878524181c208ea91fc113082948f689d9173224148ee0848414a473089c5085237893648d68b9863aa467462410e523186120c1c225522f818a0872916c5cd04f148ae1c7914923310d7e1af8149089d48961ab9224a45316cc0798dfaa44f04042e69128a44b19c433a9223889e48860be86e69597183c3068acaa43f0a3c903c2f70ce619d4903521d8f76055a90dc435223146e6099860f2372055a90cc4dd0621485e01d8540a42b00ec05646c988ca1b22909c1d9043548460849116a41f0b9c37f86b3055203f41178284a41b04d4221520b82fa113a904c6ad0ef9481e0d3821d240b060414351bd85a646f28ccc0c52331480e28892018d5a1c3a8ffc325072147f601b9131004d47ee192838aa3f345cc24d51f782fa034a8d4c619235147d625e84cd0b8147ce192833aa3e31d743b7443f874e10fa8ded1bd05e90aae09982aa827704ec09e8026a3df050c0c342ab85920aaa30dc13f0c3547b627885c0a3d7175434245a38b461a128f4c6a505e9479e28891e58d5a1b5a8f1c59b0b814786232868d093946f60eb86710cea0aec0be91bca3bf19ec15d42ab8c1e0aaa855c48f21554776351916aa3b71a942c751d981f203dc01351d783960aaa8eac6a72381469635384a482e702bc0b991a4a3a705048d451798d2645e489051d18d5a1e4a8e7c19f0385473610b821d0ad207a28e5c5490b15472623c86990949471e36f8716a38b060409351c38c4a11428e0c29b05ed46fe2a6858aa37b075c10d51bb8eb61b1a8dcc63d0f771b2c3dd51b7830204a28dac107050d46ce03e80d2a36301440dc51af8282113a8d6c559070511163068444a3570cdc06951a986ae113a8d0c18b2341469e0a58625089d469615581c90435468e05c821aa34344848cfd10502ad466e05c919aa33b04d430683a70885466e2b2821aa33315bc10d51978d621c4a8cac2d30481464e3cf87bca2fb060409651798c7a45ce3cf876ea2e310d429e516b88f612928b2c3110e2a1b428afc6eb0da544fe3bf876ca26301340278186a25305e43c15117864a1052889c54d21c5443e2b28218a1f303b42d38240a1ef003400c80faa1af00ec86b50bf890642fa869c2fb21a5436601d90d8a1c3065c8c947c78b9245f23e2c42122e11f0e0cb915e8f830bec88947bf884245ca3daced722d51ece24291648f5f1a4489447ad890a45e23d3c02d227d1e860839130862b0bec18a479d891e43da3c3c2fb221d1dde28f91168ed7121487c475f85fa1e1a385c4df21c1074e0c981d286ab0bfc1aa449d8906127218ec2fd06390c8e17e8322834b06440d241a1832206820d1c19103450d4617f835084ef0ba413b427585d209d2153c2e7054d0c4617d8310861b0bec18643b386020eca18fc2fd063d0c8617e8320875f0c041d743b786020eda1d8c301076111062428440888b1214222438389120e0a21fc485087d1b3e38586ce8e0f1c2c38346fd8e161bf20bcc77702f11cc63bb87308e131ddc3af400b8e12002a378c7090de11b7e38486de8d7f1c2435f473b8ed61cea3cdc79d0f351cbe3ce872e8e8f1e9c3a346f58f4e1bd23a6c7a70e991e7e3da87b28ebb1ed43ae47018f6a1c023bfc7bf0efd1ace3df86b28eb71efc3ad47498f7e1d22396c7bf0e591bfe3df86fe8def1efc37b47998f321e7a3b4c7990ed11d663cc87588ecf1e843b347378f421cda394c7a10e511bbe3d086ee8eab1ebc3aa47358f5e1cd2376c7af0dd91dee3d6877a8d531eb4354473f8f5a1cfa337c7c70cdd1ef63e0866e8f071f1433747818f8619ba3bfc7bd0cdd12e63bf84b88efb1df425c477b8ef612e2369c78309711b463c084b882f31b440bc46cf8da605e2366c6cf02f11ace366817880171acc00546a98d52002a364c18b090612743b787b50d9204cc0aa87b30c1e18ec3b687bf0dfe095c154c2e705510aae17382aa888712142214401890e1002201c487080510162438404870b12241c2434f85fe0d3a1a9c2ff06a50d3617f834c876b0c041da449b8906126a24bc483092d12662418498a0f30f9483c44a78916129a8adc19722b544e62479138a2c30c248b05121831a44820eac51f03a9)) (q (ReplayFast.packedGroup 6 0x324c28c8533265e2e149938cbd074e0f2c665812116ae00b43c3870d0e2e1c6435f835300120192042c3730109032e248848d15aa122c58086830cee32ac2c38cde810b032c65e808519c62fb4297853f192619f433b848d19aa19541e984390c5e2c1a065c48d091e02146719327170a0c0c4c1408594aa16a45f6852f0a7e324c17f8533166e1a0c33b848b0902124461e8ccb06722d5c5d98b8522c60364014828b0bfe0ccc655858718f20ff41fd837d0092302c39587270d7e1c6c03083210192033406584b5130e002c2f980850f4a1b32605cc3d199632ac29f8c93066631e41be8bed0a320d3421c837319a92ece2788123184a10dc92a8c0b048e2eca61ec4f10a66060c247849108320fe463c918b17aa0cd45ab8129025a011c01f933f2236006407d8c3d00562eca61ecbed00ca1ae436b8bb309ca06740ff816118794cfe02381910a7e324c5f6851905fe131c27a85c1053242345d98c0b09ca00ac2cc92aba5561b4a5f6c48f091a2fb48d5ccbd06120f1c993932918162e1412b8ce299bf0e545814bed99be14fc649848b091a0ddc66a843917da332c1e48b01092a32aa5f6ccdf0a7e324c21c8bed07a20dd462f4bed8a7e324c0c2848b091a12445808ad519560df41cb8c792356262a4f1c123023e0d124c1c3c713c514fe247848d0a7e32f4248898306c600741e049838a7e32f426691588a7f2b7c5f68533091a12441b7808f19be0db41b483630a36335462f84c5097a133427183d113064cfc5c2803106261c448678bb304be07d41358c250a7e338c2ff86290b794cfe2998491091a0da40478363098a260c1b68cd518be0f441b78cdf09c6133425e8adf17da146c0908b57005a447c38890cf267e18a429f81f51765260e247849119964bd44c1533f99be4cfc4f5862f0b86338a4f5c48b091a27ac583845916194cfe0b085c3176630f41338ce295bf123424880990a560d8a544c0e10b4209024f6c65308fd278e12b8c0a933314bc3204995891e123499249898b42170a4c1c3f918f114ce4cc86830cee122c247848d1312260c66a8995162a278c9938cbd08720f446498c5f06ce161c29949e383062e14095916307d60ce462f499599aa123c246849108aa118c56f89ed014626541cb8caa932f10dc2df49838d0619dc99f85339956122c2478491130614cc5708b1d15120e644cb4989a6823354247848d15f2122c57d845913c632ac0518988a683123c2458afb09222b4c9a08afd072a32aa9a0c6830cee4cfe1bb8586a67b15242c4533b891e123422b846115f14ce6247848d15fe115458d5337884a4cd63aa870e93334cd44cc4989891e1244569839713114cd634186770b1d4cce34186770b114cbe1f783d919c629569948cbc932f02944cb47018c261c0487849998916123c4c1829b14a914ce655932d0916123c248898315c22c741cc899700fa028c5ab8afb13de117466a837706e6337c62f833f0a664cca4c1ccab091e12449978cd506ee0dcc1b68cdf18be324c2718999072a0e6c4c1807d266a0cfa999d18b26652666247849115c60e5c1be899918f201f499ad18b16ae4cce5ea9331808e1f02997d32d091e115457e848f09220e54569532d8916123c2468491162a2c5c1ca8adea65743940345327891e123499353298b3e4562993c0e307814c9618483c6a5cf143c9738062a64713748e353218d1a190298fc9eb13cb115c4f252d98a32138c96c531d853e0bda98dc19703814c6624184610b5a1ebc98bd16f0be14c5634e8606a627480428753118bd6144211ac27b046a08fa987c04b03454c36986825504ae33a2986cced04d633f2985c5e508454c2630c8448a60f131c0dd530583ce13140dc530389b24b548f2819ca603050422852ff89f2012419052cd89f24b3297ec27b03754bee27d9248a5f313e428852f784f608fa933c5dd24cd4bd6198805306891b8e37786e2a5e7111c8b051b9806646e2978c5ff22594bae06d92eaa5df13ac019819ca5db13ac8e352eb8b320ed2974c4ed0b854b9e11281a2a5cb13ac0198310a5c7146c29f52e18bfe16fa256c4ad06254b7601d92dca5bf12f495f52dd82c2427296dc51b0a754b6618990d10a754b5e27c80490a1e018c1cc8320a59b012496652cb8a764b2c3cb52d589f24b4e2bd850ea5a313e4967c5830a1d4b361be8320a5971b7c0ce50af86fa001c85790a8a593136486552c789f2143a8e8c4d909f215ec28791d10a754b161be8984a1a718bc86952c3899a07aa94cd29903394b0639086d0a55b00b495652bf899a16f295ec59f22a94aee32885c2a57307ec0ce52b78092019295ac23d0476131c959c01903790b8e07d82e30b854ac604681eaa55f0124956c71725571afc03252a9a4121442953d1e50a1d4a9628f83508e3f1ac438f50e5a1ca0672951c50900ba06f2950c4f906394a7e043851f06a514e68678538a1bf136486f529d8b4208f294dc6510b7d4a6636e871506214a5e0b1907a8a1b1b5c35686d9219e137c0fd857d0a7612bc2865295880e4552949c59901b60eca948c59f22c14a3e173860f0efd471e019830d238e0672946c033005e361a945c199032e0862944c6a52381169634e85888b4716942d1463d8c1e18f2943cdad1f4e09ac7245213804e462490952858312055a941c10902514a0622b860d0d1a) (ReplayFast.packedGroup 6 0x13e427d878117d22cd427c84fb00862ecc3954045891e1244369404389f213ec3c08be902462d8c5ee8983005a2ccc27b84a90962120499486b907b20364189870d0e2e1cfc36286bf07660ed407a813500d201940c48045008603342024be989f213ec0c1848f0d0212440d08be90e56458c25c86eb048e434c8c58287249b42345df516380be03c48b14bdd89f213ec1998bdd0342434c12f86eaa1a713e425c86eb048e09645fd8c258f2a30b25f4c2610dd52f7659a833309f213ec5d9872b0bfe13c42e085a117f62f0e12986ea976709ac3754b35824612e2599c48f09222cd48c58b3296a32f1c5a3c1bf00a24bf259fcc2d23162f0a52fc4f909f6297c3959329167e1ae41e5898294bf13e427d83cd07ce297c35c4b3f89f213ec99486b907921b361b986cc94bf4c9c25c46d397f6462c5df46b9891e12445e6918b18e11ad688d804100c918262478491168e462c59e43ad891e12448c58609178506862478491182e462c5e0417f82fe2e0439581a1075a1caa0d0c48f0922462c0d08b9e875b0eb45c641cf82fe2e0404284fb09f21bac39581cf075b09545df41cf810a13e424784912316068612a8bfa82ff02140d084fb170213e439586b5097203840e786090cfa05fc15d924104f61b4a0e7c08509f613e43958525039e081404681e9055a1b4a0d0c0850d6a12e45c081a1075a2f641b78c9b132a330c18084df031e047c5ae802b008e019435b86b921421b5c0d192fb033a082c13881ed0b8a49642c98c2517dd0eb61b78c9b132a330c180808509be063c0cf827b039e1cac2e28bef098e164c28f884f0ef62d7435b802b256d06861d681a0909f06fc8ad43ad897209ec92080e10cfa05fc92684b9039f09ec2e284cd040a434a0d0c6b509722e0433b86810246047c3008bdd0342149492c808d041607a415686d3039e00ac02380650346428435b41cf84ce2d0a0d0c36f0246021426f818f132a06845e68bc9177a2f3c18085950a3e2eca0d0c36f023e048c04284df031e26540d085e517d2322c65b8b5105fe147c2ca802b008e4aaa0d0c11f132a0214247848d0a221e1485092bb04e20a5497d81a11422296452f884f167e2d3c0e783aca577038433e817f2482493630482ba97bb08140c28683043e021410381c30da6099c5ee8c39041a179451246d384ce2f0a35ac4b9132a2e040428bbb1752136c2ca86b50dd61b4c29290d3811a07a41568c0b8cee0bd2375c48f0922302a369c36f17462e4428f819309b626545d485950602038436986eb0c122e441b78ba30cfa05fc5cc82bb248209ec5c6819303e208343bb46b586de2e8c4ca8ba9060219f40bf8207040a0aec5c892410326147c138827b171a13ec10686d30d6a06825c0c4b9010a19f40bf932717022ea41b7837506ee2e8c5ce8baf09ba0f44186870d0e7e14cc5c98a890b42423486992bb25ea081c92652f58cfa05fc92c82bb21fa44ba967c08d03cd4aee846827b0d06061410e50d38b4219dc17984ed25752e269938123183e091c12c8c030f2a30da5c0c37509722e04247849106760d148c592f51712434c08f8b66a1a7131427686830cee1944103933e9713060c340908d023e0a1a5c0c43717012d9e5b3824704b22fd25c0c4b90cee16fc091865105e52d9e609824d17e12d9656a846115dd12e60428b6316c2137c25c8b8906ea2dc401983110e1e1ab45bd86d189be4b3a25cc08516c2137c9a3932f171612e45bb8adf06d22d941b68b7103ea2e0401990d289732d840c7932f010a137c5bd934716c62e2c5b382ff0972433c3be86ad0af6142c29b86d10c5e2dc41b98b80a6971234248808f06c54d1e28c851b16ee2b7c5b2532fa68e4cba9a4c49507454d1e2978b61010a1a0c33b848b091a12449a28b7106e62e041b48b770872161c5bd857b15d62c9c1be849516e60ccc5bf534589be4ae601983110e2e1b7c95c46d189721b4486787150a6e16b41864b67891e12342ca859716fa4c945b352018f0e48049695343847e0af29a0cc970872330299fc58f0aa94cbe9948b7ca5d7117c953c465160116d631785b4a3cf16c458851ab891e124427d84f918bd338e953819c99bf479c0ce4cd586fa0d4a665c371173932f62da85350a2932ae19a8b9e992713ec02381a298f317ac4c34c7389be067262fcc7d23162f5a4f6c165091612344f64c3d8a4a07a2612c51f0ef5302e27d84f917db2e348c58b9e976717949544b858ca6170a5abcb5716cd2d8e247849109f613e45b1918b16e52d5e12a8b60966f0df456a4a5582462e524c1c48f092213ec27c8bc52316311a3c0c48f09222f3c8c58c728e57123c2488bd9231631fa366c48f092213ec27c8bd1231631d229fc5250aa914ce21c92ea896b09ec84643fb8f4a1e021d6c3ab0ef50d4e02584ff06410d26247848d0782456400c84c7223503363a686cc8197014c88d408597da14bc3418677091e12346558587019a032c1a491ab17da021462f84e30a660eb41d5835316ae0fec1fec70d06190fee5f6808518be138c29f8c930a320bfc24784910e320d441be8c792316014c5ea911b032213d43bd435397da021462f84e30a7e324c28c82ff091e124401687870e1a1c641a8837d18f2462c5ea8191008e1aa21a4c0cd17da14fc64984910692160456c40cd97da021462f84e30a7e))) (q (q (ReplayFast.packedGroup 6 0x2ea43688c9e878f12e49938b8917510d2e1a583c709722e040918bb7184e091c12c8c0f0f2a31021e3c34b006205fc26e81cf06261c3c35687130ed2002c02185110a1e17842b9846d06de13b425983ab0b4216f4314864f078e097c13292af182618245a1446d82fe137401881cf0626002c5db825f04a64abc6138c0f0c122d6a1e3cba3175e0f1c21c846c896713b48978651040e13342aa434b89660d2a35ac691233d12ce09184b9006213740e783130e1e1ab426e804321950f1e5d7815117310eae1d58b9304ca2fd21d5c253049e2e621b8cad916120e5c4c7434b82fe0d2c26e8371061a1c3c35692d5174d0dc626e84b28697073c1e884b900760d2c1b88c21048e096460386b518750dc601d89ed02c612d45b3434b80762e545d789ed02c62e6407d824501c22e4a005c6b9179e002c25c8b8d06962f64130812317810d2e0c1868102462f0414382472499002e35c8bcf02fe073c0058bc509ba1b4c18987170d7e2e3412f8bc1024a4adc59e400b878e2f3437581cf0d722f3c0bf848d09220ce459e8bcb00520da45e4837d00162b5426c843917ae0dc45e8400b80920bf4021848f091a12441be88c715a62b5497f83ab0e461c6c005834b0ef90f1e247848d078d1bae247848d01b2035c5e69325177d1b4e0198b8c878f0c241e39329177e095c5ec46b98d7205fc18d841906751ae635c837317a11ae635c8bc902fe122c248837517ae4ccc5e586cd892a15ec1be8af08d7305fc18d841906d20cea304c67700a206fc13d92fd098e08f417a827b030a1b320eac051037e09ec97e84c70da5073e0bf81cf03aa1824994826504be1bac6298c150d720f3c0928c568dd74ca41f283eb07b232dc65c8c3725e2307a35cd329005e137c6298b4518560f548a68c5b0bc244b2304c1d5039e18241358c668c1307540e780f1091e12341f7916706120f1c35c41d5839e07545ce83ef177507560ea8367a6522ea20eac1cf07b22e720e7c1cf06720dcc0ea41cf82fe0dcc30481cf07aa2ea45a78c9f09be00ac02480650d6e1afc355878f25fe4b541be8cc106ce321a0e7cbaf194e137c0e786bf0f1e4b540d746098606123c24683c7265218241f686db97761ae61298c108c132ebc66d860384aa301a0eac1d5265213dc66d83e7198d13de1f683e119a107560ea83a987c20f5465b41d599720f3c66341cf96a600a495b41af86ea33620bfc17f0343123c2488bec82ff06bc30480430cee1a040e7872b0766075413583a902fe068430181c70bce29421d9c02b09be432c0fd83ad8f1e1b7c63941d5891e124462f41cf839e06bc25c83a903aa2e04247849109ee1a0c33b858903862f5c2be8a4e83ab048c35c81a0839f073c1298044839f097c0d085a1076617fc247849104ca073c1d6918b03a90eb62d0912f09be010c5eb90cb23ca0eb21d9c1af01e2060c09441d5839e06bc304802b178e0ecc13d84c5047a4d2c15182ad18d62f8c38581ef223a075235cc03b04b2091c0e780450d6b058425ac0e101f50ea625c84df035e1824021848f09224c9c35c84b523161b6c1d48c47170231f49008c6e875312e499386b90922123c26f84b523160c040c7804306160dd41b486b518fa31ac999843918de146499692d30752482236dc72b07a60f5c35a44b589724c9c35c8bc70db61cac1e683d7096a1e0236dc4b9264e1ae40d7860900861b6c5e28b8117ae48045e546db978e0dcc5e8833307921e0235acc4706e631d225ac33317890eb65e381af0c1200ac63981ed03ea2ef404682ad03d2090426280192235073e2478491167d06be35a8c6f0d6a06bc6168bc7075a2e7c0e782650971073e1268259008a12d40d041af8d6a160c33b86830b1e2f1c1d681cf098a12345cf86db09724c9c4f6934b0d7231d4635843914ba06bc0df908d0342091c02246db8d6a2f1c5cf8051039e131c0c2825304be01140d0827b037e1b4e11e86cd855a438235ac491091e462c5c68491091e462c19a8bc5066e1e0435a84b907ca137401883130e1e1ab45e580430da11ad6248848f23162f2c19a8bc5066e1e041d681cf098a03c49938b810d722e345eb83cb269600cc2bd8bc903f64b621dac16124290eb633b848f0d02124439583ad23160cdc19a87810c022f142f283e31796122c2488b0b00fa2b6a1d6cb9f0e5609ac5e381cf098e12e412a8261008a068413d85c4839f032c5cf83ad008a1ad40d080cb178e073c12c8c2509710eb606583ad0342091c5cf43ad81962e7c129811f0971010e27a84fb09f2010c30480cb075a12e43668045076a047c0d046cd89ea13ec27c80430c12032c1d686b521a6068235ac0cb16a10eb627d84f90086182427a8bc70dd6073e129825f008a2d1c0d0404389f213ec0e78045178613d427d84f900862f1c88d8019039e011425c86eb049a0eb2021c0430832017c247849109ef462c1a144b383f6471a1dac2470dd5073e021841900be060c09680430832017c0c181cf01e204a21d9c683030a2f1c616827b047e08f400c82ad043606f20e7c4f909f612a425c81cf0dd603848d5802b07661cac846827b178e0ed436e819d03fe0eb21dac4f50d7a1ad21d9c6eb005646ac0218a5f095212c425985e507661e9c4c181fb033a1b6c3cc85b50d990ece25484b10e2e1c4c38786df0f321ab465e819c8087) (ReplayFast.packedGroup 6 0xd14217932fa316443410b532d8cea470298fce2b04ae35a298cc953044e29a23e1c7c324014c5e1138948a5ff3a4c1318d72a5fb254497ac94721230e544a74e7da1223e942be8fa29c6301640dd46e396661b8c1164d6f9cfa35bc12b8e30a1ab4bd473a47c3a1aa02043e152138f2a0b542a051a9827a051c1724a239446089c11189408f871f0c03e90d48f87310490990d518de288c14f86830f862fa408d8187017a493c170831723511f0e33d86830cea0a443e152f583e6386286acd9321a94b6602e81b8a2234444034427d80b209f286ad2131882435496c52e78522426296cc31706894b5675181f31c414b4e8ce8186a1ab19d48e0831721a9452e05e914aa1ab4b546378a23097613cc19f85ff024644b496990d4a5ab31bc511856f062e13cc19f85ff024644b48c592d3880e454c5274c9389f6324c370c6e10a1d4aee0f98cfaa55f4c3468552ab867e10bc8c5529b9d2207cc70e52738b5e49ca93cc5cb0b6249ce98b849ea3cf16bc8f351638b962d225f4c17d22c6085a511c9510442288a4fbc9f716122fa4597526da0b215f482d50d58ade1a0c198910d002e4352934c2570be1497e2be9010a49b04d48bd523fa49a48fa92cc23104f14946825857d209949362c185811bf948fe6f2857d1bc548a634485af0be1484e63792098cea470450752039d26092c71a52018cea0bda8f0c2571c69474e1568794a357095c71f51a98b7e13ca8cec15f0159435602d91cd21aa085a390c04d24e91b96372872121d127fe10689fe84fb09f40dd4cb9927e08944ff4c6f98de32e47564c6f8afa31ba5a6c60f1699463e215923aa2f339442be8e4e86471aac1914d038052340a8b1c2af012a47328a6c1812136452e0468216a23b0b5c12050dd85ae284a86cd23912bd434e2e585f0a197452c031507f8bce41b277fc613227d364e25e84bb21fe15c4663c0bb01a52a1654385af150932f600e80ac94ef172c53b4cb98b023a3a657c0cf1cb529f61cb8a7c990745bc24f4c7d8172085a637c5831d2131ae27d850f0f0a1e348508715216a0c42631d0ed0825317e9898310989f17842df4c4b89f6143a623c2d11369310633a82f4986b011c38687170e1e428435f86ad25cd30b626e9202984b4a2c9094c21890e494211bc4d1046d303e00e90d88e57115439545b589c216d2603c4d925a52d263448b4887070e5c1c14bef8d1649a25f6c18b24e52fa623392288f8f107c3e346c9858a1b225decbbd0fb12f8e1f18b629513062c544472388b21c8a5f0c4dd231d2f7626c92d497b34cec99c4bd789b243725eac45924d92f46060907e979f11748ce47b388ba1eca3d7c4830f5d2cde35282f6821f043c59b4bcd805631ca5e5c2c924f12f2623a925e978f062c8f04bc588e646a25e1c47523a51e9e17d87a68eef064c3bb4bc1840a4962005c00b17a92efe0fc81ef1dfd2ef61108836976713743c34b898afa283a5b1c4e706252d6e85b80fa86b70d6c05f838c96a3177491f4b4d88ca45e25a4c421263109e62e582788e5f0234044821a870b12743978384968f0dd42c54b458282113259fc36306f12cf602b8186966f06b41434b35966a366c1268d76966b09941278e38966713ec0d14afd95fa094c1358f5c95fb379c12a8d9695d72bac12a82531bb92bae6c9826b1e992b8e5718f6904d6367a571c25504a637fa56dc4910176061a56cc197060a142430b4a8988b2126a375c41f0dd51d0e3b3874294bf120c2438b1e84df08c41374a4985be448a2b3c56709a9260e23792250949231e05983990ab20e123cac08d03d11e0634a86008efb1a8498e4723826a1c8a395c41b0f5a47c424c47238316055a375c69124c91b3664d8adf17dd182613582571725073e304932902fe0dcc0e783690d0619dc247849106ea161c3668ca71972323c66c857b06fa0fe457146cd8d0619dc2c3848b09221bac9a08723190e1b3464f4723891e0fe41e4843915fa15ec64146eb8dd61a0c33b8587091612346608c9f0af6125459346eb891e12341fc83c915f1073e304837306d24ca40e7817f091a12446458cc7196e10e41ba9333199e328c2bd837d15d51b4e1fc92928c9f05840468201242918260bf831b039e0cea1d9cc0504a62eaa1a5ca49083e29320e7c34b039e0ecc6318b81039e0d2c1d98c6309da2e741328c2b0ca2097c1298c1517f217fc1fdc5a10b790ece1a581cf189e0d2c0e78b9d02fe0ecc25c8123182a0fec8578c4b15be4d2c5f0851703ea47421fdd30303ea07fc1238be118560fec5fc43b38696073c5ce817f005e07ec98141cf82fe1a0c33b848b09221824024864f039e00a4369852f09b2161c1d992d50af61e3456c8b090d7a0e5c03143b380860eca369c64f26521b4c5d38caf04be30742ff8265253630d2369c1cf02fe1234248837306d20dd466c8c9726822cda327c17f0c120124994848b091a12445c093330c9e2edc657802b06e60da466c8c9726820df497f8ae915d61c8c1cd86bf00c5193e30480430c9e0ece1d98ba68d7310dc2e0464f89b205fc96a87850d564bfc1be804306d20ecc5d1460986724ca40bf848d09222d3c1ba837306d24ccc5ad8b5316922d342bd837d08722baa259d31f13cd11b612d8b9887f70ab454443c787f649921a5c34b078e00c426e81cf06261c3c35693290086)) (q (ReplayFast.packedGroup 6 0x3802904c33906f1195e33d86750cae0ddc32c4d8983f607bc6c451e18332065c0cd9246950b4cec4da4a77a3c229a24ffca6b044e25523ddd317149d17de1ba8344836f1df40db455f81c24a5a0dbd319036d0f1e0c68397093d06de3dd928914221eec9449209036e108450641b794ee1eec33a82f70bee157c84a81e5224a16fc54292890ac20a440db89ff0516155c5428a13085e0f1a53bc7bb241219d417a82bf05ee0a441459289141a26a4348842108c64dac8b682d714ed48269448a068f774da490443c78d12280c50482e70c1e121c1e3415582aa1eec8a34f178b7a4222775c18101a50f1e2e483c693ff3c5c4ff8eeaa643119c99053678d124d9a9b7c0e120f54da698c8675238219d417a9369212a449417b829f057e155c5088a07141a284c148868f090611849b753698cea470433a82f505ee0a7c9c582d7057e2844503936914194e2e8e0828b1422281c50689a914261a3c210936783164d9a9c4c133058644aa9c3c4330a794e162908554a707140419f4283832e066c1415367859e11942d7936709354e06947860f05924dfe3d8863a8f7b121c5e7860d0eba1ef29bec07f038d4dee14782f68acf15ac2b353798d1216b42f85109a136442242cc309060a2184933885880f702e403d80d2a6bf0c24182840ea67f066c18485a709a917de33a91c10bed21b6436886f09a9219e432886709a949e61348ea4a1b3095c71c45f79b0a17da549c199032e31f2330c59f0b8117de2fb921b141917de33a82f705220a2c2b2877d0ade43645038a9308421a4449f8a01031a49e22f9c5f70cc217ca86cd33f26bd2a4e86c8a92a5370a540de4f0f9e1e4a6a9bbc081038d4dd60638186a6db16bc348936ca6e703cc1fa53718b6216bc5294a858b622a12253c435094d4dbe5008a030b96183c94787b1228d29de3b887a50b6217c49b38a76a6db4d9c24b536b9422281c9b4c9a901e645ec0998a02a6cf1dc43b787a50f3e17c43329146a6bb10549ae840ea6a302440f352d588a205ec20b4f0f83f63c3a78acf1525a94c8631d87bb02a92a9e2d785b3154d3c3e78781ef1d2147e68fc863c9e2b07bc0fd8f149a2707bc689447788ee46ba0adc15b0b16151c0ad5193a3f24c82149c6910b5e1e6a0adc15b0525331e03e8cc6852719d48b891930cea470453182930a5e4d442a78a6aa6a319d48e082f70efa29a42d78cb90ade0bd415f82910aae120c9b389b5212a1a245198a3b0b964d429b3c5af0d121e6c9b1d36312a14d96080840297df0b2c5f751938cea47048c9479b88ca2f1c167879aa327464c98cc67522e14abe8a591cca327056c149852f0cea155c98c933b05ea425489282bf05ee4d9411392af128a255424186930efa0a44173860f23c2250c2d785cb232618e29b2c67526324cec17b8293224a425427684bf26ca0a44078934d847a347298cccb90ade0a4c9a68227255e4c6416583950efa47842a7895517df16bc5f7534d8526153c9a693658cea0bdc3be91e1052613bc27684d714264d942d78d7f261a376a9b2c4ef13c54d8e1cb8a44a6a3183c94793508e030ba43804959873625629b0c1ef26194d7e53e895c92b30e544ac5319928e089c50252af929e089c50651e1a63243626b7c69114d1347657e858315c72b8c6b78d1d1d5d2bf657e8e9323c235ca67accf5255d347612b826b1c79341e68382551a394d7608683c4a6b7113c2248145229d35be5718d7a95d72bac6b74d8b9b1607bc6bf4be997d2061a9acd0cb258d4d5e050810aa65700ac995535581d2061a873c02b179a0124873530f8a1e12bc29d411382260a1a149d32d052543363418675001a005c02a8059015a433417a530d80664a6229cc5390db14aae9558344a15b146c29d87910f2e1ba436f90ad033945ce27f930e9be737cc1298f5e8ddb1bb436b819c9a3f0e545064cf799ee094c68f4dfd9ece094c6fe429382b60a4a6c9c135243a490a67ad30d19f2094c690416ba2e633d20adc07d1b2505660ac816b02b54d4e017819ca2e7094c68e4ef182661f0e079917a852719d417b82930f85310614f85be8527310425f84bd052645cc50781fb03de0a7c1488a330b7e0b5c3ca8a3b047a08c477853518f6218e28b9c2930b5232e46209347097a4d440fd81ef044e4d4c99d829f0b7e0b5c3ca931701e636225f7c465178e45cc5f75353857e0b8416a89550f2a25143458d890c1e094c31c9093054d4d461498cb918824d1c25f935126760a7c1488a010b7e0b5c501823d140e08c40798da10afa367a9a8c93f057e19d417082d502ce284c501860f0b7e16a42ff84a1140e48f45064293997231049a384bd05264d4450753478d0605849a9429399721a0c149934726a7485408b80bd0116061a9a3cc41097a4d1c9a8c1fb269f07bc9a7826b04a63c748e98f6aa69f38046c482550f2a0ab46d05347852232e46208293053e43642b7933f267612fc9a38a130b5e379c9a6c0f3140d4d1e16b9346a20b11945e3910502b50a4e62084bd05aa05843ca829303f607bc6c4826b1e390a4e620816105aa0b841458cb90ade12fc2ab8a05267e284c244829321b20a442d7868b140608f450085cb04624a3c7b587a30afa17ba149c4bf05264d1e11e8afca67f24fc1cc8a04a67724bc11389a89973288c65c8a0e8d931a343645339867e) (ReplayFast.packedGroup 6 0x24c863519787ae0c4c8cb8ce4992b335c1b68c9499cb12142438595075d0e7e2448483073e50041864743890a121c2ca83d319ca1d0c1d74ce5890a120c31783d308d133860478026993302340134c658c5e11a25dccbb918ca3384399871906ea3394a0d83691931506e24484850a320d3239ec0630d7e1cf2a0cc71d0e6e033c1cf52a18912121c9504ce1a83233821d8d197090a121c06c83b08ec71c643b154198912120ca0bc5830739505607180269dcf0c0c18b8ee6a8271a8c2504bb9977213ac244848325ca500c3878735073e089c98654038912120ca0154118b320edaa07c5eb0a294ab602392ac8eef10c4034419383261ddaa06c5b70b72159aa05c5d30d0941f683e81bc9c5f38bc13582551b2149162ec841485630ac49224e2f9ada095c71754058aca42eca0282188b47168c11e5409a81223e42d8892ca81316cc2d788f4a80f086410d80c10375501605e81e8a8074b94a00839c8ddb1bb411450938d12183c15590930c75500639b8710a7ff16742cd8684a7fb183422d8636a46b1a3423085b30c1e48d424b53fb857e449a14cc29923694fe62e88781864a445c30bc1810721185630c86150cf210b43c085b926ba0cac30b53f78d2606341cd849e80d3174420a406780d2000403353f58a0a1a129f8d37127e104f607c80f72312061c09e91d8a7e74a2c013918900a208729f8ca510b6629b210fc197043d4fbe22d83a720c14fb60838126a57f13b495f8554a7d70c1c18184cf098215541bc53e98b3e0efa9f3c47b23494f9625d84c50aa94f8e22d85ad22d14ac69588208a7c319ec338858c839f073c04253df8d3e14f29eec29f0b814f3605580a321ad4d66024857d09b24d624f9c46308aa27ca3e3c4550f8d4ee627593cca70f14bc9dc4be3805a2f8a2eec69f270d11de30c84768227177408952d98a124b625e4c62117914f6e348849aa7b3434418653d7920624441d388f2a78b1ed476b83e5079637ba3b3c7670e21347e68f8a0ea2bf457c9e28d7ea2bf0f5c1f78d748eef147c8af8776a7ab137c9954ef58a32146c77a4d1f9a3e2812952c08725494f4e1e783e120c137ae1f383df079a37aa9e8ce291c320f5c70f4daf9b4e36dc1eb8daea79f137c83a53cd89c6137475653cb89be13942759026a793140c0dc440d881a11429e3d3c707de0f647d753c79f1a0f6c7c153c587b23a729e1c3eb06254f067368d6d07b639da9dfd09b02594ef61e583e31ab544463c3802d22214d560cd9354a77700bc67953b989c64452687cd0f03ea33fa9dbcdeb07ae3752998c4eb26614d5e04d9356a76b0c14181833ca76713b41fd46f58dea09ba939c69124e54ec62309394a75f16bc383c691083e320c375466f85ce172c14682310cde1bf438393ad84f205c415453ab8b5a10842309236a75343e493353a7809606929b5d36b05553b9e77384d48d8b1b143c753a58b06160483a53a384ca379a9d0cfa30bca3e9a9cfcf9f209e179c825539d8102070a9cdcda51e3e094c7215355a6aa009a908c42f242118ae3bf862b0bd94e66275930ca72b1a341c2538d8b5e16c44c9525184ca373a872d0e500c925b62e4896ca01b403482692511d154b5633d867f25a947e623291f8a6ab1a0c07293549bf337e475382531ec541be2c0906ea7173d741268e929e5b396c79682551fc94d1e2808330a3573f8c2be8fe09abf46ac6be4d559abe160c2be8d549abf354c2c08d5ea67302ec1c6531784aa3682969c4f925914946272930ca26349442c1858120d137ce6f98ea0846f408412a8f3c821f043c11b4a1981c22862882c18b2209360e1068d829433286493d4be989c61f0250cc4d1047d158633d86830cea4e3208ec67502b606dc9968a19023a15842b2856d0ad20bd417b82910236047c4278be9042e02f49279125270a44c28cec4210f7544c698b8a768ac3047450c932d036e1a0c33a8a230ac60bd417b811b006a158489880c725a544c634190cd811602240c34561806a1a0c00b919d2261047650c932d0cea15842b6856905ea0bdc1489347219a04740948181042e484c01e8344823b19d42b082f705ea15b42b7811d17d24e2c1ba9338a7174cb450c85610aca06dc33a82f705ea04745f4856d052243348a5934714ee15a42b79317224a4ce49c1c03d0159433686681ba97d31a0c108821317d1158650c932d036e288c33a82f705ea162c2fb858b0ac2158c341811d272a0dd4006801727060cfa98bc5bf262d4e0e02b92d2943319d48b8938b1b0a2862689cd131a112866996857300fa331c0db8223144228641ca80d3036e02d49cd93831e1d4e2e996939914d24cb49cc8a6300fa19d417b829105160bd433f8a3301a605f49c5939d14ad4e0e2908375270615c29cec5cb0d2219ec20f8101149e16c437587a90eea1d3c8b68403136a0e941d38167089a29729cdc52703cd4e6603e8cc70ac2034c05b9394a71710bc89c92dd25054c5e9b8938b262d4e5e118922ca72b162c1ba9393867e0d142178330a72302540c3538f885e48ea9c6d15703794e2e0f981fb1c51266623286910b5a10848b6876f0b161e7c4cc50bf883e040485f4bbf977e396c0f88e1ca6d7424c31e4eff89063bfc54441558c1a117c09a8154a17f116409a90bea6d30c2493e8916a69f35940f98d7ca62f4d3c758524783f6)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c5c1432986ae0c0c2438483007e038c2508b1f064a0ca447e80270c3a0d7a250c0e3007e11d407d4471864a484433f838a87832ee400183c1012e000c66443c586b60c64193856b06ae0e2a1adc4890906000c04b835b15ae2ee466483df06e6334a1e0c3cd197505160a2802686b7025c1a28bb90006025c18c835b0912120c56b833d867a33221aec35d08e6150c1bc435b8912120c2438ae1066a332456b83df19a611cc57a81090eee16b457943598ace0e2c1c883610302491426a434f82fa0e1c2284319812e1224242848709060c641a78b1515d2428c1aac411081e060433f8390869f12142438355069e0d6c58d434f86b2025c18c93df081e0d545dc8325069d0d6604b86730a790d5604b83588633025c242848706320d541e0835916350f0618c8487090a0d541adcbb922e21a7c58c85ad15f10d5604b8319177212242428355064a2b541ad85b315dd0d6e04b831906b31a6423c84a086ab4f7c29e86730cea1a6420a8617069f1224242834f15a90cf61f18c5c8633025c0208483090a122457490a3090e2c54485830906b60d540738111078a0c6419e907714b50d5692291170cfe17541c5835909a9025e5dc8485090e120c04b847107820d5458a452387160e3433f84478302105a1e0c3c100062ee457284470a460e2c1c6867b02fa1142223cae50782111c1c583c115ca111c58f84731239111e238800317720ccc19b8c5d16aa139c1f4844719a524765728471012e01045dc8487090624742d98b20923b0c241dc842d0ace24742d68920963f0e2c1c6867b24152bb6224844b0cf64882573c14b23852b9604b84711772121c241848915c210b42d88af28d6311cc2244471812e0f040208471091212142418ad711da2c0447783250e864b541dc856688e3025c243848315f5025e219842917721214243809708522ee423889830912121c35844718d3211c21a7c489090a0d3a238c47109491d0e1c586e7080e0cbc0be861d08a1188696a838a8c3b187431084d487830f041ab84870e861224241843515c11d0e3a183c106ae12242418429085a2bca3a1c3c106ae2ee42448483085216c456b43c187821d0a3abc0bb07211d0e243848517721d0c04bcb19012e12142418487162a16b48e48b1a8e871214241848708662c52358cad315ca16b4573452386660cdc5aa8c5d197600b4273919687832ee4242848308522c041aac42d0b622ca21a7caed0b5a2bba001cbb90006136c5b740039772136c1a7800318c23194666835507d20fbc1eb8cd7170e32fc1e0840718f64a843ab8c948783038c2438483078211bc2398b21086e16b458f435589b631846328ccd090e120c186870d0d561cfc9508ce518f632fc2038097196a1ac204bc485090e2be2001c34f012e000c1b7874280070dbc1bb84191772136c0208489090a120c5ac830d0e1a1c4c38786ab0e7e1da439a92a119ca0e742b98003191a148c23486290aaa0d541358ba08007000c5dc4b5987d2000c6464757891212146484097869e2ee426d837706de1d5c6328c5907be025a3abcc55000632221a7c375069e3334244848306722d641998c7b28324a821a7cbb906ea0d3c1ef837319ad0d3e5dc80978912120c3ab80968007136c2448483000643141884003891212142418003069e33143934523840e2e841338c2e86ab13342918c8518d2322494a8b74810f122424280870a3e0d52851c489090a121c2418b15064a2ba2622c5192836428c29b4763a8361d8c0494b6f8af61224241839d0e6a1cec3c9878d0a2a143c2d78739895e14da1b5c489090e120c5708a5f0ac6169218fc7590f15025e24384832615010618b831f0082025c39c836b18911ce65cd873918b9025e18f80410912120c6308b6f0e66025a5b7c71928360db4624431f80823174020831f17711d5e3ab8737282d0c7e62c8743097e0c7c1b78c608e872e6c6248739891212142418583073a1ccc39d87190f1a0d3426bc4af0da10c7e24484830af61d0c1ce8c510e661ce435587692542024c62283ed07be2dbc94a8c5480832ee4020831f09ad1ac6244848706f20d5c56944d789ae122424186b1218b1c3c662c735282d1ac6972830d07d22eb218fcbb909ae0c7c1eb8ce50d621c4c186431f86ee0c7a648c71d0d561ca4386834f00060c4218fcbb90082114c25f84d70912121c2418c912542319418f83ef218a1c3c39a839d0af632fc6668c7b080e0efc65ac46f15f53196243848307c61794186933508450c7e25f84d70912120c18f830d0e1e1cd46324c9189ae122424284830e3a1aac39b87290e1a0e74188857b00060d3c64a431f897e1224241831f18cb0e742bd8cbf170e333494a8c7a863f12fc26b8489090a1ccc39a87190e1e0c44001834f18ca0c7c1b68c85252a31a21cfc583280501065dc8041073d31961b68b749763058c90a439f89ae2d545d88cd307d2033c1cf4bb189ae00b48cb8cbb097e111c8b08b8307de2ec2223c44719221e1c386871928360ddc66e404180822ee25d8c489090a121c2418ad515f22c04192842906750c7e1f183e9198a32d49798c88812f16041ce4093890a120c632404197624b9438686ab0912121c1358b8301260104029831f18ed024e26b8033232e32ec071803725ca1c3438c84c3098212242428481004e020c1a78c91012e) (ReplayFast.packedGroup 6 0x2b840a4842d0ba2000c073859f2271039e24484830082121c5708149085a17442428ae902de44e41dd80e703660d1401f80fa836700dc07d40e7829206cc0fb83350906122402088d5090e2b840d9832b01ce235c26a848515d2000c1ae85c283ef121c241848900822b84084842d0251052624384830912010457080e7000605240bd85c10b3e166c217841282931224241804101ce121457488d711aa121c57081b3065618740018149089a11cc2df41498912120c02080e7090a2ba446b88d5090e2b840d9832b0c3a000c2cf84d515ee000c073859f0b76120c2448041090a11cc5744145829205120e5c03519c106ce24180410912121c57080030366166c9c741b38906010424480e7090e2b8400181b3021201a42e041b3890e120c24481cb15c105be0208489090a120c574847500060104244848509062ba42438ae101ce05bc46a88d70365072e21685c083672f241ad8369007a027423b81110b7610b4773416f8082122424180ab14f605bc297837903f6121c241848915c223542428ae911ae2f2404e80a7022202ac24081b30c4a49f41dd8ad703962eb45cd83eb16bd072e05380ab013a4f340b0918926a249820d9c489090629ec0a7848522922eb45cd8b8f03ee2e5c0b08b5f07d600c42358767062905be241848900822354001848515d20d6c07388d7179213540b78489090602ac53d80a7013a12145748bc90282235c46a848715c22ed41b791af0896469c1dd8ac103d2009c5c781b303962a820b7c00300821224242848315d20d6c07388d711aa2f2426a816f06de11dc2e1416f8082318427a84870906122457092e506561c3463d86ab0639039e00184f109da039c66e8c61073e2ed2073c5810082000c27684890906162c5784097a43a18ea020c34f00820ca41a78319012e010433a8671000605bc91283570c921b9c07385bb03024af42fe812a82df0d3c19e83190082000c334817502de121c24184f1068a19d433885a9244a0d5c5e186490dce2c8405d80bf249e0d548df8b1c869f0c6402080030bf6489432485be867b260c18cc0410ce6121424384830632484458a4319890e0104351848506322c5c2c08003067a13b41af433d80821a6419e85e1012e16ec001433d80820cf4242848709062c5434f8b18867b0c640208675000612142418b290bf64fe218cc04108520ca204bc0410d4e0c64001859f008219d43398485090e120c58a8325012d0c66001859f008219d4338835701cf0e2c1a786e6812f111c1c840418006039c020859f012e0c942914097a2e2025c242848306ae2c02020c0e722e2025c24183c506320104476833d0ace0d5c3a1433d890645c404b800307820f1427690bd1612000c22985a90cd205d40b7848308ea11cc4f38b0d059e0cf2020c0e70006010427891f28083039c1e2831922e2025c240848311da010218cc309060e0c1431040418ace01041ac861d09aa0d8437383190d090f168b88097090a120c58043c1890a025c24191711602039c1ab8325163d0ee61ab922286d7187426a8361089d039e8b8848709062bec04bc0e7012e11e4252809686bf160c66e40e78006313c073435b8b3a167c5a2435588a60d5c23a89ef067a0afc1648ac70297052c57383c306a90cf690e913a812f039c2f080030b7e12142418487012e2c540018473090a120c2438b150c320d5c9ad859f15d9039e04b80030b5219a4242848102ea05bc3318487090645c458a88ff11fa297c07389ef01e60cf415f932116421864a0685b70b72194c1ad935a867b45c424380970906039c4f780f314be000c19e8b6b06be4dbc8c3435f890a120c2438b15156e42345f98231158e052c1aac62505710cf61678b210b6e16e49ee82f081cf45c404b8a5f01ce0b6614f82f281cf025c8b88483090e12040018485162a23fc47e8a5f06be039c15f82d90b861674241848722e2025c2428bc316290b660018487090613c4276835506d62c742c08cbf07b23182073c4850906121c58a814114be000c240859f0786453c2e1918701ce12f4276836b163a0cf431282b9057a498c16c80c526a10d7e30c940d0b7211dc1adc36121d61a121aac003090e120c27884ed06d62c742c08c61170e30fc95e8165197e0f4466b433d890e120c5638ab7047a08c4604857b18190cbe2e8842d222d025e24184850006025c1978325085e0d5494892830102296a197c4290a790c6633c840b069d025e04b835723f5025e04b81810cfe0e2420a842d0cfe025c0c08389082e0eec001859f0612030c05f817d178a0c642dd802709e200d419f43198986134c2dd4097885e000c04b91ff0632167c1928354863319fc192935c812f425c33d809702f60d5c206838c812f19fc88b40038006025c251831908de000a194c6750ce61e02020c4c709960cbc1ac4003812e000c5dc8329067a0d6c2438483078201041ad8097090e120c211404186b60c6404b8041090e120c18483b906b6121c24183c086530d6c18c80970082121c241832906be0f04181848709060ee657d83b911da0d621afc09706b6000c1948bb906be0f12211c35515f50f16243848306860f061928afa86bf12242438483066a49746648c77197633943a0871b0eaa0c74874842309ea2f4c2f491b1037e308a194c3c11772010404b831906b60f1400183291992)) (q (ReplayFast.packedGroup 6 0x1e143c687890dd2428439d90cf03a638643c08e71092a0e8c47e88ed0a560de247ec4ab0c6a39541008a8291db03240f681fd249e1e5416a8e548f03143c3c490cf066a0074527807f06da39a45eb81ed03fa493c0b38e548e172f5c1b68e688d3f1c3c38886ad219e143c28a84af09f617847078e130bca14dc70a82e38c5216fa0e5c2e30396137447685830e164ae434f830d05c6072c476870b09ba4ae42c1878107ba23f4708876718d6083471148fd83961e041f288ed0e160b8c26e92b90b061d9c47e851b03e6437c3c887930dd2428435681d30a2a358c2f5811f1c0923f694b8d648d3f1c3c34f86ad03e6143c27d87671c051c2e17188ed0b06072c26e870b1c261d9c713820d18d51c2e17188ed0b06072c26e803325ca1c5c38786df0d5a1c2c28784fb0ece3ad2476c78105c6072c26e88ed1d223b8c01984fb1216143c9888e7d123a23f438b491d89ba0c4c1f2811f1bc9242e748803309ba1e3c47ec6df033a1d9c78748ed89ba15f49a28e0b09f6143c3c286e92142074c3b38e1c8f030cdc89882e3039613743c08ea31dd200cc27d850f0f1e1b7c3b38f1503391e0626e83372572383c635820d0ece388234cc5050ba20cc20e9c1f303a5072e19a81cb0d321d9c785469985c60cd40e58edb09f640441068e7527961b440f787850f1e428436f90b50339072e19a81cb0d3243543b3c19900a60c1401a8c988d33072c171857d09b20cd434c84fb0a1e1e248678781033239ac3b38bd71cd11e06171857d03961a6426c84fb0a1e1e1437490a103a60cd470c41d3841a146c599800903a51d9e19a8053060a4b6c70c809900ee009a34cc3351c11072e171857d09b207ec0e584470339072e1828053066a0b8c01a857d09b2162c0e58ed509f61a6428780270f0a02343748f07041a42ca0e5c02f060a014c19a82e3006a15f42c581cb0016360434c80270112022c86341cb83f615f42c5833509f61b443c287892142433c85a8bd7041a072c34cc0811095072e01a8053060a072c013808d1e09111e36c86990dad0b8e19a82e300a60c1401a8781004e066422381990ecd1e060468767088f403c76c9027088e3c223b3d3cb25724d8478d42e38f021d9c171858b010201f404f8cb88ecf1e0447680bd05c7162c19a833700a60c147398ea118de1d9c1e583e507c63a646bd8eaf0b3e00dc2058199098621a4171820891db1e0419a833700a60c1410e8217033239cc750876707960f940db8e991af607642054781866a39cc6378ead27720c3438890cf0f021d9e7568053060a07cc71280350ecd1e0602983050a764b6c28c8e251d0606640e54767811a0664013475d8c52313a3a5c5d108251d0e10e90bb0e07056c9c241e58a4a079237bc20324ad1bd66bd824f1c79076e26681da8de700c418846c1860a0cac08686c08d8b137463546c188260ef426a46af8d2e163a351c08d04111a7e38787110d331ab4867930e8cd319cc33f858e8a97152c10441e5987a0794048821c8cc70ddc0b446498ac64d1a218c1090ba210c420946258a4a08143ca4621820e38c230bc61704a6491a30bc1fb1ed5180e13b8e7683b7076c8a245d3858a08c487892712459162627d931084db09b48c5457584aa099c1358d8e8ad715ac12982651e7115ae6e4824d1b450a662e982988acf10742fa44cb85360bba0abc1330592055a250c45f1b250b6635082d888ef4ea4864446b897a13342e1444783ea1394106858121590a9e24791ea84eb0b7c8f441c984621dc43b686f90dfe0aa41538171039209d40cf8218884704cc1648bec881b0724153440b806e50521e2c3c507da0f8475243c59d560f9c74f43c18d2242fa1ddc397178d0e7e16f915086c32d843048bba86bf0b5c17a435d817231f410d81870ada38c21adc4bb098e170a1aac2c501fd0d3e0f1809127210ca69e38dae84f34d7c209818701c649ea13bce2f1e8a094c6ed426f8b02436a09bc1371ffd087e0cc821e84db430484c41af975e329c042826d04de316c13b8c75066a2d4c5e686d9219e0da46478bd7035d09de042826f18b60da4647826d06ea336465390af260509be2758033253209b613b826f04da2d4c13c8c5b09d61a0c0c2848f09222f0410e918b18ea01243e080cf194d09b6136832918ea021465380cb09ea131c13c8c5b09d600cc90c8c2d0e1e1784356850f0af633645c0912f04ca30ea194c26d039e0214021827918b613ac972870d0e1e428435691730446143a13cc37504ed09b6136826f83de2faa136c26d19b607b413b852504de1e5213bc1fb19b109be156860284db07e461d41758d1a464a09bd03507ae40ba07fc28d0462172c30786890b5e0ca437987a30f6209bc13692290bde18ec31c802f07c2136407f870317960aa41538175026e146c0fa866f0aea03d435786c082ef00bc67140ff8b5e183c3448231051a0ca43d886390a5e18ec22985cb0f4617bc26c86f304de48a420c826d005e03c437c827704f213ec07e817701fe19bc2ab857506aa0d3c1acc29b02550d3e251834e86ab0f8423280f50d8a143a1a7ca63067b1a942c443298dee1bfc9d6431984622f2c07986f50e050c56232818b246d07de22d87ac82df1174906414988ba494c8dd87ac81cf1d743a540418ada1a12001c041086a000a020d1190007121c24184890082) (ReplayFast.packedGroup 6 0x226493388e68cbb232c32e887e8dc3099c71c46038c1a2f3c34485ad0eb64dfa2f1d099245d15a6352829105ed15167d38e9304b23f92282ce771f1a097c6ed43bd9b8e39941358ffa864f0c9c133856a864f0c9c6bf82511acd0c9e12782691c8109b6276826c857750041d040c7818e298a11cc29122e908364d789b906aa26b20e5ce2f0c0500163be8004818f253c1128a20800b0014063854d0395077686693748397031c085c11d23b5031e029803500fa031c0858005060a212c0e5811d197208748a5914d043205f40c2924f0a4a0ddc09e921302d1072e063800500a600d44258305040e081417782f5023615a43388677219a0aec15b80e9004d031e03e8337223215cc08580050a5e0ef43c08cb90d1e141406382bf05a60b740ee894112aa253c4a2892f0ab6120c2d7860f01fe119414981cb062a250c9c08583041a178c1488ec083bb08945138a21142e2d344d540c78a0a15cc1de8cb90f020cdc88c80050a5e014c17a82ef051601dc14880c7044a20ec5138a21142a06341cd85af06aa1c1c1498a1711da26ac0ee8af0818f00142b983bd19721e0417a867705de046c14880770ce2141402983050fb225544a18355128a07740138143030e0ae40638239064e1512282c573077a32e42a98004877b042c00283bd0d36292408e821906be07921dec10b0ae6014c37089ff142614141de46e1821648bc19b91190ae60c6c3708953130e291c5328559016606349ca846114a11b8608580530dc2141614885048dc3042c9178337223215cc002831b077a04743a18219015e14942aa84ed0dc2089c3dd8947129e10842d68395209d1b8649f8a0d140a281c0c6839b0ab24ec21dec053060a0cdc002810b0dc20cac03b8109077a047c17782f7040619d410c43bd877a080c10c867f082643b468e859f24950ef617a86730cea104c94583bd18491b86085922f0ae6001402993470662086426393e503ae080c177811f0522492c9a64505a45e044c9a38331043a141490246c19bee35dc12a8d9a8aa3098412c8ff0877b0ef42a2c5510a8a1352223c20f23de30f2192ca59050909b68a184d50a4a086a085c0530a12446c84c92d9032e0cdc18280770c420a44095892105ee19cc08580bd16b508a61e28d7683971a34232936a800b0cd400283370396260c08f826c800b260c08f800482ef257453e8a8e800b260c36081cb064a082c19a8acd02ee00147568d7b1ce600c488f87170de208a20bbc20b261a05dc6eb802f0dd905de9868177088e0674000802f1b0213ec3708b3282ef3b6c6ec84fb02ed15a614885688ecf3a3c7ac82531bc51d2615882ed0d091b062848291109d15a652488fc84db2b346379131154248fc1f291c68397260c2c5833503da02042b48f0f006a072c2a0912505221df44ff8a770b5e0b3413682d50b7e3f92136c58b229223f41bc81671215072e2b48f0f0ece02040f6832513060cdc05c81cb033e142413e879d030e03ac0a1922b04d915a603e874883970c94576833700a6072c917821d0cfe4d1c2b4815b0d811d26040832513060cdc88c8291213248bc3a4822725e91d46522839714c51d26192858b245e4d8c53143258b160c9437ec08100fa288a192c32518de0cd455b432593060a2c19a8acd0b160cdc18d808100fa047c511895122320a443be8a63146629a434885cb15e62bbc57a8a45064a295c08084050ea21d2437e87a324d248b257ac39720192bce2108a4e95e30c1419280c722152bbe6bb930d1ba52bb60cb802303951d2e086874a95cb181c34a85c295c319fc33a8606959b4f2c9dc8e7509b239ca2dcc5b70b721352563c47f167d260e040898295830b741774abb98de2ade9e5930d15432a842c1925e9543403c2c09026950741fc8344a1d8e5e493a4c1c07d066e44642c58053060a28740e58011003a008c177877d21360bdc09586730d3647648da85bf15060b4c5428983146625445348a6314d6293c0c4828d22c5260e4c1923912a52a0e2c588fd1306254c4db8a6d14ca28f452fc39b0d91287650e8a598ce60bda50ec2f700a6142488d92d9060a19d434d8a1d001e007405e8c2505de18848d48186943b0cdc03b810b80a6142488d909925b2065c18280270216464409549ef965a2aec59783551599260e8988e7d0bd649ac2f4858120b1248609e812a923b19d48d1490ba10e46aa47eca6b147629a41aa8a3291db2874112894a8f03289411289528e17108420d8a588d3f3e0c1e68f8c85f70bec6fa83e31c010bee1f283ef20d9069629482b8800b072c19a83370f021c2c0028e8b07960f9474480e31ae50016385869f062200c447680051d4635f41e580e31d3500160188001000a007417d83cb07c606940718d631afe13ec635859f0a1e082c10687891aca433c47e81ed03fa079c6b584bd170923f65eb836d1ae106967068d7509f603842878e370f0a42840d28273023e392a17dc2fb1c1e35dc27d80e301c2143c74a8e390f0a16643bd851906da3a02476c8ed1aee3a7c071915c91db0f2c1ee8e9701c635e2385ce751cd639bc70484fb0a1e1e24867870b1ce20f848ae80e31ad91c2e5ce801d0e1607b40fe8e55181e059c6b6924f079e03440758e6c8f030cd43c08e6b1c160c3427d93128f03072c00e858b066a0cdc34f830d1cea39bc70484fb0a1e))) (q (q (ReplayFast.packedGroup 6 0x7260e48355099621020e4c927123e23045659121058a07222b5c4d104e2009411f856b107244943b9887110de0d5442d857585aa23b22b5c47d08f6055c23a82271256213448d891111e60b343b9818d0c1a4eac49345318aea15aa215c80d0536055c2d2882f072620741cc8453004200542158835073e02b2215d14110560c2417b877305de19cc41882bf051a4db420c841f227220921ddc13102aa055c1dd8531085509fe13f81ba8a630a4414d883c8857059c17743bb89a2009440b8291166e0eec8de842384820c921ddc82f044e2042098c1550a62108c8de815707260eec05988e3115a1df4098835511bd0eee21191bd02ae114c1dd813183121344012877d048204c419288a511522244344860f059213f444c43258522041c1924131804a0c1c1848131026a04cc45c889108a20a4408390c287770e4c21591bd00361324183830904e20ba41dd8131026a04cc45c88c5115a11443be860b0ce219ec46091c105ea0b3c34485cb228e06ec3d882190efe080c2ac90e3117d10ae18283090906121c24488d7119e10ac2d543bba37a06241c987230ef21eac3be86b301fa040437d87010efa1a9c16480ff123e0eec46f46fb860a0c2446288c1116a0a342e5922908321042359c2e90d6605e436386fb0e0a1f0c46282cf225622c23e1cb1b125a0a3492c472385d246f40c486cf02021c043be8a8f116a0d544824701951e2422353c77d020203f489382bf0c2e22d407f89048c2f0c14184842b082114c60a78021002a2924056449d8d360bda18cc89f24ce23fa0abc1570ffa0c64211847b0fad108e0108015029e02b218cc1570ffa449c15f914105161a9c93b91bd05be1f5c3f488090fe216cc18c82910fc9055e21188010e46055c298442388461df440244738fca499c3fa44238c2e1fa4173869308a6055c3eb818b07261fb41ca849d0ede440c3ba855909121f6c90f87e50846172c404878308e6184c3fc461782ae1f5c8de87df06120c1c57387f9026a0b2c3e187f082af0e4c3f6848908a60c1c18481570fca0ba430b88050d22172c38088010ab20e544c1876d0efe182c98087f90c1a11f440449838d22125c20f8a8f0fe91c063529125212a0bd44c188088c2f1a840b382f482af487c3ed415582ae185c2b487e502aa1df440285cb0c2e129c3fe869107261fb424484d1004a0c14183912515e21f5c3fc845923d20afc88e82d70fd208c43808f4907023d3a0aac6170d4a0bd4404877d100a185c25387fd0d4a134401284c1060e0c2415f898315ce42543fc8ab70fae08fc2de818b0b5e055475582531ec9260e15f87e501fe1fa230bc77d10020e4c3f687db243e2bd44c18419100a1a3c24487e505d215642e58af30efe1db41ca8617092d2bd604093b495e70c1c184860b08921fe4309860d0fd20d7c40446178fe2185c4c1d1a50ff9185e23184550fae05043fc41578c2e055a46ec8dd123e1a4c49348dd8d1e1a4448d472d86aa227a313c2e122a1185e39680ab0282134400d8021099e132489286170aca1a9484a82f703d2189ca02827d043606ec0be818515e5185e46e912501561cb4268801b098213244c181bb21fa16ec30b829105dd185e26084cf224a15540a084d1004a185a4c1c0ab0042133c57a82f705de19d416a898295eb02ac01092750982133c892855511ba050426880250b862bd430bc2d50482058430b4af582fa0c0c1828169023e048c1a0498383d2086246ed1250efa5022396c0ab224a1dcc396940909a2130489287730b76487c0a0802505362cdc17782d502c2090c30bc3030612260c8a991690c2e21c422d88628e5b449426084cf0aaa16962b291da82af0e4c0108015015a46f458b85a5234a237439681571492214a424caf51245055e55b81568e5b2bdc1008af88e471a94889415783121c8c0ab88408e47440c3b78bc7109116968ea91bd0726237439685a50e4629244624723978e1dbc881872315df0afc265472397da1c8c57745a58726237490f818902661b241618b1d08b21c8c8d086c722061bfc3b790f1093a228c34885650a9a16944524b1d860e0c245248917238219c4224472da43e06248de88bb113e2924491872d02ae1b1c37f8b1b84622f2a46ec303060e0de42a688dd12360e6446b48dd872e0e6c46e4b1780420054056880d237a487c40b881b162e29241aa88349633205c9338824962f1df44184af9860e0c24918844902fa19ec10d4af7860e0c24224867105e92bd622c891695e709fc8c64af1860e0c249844aef917204c49184aed8d3647021afc69b06bd1cb68de872c956f2adc22f846512192ade415845710511cb690f872d1036205c1aa877310611cb623288bb113e0d543b9891e8cdb19b4233846511dd19b64108461105516ae08484108a63008400a80ac89fb03cc2d9932085570b24099860f05ce1a2c2ac83990166122423381570cda025c36385310dfe1cb43bf85ab055646b446384fd03252a3e1828309021210bc208463d859218f2358c303060a0cfa30cc307061218643584a7d88ea05021c9c56f060a0c1c062839294b30c0c184905d203e0f5c8334a478ac60e2a0a0c141246126b64108987a3d2028c3f880ab130723cc113885e8cbb0c1418380b1016619724a3d1dd124302ac9f548fd81461fc2476d08f05e91e8e29783788f3b) (ReplayFast.packedGroup 6 0xe0448e88d70b56246a138c0ff02a616b4182830924ce09c4344860f099223ec09c860b058e18ec3d8807b0dfe475c421460b81562182264c89501fe054c16287c70b9216b4344860f275618ec0c687b10ff201ec94786a711061574469449988f6251a07fc275003620d453e8275003620d407f93e7124503fe13a891702a623e43e38700803709d40a98849003623e407f844912461a440c5860a82ab05544844449886a200207fc3070612114c22e8463122e03fc491401b829e0c1c184801b08a619b422f846711d603fe22486710949006e164815305461344012801b048203fc19288988037134426082750b76183c0a98689059216b4849863b0f6e1e944248315029e0a8c00d830309920c2424c8feb05ca01ec31b8879228206f46c188848c6f2124145829b0be249942e5883c8933053c3f242758c3209d21e3c153060a0c2424c4275a3920f1c13a811d0d5d0f1e0a983c711e6246c48887c7151e240a1e3c8dd078e23ac4868849224a20a40c584630c1745b4239c76f22064e221e3c8dd05ce054c1828309090a184c1e3831911de24743c187090c16227c93388ff074e05bc239460b890a237448e815306321e0c3a788ef109213f620b8479951e23fa239c8a51056134426084cf0606132418380a306f21ff42a9822710cd105e1d39364878f23741e384170d4e11cc2ac855b00f621ea239c8dd02a60c14184847308f212662e485cb0f3911e617388491dfe2084170898688e723741e3841708e60e54309848505ce054c4248455092e1db43b7877f2206028c57c818b271111ce35382e702a6212446587c710b2172c77f80a31039105e309848505ce054c182830706121fc43e384550fea11cc2e584170efe1db44c183950a461fb220bc5590ab61fb41c987e0878f04e4309848505ce054c424818d07364fdc3b683c70b921cac20b43c7878e054a20bc77f0ab2156c42688ca878f121442d884927ee1de43b6818d060a0c241e384990efe171c20b80fd0d9e02c40598478893315642ad847990b20e4c42143c790924fdc3b685cb0efe15642ad807b060a0c1c184852310f5054e0a9892700f622241e3822510090f1e03d888902a6249c26884c1099e132411180a510d9054e23c891f11ea0c1c184815315ce1864460892d0c1e1a341e384751062062c164813309f90f1e23c891f02a61864496868d06120c1c57388c110920c0c0a0883103160b243d191f882a716ac46f8479123e23d44248303060e244c22a8153093224b4346860d06f214bc30587b90eea45b41e3883101462012305c479123e1a3430588f4893318dc0a9c91309a21304438847d0b8220c409a8479123e062c47a84550b56237c42487e501e6054c36391030eb61dbc8b684990cbe05bc3b5837d0fb521c623c84d1098216ec496847f01460c2423c891f0b56237c402839710e241242d988f490e316ac46f8479123e0e5c0b185ab11be23d41818305060e21c41ed83d9200521c647a830310df379c1eb8dce8fb70c0c1828ddd07ae372a23cc4a7234a11e4438892d163221bc168807b11120bac8d28479125a11bc489860d090a23b44388453124e1f6c47a830510de14d492187b90f621c243bf8bcf0b8e463c4824b19814a4694438880503124fec8d2887108de244c09a8479125a183447684fd11e92a263488a888d6b1a44544876f2206062c22c81350d6a096c0a9481b85aa206a58bc29110f313440128878956f0c1c184877f251e183455b4879864a4654177486b860e0c243bf928f0c1a21e4573888290af134426084cf099221b442b886a86330c1418485c90b960c62476c68b0d12249a44ac487090a23ea440c0b3016223b242cc3050612225493388ce88e70c14184847290af215c175855b0f0617242e5885890eb2b9c46246b38d22212418283090be21bac2e586b290870c14184887524ce220241ec3050612210c933883c95f30c1418485c90b962c6257bc3cf202d2bd61e48dd095e706ec10e469f8d3e0f8c1e58fae95e30bac565c07b11091976057865c956f243457388ba923b15642ad88ed91ae0e4c442485b844a216a452c47d105521c623d883090b701ec440484d872621fa424c419100121068f48902907322d457388fa905f01ec43f481b827e0ad21dbc487090a0eda408c2bf05dd203613382651bed2006181830506751f96012801501f51f7e01584e525950bc635082f08fb7156c2ac88df072622223e1c303060e0c2480283d720791c8e21c929e89ff13fc9d346fb9bee0f6482f46b39152499c48446a7860a0c1c99c46378a920c0c18383788c2f10649e2460b8b6618da2d5c305060e291a0aac1090c2d053609982c90c1e13f2098c46503161a3420d8bcf23e2126a03dc13102aa053403d456b86fa3f8a0abc81b106a0d5440b407b89a2009403d91bd048202e400d84c9064a055c0dd8c7d043a19d410082f482af470426586750402468a03dc07b0392468c05c821d02ae006c26481bb08570a4419282ad05dd0eee55b8849106907263be811c82af008426782e503d2247417a414d82aa04c430c912305ae00842678a4903d2468c34180b9239a1a6c17b8025099205340c3827d037e034a0aac0a30263055409883bb0b4a10ac0ab8453060e0c2423d856b237a0b74560912524ee0a2c33886750d424c040e484cb10a5)) (q (ReplayFast.packedGroup 6 0x54c2d6868901fe07ac244801b060e0c2445d8af106322b9c486860d0c761ec455b855d159507de07f862d100207dc224889f01fe0c24183801b11762b9c486815306322bc434481eb0912055c424807b110a15743c1874f09f907de21a83050612499c0ab81530b5a03fc09b84d1098216ec00d8307117623fc573890d074e412207fc84902a604dc0ab81f708c203fc3b887a52812006c2688025060e0c24138823f04ea2244573889d250215d440b42758b960a349bc427189a20094183830904e22b9c21142719092054c09b815703ee118407f807b0ede1e7c3ba876d28121a440f5848904e21994333866b0c1a21ac4228291251221e4488822310c509c6148863b057e0b3417986a5162e215a0fbd4090926055c09b84d1098216ec00d815310920c141838309118a2b9c48b845501fe1dc43d286b3051a22a442992670996242416a83a708fe41820f5c157026e134426085bb10920c0c18481eb2026412482783d903ee21ba0f5c15702a616b447183930d4e16ac4468809044a24aa0abc01b02a60c1c18483c7116223e4573868911d61214306814102ae232c163844911dd055e224814111f20c24183801b11622b9c475860d090a054c34483c7026e2124477845701fe1db4202877e82ab1dec1fe414185d620ba09bc01b02a621241838309000604dc1e388b111f22b9c34488eb0c1a1124477815511960e5c0a087f1104202948cf82d110bd05561c982c705d621fa0a0c39711f904de224815504e20f641bc81eb0282055c26884c10b76006c4248303060a0c1c184847f15ce22ec13a88ad06fa04dc0b68ddc84e30de40f5814102ae134426085bb00360c14183830920660df4152847f15ce22ec45685ab267209c2152c37909a213042dd82a486f305040a985ad06120c1c00d88c515ce07ac23f815709a213042dd884906060c141bc837d086a04da1bcc305060e238c98c838a83d750240a0815509a213042dd81eb06fe0c241bc906086ff006c1838309077619b443a437982aa134426085bb07a20c0c1849169109229640fbc1210d6107ae26884c10b7621240fb82a507a207aa152c849061210d482f41f789a213042dd884907d207ae21a8a5882830a944a382a506fe50240a0815709a213042dd815306060c14183830903d62bc4486837908b64f8c9f781610a5e418447f81f70a4610f20f5c2a506fe50240a0815709a213042dd83050612118481b906106fa07ac21ec497074e234a1bfc0a30156251c40493eb12460e5c2d588e2854b50240aa84d1098216ec152837f01e20c24424905f060610f46ad81250652097c74e443d860a0c24819804906ee418c27180cf0f810dfe26884c10b760c2415281631bdd0a9623a847b02aa055c26884c10b760f641bf8445074e0a921bfc30506fa058c6ee41f786fe10f41d3870100060c14184868927fa1ec43bf85cb06320e548f4884124ce228a0aac15503ee11d4a0484d1098216ec1818309203a05540fb8307060a400c22283a708f60a9615285ab092d0a961528497951e233a152c305060e0c2435385230fea0a9447f4445860a0c1c18488d308f61a9c2d58523121a1fe4152c39b27ad07de0aa815709a213042dd8303060a0c1c184814128124094801901d0872234c0f5c5ab124105560ab84d1098216ec0a98303060a0c1c184815503d607dc15285ad106a4da422e901720020e9c1be89090a46238a152c3030612409480e84391052119c9b441f789a213042dd801b02a60c0c46288b90b5a116c81241eb89a213042dd801b02a60c0c182830706122b9c58f88c5115a16b4801415589a213042dd801b02a6212418183070612055480e90150b5a231457381f682ab134426085bb00360c0c18283070612055480181eb08fe2b9c45688bb04eb1a9c2d582718fd20e6c45f41eb89a213042dd815510920c0c21a902082ab006c0a98307061216b44628ae7122e11fc1d3815482af134426085bb06060c1c0ab94092011055e26884c10b760c1ca0481eb061241041e8815707b237840b28fdb10924114091881083d7134426085bb109207ac13a83e904e21f0a13ac1eb09a213042dd8849060e0c24820904507a209c60ab81f7886a11fa0f5c4d1098216ec00d815310920c0c182830706122b9c46285ad208241141ec8de102db048419f415786060c1c1849007207e0f5c82340ff8d22125a00dc27501fe12640a9801b09a209d4151802502ad03fe00d82750546054c268802501fe055e120832502ad03fe07f816d028207ac477890d08b607da0f5c16d028203fc0a981eb11d6115c1388355113107ae0a0815301fe134426082750b760a8c0128021099e0c0c18485ad08c245a4138807b048607ac7b28f19054a05847fb416d88a611d4547816c83ef03fc0a982710e5905b613880ff02a621240b6844511fe0c64486889f01cf105c07381f6888b03fc0a9827102da13241aa889a82db22540a980ff0d12183c173884902d909c60a980ff0d12183c1738849060a0c24933889504e205b61e388ef11d6239c09c82c7119605b43c184058aba20ba0b6c7750e9e1c2424d8497088a05b41be8404858f21241c986a70b5621fc3f888f327ee156c89f4271860a0c24933889502a603fc344860f09a2130413a85bb05ce0c1c2d6827111fe0c6448681f7074e1c2482090330f06) (ReplayFast.packedGroup 6 0x3f604680fc86ff000c5bc4379800631321a5c00316950ca60018ca88633000c652430d80062ffa184c00318350c1e0018be6860b000c5d24303800632b217cc00319010bc60018c9c85d7000c65842e9800631b216dc00319410b3600a820b015e4622163c68d23f1043e2eb810e856f066c50c42b58d1a1e6a158c2e918410aae1f393d2854b4664997427581761b9a03dd12300f509c60018c3280f701ec05284cb106e08e426591e9109508e611180ae80f701ec14d823909a6066c2618f1684730a74178407b83d201ec05787d9044a212a0f4cbbd015d06660cd8197047101ee0cc807a827304243bb40e79afa092471f40af83d202bc0738a9304e204e41cb82750ffd039e0f480e715264a2c99687d881cf02bc0f4819b032e0664945910f042e19d433d817d057a0a94425883f05ea039c93b82df10161b2442842a5854a07a209cc139032e066488788da815f02bc0f48847054b4cb49454275832e06648874271815e07a409c8271029305243fd4271815e07a409c821f87360e6446a41b79c6a39241248d7282930e543f54139818a15bc10f40af83d24a2c33a916b03d24a2c33a80af0949039e11381b6815f07a4549928b032e48bc0cc910f042e19fc8f0819b02fa19ec15e8675003e004c229853d08324724237842904ea0a94056837703da082415f80af11ca241c45987cf10460aac48040af83d24a2c0cb8199221e085c33f91e1033605f433d82bd0aae02bc45b8271103102be0f6848903d24a2c0cb8199221e085c057867f23c2155c17380e7106624a44538915031204cc0a485cd0202184c2bf912881cf0b9c24481e9251619fc8f08199032e085c0578557221e183c07388e911e2207c44b81390d16062491340e783d24a2c33f91e1032e066488780e70fa2209c48782ab83120aaa073c7ad01ce04e43b088150d964a12152c8070fc61f9c3fb87ef01ce1fca13ac8e11126232446688ab01ce2342138c88f115e22f446182e90b9a1a2c3de4149831209c447b8149122909c609982e703121224307868b0c7a1ee43d8873102f21dfc1ff88c681cf173407341f79fee398412a8f3283d70b7c0cc854a83d3066c0cb81e9047221ca0f4c77d04e207dc0f4887709a6066c0cc888703d608c41aa828d1e523c7c7768e2b111644bc16f8f2703ea2152138c1e910ee0b0c162888b224a204a0fbc1f711161a6c0f582f683ef1df42d7888683d3066c0cc81e9056e19c417981eb853620ea0f4c2d310aa0b5c445819b0332206c40984d30046130c009887d0b8603ec07985b31b1505c6320865f0c7d05be4a9894b083e253a0b6c2b9056a14a496741578bf217ec3424155a2ee0d2a0a9c4fb09be14420a0ced70f6a185c37d413788ba119c2318b2a81ff1a7498e40fd84020ac2066cd0f1a6501ee2a682088043118c9c44015802a10dc400401b8e324a9200ac01506060c1403e833e802b03fc30c84490036054c4248021099e0c141838309002a11f405580cd00f61f2c45d88b90fd204dc0f4869108aa0634547903f20623c443d788b50a3e1dc43b685c90e9a1d6c20181710886184407e407b802a03fc0558021099e186c03d81e6819b053c07f801b11620b6c4d6401581fe18642248015019a23ac410845911dd0336066845508c620a2066c82b08ba243200ac0ff0c3211240a98849002a05040aa8af106321ff4415890d110211e409a8189090a055c44f8417020203320abc0ff0036112401288ba82ab212434887af22da06343eb41418892054c42488eb10422a24477401581fe18642248153002a04dc0aa8157028223ac3f8882111de19741e08899004b0a44012415782aa005409b8153074e16c40a9844901fe186448687710f4a1bac145802482ab006c547827511ce2a3c3fa8825026a03cc2248479031a441a09bc0ff0c32006c45888b9074e2a3c45a40fd8b621e943a3815310920be409b402585ae454200ac153002a1dc454788e7104a16c401288e6802b1db43ad87710f4a1d1c3a680ff0c3211240a9884905f21724200801511de1f4c415890d0f6605bc28e865f0c2203f409bc5ed07ea0fc427c84dd0062459207ec44911de16c40a9401582a603fc30c801511d620a42d880ff0c3223ac3b880258e8e21249b94015826e05543b888490e9a054c2e4840303d60fbc34880fd0f4a0c0c1828801002a159c0b68156802b054c2f38309002a04846f640158516009400a80fb024d07ae0a988490e8e0c0c184901507e603c480c81578b520c0c18283090bce0cfc092832882ab1db43ad88490ee21d340a985c9080605c422186110882147420087a506060c243f8882102aa402c1cd839711e616ac46541558f9a054c34885c910920be4273830d0e1a1dec27c86b50be904de3b6875b10921dc43a681530b92100c0b884430c22110428e869108021e9417c85ed09f204dc3e6815709ba05520abc4d109820c0c18485c1203904de42481530b921dc43d286910e9a10042f684f90eda1d6c201817108861844220851d0e8e0be41fa83f100621374188870d0ef603cc3e440ff826e03fc2248922826f11240fb815702a616b434480ff03d6122409b84d1098216ec00d8305060e0c2445d8af106322b9c48693fd205a1ec455b8381207507de183830303ee114c3d141f783ee11241384275860e0c2441c427182ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd241f58b7d07ba32dc09182f286930f545c082e18cee19f422982fd0caa0dbc17042fd821e0d2417e89ea8693122c24681370692115422d89f886931234245813713ea11844f842e1821e0b841ac836106920d9e1b3845d077d0d8664d83d306c10efe245848d0922277c2318ae886930df41a483d307920f4463f8cd10666319a1b0cc87264e0d821a4c34907be0fa41b09327196e31c41998c528693330c1a48c7e86cf122c246849113c211544ef435986b2327c9938cb306c30fb425c435987a632ca170c10f0cee0b841ac91c113610d6633b848d06b211648e08a4a86b3043c17e89eb0cfa19dc229865909161524584848d160210ec15f82d715860d64248848b15ae156433b84810ee64dec5858ab50d1e19ba1acc48b14990bf6087848b091a0bf44f289e685fb122c24692ea85c3043c64d8ba304d609545bb936f17f9043e08782e105fa326c291826b17450bf6170810f0a4614741b7835908a60b8433b867d06de195417e80a3176e2e9c5dd862f0a020d821acc26b0d9a07d467342e1821e148c99482e107aa0fac643836918a50b86605810f057e0b841b7865125d22e8c2d084fe85c3302c994851d06b212941b381fb26824d2c170846a86cf043c2918ba3176e4d2c1b484bd099a2e742e0803109c61784189870f010a1ab4021851086c3302c245852886b3302c087851d03da0afc314846b26962e8c64b81f517ca474c27f410f821e0d841ac810f06ce0d1c051848d092213f456a898b072e2e9a1acc10f06ce148c245848d160210e41ac836108650d9e29183d506ce0bf629182fd09ed0d660878347265213f2087c5230916123408783bf08c2116c12f8a5b0a460f5429e818306b10efe291810f07aa14f4605818309160efc170825f06b2299a1dfc10f08aa148c12f852307aa14f46058183091a0b84530835986b20a6c2a582fc821f043c29180a31816122c247852905c2264c57f850104d6097c0c68707077e294a2a5d329183d14a61708b0c821f148c053809d1816122c24685291602097c21c8a4d091e122c57d848d16020b5456185d3156a0a3c0879159183d14a631485230146123422b850117b2262c135825f031a1c1c52583bf8ee60efa291c53d0971129624682e1160d0efe245848d0a450bf629e848f091a12e41f683d507d6330c6338995077e0d241b48375067230442c98c7f193632cc6738b5d032a0bf402480850a320df426c80430949148e5858b0508ae2c4a28ec51d0a52116c2918c0b091602ac1708a908a7b058460545298a46122c24680ab1515148e28e8c0b091a118422a82e105ba2a3228ec48d0a3a02ac53f451d8a3a148c0558a868a470b84605451d8916115c0558a808a2b300c1fc8bfa8a2710e458045018922140422a845715ba0e5c4c94501891a1244280839716c914064c58461133513fe6188bfd02c2094c5bb44fd974610e45d444c1975629545b0447b991610e465b4361891e1234993899527d20d82237c255172910ce661826b175110a62148b57171510a630486da82ff011c024817e861f136c26f8bba853310848b642398b66119c31d421f9abe09ac98b41eb872e0e6458441e9a4aa0a64846414980620c3a086c4c1021a1042009c1490026158c10f858d03d615340f4421f8d4a05220f5c197273906661358d8c829305243ec819902921df440187ff00f602bc111828f0fba1f8c16f82d3100e0d543f3419982924c6c3ec4149829202bc1128199114105263be807b015e0894110892510d20b7c169892906aa22f200fcdf120f23752009c21f0292004c00f84a703d60e5c0578221237e21920f5c21f0026052400f80af044246fc42e401f91b60e5c90d8918802705243ff92890026201c03d85150fce0b4c0f4401382921ffc03d801f002607ac17080ac8293087c0a4850104724724403423980f60afc8d2911908a611ec237843308521fbc3ea87f71006180c3f9421f89fa13fc28987e70472087c403851583321f8c1aa88030ee61f6210fc21f0fb9144e27e8501844a02ba27fc4fd015e13fc11280af04461f7227fc2d300f513f627f91bf09f913fe27e928903d113f603d80af0ffe13f4416822105ba21a227ec4fd12321ffc03d80af044221a416f82d312521b2445e44fd894e1ffc27f8929228213f4425829d051e22f44928355114113f603d80af05a613f227fc4a70ffe02bc10f84fd844221a210fc2df00f5052610f814883cf0fc4094405b80b62cf204cc0990a56079a26ace6704ae38b2269c18d275513461cc9090899f137c01584c98092033c86592d0898707ec9cc44c1881e2d442ea823e894b4b04190449ba4fa0db4573436b8b3e101c284805d23164fa40a2836a89331b9427f44978a2a12a428940658052019223ec50127e909b63929172802b00541364479802a16e223ac0152465076e00a81da88170054205436b802a0daa224c0150c39051600a8144888b00549f9413b802a04ea221c0150c2904f600a813c888300549df443d802a4d52211c01526ad105e00a8c24880b005493d4403802a4762200c01521e90ffe00a914287fb00548fe43f3802a43aa1f8c0152135044600a8110804f005401343c7802a13521e0c0150e5e442492743bb8c5e12aa1c9c5b308c218ea163c18b058d00860c58020864f0afc193410f89a6043a1c0c29127d9) (ReplayFast.packedGroup 6 0x4bdc09284151fd2050c7f783f901ae083c1048f0303de28221a4c19f02ba035a034c41500d2478a190c321069237bc1f48dd086930f441e98dda86434edc6fd430f812a035a17ec60f05920c5202dc5d1085a181a005c00b00b50b86005847c82af002c0ab42ad8016168a144c00b07810a1e005844683bb002c0ee427980161d22117c00b069d0756005827883a3002c1ae40418016010209ec00b0279073e00590cc839b002c9ff41af801641f20d0c00b2815067e0058b5a832b002c863418f80161002075c00b01d5061e00583fc830b002c8c641838016435a0bfc00b22ad043e005859081eb002c85b40d980161a1206bc00b030d032e2368a50810b04cc307809681070df4024873d074101962c0843280c312dc258835100120c82025c39b1485011636b86ad258d010e26385c08017032c0228123032a0bf40058b6101b22eec1ed828902fe0c042148045091a12440308339030a02145ce8ba7171a010c187803117c20644025870d0d521dec35580830a2e33541b18ba280c3002c5b0819505fa2eec1ed817f021e06bc59d80490052018435b86bf0d561c5c5b18b9d06ca02145d392cd1745018603080cf174d002e005826b0971002e08781af06e6065407a808502fe2e2c06b916717c21c3438b86bf0e1e1ab40c18b5d21421aac01782fd01b2063c180842925da0614032800b19aa012c8b986cd039a1aa20c1c6ab02fe13ac0ca8b8b005e4b5c032417f808a035c0ca848f092205fc0cf918b066e002c04284b90306010c187826b005e0ccc07a9167186a1e9a0bfc19505fa0c040228c0b17760a245cf81a116c20cdc1ed80d9010a2cec187817f0052073c38687a706662e720e7c1910d52020c021819121421dec3548b3305c207441058bb70dee2e420cfc19516e609ac63f4183832a2d741358b3881eb0654633826b16e101960cf8b7a808b043c0d7818303aa04a411780f50abe073c0ea80d7032a01946088b9318060efc5fc8045079a49fa117cc0b021e06bc0c181d5025205940e780d7032a01942478491063608bc1b2803f01f603846088c030a2a0ea41e68ad2845f0c6c1a041cf80ca043c0d78c05039e157c5bf41d58196047c0ea84b8833f06540cf41d58102065433b86810c020d240e7c19519a209ac5d5419f996609ac5d341859816032c0c281d4832b302c0878481035d053e1e592ec81eb043c1b981ae81af0e94994932705f9032e22c80cb185201945f8810f035e2e54135855f16d1032e22c806517e2043c0d781830d0216840e7819f050e423411e845d172a194c1568bdb131213c42768c1506c2309a032c45900ca0944127824d17762e5408781af265212e40e78ba902462eac1b98b9d0796047c93f8b3a80cb08bc0ca83ab032a094c22c8b95032a094c06b80f1045e043c0d7848b091a021421492f12652194c0e783b317520f3c21d80cb167600a402380650d761b0c07a814f08fd032e5cf810f035e4ca45d483cf0ca6010c65580cb173a12ec263803109ba0c4c2de870f0bc21ab42884195845e0d6425c810f035e27b422c819508de30a20cac22f032a095408781af094a27b423d44a5821e0ddc0d7447b810a010c67381fb023e0efc5e691e525910656993819517521664252810f035e27b45dd8085061e11ec08f8b3a894b1164260447b821e06bc9938ba90602010c2f285110f0a1e343bd871505c22f8c6658bb686b311ec1ac8b9888f711646098b6d024630e408781af264e30dc0e7837318560f2c08f927f16850d26245848f06920554236c70b14c91166236845908f511b60e7846d0516117408781af08f61206329848b091a059c23f447b88f62eec1318b6088f7097c1308b8a88db0a2c3408183033e0a1c236845988b2043c0d7847b04c2157c608447b821e06bc2af8b9288db0a2c08781af211a27b45b38b93048a2e6222ec45d08da2da412c8b6c88db097c1328c1288bb2e542368b6088b3092c1238bba88770fe41b3871f252510ce0fd87de86b30d64621824d18210efe5ae825516810d9e1fc90e886c307d49cc435984aa099c5fa42fd891a123c214932508662df2144c5950b2e0a245d442e18a32146c5d18adf17210a264ca8b92821f0a2417081cf239e043a144c081021f0a24087848b091a0bf20f5c1eb15ad0d26245848f02aa294217ec9b1149a1164525428985c20d6417e83c907aa0d2408783672652122c2468085097200fc07d9333003a0a246678369194611ec2bd89f3164d0a260e7819f0d02060c27881e905121234248833902460ccc21b81c50b8213341b18361075209cc60c8c1d06fa305a1d4cbfd18020df45fd4361891e123451683a7145d0d6617e83d107920f5417081830d022dc462b8123182a073c0cf8b9d050e42341238bf885fb0b8499482fd18a60fac1ee8b7d196e04845a78085039e4ab45d942fd85c24ca417e810f06b219dc5be803f01f603846018361196e1a0c24586810922327c1d4807d023e0214357860718f2307a1d4c2e12652043c1ac834916fa13c401f80fb01c2300c1b08cb7193e125400c8cc10306122c2478491025a0ea4638933306620214263857b0b820a8453143a986360d0a1b0cb7d0246307c1238ba886b30b84087836726520ea464f8369190e0df41998c7086930b84994834906b20dd462943598cee0bf417086512652)) (q (ReplayFast.packedGroup 6 0xd4028807b249e04ec14e42bb9cb6160c1058e070d8a12e2116c08100a20bbc891829127ca06ea0fcc6f10459063e15d8bb2802b13b400a85030aa901ce21e82b880c700d40288288809f018c0fd81f900e63b4c00d820b03f207ec7fc84fb09be07bc78181ed1fc6160c3688c930f0a351485091731f9e013c19a83590d8a3db2039c07303f607e40f780631e06006c0c7820f01a5063e1078051031e371c1a7825f1ef901ce031858b00e5060e046818300b2063a039c06303f207ec7fc8fe30b06137c0398fc506e63fd40d18d450056033c2648fcf06663fbc251847883470cd419c835d1fdd01ce2c181fb03f200cc97285010e2e13e435f8fcf00e612a46a24073899e0012031c01b09fa15942c786710346189403990bb02fa0ae41b781ed011a460c1ba85730a4a07e4105854706ee469c23a81c300c63b147e18d3509be324a031c03325ca1c5c35f84ff1a863b447f080cf008e018a27fc50109ea13ec99f8d0d1d923b3c7638ecb019e10e44a6447580f600d492784ff08e908867bf826b1b4901ce27e801b0aca163c33881a30ae607e40f6836f06ea0e3c14382211a863f847eb802b019e020c0398fcc8443137c1108fbf1a6a00ac26480731f79088626f80330a0213d427c85171f92088469b451780ba4e4a143c08d0c4a01ec01a8051004e050c15c80e5050d0ffe03d83fe89fb006c6c284fc88df11bc7f243ff8e8608742a7811d07fe16dc32b45158aaa2b641e3869b054d140e32381cc89fb07b40d183750a4a006c27e85030a2a448c2aa4515a45e12ec0ad821d01824e4a281c37509fa006c19f850900ba0dbc1c7939289fb07b40d1808d0c4a006c927813f09fa130227fc0e102d113060f6924f0e42130227ec1ed03461894046924f027e014426044cf837e0bba260c1ed053912a6067806688f312544ce429d80f6493c20186628443033c88841e1a70a140c0eec4790cad068e0fc81ef1e02006c5df84c10b06082c01992e50a021c5c27c86f11df608b40678d1102db020400240d1808e00b403186b70d7e428438b81a309521e1a00dc0d103ba006c17781ed0b1631bc14e91f703c207c40fe8e271a123a4404c92cf011a078c74284cd02da08840e1912314d6028c6234221819209ec26a85c51cf635f4014808283c3034414e91f71dd6077400d8c6f05de01ec0f68e631a02399426781f31c2e4b3c04681e3098a05b426a8e07044243ec0508e5505ea002c0f083330ce6318a14ec1dd003631bc2c582ef03da288c0e1829d051e047495184cf03e207f47138d091d2239ec04c80cf1d0a0e2c96244cf803607740f68e631a02399472d8e57019e07cc9ac8e17215e13fa068c1dd003607b42c58c6f099e01fc00282f50cea1d5c06881f103fa389c7488e7b013213f474240d1800a077400d8c6f0b1607b47328e5b03e6385c04c85111489006e00d8bc1099e07740f68bbf23ee47a489182f527ca19c4350836f06ee0dd4227834509ee0cfc87d8407257e03440f88e251c4638a49e885830c662c42068ce631cb2398472e858308720f44581407380ba14249c9401b9782133c0ee807b00fe01ac0688073000a2efc8f480a306ee0dd404d836f09ee009c07a801b03e238947118d650b0605444da401b9cc6385c72c801b1cad144672c837d1cad140626e8c5e89ff026472c44f79caa07c470c4221808e13ec01684dd0441133e26584f689730dd472a43b3852a4a8a1c8c26d19a90886649850f0442432a0eec1fb03f20bbc1c8828f03ba070c95183b3178235147f18ff9099e3f3a1d9c1ef03f22efc7808d11099e3bea0eec1ed05de0e4414e811d03f607e403d803500fe06fc03883b301322f04046854106b2078c013857502760e2c07281dc876707ec0f781f91e062efc7808eb306de13ec77e84b90da10e460fd81f903da0e4427b80c91dd647dc8f481cf15b6035c05b84ff17824c146a28fe31ff23b4c01584df09f6011c86583b289ff07ec0f781f91e06344427f92d906ea3acc9988ef8872307ec0fc81ed000a13dc8f480d105ea19d41c884ff01322f047ec8fe31f9e0df48438a4489ff07ec0f781f91e062efc7808efb06de160c77e84fd86fa291227bd1e91445135613d92a289830dd477c44b98f0a1e34355871519aa3bec19a92e51df112de1318e6680371374968837d00361e12258c13b01ad04d60708026812f04d430680968943062c94085810941129682884918afa414a247c013091b0fc409541e184660784013448b84be098c74944818c6a18cc82d447d83f607cc711447b9d16413c12a8f5688df09ac6df446d84d63fc222ece911d1a18d472d44598d8209ac1298f60888f111c12f82471b2d111e6d682531e4110a63568496880316cc210846120cd0ff608380d6878314c426a8d6a83bf077c0a391df04350efe1ee842482e316b423381708767421c28743ab81da169c97b43a989b6427a1aece651f9e3fe41b98ff506ba1e3439d8fe306d2421c24a8fd906c30df41ce435d89f21b447f14359866e3fbc19a8fc51ff20d644f18dc6809f023401a807b04be371c026802701c2091c79b404d809e01ac026818286b30d641a78ed286b30f9473284eb00620c4c38786ad09f6143c8438fe2869f39940df82531e6e09ec84c8fcf00a206ec28384c7036a3994129825f1e6e3df43d0823d21da) (ReplayFast.packedGroup 6 0x60c10d815f21fa29dc4ff85af017a005401a814306ea0ed42228291064a03b49d987bb22d214141f58d8a8307468c63e818f023a15b487e884e815b00540f683b5015904f609e80af03da0c943be8381023a038410d803b059904f60f6877d023a476c0f6801501a202bc3be811d0436086402a81bb0976131c05e8181027a29dc0c183b5024e02b417687bb0b8216c40798a8505aa0ab467a8f0f274a08420c1c01503da057c34d86450432086c02a82ae82bf4f94381940682b701540dd413da3ee0742057c0af03da1df408e815b067a034400a813d05aa449403e89ff03da452453b801502ce1e5496f93e724121eec20082a6827b07b4057807d0efa047450e40fda63e394a057c20b015e00540f6877d023a03f421582910702041c0d882f7027a060a07ec1ed002a023487f83b501fa1df408e80d105760b540af8795098a133416885df01b209e45e891c515e50b462179282857707b400a80d1011a43fc1da877d02b6047419e8a7701fa1504006921b05761a6c16b80d9055e1e5410e84c5099a06042ef842f02510aee0f68a8513fe0a7415382bb0a6a28cc2e5828d16921eea108c0cf12a107960f2833e80e739440398db483cb0d14216934682b700540ad86450c9a07b429280d10a9e0b5c61e8017017a072410580af01b2087409d85070375056e2d281ed002a018c06893e50a7e056c10882d5187a079405e862101ad0846068821113fe07b43be8a770a5e2a1490d82bb8b5e005415f82a7053a11948ce8174842307b405c87430422476c0f680b90e86005403180d701a2082c05790ff27ca108c8ad42af82fe06ea153c94f044e298a14ec18b0312253a144ce491c8a0df4723410da1da0432035c06b07da0fac81581fb1ced01ae23e806b20e50a1e1f5832084ff0c841f79168845b02b48a981ef03f601ac78e41fd854e17641e341f98b9607ce146927283e33d0c1298dd883c31b0422c90d91d4907764c9899112d60d544ba418fa402468a0c1c69b05c905a6170910c82a326041ca898c829349ac541414382ce287209dc5db0bae0f1a068c29b26ed03062248145089d02b66c4934e810707342e0407384a63c9a035c3ef07da408a031c2af012a30f2030c40901b1013e3c7850e8053141c13f401b8cf219fc2964015a3d2006c00a802906ea0184027820b00c634047328e071cb6160473184d91925018e1ba820b03fa342470990b1008e033c7568c6f0dc500a600a802900c2013c00d820b00c607f46808e551c0e011c6578be880c739d46848e1301a2033c7484029802a0184027801b041600a46808e551c0e396c06780d080530ddc0f6801b002a00a403083ff02fa018c0b481c303da2a1417a82d10d3627fa031c3ff018200a48a5807b08064852014c0b907fd005600d8d85002a0184027801b03da018c0f881fd1c4e342410781831afa01ac1b483731d0a3aa40148e91019e31bc4c7808307c239ec1998ea280d7018400a804f00c607f473a8e911a12033c7568c6f067e063c284805d06f64e4a031c063002a0184027801b00f607b46808e5b1cca033c0f985811c2e083c0c18d6b00d60c5c1b48373131e0e3c73083ed07c226141ea8e671cbe14441b58e5c80d7013c0308d01002a399472d80cf1caa138c8884063802a0184027801b041600f403181fd1a1239d40fe8e91019e3ab46378bb303f21c5a031ce551cca138c72d8d01019e444472a4015803607b4031872f00d6083c3128015015a0ddc09f818302d1005601d8073002201ac292801b041e07b4031837500c2013c03d836f06ee0e3c0f6833f068a14248c58015080e454c3dd81c70a2a12fc97b832680e7013c6b5804f00c20dd472a83771cc20fac72d8d01019e398c2c1898e80d707b400d80630e5e0dd4030804f177e086c27b836f02fa01ac05682cd06ee05a4071844b027607c470d8cfb1c4601cc70f413b9a0239647308e5d00e7033c1e88439131501ae00d9199009e0dd427b8061007601ac0f88cfb019e00ec6b280a706ee388c0a883eb127101ae1b78e171ad601ac1bb8e6080d739641f581490e1a1c4c38c8759254a1c8c2888e5d23160fdc2038e5f092a0efa031c07b02b6047429081e080c3013c00d81ed00c207c40fe806b00c6162c8c18035221e42ec0be85410aca1cbc312837708ea423c2c7406380fa159403d813b1c4e083c031406b806a006c03d81ed00e6452c035801b00e601840fe804f0416050c7488e1303ba39d47568c6f0d89077619a83691cf60e44742414383da006c027806103e207f4039914b0286493c312813f0981050e03d8e270432056c08e85210ada050a039c07d00e5050e0ee938480e7014400d807b051201ca075cd6904d2394a039c06103fa07c402781ed045a389a030c2870b160182035c0b900d64abc10e8027028619ec0394061809e018470382871cca396c00d820b1cc6160426c84fb0a1e1b143c28e5521420cd48b98e5680c3013c731803500f6013c1438e6503e6385c0468051004e006c1078e5b0b0207b426c829d019201fc07580051cba497472b830109f20aec72c85110a3223641d087330d561c64030877a85770234295914909360d8a14ec07b009e0a1c73281f31c2e014400d82898422083c01a81ed05110a1e027801b03da398c15d822d0aca163c338813b050e466a09dc5650e5e))) (q (q (ReplayFast.packedGroup 6 0x4e6423e427d84fa3cb2245c26504ce376a23ece551e5609547e341838306293222dc1090826079633981e484f327e422d89f083ef09e40fb4479849a099c1f3d3991e890946685825119f909f613e938a84f309e4755824d1ec909a613483e704a21b821f3cf61049a3a92134cff11e62095472f41e58cf219fc0f241d183a20f9c74982691ae50ae615c853a88eb0a1c503446f838a058222cc4671365108e4a9828d1285104628d85191df90c3e3488c830d2217b2048c091061d00460088cbc814f029c04e83f088130464200c1cf24290e5e5158a29050e28d21a9c9c712620e5c4df41e3929e24bc4aa81e312890c4600a893e80cb1d14032426d84da0d4a15cd0d1062101ae035820105710b6629c819c82c345040b0417188223c820b0c161025e0bbc00a8a0d0efa14bc0788a11140e05c44d4862702ca284c2df840082e30afc03f917b0ede04cc3cf8a0302e243720f9c03f033d05860f9812f02c207cc313917d226642ac16c85bf00c2108c20441f38efa0bbc2c5917d21e6440406981f288a3441450941f3802a28345088a0f13522804504893f083e4fdc1cd87710df207cc50982d714060a349cb41f38b96062c0f94227844e254a224c5b10e0d06ee0848b51248a06ea222ca11051a280221eca31051a29920d7c1af22c110b61338f7288233e9c12a8e48881f430484c840f0822141c71844238aa2397c12e8ea48443088472144099c9a3ddc1338fb6823b04dc230811c880b094c795401fa0f2007c1f08af4803f41e457b801e85db133417643ff87f212621f3c26727450f1e8af93c087830f341f38d74846f08dc73743bfa05609547a143b59d2a35dc1ed8ea48743409412a8f3e872b19242c34327864e0f021c9c2ad1cc50c866b583e51ca909de7e3826b1b7108fe2b79346828b051422840e9a73209da072c0e501d107ee0fd832107da08fa1c8cdb31c9e094c792437b89be337a12bcd711d0e095c719436b802a4c8a1aec01527310d6612f8dce869f09547ac433d87360862196ca4d149e0e6c4a442afa0264e64749427d84a2099c71a4153875a054a020c04104fa06120d0c1a1055d0cae83582551ebd0ace2f1925c84870acc961824285ff176c8d842ed897e1552170c22514290b464da8a6b14c6078c51d42c78f0229a2025d2fd0ea24bf4268804a85774b6428482a4855b0ab4132824d1b3d0ab679a82531b8901367418f5104a6377a00bc017009908e6167823885331a341c941db897a076a115c01521bd080e00a822a81431a3c05041df817a077a03fc6910531018e101806280f32a4c009407180f201c403f8013004d0a9e3478584851f0054376419385fe064a143c2c524690a0e13282671b6d09fe6c082531d6d042e085928684f3099c1288e3a847f0f54143901c81d303a406b422d848e3d5a0a3c01d028e4d0a111c005067508665188a6714ca0d5451c4211966a370472f82531e6107f65568a9515560d5454c41118222104a0fdd16904fe45fc19041ef814a03fe07f8b3683cb07f406c40ffa39600549448a13002a4a248f480ff14220a44500835514060b544d482bf002a129c5068999140d078e16482c683a311bc72d41cb87de0f6c7e041b189c64f6429d41af86560cb4060418f828a112a0c1d26f1361057e34e86690c0d050e2318461137104ee15e82e4823b11544fa40f587e2009c07a812a82174bfc24582611bcd032e0e783b4819304ec8c240af80c23c52050c6910d122cba04dc4e709d64e1c758406b8c3e0af2027c6790a5900563be804f002a01ac37e405b8d42016a00ac77d002a013e0f6810a802b026c05080a3009e00540f68eeb01a602bc17b86730d360a0c14282e504661012057c291009d02b614781c6809f013c04dc06b015d013e3be8015009e01ac15f81ed0136028c1b9837506d2486c8fb8eeb01a602b434d82d72382078c0648a3b14d2298c4da8ef1149d02b63be8015057e07b417291a7015a032c20c8129025a03c414d8a6914ba298c4da924d149d032e3be80cb025a0a2c14d8a69023a298a065c77d0b7e10bc065828b0536048c4fb8a69023b26d49b38a6a8197071c52e8a63136a29ac527813114ad02b60358015057e07b411180c9015a070c51289ab1442289c50f868f26e21282064cf0f18de16042c181ef1e35013e035804f015f288c033c29b038d01860aa80ca809f01ac00a804f03da0b5c04d81e30d360bdc06491f71dd60cfc1a28adb0016018456680af0efa005416b869b03da0474156939313c6444425d84c70b82072a030c69b0c8a150c170857100c243ea027c0a3002a07b4172815f014647dc19f800b1dd62b6c04d804f0d4217740f2869901b243bc3118ac6809f050c0af8acd03da47dc19f800b1dd62b6c064806b030602bc9c98067222212ec26384f50b764fc435f90291542013a0c1d1f7067e002c7758adb259e13149c9415f83da47dc19f800b1dd62b6c9f29392828701ac0e192a3067d04f6959823e815f344c0fd92ba815b4d4426281ae80d716940f6806b039204f40f69125015e060c50e406b83da0724057813d01a2057c10d80bd043207b40c18015015a00d450e8143076a0b549f3877d00d6456c1488325091e43e419c87bb0b7e08b2035c1ed14ee12ec26391810b7a063c19c806b0f75063e0aa8f1482bf02bc09e80d103da) (ReplayFast.packedGroup 6 0x42bc13a41ef84ee3d740f780cf066a348213bce411ed2137c00a8203a61a3d120f7ce41002a0f9c7208f69002a07bc9ea8d2083df080c0f78f6900fa0ce40df8f5d1ec23ca430285830bd6268a101c1ef1ed2080c690807d04ee2542101ce411ed200545e690e70db23d3437792d91eba082c2c1820283df00540f782ad237e24fa156c1ef1ed200541568d21067206fc2c58f610c0a3ca40b685eb12bd0ab67208f69002a4f52078c11f2111011626f804526a5012602480f08503006c20442778b063d7213ac3691ea508be28d822a844300545c441d59406063430793ab140d055e06c815723ea0fca088d1f50b820fcc2cf81108227044c96c8476834b1a8c03840bb891602ea023c04701e1060e27282d88287071c0b041278af60ae205fc9c1017e486c4e340bf803624c42498127017e0e6c4e44127803624c40c68493024e1064210841b1396270c2e8813902120cbc18d89bf0166050c4e682c1272a15644e4829f2629050e2e881c9101e1a5422180d8824f050c4de8183024d050e0a185691391060e0a189c90d2e072499e414383062bb40a1418380364cea0a1c01b0ae6049c4de8143243e2a120a1c01b126215cc1104127939a1df44e5801b126206340fc40bf83de07241a989c7017e0da409389c90736006c49840bf938e09d43738931017e0e6c4e49383024f271c0f783530ac6050c4e0812708a6115416089c50a924f841dc4127886e272c21789c30b92271c4e084190ac607bc498818d27b61db43ad86af139a2d2414581830dce291c0c080bf066e48540934183868e0d5c4e2860d087d050e1a28081135104f609e86931add04f6531868f14c904ee726835d1f0904c67d48f871f560f2c7d841298286060a078c02b21c9034e1ba83730cb502ee13b8e54817312ec25f813c815f1cec1d140a38b0641ba00dc0a30035019e33285ee80470a0417f9184803701f400d80670175006e033834506ea00f405c8291053e006c03d806721fe446405281ef01a63bac8fb8cc705ea46dc15b8673027604a4057401b80ce02e414890ff22320a7c1a280a506d20dd401e81ef057e034c77591f7198e46dc078907b062e008c071801b045e0d7c00a81308037019c0f780af03aa006c22d40af815e0ab205cc067068646cc05c829682774d440d2822e81773bac09640b781c64a5a05acae50c0901fe1e68d4a80cf029403e843700fe127417b82ef0ce2034c87f91f7016a02dc05d91c5007604d40339393098a4d4409d41319352283468f845080cf01fc8fb806705ee19c424e914106d20dcc227842f002a04c203fc06705220054145841903de284450389a9141e280434785b10b9617c43d4877500fe10d450642c18582118c23089cc843f087c7b58eb104a6380204dc09b222901760cb805d004d0b065488467138d0976160825d13510ab65068a07135228445048d1f088a062c22441319426281c50689a9141204c450540438976010a128c251049a099c69042a5880a39520dbc447036d088e15686f50725087626f84db09b23ac20bfd07504aa3d9a0b4cd071ac1035e753907104aa3d8a04ac0d701ca0252086c5cb12d9018e51d8a17044a2512020cb51021900a601480810052070c01492ab06de0a52014c029024a088a014c16d039203fc1a2842f058605b419f82cb0c9a19140148cb902d20872014c17f25b20174152802900c60102165d123058705b40e4816d01fe0d149f2833f085e32e4973849881ff05b407f42c185960b044d74243a09e3a2c1308f9e8287050c22c8a6682db081c0b64213932e04ba0b6c54d06ea05b417741dba1ee46142b0406b8c3e01aa00fc419003d025604a824280f301e40ed419b8a4e084a09ac19b026909e6344862a812f117c04b41eb80760d220a4c28b02910476259811d04f105461b881eb02a105de0bb895912b60e6453d4283a37a0b1a0f5c39b03d509761618a02844300544dd82251391084e109935081d703ac24d8221096e35aa110c25d04b635fa075c221050603aa216c42d0a8a09741308e5a891f123c51f82c3137112a69cf84a9274110b62a2842d1c9112a62f485eb20b1127e19c81c68937097c12c82611b9111b6072823a879f11b440692791aed0f061e08e9d079e35fa236cdc108da397a23ecfdd1fc217947f24295837e0a541c7829708f9030e1c792d9018511f61c5838d00aa15821ebcdf120ce0f6c82e41e38baa44e20b6c1e3024a05b419d421783b2085a0b6c16d03c50cf66eb82531e8104a60ea812885a3289c535822512a90a1e6a782551a2d08666ae83d71ab1078e24d81e2841b4e646bf41fb841a26da0f1c0a505360a4414f81fb05ba0b4c16f852f04320d1420c82d1067a078a10cc29b05220a7c0fd82df05ba0b4c297828b043211f41a28419050e078a1cbc14d149907ee052855306ee132c14889e318820744193832d21da07ea143c219072e29b4528828714790e5e10c818d093e1dc43d293f10be2172c1cb44a7935e26c44dc82871365050e0a18182842f0b3410b42e185c228ca250c99f134225bc1aa8978893710d41a24499a21a0872016c02d006233a21d9c27b25690aee284805d054b0aec152929a852f0ecc0e140c3871a0e2c06193c8834f069c0e141b9837a0a5c0dc421b859a086a247c2cf058a26ba23ec0a10d1a1a4c598447988f2)) (q (ReplayFast.packedGroup 6 0xbdc33991850cea08cc21580770435039617b8673230a031491580e503a905e617b869b0efa16fc343914101fe006c9f881fb032a0a740798a53065a05e2085c2f70d361df42df810a82f305e451b41d585ee19d433982410476131c8da91b100a201dc20b417b820e04f400d812b0832129c2df93f1053a05e40ca80f3146d05e6364839682bb057417b869b05de0afc3be914115820b5400a8a0d14260754508415d85ee1a6c3be914105de006c4a9894f12aa05744a286c9125e2b04188415d85a60b5449f8bef125d03e6536828d1469036e044805681b300ac9dd405984be0d8202ac05500b1004600d82d7224a168412082df0021000e001827881ab000c90740cb800605e2049c0030efd023e325864301b1022e0918121038d021e07c84b080af045c0f5400385d60ba40478057010e0b6c182832906120ccc1bc800301260bc404583d106fe4bb412c801b023207b406582708127015c16d809306a6097c1bf40038652023c02b82db06660de418280870612000c04980d505e2101c1a983c3036d0356045837f048e0dba043c0d5010e0ccc1bc40d5811e015c16d8305065203541bf808b05e2101c1e182530619035618589e2811f0d2c02b82db05d60cdc174408b87b20ec43d3408785b6015e1828057010e0f941d6408786f2015c243848306e60c641f084250ea60dd41b487190606506c17c405786fe015c0bd84190036004c043808b02ba002c201408b80ae0ddc1bc80d50631021e0498089011e022c1fe90ab211a4af41d78373010e314406d8bf6875f121424384830896128c58a417b85d60ba202bc3af06fe05ec00d801301c600ec1758089004e015c174417b876e05ec0f543b78126167c8559154875f0c1401983af05e10eb6243848307590ebe24384830796109424284870ea61d6439f8713095a0eba1d6d33723710bae175837906524a84355870d25ca0c12175c32925420dd41b4871d06060bac17c436f861a157c18c40dba14a036a17ac7550ec90356243848305c20354178874107920bd206ac03f090a121c17084b501f60bc418680d52821036e2cc80db076d0c1e26e831285d71ca4a0d4087811e0234043409385d60c1c049837907c60fbc1b7409386e6024a183c093060e0dde1b98378860f024c175830706061384182803306261c3438c941b06da0be2049c2eb060e0c0c18c8377075a0de404987690e260ee21d6c31906ee0c1c18182eb06d21d8c17c4377860e0c0c175862f09c20fa41bc832906d20be42be8c44810f2f7c0438c4886df0c141bf82db02460984184430785d60eb41b7837706ea0c1c17c83790632021c1f487190e1a0ee68dc8304875b00545e08205091212141b7838f14f218941bb91a6835b00540ce409580ee01bc201848c80b301640d68094873334949cc8cfe84ab03fc12a439581020d0a12acaa50036259400a8a6f14360954524829b09962a8c5548ac105a6273c52f8a9684ab475450d420da3ce2c3a0ccc1c9039905160a2820d1bd6065207ec0fd03320654109c25303dd066612a8198828b08341eb819507a637a2053c0a704020bba09bc47f06da051208ec11d17aa04dc9538b06814f006c04685bf08d61e540539217249e084a1c9c24704be367a1c6c24704be36421b0c2610329085e01b84b4801f003c10b425b83ae082210bc01d042d066e1aa89fa8133497404c819a848b37146df8d6b048a33c412d80151799096e122825b1b8e33c46b5857b0dae1ab460384af086509161228db906e636fc6e182451b720ce46e08495066a36ec12d8dc70af62f743c683690e760d846de41d38dd242840e9437183ea4b6a12dc3751b7209161ae8d6a82a70964122825b1acd04fe27d813e80eb00ac0a9406d80da01d401343538b3e4a521a4c3c908750cfe2c589508647107c9ed431d819e2572155c739180d072e0e58fea841b083415583ed07aa417a142c4d905090bfe36983f90e820bd63aa842480cf197c033400189f24be41bd878500020c8a041c4f1010508669de821881ff03fc2c542e1807e427216cc57b0fbd0b2e1658e8f09ba39aa165c4df09d6403a161c69d07290b061359028841b0aac1eb4195841a06546ed42b98f0a1aac85442858af60df45eb82b70f250836142820d19f10a166ff83751c0200546f38d7f179a1b648678bd705090ade27c871b0d5a1cd418e850b083e0e72106c20d0f0a1aac6ff81951bb60cd46ee84f91bce35fc10190a906fa0a161b48de0841b37fc0ca8ddb066a377427c8de70da235fa0cac0150419060612381ee82b70604142815a830f0b844a14163815603ea0b0c09f0269055e33986790cfe055a027c04f0825051e052816080530dd4014413fa14e4bea07bc1630501029e21b80f7053e04ac00d8013014d03de14f80f901ee10dc09f8187028e02240ca4147856e04fc21b80f701f2061c8458605227a44dc0a342b7827e10dc07b80f9011a061e00d8013030e11020cdc38b03360e32156d01b20560f6c6ec41a1a27a2b840d0427789ca011a13ac5e50a1907be72082ad00663d1413b82ad1c823da426f81ef1d7a13ec7ae857b0a1e1e248678e4100663d147b48f5d002a2f5c13a42ad83de3af47b484fb1c823d74101c015075a1b420f7ce411ed2137c00a820303de09de1ba8f6a83df39047b4801504ee07bc7a68f5d2606) (ReplayFast.packedGroup 6 0x2cc535810900b6045409e87af0b621dc43b787a522061a6c9c48a3b05ae00941798a330516434a084ca63149e108402d81148167298c3468a4f08c6042400d895103120b3c0ac811502720c6c1978a45009602cc1c28bc70cce1dbc3cf829882b3293c07982cf08c6006c4a881890f5e1dbc881815883a70344893801b12a2062416f82d314d628ec3be81150d12053452741cf8076046a0e4c4a103fa08944f741219d6204847dd811f032a00bc83a81cf20560cd481c81c920b5073e83a81211f76047c09282fb06d5048602c828b010204840a441c989f2080a0a4c1490c0a04520b8c4e5279d032606486b8823703840d680fa80fb05c403e920281fb03f40ea8261023506f628d822b03a61e4208bc01b022e100203fc21900fd06d620f926522de0c8a0d6c0ab01a3034400141a382760d0a0a4d26b0292021a064c4bf0191064e2728370830f0a540614185805606b20b9c01107f5036601980d882cb19fc0ed412789ba049a09dc297038d046e12582631acd032626685a10191045608a921b14c9045607f801b022a046c1418a10823703fc534801b044d045608a89b7031629442318a3d01fe29a400d895308e6448208ac003237e006c16391bf14d2449453691bd147a183c162801b12a629b452893f1247903ae10192d106fa0ae205ac08707ca02f203fcd4d00fe353a04ed103004101f60bb817080d312ec26385cf016901063078231058a0aa200bc165034604ec08a811b00d2010419a807d00f60da400b80eb013a485a075c90b09b2005420880eb0a7617ac0a3c4290f2504ee08a811b00820cd40f6837306d2242c10480eb0bd6125c3c2878f0f121aac36f90cf027639947e78fd909be06742b590a88277136486d84ab027618a40538fda822b3f8419a8fcd023601a401c807b00de04541b981cf1fe604d420584951e6a3f9c1e482fe82370cd419c80151fda3fbc7ee8fcb09b24b443c490cf17ae0da47e940eb9ee63df47bd8f6f050a3dc2034c0410efa03ac2789255026e01063be83392232047c040811b066a0ce402084f100d2495403082108083020408f833506720c9c1e7804100c104ee86d83bb1fa904de122939b04be0924716409d813a100a095c5a10022170a062c4f10cc100a600d8028812316fc0484087810e04ea04cc0c50e39021e5a381371f3e021c88c8173002a021c0958d2d066a026477b8f91028e0dd47da41479f663e7c28d91d0826f04ac03e8d2c810f04dc0438e4d03da4e6209bce4d1f6a04dc7c293451f6504de7da81ed025634b47cf8fb306d23e5c28c91d1066a3e42095cfb3030a3ed47cf805f068a04dc0f68e4d179a1b648678bd7025504de0a38f9f030a3ed42c58136830b017c2fb4147a6fa01f40a3418186ae11c2016c033005905ee018802f1a0505e61328267032905de130818082e700540bb416582da0204001415d8c5e3f7a09bc0150b020c72095c3691f2d042e18f842681eb07b40a140d582da000a062c5190e6e1ca4867839d069a115c29b40bd818a02f46d340c5802a4e646b440bd817a33bc6d68db3066a0ce46d48db1018a0dd46da40c5802a0a141b48daa817b0dd46d98dad019e017c2c180bd038e0cfa05ec0a526fa000a04ac51f03ea0b62049c015019e4caa001c77d000502462d98194800702442b980152436006c53b8a0d000610845034003802a024c5018095002a006c49f921b141a0634048857314ee0e6c0fc8a010b5e000c14882ef02ba0afc18a80be800700540498a03012215cc00d921b141a24fc1cd818d14ee1994001835f142649cc149828b02ba02fa001c66b0cce199400a80931406024400d893f243628349fb87710f4a1db42b98a770442000c04ac35f1425024e048801b002a24fc90d8a0d27ee1dbc88180930c1e284c89280bf0042281a049c0bd012a0b9c048801b002a24fc90d8a0d27ee1db437f85730736063453b868f1972024c2bb85790ab20c3c1538a05049610348cc40bd812a024400d8015127e486c50693f70eda1bfc2b9839b197207243328173017a04cc05f912508ea284a04ac2a3002a09741628094817b00540488573003629dc2e58a010cca171c49f921b141a4fdc3b7879f0ee21e943b6818d0d1e02f48928a130b5e0b1431c80d504420a2c2f940bd85461db40c6825d0522035204ad1251425024600a80ff141d0226829863120a9016e14f805a810f0dd47c2402380ee014400d8013023e00dc04380890216008c16682f701c619c434d8136804701440438089023e04540da82170045022608f816505dd021e0288121023e045400d80130122021c04480948123047c08a8051042e024401181b48123085c02880370242047c00d80130416024420580f5081e05f410780c5064a1df417b82ef22b619c434d84c509ea0d6c15e844d05ca04741b181ed02da0184833905d20863c4c832859509c2064a048c217022a014404880bd064a4382085c037033d041e263859d030a06f2072ccb905a6061a03bc10700ee0acc0854077820e01dc072810a820f0bdc34d82ef057e1df407f801b228207ac56082d302f2041c0958419058e031c16880630b5e05ec30782fd065a134c497417981fe05e40f54187830e0b1c168835500c507ae00d8cb882f30bbc56082d302f1042e07f801b2282012c08541d5832a07bc12480fc80ef)))) (q (q (q (ReplayFast.packedGroup 6 0x26600b8d011cb60dd41b983691cca3984199812b0af6136472c8e570a220264966412b802a398c095801727323f0a095c1351ff20dd40958fc2826b04d42978d431cc6242c219851906d23f5a09ace6309863f0a095c35d1cc50466278812a821f04dc0a980bd04ca093c715410789d205c2065c1330195040e1e083b481f7072c12240df87c20f7c0ca40a586ea0292064c1ad022d02967f08fe3002e34ec03e8e5a8107136485c818280fb00ac26c801512160614034c07d0305014e0418069002e34ec05285e100a607b422e84e5005606742868fe080a70294041806900a613c431480c90bfa06642e140c9802e050a052c08300d20b8c029c05302ba3f92041c0290c52020c216408981c606bc8a7408382da13bc01485c30b360bb498a85be80d33f8c748805309e218a42e185a1049a3d6a029c4810111007601a801d00a601a4014811f02463a2c6a8904d2096136400a9131030a1f7c03ec6d7095e1ab49644075893e000a034c035003a01a401f811b00fa10dc278819702ae00fc2df80c923da192c0d6811901f643dc06f810680d300d400e805300d213c40958f5700a6021c1238e8a80d300d400e824300a7014c2f0841900d201d48f680ef03c501d620c80ef081e0a6c2544069807e06b425a80530bc2106407d80df00d2462c03a80830952043c1c38186810716fc325808280eb462c0d690f7047e0e24087816480d3106402985e100d244b4251839500c101a620c8343023e12a2029c419007e014c03480ef035a03ec87b81f3014a01d41a140a58536045203ac5090e9644340dc406980a6106401f81ad22fa067a029c051023e106404081150c0a06840d684f1025619cc0f9806902b5012636b86ad25f20cd47c7401d806a012420c801d014a014c77080291dc6047c2c581c30279014e081801d026a087427d819101de014c2f280751d123a4418083cd0b2a0ea4954878b0a321e6473f85b506ca3a3203ac0150206014c2f2801d026a106403a80a5023e162c0e18d550049014e09a8103003a416c2c5857d00a6009209ac01d083200a40524103803a416474781cf069d029630284a903820452029c1c1023e070a00ec41900a600741a1405389e207a407780530206047c724401d807e13c40f480ef00a6040c20c8e490052006c0d6801301f643dc0f9801d01be02941508431058631bc012410388320a2c7478e0b1c6a3a242f5827307fe39e419a846f1a0a05b409f84d91d21014e07784f103d205640818135066a014c26f85890f0a091c3558f5506ce3d1a09ac28b083211bc0f6805309be011c0b0410382b203bc2788419007e006c0d6801301f643dc00e80df020600a408f810f068602942f082a108620b0c012800303da04d46a9827720ad04d601480751aa9040e0ac84191f46137c09a833508de040c694413581de13c40f4841906e604d20acc41902b23afc0148ee31dc203bc278803f0036047c0d68013068603ec87b81f3003a037c05282a108620b0c09ec57d004902962df80430b820444325800b0399012601a813d014a012475f8ee51c16056627881e9048e3aea024c159014a0ce40e280491c923a4c7478d0509e207a427d8e3504e6492485087852592000c0b68e908093029402490591f4613c40f48053848e3d62024c1590672137c02480531aad01260ac8339014a13c40f480491a5205861238d188093056427d80a5066600ac0b08049002a0dea024c4df051a3e3c00a804882c313ec26f924921421b540c24159814a021c745904f09e207a411640a58052048c8258edf209a03440de80a50c9e3c3209ec035027a048c0a885a908f5054601f811a827b00d401f811b0b5201f209acebf010e3e747d08f2106923e3a036c03b0269014e00a8046806b03448df80350416403c068801502da40445508053004a39ac03681bf1daa13ec96487850f1e428436f90b518e501b60688e6b006a403c0b68aa1202213641058d4900560a3a029cf811cd60d647358f81006a03441308259048e404c7df8f3b0b42081c2e28aa1240e009201ace6b006a3efc02982591f01014e01a8fbf1cd649440688139006a1a8c7df81511cd604f400d8013049a3cec26a80e100da070a01ace6b027240440a8813d006a014c0df84d51e760d1412981231b9d014e06882011e0e403c0de8ed4806b03447358151027a3e040e38053006a097c1238dcf02c23cea0a8c13d002a001496c8d491daa39ac1658046827b034409e8139237e2a84012414b82da069209ec0810272404473584e5002a3524015819d0dba1af495b8ffc827305b406840e781ce3942084c25f048e3682081c1ed008d02860bd8d6c812f0094068809714922c4204bc097035a27a48ea84cb16120b4c3648ac4812f1df4587801b131e034490d8a4901562c240a880a1162208344f4818d059e119404b808516062b14081835705a6052a081c01b03020542077c1ad05c1024631480908167040c077400b80160e24198409d8b06125a02dc1ad0365009601281ad13690096527801b12a206243be8115004a28ec0e98a6308c61ebc04e876e804b074c3be8115149e16c4079805b14ae107400d89510312298c09e84630f5e06d43b8876f051a1d1c3cf8a3307ea00941d283a714d6297411c8ae70cce0d1c1ab83831489016e0e9801b12a206245278a6308c6) (ReplayFast.packedGroup 6 0x1ec0048369000e04e404c80948013020403d4007810e04e428c800722f2393c26c8335068e0a2472284f9056e142c393878506a21aac004875e800f0054003402581020092003c04909ca09bc27287910f2e1c6436f819d000e0cd41be8f92809315ec0a38bd680030ce40438fa31c921364024801d1ee60cd40ff8f8f014a00041fb83f9085a4af47ce40a58bc212a42789255210101260528e49017a3e8c26c8049002a4d4a052ce49017a178425484f1014901260248fa2814b06dc1328173002d023613580bc80a304e402883691f35014609c8fb91f4a014472884df24b63e5427c80ea80a301ec04681391f4a0cd47ca837d068e02940288ec304da02de105806280a304e40a483351f2a021c02881bb01864af452083f91f59029609c8fa5066a3e547dc84f91ca202f40178202811b0ce403dcd2900f634941ba8d331a6215ec0e3809480f701ec09c8d3280f733fc05b805303fe4bb40528cff016e014c0ff803b00f634bc18583d1011a34ac0718162816f0294297830b036603341cc407b861601ea052c30b002a33fc69280bd00f634bc1f592ec80f734941b6807b014a34a203dc36d1a4e14646988d25016e34ac05f81ed19fe01ec69440b7816e0db469385191a62349427180bd0de61c44867822a817f0f641e580e501790296698857b1a4e146400a81b0811b3494052808d1a5d02961f583dd017a0294043408d9a62349404680bd04ca03cc0298167017d02360c8836d011a34a477a807a81cb03dc04340d98d2206d2005c17d0015031e2178142814b06b414040858592021202ac1a900a90286351806c813b4e646eb406780c6000c03381d7040a080404e8025091e242a04ec00300ce08142c5406781fe018c8cc877d0096019c3be85bf00c646643be811526e2012c00a82ae80cf0dcc2df93f102524152031c0ff00c6449c3be819f013a00a40338003015629240d78025018e08940bd82cf0256421c2be8292809f013c828409d80c60bba033c0630efa000c08a8181013a288407f802507360bbc0558a49051626ac0d78bc7059e0a4c23287750afa019a04ec063224d019e2d787a90f72019c8a340638006018c07f802505ba0272031c0ff0efa000c16f82d301ca06bc148877d022a16bc03180252282044c0638a5f02de0bf204ec9ab044a05ea00cc23b047a006498340218042450414d8134804300843d581270142045c04e80d90149050e14d80812201029634885cb031e17c2010c6cb243602740b882dd05a602940ae8021028505c600a817081b310840a140a1851a045a034c069179900b601680d9014107161268d90838308d41d9419b93b627f40cd89dc837b4e94936404f81fe124401240138026013a0dcc0130881006e00d81c88367006c32740e580360392088c0130221018e00d8062821b006c08641af80360b42063c01b018d069600981e48343006c211419f80360b1a060c0130181066600d81dc8097006c02541978026079a0b7c01b02dd064600d8bb0831f006c9c6418780260fc20c1c01b12c5009e00980268303006c4a0417b803624ba0b8c01b12c1059600d897a82c3006c4b4415f803625f20aec01b12fd056e00d897682b3006c49941578036255a0a9c01b12cd050e00d8992826f006c4c8413580362552093c01b12e5045e00d89a68217006c49b4109803624d207ac01b1275039e00d89a28197006c4b840a780362692052c01b1279027600d89a08027006c00940999f3215ec7cd409785ce032a039c0730212039a027c04f08b5016e071805a806304ac0298017048a026404b8e43064239542f584dd00620c4c38786ad013a396a04bc2450132005c04b825f1ed9025e122809702550266095801700523f14732809787ca0daa029c0531a01022612f824480a734ec04483751a8a03440f680ff0256026469f857b06e60da46a08d39012e14641ef80531a8d02661998d3706d24c0c8578d38812b03fc012408986ba34d203ec2530489014e09584df0af614ec3cb86df23a24d4c69b82450666014a03dc033024d014e01f84f1025601ec1b9837506d20d0c0448099026a01f40d684b521ee469408b818f03da014c04a80a71a723f545e6811d0c520292053cbd70f221e5c39f86df179a34fc6a08d3d1a2a0f2429940959fea3fbc7ec8fe9092a0f24289407d82560dd403d84f106e60da401f83430112014c03e8629012a3df47fa8fef1fb23fa424a85eb079210e421387530e32029c94f8f02812b01f4314837300a604ac1ba8135013201ec2788369007e0d0c044857b012a03d47e98fd51fa217aca0784950792042a07ac12b00f613c41b98369007e0d0c04483750132014c03e8629012a04dc2bd851901ea1f7a04acd231ee202540538ef280fb0dcc029807b09e20da401f834301120dd403e9083010e3de47ba813f879204f607f809680fb0dcc029807b09e20da401f834301120dd4095807d1fea3fbc7ec8fe9092a17ac1e48439084e0bd4234407d825601ec278837306d200fc1a1808906ea04dc03e8098814b15ec36c86d7219e1ab4155405380a6029209bc28b1a7e35046a28d3b1a7a17ac24a857b0792025ca09815f161504d626f84d91cc9026604c83751cc902661b980991cbe04ac72d857b1cc204d424a83a30e6a1e4c1b48e590a3208aa044c59f011104d600b8caf1a01)) (q (ReplayFast.packedGroup 6 0x40e34007839e001c004c0010689001e0038011132d001e0048015273200a404d8075002e0eac9cc8001005a026c0ce8abb006a04f400382ac802f005c00a80471dba09ac6c04017800233cc1358d4e80130d7402c808d0a09000602f8009003e00c4017800b006602240008259002d00ce018802f00b6002c045801f0012005402f807b04b2091c0474031803e002404b810f0052034c1088031002e02b41b98265049a48fc6ce813f1b3100c6004801f002a4e64020402f803e00240788326803f00dc004801f0272005c13280b0803f002400a801f0256099404e401f8012021c02f807b01a604e400a802f006215f400f803325de4bb436b86ad092e020c2f08090803f034c09c8009010e017c03d802f006203442be8095029603b40df8acd002a374c6c08c4b0f12433c01a8bd71b9a0db400f813c806304e400a80a4805f2b34004801500be00bc13293530dba1b5c38a86ad006215f404a8c4b037e3b3476283e5060d00c60188fee8013017c027830b0272011401c801d0086002c0008247210a0022021c04f008a00e402f8177008500e601c811a808b013c09c8097067204641b980ad008a37cc3b38df9009248fc09f8dec809304e412983e1210a04f2022c04f012e012408c833502720114058d23f001102b63be80c4808b094c017801509be31cc36b86ad015a15f404a8045189606fc75c40ad9eb64b447a540a784d6084a04bc139001201c608e81bc8093013c09c830b002a017c000824704be0ce4038807900e6366c2f581b700920da46ca4071809e017c185800102320162027c097023e00549cc80d300e2017c03d8247012e04e47a18f3d03663bbc28d8f410bd615f4027409780e204e400a8097273207c419e80a701a215f43c7878904021b7c8678c7303264a32053cacd03e20cf42be8095189606fc13f409780e20d7404b4071806e00549cc807100221df42df40718272029c06980d1012a027c0568070806f00dc08d40ad81da050409e40a780ea15f46ec826b0241025e02f838d0001023e798814f1e5d022602f800104b2091c795408784b2022203cc393072101ae0dd80790245010e08f807a8083010413282a480830714122402182fa07cc89a401ba4360214031877d010e020452480ad003602040568a49018e021c3be80ab017e062c01080a701620104021806b016a023c0998231051a0ac2020c18b019603cc06180bd0266010408080970e09032e232818b0b5e032c07580db051a0362065c5af06aa0bf420f80e6814f038c06580a706aa03da010c0ab0efa021c52480bf0316020405691c10d0e132c0638225004203342c180e502be053409b40e594921df404080ad0996008406380870b5e04343df8198819b062c364815f02b6058414693ae817f020405684cb01fe089401080f502120d540854085a4361df405f80cd010902fe09a80e5010e018a042caab017e0212072c77d002a02fc04280e5243629c2042c0cd0109039603180e523821a1c8ea80ab017e2ab40a989d30312049a072c77d153a033454c91d500c502160428ab0819b021405f80cd015627640318087153e0a6c17782bf1de20952066c0bf010a005453a40bf8d3647040314085810a02fc00a8156817f021405f868d00c602ac0ac8087024e060a05fc18b01560562042c1ad010a275c0c6825500c616b423080bf0f8a172406640bf88c216b421080bf00c615f45778174819b031c4e8408588ca063434680630286034407285af09960b4c04280cc828711941cd912114be1dbc3cf8aa7059e119434682b50c7615f4332801500c6050c53980871539050e3df8254826b0054538413186e60cea094c32721da03ea093c14d04a9048e0d2841481ab041c0ce408b81a2292409191410116035207ec0fd238a11b207dc3c702f203ea06ac0ab00cd021e16984ca80f701ec012c139004a39f409e402580be000418580d3010e009406a805b0d3d035602f80d3004a00dc000808707960c2c08d805b0262392c791824d1eea1df489640d381020ce404a80d5002a2aea03ac2c11bad013e0a3822a8097012c1b98375024e000c02780ab00ea030416f80d2818346940944075824e01d40018a4925c101d6025836906e600f41ba8339062e127c03a804f01564694031839f0181012e1b48435026a0e3c025812781a20ce4093413581a20ce40318127838e292408b411d84d648fa08bc13901a207b405580a9022e0a6c04a411798de4e64550837306d20c5c8d281170182028c25240c1825204740e181ab0352030208bc29b00c5044e00781d921c1044616f899681ff03fc0cd401b81fe006a025c0ff009503de07f816481e703fc56740eb81fe2b22073c0ff1571039607f8aae81c703fc07340cb81fe032a053c0ff014d036e07f8ab2819b03fc54d40c381fe2c8a05fc0ff13a902f607f8abc816b03fc592408f81fe2afa035c0ff15a1010e07f8b308017048c08f834300ae05f401d811b01b60324014812313c613c43be91ed022216fc02191f500d6166c005910d011e4ac2009c21500260aea052d3991bb1006613d8018813309340f7405184a2014a012c0b50003000403d8f8902723e2c2be800981fe0092003c6d90dae433c35684d70455000603d8051067200040038081010e0dcc07f84a302aa0da419a923b0cfe0e2c025400780a2) (ReplayFast.packedGroup 5 0xdcc16f80ab0616025400e80c10145003e0008196801300040e38009001e004600382230256002c006400f8052005400780110116002c01380210025009e0038001050e4bb496e807e804300a400780110016026c00a802b033a1b7438a8787002206cc005800f005200841b6806500390086003808b046e005404d802b033a1b7439d83a1002e00742c09348802f033c00e4013a732001c1df4011801e002400a800727320cf2007c0090052005400380010616003c045800b02d200ac06a86dd0e7600440098373003a035c2c080cf2691004e003817e8023001c195400f801200a400a80070022003c27281850db20da4867876704de0132007c0071bf900260148015000e002400b800f001611e2007c015000e00042988041001e00b400f92ef00321b5c2be86ad0025005e0048029002a001c000804b002e002c006805104d20dcc5e6827d121607dc36e80cf092a02ba00bc0090052007c00b8018803f093403e4019800e3cdc1328da0802f00540078bcd0dae1ab4003802b0a6215f4009c4970eba01a2004c0170012005c00081c30052006401f80ef019206cc1b4809f06860c5c02e805701ba004c09d401981a2005c00c80ad0002070c003803d0156027c00f81a9004e0084059401f8002068a00cc4df0052001c00080a7043e078467a819504ea061200bc0d100960054045801925e217fc000802d18e61b6486786dd0e2a137c0148201003e094c0178bb30626005c675809125c500be00381f1045e361a00fc001005a137c003802f1766007a017c00703e208bc777401f99da4f0c68d4019800e03a200bc007000233da008c007000205aa007c0070002014c132824d19d9003600382670131001e0068007228212740018ac100cd001e0068007000200f4025800300c646f400c800f052249040cb400d8022001c00081c7038600a400f800d020e005a00fc0290192082402a80a0802f00040bc805301260742008c0070002071c01481c30756005c08c804b06e6004200bc151000d00460a2807102790036278802e800f007c00180170052004400585a1001a001c000825b070208f200fc007001a005c01480110002069c94e825b01a100460038017005200440e7817902560ef42be80948023005400680070002069c0e181a9002249040ef806c802f001c17740118252007a006c0630022001c00b800d0002070a006c3ab04f602e401780fb01c2046c00681c0805f1df492a40178022005c0458001038613541a0401fa5da02ea00bc001005a00540088029000e070c56684d5033a1b5c97686ad002e09946e58dd925a6375a00bc12b1f8a4b4c7de401180c6))) (q (q (ReplayFast.packedGroup 3 0x2a404f8187000213cc08b812500de001400a813100c20032000c04b00020cd40cb4001800e04f400090ed03c22b8c10f8aeb15fa037c142800f06ca0024001400da262003409e401580d60212009c20b00350046089808480030004081400f8002095a006c0010451002600083c4800f000463740039af2000609c8007011600ec004800d0006000404f81b8800f00340048007012a01e42be8072801b0024001800f00120254008800b011600343be8115210e11f2008c01f003215f4008400f85be003c00a80130016022c04d80272732005c99540139882002400380a70efa4fc40ca400f8012027c054804b001e) (ReplayFast.packedGroup 2 0xa7c00240038006071c00180058002022c8be90f3025a041401d81b900260042001c29b000205b40058a49012a4fc40de40018002000c04080768007000400182ef00020444097400380020bbc00082d327da03f2000c0ab00020a6c05b4001853600048938a4900cd000616f877d0b7e05b40f682912436)) (q (ReplayFast.packedGroup 1 0x4012839f0102450417782f705a619cc00291b5012a045421e80f9034207ec146839b0d9228a2002d14100450006000811f0007000c14f81c70006) (ReplayFast.packedGroup 0 0x3440d6877d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27681 : (runProg 6 (evenMask 217) (s27681,get4 s27681 0) p27681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h70 h76 h82 h88 h90 h96 h100 h102 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,Z7737,(R u1 Z3 1)⟩,⟨(R u70 Z1110 70),(R Z5195 u20 20),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2210,(R Z6424 u104 104),Z2210,Z2210⟩,⟨(R Z3118 u116 116),Z7172,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4348,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1388 u95 95),(R Z5399 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2401,(R Z6603 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7267 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4682,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6753 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z7441 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z751 79),(R Z4876 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R u24 Z2875 24),Z7058,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3773,(R Z7645 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4164 u106 106),Z7762,(R u65 Z30 65)⟩,⟨(R u24 Z1185 24),(R Z5218 u20 20),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2254,Z6480,Z2254,Z2254⟩,⟨(R u127 Z3164 127),(R Z7197 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z4458,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u76 Z1440 76),Z5484,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2501 u104 104),(R Z6635 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7284 u82 82) u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4718,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1788 u36 36),Z5859,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),Z6817,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R Z7571 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z939 u20 20),Z4900,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6203 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z7105,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,(R Z7669 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4208 u20 20),Z7807,Z88⟩,⟨(R Z1286 u90 90),(R Z5286 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2317,Z6528,Z2317,Z2317⟩,⟨Z3203,(R Z7226 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z343 79),Z4508,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1505 26),Z5683,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2528 113),Z6668,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3415,(R Z7340 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z648 79),(R Z4769 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5980,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2779 u38 38),Z6835,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3699,(R Z7594 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5081 u106 106),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2131 u106 106),Z6248,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7123,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3882,Z7691,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4292,Z7839,(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1303 26),(R Z5306 u20 20),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2360,Z6563,Z2360,Z2360⟩,⟨(R u63 Z3233 63),(R Z7244 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4646,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1542 96),Z5824,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2546 49),(R Z6707 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R Z7380 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u70 Z714 70),Z4798,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1911,(R Z6104 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2837 127),(R Z6882 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3741,Z7626,Z3741,Z3741⟩⟩,⟨⟨Z1069,Z5168,Z1069,Z1069⟩,⟨Z2149,Z6312,Z2149,Z2149⟩,⟨Z3071,Z7151,Z3071,Z3071⟩,⟨Z3992,(R (R Z7715 u104 104) u116 116),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4048,Z7747,(R u1 Z8 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5202 u20 20),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2223,(R Z6439 u116 116),Z2223,Z2223⟩,⟨(R Z3123 u116 116),(R Z7178 u82 82),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4364,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1393 u95 95),Z5404,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6611,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4692,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5847 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6762 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7450 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R Z4883 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z6164,Z2022,Z2022⟩,⟨(R (R Z2907 u88 88) u116 116),Z7080,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3795,(R Z7649 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4172,(R Z7767 u116 116),(R u1 Z37 1)⟩,⟨(R (R u24 (R Z1204 u20 20) 24) u32 32),(R Z5235 u20 20),(R (R u24 (R Z1204 u20 20) 24) u32 32),(R (R u24 (R Z1204 u20 20) 24) u32 32)⟩,⟨(R u100 Z2273 100),Z6492,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3177,(R Z7201 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4468,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1470,(R Z5493 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7288 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4726,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u100 Z1798 100),Z5864,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),(R Z6822 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z7577,Z3665,Z3665⟩⟩,⟨⟨Z949,(R Z5057 u20 20),Z949,Z949⟩,⟨Z2086,(R Z6212 u82 82),Z2086,Z2086⟩,⟨Z2965,Z7109,Z2965,Z2965⟩,⟨Z3863,Z7673,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4240 u20 20),(R Z7822 u104 104),(R u1 Z92 1)⟩,⟨(R u26 Z1291 26),(R (R Z5292 u20 20) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2342,Z6539,Z2342,Z2342⟩,⟨Z3215,(R (R Z7231 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z353,(R Z4622 u106 106),Z353,Z353⟩,⟨Z1510,Z5695,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6679 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7346 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4777 u20 20) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1886,Z6000,Z1886,Z1886⟩,⟨(R u102 Z2793 102),(R Z6841 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3716,Z7601,Z3716,Z3716⟩⟩,⟨⟨Z1023,Z5085,Z1023,Z1023⟩,⟨Z2137,Z6264,Z2137,Z2137⟩,⟨(R u63 Z3024 63),Z7127,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3902,(R Z7698 u104 104),Z3902,Z3902⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4302,(R Z7846 u116 116),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u26 Z1307 26),(R Z5310 u20 20),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2369 u38 38),Z6571,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3239 63),(R Z7249 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4654 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5828,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6731 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7390,Z3517,Z3517⟩⟩,⟨⟨(R Z720 u80 80),Z4826,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6124,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2847 127),(R Z7041 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3746,(R Z7631 u116 116),Z3746,Z3746⟩⟩,⟨⟨Z1074,(R Z5175 u106 106),Z1074,Z1074⟩,⟨Z2153,Z6332,Z2153,Z2153⟩,⟨Z3087,Z7158,Z3087,Z3087⟩,⟨Z4004,Z7721,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R Z7752 u104 104),(R u65 Z21 65)⟩,⟨Z1168,(R Z5206 u20 20),Z1168,Z1168⟩,⟨Z2237,Z6448,Z2237,Z2237⟩,⟨(R u63 Z3136 63),(R Z7184 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4424,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5414,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5851 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6782,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3635,Z7475,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),(R Z6176 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7097,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3810,Z7655,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4184,Z7783,(R u1 Z44 1)⟩,⟨(R u26 Z1236 26),(R Z5243 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u76 Z2278 76),Z6504,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3195,(R Z7218 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z308 15),(R Z4488 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1482,Z5508,Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6651 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7292 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z618,Z4752,Z618,Z618⟩,⟨Z1817,Z5872,Z1817,Z1817⟩,⟨Z2764,(R Z6826 u116 116),Z2764,Z2764⟩,⟨Z3686,Z7583,Z3686,Z3686⟩⟩,⟨⟨Z960,(R (R Z5066 u20 20) u106 106),Z960,Z960⟩,⟨Z2105,(R (R Z6223 u82 82) u116 116),Z2105,Z2105⟩,⟨(R u26 Z2981 26),Z7113,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3873,Z7678,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4250 u20 20),(R (R Z7827 u104 104) u116 116),(R u65 Z117 65)⟩,⟨(R u26 Z1295 26),(R (R Z5296 u20 20) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2347,Z6547,Z2347,Z2347⟩,⟨Z3221,(R Z7236 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u70 Z380 70),Z4630,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1520,Z5706,Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z6688,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R Z7350 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z690,(R Z4781 u20 20),Z690,Z690⟩,⟨(R Z1894 u38 38),Z6012,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2798 102),(R Z6864 u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3724,(R Z7609 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z1039,Z5096,Z1039,Z1039⟩,⟨Z2141,Z6280,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z7131,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3955,Z7706,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4312,(R Z7850 u116 116),(R u100 Z177 100)⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨Z2377,Z6580,Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R Z7253 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,(R Z4662 u106 106),Z459,Z459⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5832,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2575 113),Z6737,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3551,Z7421,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z731 15),Z4835,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1967 102),Z6132,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,(R Z7045 u82 82),Z2855,Z2855⟩,⟨Z3760,Z7635,Z3760,Z3760⟩⟩,⟨⟨(R u24 Z1078 24),Z5183,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2157,Z6404,Z2157,Z2157⟩,⟨Z3094,Z7163,Z3094,Z3094⟩,⟨(R Z4024 u106 106),Z7726,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R Z7756 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5214 u20 20),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R Z7192 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4444 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1430 76),Z5450,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2476,Z6627,Z2476,Z2476⟩,⟨(R u127 Z3293 127),(R (R Z7280 u82 82) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4710,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5855,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2706 49),(R Z6811 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,Z7485,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4891,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,(R Z6192 u82 82),Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z7101,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,(R Z7664 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4192 u20 20),Z7796,(R u65 Z65 65)⟩,⟨Z1280,(R Z5254 u20 20),Z1280,Z1280⟩,⟨Z2300,Z6516,Z2300,Z2300⟩,⟨Z3199,(R Z7222 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z334 79),Z4496,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1496 u95 95),Z5640,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4761 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1859 100),Z5960,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2775,Z6831,Z2775,Z2775⟩,⟨Z3692,Z7587,Z3692,Z3692⟩⟩,⟨⟨Z966,(R Z5072 u20 20),Z966,Z966⟩,⟨Z2121,(R Z6231 u82 82),Z2121,Z2121⟩,⟨Z3002,Z7118,Z3002,Z3002⟩,⟨Z3878,(R Z7685 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4264,(R (R Z7831 u104 104) u116 116),(R u65 Z128 65)⟩,⟨(R u26 Z1299 26),(R Z5301 u20 20),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2352,Z6555,Z2352,Z2352⟩,⟨Z3226,(R Z7240 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u1 Z415 1),Z4637,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1534,(R Z5820 u106 106),Z1534,Z1534⟩,⟨(R u49 Z2542 49),Z6696,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z7359 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z696 u6 6),Z4791,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u102 Z1900 102),Z6023,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),Z6869,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3729,(R (R Z7615 u104 104) u116 116),Z3729,Z3729⟩⟩,⟨⟨Z1052,Z5101,Z1052,Z1052⟩,⟨Z2145,Z6292,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7135,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3982 u20 20),Z7710,(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4324,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1364,Z5392,Z1364,Z1364⟩,⟨(R u102 Z2388 102),(R Z6592 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3253 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4672 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1659,(R Z5838 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6747,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,Z7434,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z741 15),Z4845,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6143 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u24 Z2866 24),(R Z7049 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3764,Z7639,Z3764,Z3764⟩⟩,⟨⟨(R u24 Z1087 24),Z5189,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2191,Z6412,Z2191,Z2191⟩,⟨Z3100,(R Z7167 u116 116),Z3100,Z3100⟩,⟨Z4032,(R Z7730 u116 116),Z4032,Z4032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4042,Z7740,(R u1 Z4 1)⟩,⟨Z1111,(R Z5196 u20 20),Z1111,Z1111⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨(R Z3119 u116 116),(R Z7173 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z194,Z4352,Z194,Z194⟩,⟨(R Z1389 u95 95),(R Z5400 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4684,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5844 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6754 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,Z7442,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z753 79),Z4877,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,(R Z6159 u116 116),Z2001,Z2001⟩,⟨(R u24 Z2878 24),Z7062,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3774,Z7646,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4166,Z7764,(R u65 Z31 65)⟩,⟨(R u24 Z1186 24),(R Z5219 u20 20),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2263 u36 36),(R Z6483 u116 116),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3165 127),(R Z7198 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4460,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1447,(R Z5490 u106 106),Z1447,Z1447⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6636 u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨(R u127 Z3298 127),(R Z7285 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4720,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1789 u36 36),Z5860,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6818,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,Z7572,Z3651,Z3651⟩⟩,⟨⟨(R Z940 u20 20),Z4901,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6204 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z7106,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,(R (R Z7670 u104 104) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4232 u20 20),Z7808,(R u1 Z89 1)⟩,⟨Z1287,(R Z5288 u20 20),Z1287,Z1287⟩,⟨Z2318,Z6532,Z2318,Z2318⟩,⟨Z3210,(R Z7227 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1506 26),(R Z5689 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2529 113),Z6672,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7341,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z656 79),(R Z4771 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5988,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u102 Z2787 102),(R Z6836 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3701,Z7595,Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5082,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2133 u106 106),Z6252,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7124,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3883,(R Z7694 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4296,Z7842,(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1304 26),(R Z5307 u20 20),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2361,Z6564,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4648,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1546,Z5825,Z1546,Z1546⟩,⟨(R u49 Z2547 49),(R Z6708 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z7381 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u70 Z715 70),Z4801,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z7037 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3742,(R Z7627 u116 116),Z3742,Z3742⟩⟩,⟨⟨Z1070,(R Z5172 u106 106),Z1070,Z1070⟩,⟨Z2150,Z6316,Z2150,Z2150⟩,⟨Z3081,(R (R Z7155 u104 104) u116 116),Z3081,Z3081⟩,⟨Z3998,(R Z7716 u104 104),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u20 20),(R Z7748 u104 104),(R u1 Z18 1)⟩,⟨Z1129,(R Z5203 u20 20),Z1129,Z1129⟩,⟨Z2229,(R Z6440 u116 116),Z2229,Z2229⟩,⟨Z3124,(R (R Z7181 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4366,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6612,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7273 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R Z5848 u106 106),Z1712,Z1712⟩,⟨(R Z2668 u36 36),(R Z6763 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3620,Z7451,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z762 15),(R Z4884 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z6168,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7081,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3797,Z7650,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4176,Z7768,(R u1 Z38 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5240 u20 20) u106 106),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u76 Z2275 76),Z6496,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3182,(R Z7215 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4482,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1471,Z5504,Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z7289 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4728,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u100 Z1799 100),Z5865,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),Z6823,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,Z7578,Z3670,Z3670⟩⟩,⟨⟨Z950,(R Z5058 u20 20),Z950,Z950⟩,⟨Z2095,(R Z6216 u82 82),Z2095,Z2095⟩,⟨Z2971,Z7110,Z2971,Z2971⟩,⟨Z3864,Z7674,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4242 u20 20),(R (R Z7824 u104 104) u116 116),(R u1 Z104 1)⟩,⟨(R u26 Z1292 26),(R (R Z5293 u20 20) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2343,Z6540,Z2343,Z2343⟩,⟨Z3216,(R Z7232 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z360,(R Z4624 u106 106),Z360,Z360⟩,⟨(R u26 Z1517 26),Z5700,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2533 113),(R Z6680 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,Z7347,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),(R Z4778 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1891,(R Z6003 u104 104),Z1891,Z1891⟩,⟨Z2794,Z6842,Z2794,Z2794⟩,⟨Z3718,Z7603,Z3718,Z3718⟩⟩,⟨⟨Z1025,Z5086,Z1025,Z1025⟩,⟨Z2138,(R Z6268 u104 104),Z2138,Z2138⟩,⟨(R u63 Z3025 63),Z7128,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3926,Z7700,Z3926,Z3926⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4304,(R Z7847 u116 116),(R u100 Z174 100)⟩,⟨(R u26 Z1308 26),(R Z5311 u20 20),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2370 u38 38),Z6572,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3240 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4656 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5829,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6733,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z7391,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z726 15),(R Z4831 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1958 102),Z6127,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2849 127),(R Z7042 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩,⟨⟨Z1075,(R Z5177 u106 106),Z1075,Z1075⟩,⟨Z2154,Z6336,Z2154,Z2154⟩,⟨Z3091,Z7159,Z3091,Z3091⟩,⟨Z4018,Z7722,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R Z7753 u104 104),(R u65 Z22 65)⟩,⟨Z1171,(R Z5207 u20 20),Z1171,Z1171⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R Z7186 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4438,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1427 96),Z5415,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2454,(R Z6620 u116 116),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4704,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),(R Z5852 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6791,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3637,Z7479,Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6184 u82 82),Z2029,Z2029⟩,⟨Z2912,Z7098,Z2912,Z2912⟩,⟨Z3811,(R Z7657 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,Z7786,(R u1 Z45 1)⟩,⟨Z1273,(R Z5244 u20 20),Z1273,Z1273⟩,⟨(R u100 Z2285 100),(R Z6507 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3196,(R Z7219 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z309 15),Z4490,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1490,Z5595,Z1490,Z1490⟩,⟨(R u49 Z2516 49),(R Z6652 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3327,Z7296,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z621 15),Z4753,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1846 100),Z5890,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2766,Z6827,Z2766,Z2766⟩,⟨Z3689,Z7584,Z3689,Z3689⟩⟩,⟨⟨Z962,(R Z5069 u20 20),Z962,Z962⟩,⟨Z2107,(R (R Z6224 u82 82) u116 116),Z2107,Z2107⟩,⟨(R u26 Z2984 26),(R Z7115 u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3874,(R Z7679 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4252 u20 20),(R Z7828 u104 104),(R u65 Z118 65)⟩,⟨(R u26 Z1296 26),(R (R Z5297 u20 20) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2348,Z6548,Z2348,Z2348⟩,⟨Z3222,(R Z7237 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4632,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u96 Z1528 96),(R Z5817 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2538 113),(R Z6691 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7351,Z3467,Z3467⟩⟩,⟨⟨(R Z693 u6 6),(R Z4782 u20 20),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1896 u38 38),Z6016,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z6866 u104 104) u116 116),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3725,Z7611,Z3725,Z3725⟩⟩,⟨⟨Z1046,Z5098,Z1046,Z1046⟩,⟨Z2142,(R Z6283 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7132,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3958,Z7707,Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4318,Z7851,(R u100 Z180 100)⟩,⟨Z1343,Z5325,Z1343,Z1343⟩,⟨(R u102 Z2382 102),Z6584,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3249 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4664 u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5833,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6738,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3563,Z7423,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z732 15),Z4837,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6136,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2859,(R (R Z7046 u82 82) u104 104),Z2859,Z2859⟩,⟨Z3761,(R Z7636 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u24 Z1080 24),Z5184,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2158,Z6407,Z2158,Z2158⟩,⟨Z3095,(R Z7164 u116 116),Z3095,Z3095⟩,⟨Z4026,(R Z7727 u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,Z7757,(R u65 Z27 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5215 u20 20) u106 106),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2243,(R Z6467 u104 104),Z2243,Z2243⟩,⟨(R u127 Z3154 127),(R Z7194 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4448,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5451,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2477,Z6628,Z2477,Z2477⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7281 u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4712,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6814,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7486 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4897,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2050,(R Z6195 u82 82),Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z7102,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3829,Z7665,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4194 u20 20),(R Z7802 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1282 u90 90),(R Z5255 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2303,Z6520,Z2303,Z2303⟩,⟨Z3200,(R Z7223 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z335 79),Z4500,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1497 u95 95),Z5647,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2525 113),(R Z6663 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,(R Z7325 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z645 79),Z4766,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5964 u82 82),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2776 u38 38),(R Z6832 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3694,(R Z7590 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z967,Z5073,Z967,Z967⟩,⟨Z2122,(R Z6232 u82 82),Z2122,Z2122⟩,⟨(R Z3012 u106 106),Z7119,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3879,Z7687,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4268,(R Z7832 u104 104),(R u65 Z129 65)⟩,⟨(R u26 Z1300 26),(R Z5303 u20 20),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2354,Z6556,Z2354,Z2354⟩,⟨Z3228,(R (R Z7241 u82 82) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z426 1),Z4638,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,(R Z5821 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z6700,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,Z7360,Z3493,Z3493⟩⟩,⟨⟨(R Z697 u6 6),Z4795,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u102 Z1901 102),Z6024,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2815 63),Z6873,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z7616 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1053,Z5124,Z1053,Z1053⟩,⟨Z2146,Z6304,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7136,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3984 u20 20),Z7711,(R Z3984 u20 20),(R Z3984 u20 20)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4340,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1369,Z5393,Z1369,Z1369⟩,⟨(R u102 Z2389 102),Z6595,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3254 127),(R Z7263 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4676,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6749 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,Z7435,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),Z4846,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z6144 u104 104),Z1977,Z1977⟩,⟨Z2871,(R (R Z7050 u82 82) u116 116),Z2871,Z2871⟩,⟨Z3765,(R Z7640 u116 116),Z3765,Z3765⟩⟩,⟨⟨(R u24 Z1089 24),Z5190,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2203,Z6416,Z2203,Z2203⟩,⟨Z3109,Z7169,Z3109,Z3109⟩,⟨Z4034,Z7732,Z4034,Z4034⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,Z7743,(R u1 Z6 1)⟩,⟨(R u70 Z1112 70),(R Z5200 u20 20),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2214,Z6432,Z2214,Z2214⟩,⟨(R Z3121 u116 116),(R Z7176 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z212 1),Z4356,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1390 u95 95),(R Z5401 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6607,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7270 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4688,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5845 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,Z7445,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z755 79),Z4880,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,(R Z6160 u116 116),Z2002,Z2002⟩,⟨Z2880,Z7067,Z2880,Z2880⟩,⟨Z3793,Z7647,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4168,Z7765,(R u65 Z32 65)⟩,⟨(R u24 Z1192 24),(R Z5220 u20 20),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6484 u116 116),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3166 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4464,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1452,(R Z5491 u106 106),Z1452,Z1452⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6639 u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7286 u82 82),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4722,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u100 Z1796 100),Z5861,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),Z6819,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,(R Z7575 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z941 u20 20),Z4902,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R (R Z6207 u82 82) u104 104),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z7107,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,(R Z7671 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4236 u20 20),Z7811,(R u1 Z90 1)⟩,⟨(R u26 Z1289 26),(R Z5289 u20 20),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2319,Z6535,Z2319,Z2319⟩,⟨Z3212,(R Z7229 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z346 79),Z4512,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1507 26),(R Z5690 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),Z6675,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,Z7343,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R Z4772 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5992,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u102 Z2789 102),Z6837,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3703,Z7596,Z3703,Z3703⟩⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z5083,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R Z2134 u106 106),Z6256,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7125 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3885,Z7695,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4298,Z7844,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u26 Z1305 26),(R Z5308 u20 20),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2364,Z6567,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z7246 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4650 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1551 u90 90),Z5826,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2548 49),Z6711,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3505,(R Z7382 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z716,(R Z4806 u106 106),Z716,Z716⟩,⟨(R u102 Z1955 102),Z6112,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2841 127),(R Z7038 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3743,Z7629,Z3743,Z3743⟩⟩,⟨⟨Z1071,(R Z5173 u106 106),Z1071,Z1071⟩,⟨Z2151,Z6320,Z2151,Z2151⟩,⟨Z3085,(R Z7156 u104 104),Z3085,Z3085⟩,⟨Z4000,(R Z7717 u104 104),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u20 20),(R Z7749 u104 104),(R u65 Z19 65)⟩,⟨(R u24 Z1130 24),(R Z5204 u20 20),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2230,Z6443,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z7182 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4368,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1398 26),Z5411,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6615,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5849 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2669 u20 20),Z6768,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3632,(R Z7469 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z767 15),(R Z4885 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),(R Z6172 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7095,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3799,Z7651,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4178,(R Z7781 u104 104),(R u1 Z39 1)⟩,⟨(R (R u24 (R Z1207 u20 20) 24) u32 32),(R Z5241 u20 20),(R (R u24 (R Z1207 u20 20) 24) u32 32),(R (R u24 (R Z1207 u20 20) 24) u32 32)⟩,⟨(R u100 Z2276 100),Z6500,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3186,(R Z7216 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u70 Z294 70),Z4484,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1478,Z5505,Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6647 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R (R Z7290 u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4732,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u100 Z1800 100),Z5869,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2750,Z6824,Z2750,Z2750⟩,⟨Z3680,(R Z7581 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z951,(R Z5060 u20 20),Z951,Z951⟩,⟨Z2096,(R Z6219 u82 82),Z2096,Z2096⟩,⟨Z2977,(R Z7111 u104 104),Z2977,Z2977⟩,⟨Z3866,Z7676,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4244 u20 20),(R Z7825 u104 104),(R u65 Z115 65)⟩,⟨(R u26 Z1293 26),(R (R Z5294 u20 20) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2344,(R Z6543 u104 104),Z2344,Z2344⟩,⟨Z3218,(R Z7233 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z371,Z4626,Z371,Z371⟩,⟨(R u26 Z1518 26),Z5702,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2534 113),Z6683,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7348,Z3460,Z3460⟩⟩,⟨⟨Z669,(R Z4779 u20 20),Z669,Z669⟩,⟨(R Z1892 u38 38),(R Z6004 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2795 102),Z6843,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3719,Z7604,Z3719,Z3719⟩⟩,⟨⟨Z1026,Z5087,Z1026,Z1026⟩,⟨Z2139,Z6272,Z2139,Z2139⟩,⟨(R u63 Z3037 63),Z7129,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z3946 u106 106),(R Z7702 u116 116),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4306,Z7848,(R u76 Z175 76)⟩,⟨(R u26 Z1310 26),(R Z5312 u20 20),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2373 u38 38),(R Z6575 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3241 63),(R Z7251 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4658 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1645 96),Z5830,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2572 113),Z6735,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3546,Z7411,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),Z4832,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6128,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2850 127),(R Z7043 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,Z7633,Z3758,Z3758⟩⟩,⟨⟨Z1076,Z5178,Z1076,Z1076⟩,⟨Z2155,(R Z6340 u116 116),Z2155,Z2155⟩,⟨Z3092,(R Z7160 u116 116),Z3092,Z3092⟩,⟨Z4020,(R Z7724 u116 116),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,Z7754,(R u65 Z23 65)⟩,⟨Z1174,(R Z5209 u20 20),Z1174,Z1174⟩,⟨Z2240,Z6456,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z7187 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4440,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1428 76),Z5439,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2465,Z6623,Z2465,Z2465⟩,⟨(R u127 Z3291 127),(R Z7278 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4706,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1737 u38 38),Z5853,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6807,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3639,Z7481,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4889,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2038,(R Z6188 u82 82),Z2038,Z2038⟩,⟨(R u49 Z2920 49),Z7099,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,Z7658,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4188,Z7790,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1274,(R Z5246 u20 20),Z1274,Z1274⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6508 u104 104),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3197,(R (R Z7220 u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z328 79),Z4492,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1494 u95 95),(R Z5634 u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2517 49),Z6655,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3328,Z7305,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),Z4755,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1848 100),Z5918,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2768,Z6829,Z2768,Z2768⟩,⟨Z3690,(R Z7585 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z964,(R Z5070 u20 20),Z964,Z964⟩,⟨Z2108,(R Z6227 u82 82),Z2108,Z2108⟩,⟨Z2986,Z7116,Z2986,Z2986⟩,⟨Z3875,Z7680,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4254,(R Z7829 u104 104),(R u65 Z126 65)⟩,⟨(R u26 Z1297 26),(R Z5299 u20 20),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2349,Z6551,Z2349,Z2349⟩,⟨Z3224,(R Z7238 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z406,Z4634,Z406,Z406⟩,⟨(R u96 Z1529 96),(R Z5818 u106 106),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2540 113),(R Z6692 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z7355 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z694,(R Z4783 u20 20),Z694,Z694⟩,⟨Z1897,(R Z6019 u116 116),Z1897,Z1897⟩,⟨Z2801,(R Z6867 u104 104),Z2801,Z2801⟩,⟨Z3726,(R Z7612 u104 104),Z3726,Z3726⟩⟩,⟨⟨Z1048,Z5099,Z1048,Z1048⟩,⟨Z2143,(R Z6284 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7133,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3978,Z7708,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4320,(R Z7852 u116 116),(R u76 Z181 76)⟩,⟨Z1362,Z5326,Z1362,Z1362⟩,⟨(R u102 Z2383 102),Z6588,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3250 127),(R Z7255 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4668 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5834,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨Z2594,(R Z6745 u116 116),Z2594,Z2594⟩,⟨Z3566,Z7426,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z734 15),(R Z4842 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6139,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2860,(R Z7047 u82 82),Z2860,Z2860⟩,⟨Z3762,Z7637,Z3762,Z3762⟩⟩,⟨⟨Z1083,Z5186,Z1083,Z1083⟩,⟨Z2159,Z6408,Z2159,Z2159⟩,⟨Z3096,Z7165,Z3096,Z3096⟩,⟨Z4028,Z7728,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,Z7758,(R u65 Z28 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5216 u20 20),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2245,(R Z6468 u104 104),Z2245,Z2245⟩,⟨(R u127 Z3162 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4452,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u96 Z1438 96),Z5452,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2478,(R Z6631 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3295 127),(R Z7282 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4714,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1786 u36 36),Z5857,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6815 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3645,Z7488,Z3645,Z3645⟩⟩,⟨⟨(R Z887 u20 20),Z4898,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6196 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),Z7103,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3830,(R Z7667 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4204 u20 20),Z7803,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1283 u90 90),(R Z5256 u20 20),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2312,(R Z6524 u116 116),Z2312,Z2312⟩,⟨Z3201,(R (R Z7224 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z340 79),Z4502,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1499 u95 95),Z5650,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2526 113),(R Z6664 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7331,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),Z4767,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5968,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2777 u38 38),Z6833,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3696,Z7592,Z3696,Z3696⟩⟩,⟨⟨Z969,Z5075,Z969,Z969⟩,⟨Z2125,Z6236,Z2125,Z2125⟩,⟨(R Z3013 u90 90),Z7120,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3880,Z7688,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4282,Z7833,(R u65 Z130 65)⟩,⟨(R u26 Z1301 26),(R Z5304 u20 20),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2355,(R Z6559 u116 116),Z2355,Z2355⟩,⟨Z3229,(R Z7242 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z434 65),Z4640,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1540 96),(R Z5822 u106 106),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2544 49),(R Z6703 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩,⟨⟨(R u70 Z702 70),Z4796,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u102 Z1905 102),Z6028,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),Z6877,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R Z7617 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z1057,Z5135,Z1057,Z1057⟩,⟨Z2147,Z6308,Z2147,Z2147⟩,⟨(R u127 Z3063 127),Z7144,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3986,(R Z7713 u104 104),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4342 u106 106),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1375,Z5394,Z1375,Z1375⟩,⟨(R u102 Z2394 102),Z6596,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),(R Z7264 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z4678,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6751 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3579,Z7436,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),Z4847,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,Z6148,Z1978,Z1978⟩,⟨(R u24 Z2872 24),(R Z7051 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3767,Z7641,Z3767,Z3767⟩⟩,⟨⟨(R u24 Z1091 24),Z5191,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨Z3110,(R Z7170 u116 116),Z3110,Z3110⟩,⟨Z4036,(R Z7734 u104 104),Z4036,Z4036⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4046,Z7744,(R u1 Z7 1)⟩,⟨(R u70 Z1122 70),(R (R Z5201 u20 20) u106 106),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2217,Z6436,Z2217,Z2217⟩,⟨(R Z3122 u116 116),(R Z7177 u82 82),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z4362,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1392 u95 95),(R Z5402 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6608,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7271 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4690,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3596,(R Z7446 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4881,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2016,Z6163,Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u116 116),Z7072,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3794,Z7648,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4170,(R Z7766 u116 116),(R u65 Z34 65)⟩,⟨(R u24 Z1198 24),(R Z5221 u20 20),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6488,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3175,(R Z7200 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4466,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1469,(R Z5492 u106 106),Z1469,Z1469⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6640 u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7287 u82 82) u116 116),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4724,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u100 Z1797 100),Z5863,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),Z6821,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,Z7576,Z3663,Z3663⟩⟩,⟨⟨Z948,Z4903,Z948,Z948⟩,⟨Z2084,(R (R Z6208 u82 82) u104 104),Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z7108,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R Z7672 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4238 u20 20),Z7814,(R u1 Z91 1)⟩,⟨(R u26 Z1290 26),(R Z5290 u20 20),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨Z3214,(R Z7230 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z349,(R Z4621 u106 106),Z349,Z349⟩,⟨Z1509,Z5694,Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6676,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7345,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),(R Z4776 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u102 Z2791 102),Z6838,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3710,(R Z7598 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5084,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2135,Z6260,Z2135,Z2135⟩,⟨Z3018,Z7126,Z3018,Z3018⟩,⟨Z3886,Z7696,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4300,Z7845,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u26 Z1306 26),(R Z5309 u20 20),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2367,Z6568,Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R Z7247 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4652 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5827,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6712,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7387,Z3506,Z3506⟩⟩,⟨⟨(R u70 Z717 70),Z4809,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u102 Z1956 102),Z6120,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2846 127),(R Z7040 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3745,(R Z7630 u116 116),Z3745,Z3745⟩⟩,⟨⟨Z1072,(R Z5174 u106 106),Z1072,Z1072⟩,⟨Z2152,(R Z6323 u104 104),Z2152,Z2152⟩,⟨Z3086,(R Z7157 u104 104),Z3086,Z3086⟩,⟨Z4002,(R Z7720 u116 116),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R (R Z7751 u104 104) u116 116),(R u65 Z20 65)⟩,⟨Z1167,(R Z5205 u20 20),Z1167,Z1167⟩,⟨Z2236,Z6444,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z7183 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4422,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1425 96),Z5412,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6616,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R (R Z7275 u82 82) u104 104) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4698,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5850 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6781,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3633,(R Z7472 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4886 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6175 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7096,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3800,(R Z7653 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4180,Z7782,(R u1 Z43 1)⟩,⟨Z1235,(R Z5242 u20 20),Z1235,Z1235⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6503,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3194,(R Z7217 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z300,(R Z4486 u106 106),Z300,Z300⟩,⟨Z1481,Z5506,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z6648 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R (R Z7291 u82 82) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4751 u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1808,Z5870,Z1808,Z1808⟩,⟨Z2753,Z6825,Z2753,Z2753⟩,⟨Z3684,Z7582,Z3684,Z3684⟩⟩,⟨⟨Z952,(R Z5061 u20 20),Z952,Z952⟩,⟨Z2104,(R Z6220 u82 82),Z2104,Z2104⟩,⟨(R u26 Z2978 26),Z7112,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3868,Z7677,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4247 u20 20),(R Z7826 u104 104),(R u65 Z116 65)⟩,⟨(R u26 Z1294 26),(R (R Z5295 u20 20) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2345,(R Z6544 u104 104),Z2345,Z2345⟩,⟨Z3220,(R (R Z7235 u82 82) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u24 Z372 24),Z4628,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1519 26),Z5705,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),Z6684,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7349,Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z4780 u20 20),Z671,Z671⟩,⟨(R Z1893 u38 38),Z6008,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),Z6847,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3722,Z7608,Z3722,Z3722⟩⟩,⟨⟨Z1027,(R Z5095 u106 106),Z1027,Z1027⟩,⟨Z2140,Z6276,Z2140,Z2140⟩,⟨(R u127 Z3049 127),(R Z7130 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3951,Z7703,Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4308,(R Z7849 u116 116),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u26 Z1311 26),(R Z5320 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u102 Z2376 102),(R Z6576 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),(R Z7252 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,(R Z4660 u106 106),Z455,Z455⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5831,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2573 113),Z6736,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3547,Z7413,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z730 15),Z4834,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6131,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2852 127),(R Z7044 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3759,Z7634,Z3759,Z3759⟩⟩,⟨⟨(R u24 Z1077 24),Z5179,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2156,Z6348,Z2156,Z2156⟩,⟨Z3093,Z7162,Z3093,Z3093⟩,⟨(R Z4022 u106 106),Z7725,(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4140,Z7755,(R u65 Z24 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5210 u20 20),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2241,Z6460,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7191 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4442 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1429,(R Z5447 u106 106),Z1429,Z1429⟩,⟨Z2475,Z6624,Z2475,Z2475⟩,⟨(R u127 Z3292 127),(R Z7279 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4708,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5854,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2700,Z6808,Z2700,Z2700⟩,⟨Z3641,Z7482,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4890,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2039,(R Z6191 u82 82),Z2039,Z2039⟩,⟨(R u49 Z2921 49),(R Z7100 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3817,Z7662,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4190 u20 20),Z7793,(R u65 Z63 65)⟩,⟨Z1277,(R (R Z5251 u20 20) u106 106),Z1277,Z1277⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6512,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3198,(R Z7221 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z331 79),Z4494,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1495 u95 95),Z5639,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2518 49),Z6656,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7322,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z630 15),Z4756,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1853 100),(R Z5942 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2774 u38 38),Z6830,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3691,Z7586,Z3691,Z3691⟩⟩,⟨⟨Z965,(R Z5071 u20 20),Z965,Z965⟩,⟨Z2109,(R Z6228 u82 82),Z2109,Z2109⟩,⟨Z2992,Z7117,Z2992,Z2992⟩,⟨Z3876,Z7681,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4256,(R (R Z7830 u104 104) u116 116),(R u65 Z127 65)⟩,⟨(R u26 Z1298 26),(R Z5300 u20 20),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2351,Z6552,Z2351,Z2351⟩,⟨Z3225,(R Z7239 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u1 Z414 1),Z4636,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1530 96),(R Z5819 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2541,Z6695,Z2541,Z2541⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩,⟨⟨(R Z695 u6 6),Z4784,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u102 Z1899 102),(R Z6020 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R Z6868 u104 104),Z2806,Z2806⟩,⟨Z3727,(R Z7613 u104 104),Z3727,Z3727⟩⟩,⟨⟨Z1051,Z5100,Z1051,Z1051⟩,⟨Z2144,Z6288,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z7134 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3980,(R Z7709 u116 116),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4322,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1363,Z5351,Z1363,Z1363⟩,⟨Z2384,(R Z6591 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7256 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4670 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5835,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2596 49),Z6746,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,Z7429,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z737 15),Z4843,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6140,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u24 Z2863 24),(R Z7048 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3763,Z7638,Z3763,Z3763⟩⟩,⟨⟨Z1085,Z5187,Z1085,Z1085⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨Z3097,Z7166,Z3097,Z3097⟩,⟨Z4030,Z7729,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4162 u106 106),Z7759,(R u65 Z29 65)⟩,⟨(R Z1181 u95 95),(R Z5217 u20 20),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2248,Z6472,Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R Z7196 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4456,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5453,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2479,(R Z6632 u104 104),Z2479,Z2479⟩,⟨(R u127 Z3296 127),(R Z7283 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4716,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1787 u36 36),Z5858,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),Z6816,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z7567,Z3647,Z3647⟩⟩,⟨⟨Z917,Z4899,Z917,Z917⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6200 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z7104 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,(R Z7668 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4206 u20 20),Z7804,(R u65 Z70 65)⟩,⟨(R Z1285 u90 90),(R Z5257 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2316,Z6527,Z2316,Z2316⟩,⟨Z3202,(R Z7225 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z341 79),Z4504,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,Z5651,Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6667,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7336 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),(R Z4768 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5972,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2778 u38 38),Z6834,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3697,Z7593,Z3697,Z3697⟩⟩,⟨⟨Z1004,Z5080,Z1004,Z1004⟩,⟨(R Z2130 u106 106),Z6244,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7121 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3881,(R Z7690 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4288 u106 106),Z7836,Z141⟩,⟨(R u26 Z1302 26),(R Z5305 u20 20),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2358,(R Z6560 u116 116),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7243 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1541 96),Z5823,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u49 Z2545 49),(R Z6704 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7378 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u70 Z705 70),Z4797,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u102 Z1906 102),(R Z6103 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2834 127),(R Z6881 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R Z7624 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z1063,Z5167,Z1063,Z1063⟩,⟨Z2148,Z6311,Z2148,Z2148⟩,⟨Z3068,(R Z7149 u116 116),Z3068,Z3068⟩,⟨Z3988,(R Z7714 u104 104),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4344 u106 106),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1376,(R Z5398 u106 106),Z1376,Z1376⟩,⟨(R Z2397 u106 106),Z6600,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4680,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5842 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6752 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7437 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),Z4848,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1980,Z6152,Z1980,Z1980⟩,⟨(R u24 Z2874 24),(R Z7052 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3769,Z7642,Z3769,Z3769⟩⟩,⟨⟨Z1094,(R Z5193 u20 20),Z1094,Z1094⟩,⟨Z2209,(R Z6423 u104 104),Z2209,Z2209⟩,⟨Z3113,(R Z7171 u116 116),Z3113,Z3113⟩,⟨Z4038,Z7736,Z4038,Z4038⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27681 ok27681)
