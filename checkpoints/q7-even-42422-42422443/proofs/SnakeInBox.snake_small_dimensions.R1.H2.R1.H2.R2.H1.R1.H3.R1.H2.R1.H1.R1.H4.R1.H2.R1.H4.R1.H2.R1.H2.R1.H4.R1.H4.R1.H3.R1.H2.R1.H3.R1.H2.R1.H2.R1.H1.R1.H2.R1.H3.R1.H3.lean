import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s11009 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315628107) (lf 3482023) (lf 11140792358)) (node (lf 1243039678052057092) (lf 68725718605853) (lf 783712103512260636) (lf 747687702123823140)) (node (lf 100617059360903) (lf 66528037642343) (lf 819749698234925100) (lf 1099005860212703320)) (node (lf 94905178124558541550600218) (lf 68727329366077) (lf 9932890132) (lf 94905178124558541550600218))) (node (node (lf 11074183301) (lf 51133264076883) (lf 95662008287272) (lf 14764703800)) (node (lf 1228948) (lf 794719) (lf 981870488727535644) (lf 1062939679261392932)) (node (lf 1400875) (lf 68727060930667) (lf 981879284283686956) (lf 1400875)) (node (lf 614467) (lf 3375389) (lf 91268592222216) (lf 614467))) (node (node (lf 13490004103) (lf 51132995510293) (lf 79172353720336) (lf 120959835799626)) (node (lf 51131384569877) (lf 1990887) (lf 94566321848360) (lf 1098969576328855590)) (node (lf 11745452199) (lf 62129856946281) (lf 95665565466670) (lf 11745452199)) (node (lf 113812943986823) (lf 3350935) (lf 747672308692598792) (lf 113812943986823))) (node (node (lf 13892968591) (lf 66526426865737) (lf 79173159485456) (lf 7748515297854340235284)) (node (lf 303139) (lf 15638241477) (lf 7516880936) (lf 8707809066472044118084)) (node (lf 16443023509) (lf 7986667575) (lf 109959216627784) (lf 16443023509)) (node (lf 57730333745161) (lf 3359067) (lf 1044909887320686600) (lf 57730333745161)))) (node (node (node (lf 1138823) (lf 13893165199) (lf 3309941) (lf 11408965674)) (node (lf 1237015) (lf 8389402717) (lf 819740899725983772) (lf 8707610890496253411364)) (node (lf 1035927981061849222) (lf 66527500509225) (lf 7896107278036934131756) (lf 1035927981061849222)) (node (lf 12550815898) (lf 14020088513050675216444) (lf 778296) (lf 12550815898))) (node (node (lf 2617319431) (lf 51132995625029) (lf 117660831187030) (lf 13153894460)) (node (lf 6107144219) (lf 12986944728738600517664) (lf 85770229252124) (lf 9003056033251550101540)) (node (lf 8633913991695749628042) (lf 68727060930605) (lf 94566053969964) (lf 8633913991695749628042)) (node (lf 1663171) (lf 3260709) (lf 9127526408) (lf 1663171))) (node (node (lf 11476787339) (lf 103367511432038939215052822) (lf 774698308798349328) (lf 15570108504)) (node (lf 10537353364) (lf 8929278100447367282850) (lf 981880382318559272) (lf 129749620326456)) (node (lf 1433745) (lf 7852679251) (lf 100062001266742) (lf 1433745)) (node (lf 8486466154191170060422) (lf 3342661) (lf 8707610875103090622472) (lf 8486466154191170060422))) (node (node (lf 149535729000456) (lf 104576584825608357357961242) (lf 837755296490520604) (lf 8707745989688981749780)) (node (lf 1368227) (lf 15906676901) (lf 117655261069352) (lf 1062957271447437380)) (node (lf 134152365310100) (lf 66527500640313) (lf 119855089664084) (lf 134152365310100)) (node (lf 128106595147913) (lf 3408225) (lf 134150351650836) (lf 128106595147913)))) (node (node (node (lf 2483101701) (lf 1687696) (lf 3219847) (lf 129753781469226)) (node (lf 1499287) (lf 6241820701) (lf 963856087936303132) (lf 990882084149461028)) (node (lf 57727112241189) (lf 128108541542600) (lf 963864884029325356) (lf 57727112241189)) (node (lf 68723570860061) (lf 14093861976347205419070) (lf 13556768842) (lf 68723570860061))) (node (node (lf 11208351879) (lf 64327135158293) (lf 6346382602065745772560) (lf 15838576700)) (node (lf 12550643867) (lf 843877) (lf 837764092583575592) (lf 990883183661088806)) (node (lf 59927477723179) (lf 130307833233580) (lf 819750797209681966) (lf 59927477723179)) (node (lf 125357748953282) (lf 3211559) (lf 6125057697579801018376) (lf 125357748953282))) (node (node (lf 13624500363) (lf 118211594469526) (lf 783705508053106704) (lf 129757136912476)) (node (lf 221199) (lf 7852630117) (lf 95665833492520) (lf 1062970465587003448)) (node (lf 11289920815357025861650) (lf 16443662515) (lf 102262903668794) (lf 11289920815357025861650)) (node (lf 57729259987013) (lf 3162443) (lf 990866690986672136) (lf 57729259987013))) (node (node (lf 10134659219) (lf 120960977617050) (lf 85768349745180) (lf 9002956945263654748180)) (node (lf 10773348923201055662114) (lf 7047274567) (lf 8053850152) (lf 9003056050843736145988)) (node (lf 100617327796375) (lf 13872496543862660726840) (lf 8053981268) (lf 100617327796375)) (node (lf 1044945627757707400) (lf 3514795) (lf 11006345252) (lf 1044945627757707400)))) (node (node (node (lf 4630814725) (lf 102158438020456222141603906) (lf 3359103) (lf 13153894456)) (node (lf 14429905047) (lf 14832844956) (lf 85770229153820) (lf 1044925280483246116)) (node (lf 31338833158153) (lf 7181262891) (lf 94566322176044) (lf 31338833158153)) (node (lf 516151) (lf 3457297) (lf 15570108511) (lf 516151))) (node (node (lf 13356032135) (lf 64327403610181) (lf 774698303698042896) (lf 120959433146436)) (node (lf 12550627467) (lf 1990885) (lf 963864884028997672) (lf 882796792335859750)) (node (lf 15906218149) (lf 7584211047) (lf 95665028497454) (lf 15906218149)) (node (lf 1630279) (lf 3522871) (lf 8117306057544056471560) (lf 1630279))) (node (node (lf 3154255887) (lf 66526963769431) (lf 79172890951696) (lf 134156257230956)) (node (lf 10335993998) (lf 7852564517) (lf 109959216431144) (lf 1044942872669356092)) (node (lf 8929061901273685835922) (lf 13724936101522781798484) (lf 109958679658568) (lf 8929061901273685835922)) (node (lf 57729259986953) (lf 3424599) (lf 882780298319200264) (lf 57729259986953))) (node (node (lf 12013723795) (lf 6510321755) (lf 774704905331245084) (lf 1098959680724205588)) (node (lf 15369347237) (lf 15638257831) (lf 8322482216) (lf 1098993765584666706)) (node (lf 66524279136297) (lf 8389615675) (lf 8322416736) (lf 66524279136297)) (node (lf 129206509461643) (lf 3178857) (lf 127554355527716) (lf 129206509461643))))) (node (node (node (node (lf 155653) (lf 7315628101) (lf 3506545) (lf 120957419880486)) (node (lf 1220755) (lf 6510321749) (lf 783712104586002460) (lf 747687704002871332)) (node (lf 819750800901554310) (lf 66528037642313) (lf 837764095133827116) (lf 1099008059235991640)) (node (lf 102816351084699) (lf 68727329235005) (lf 11006631972) (lf 102816351084699))) (node (node (lf 13221666949) (lf 48933972369477) (lf 117660831105108) (lf 15570108472)) (node (lf 1228936) (lf 778331) (lf 981870488995971100) (lf 1098968476817227812)) (node (lf 102815948431499) (lf 68727060930661) (lf 94565516967980) (lf 102815948431499)) (node (lf 680003) (lf 3391773) (lf 93467615510536) (lf 680003))) (node (node (lf 13490004101) (lf 64327672045589) (lf 79172890591248) (lf 129755928952906)) (node (lf 10478164982626875818004) (lf 1990891) (lf 819750793317302312) (lf 8560280133385698639910)) (node (lf 11745419407) (lf 202317723713644) (lf 95665833902126) (lf 11745419407)) (node (lf 118211393151111) (lf 3547567) (lf 747672308961034248) (lf 118211393151111))) (node (node (lf 149534722342920) (lf 66526963769417) (lf 79173159682064) (lf 882786896731209748)) (node (lf 319523) (lf 15638241445) (lf 8053751848) (lf 9002956971651933814852)) (node (lf 11946721428) (lf 66528306077785) (lf 117655261069396) (lf 11946721428)) (node (lf 13490512069) (lf 3391835) (lf 8560280116893024223240) (lf 13490512069)))) (node (node (node (lf 7158066364012550996100) (lf 113813011087502) (lf 3424633) (lf 11408998442)) (node (lf 5838921751) (lf 6510321693) (lf 819740902410338332) (lf 9002758795676143108132)) (node (lf 8486322024707295297670) (lf 108807456308923179341512744) (lf 900814489917128748) (lf 8486322024707295297670)) (node (lf 12550750362) (lf 14020088513050138345532) (lf 778300) (lf 12550750362))) (node (node (lf 4764803079) (lf 64327672045651) (lf 117660831383638) (lf 720956)) (node (lf 6107389979) (lf 12986944728738600517664) (lf 85770229448732) (lf 9003074047650059616292)) (node (lf 1417261) (lf 7584194605) (lf 94566322405420) (lf 1417261)) (node (lf 1728707) (lf 3309861) (lf 120955406614536) (lf 1728707))) (node (node (lf 13624270987) (lf 118211594469526) (lf 783705505637187600) (lf 15838576728)) (node (lf 14765236378) (lf 7315726437) (lf 95663954444328) (lf 134148203708472)) (node (lf 1417361) (lf 7852679219) (lf 100063075008566) (lf 1417361)) (node (lf 8486466157489704943750) (lf 3162439) (lf 9002758780282980319240) (lf 8486466157489704943750))) (node (node (lf 1187977) (lf 104576584825608357357895706) (lf 85767544438812) (lf 9002893894868871446548)) (node (lf 1400995) (lf 16443547845) (lf 117655797940264) (lf 1098986069003272260)) (node (lf 16375906452) (lf 13872496543863466164312) (lf 7516979284) (lf 16375906452)) (node (lf 15638012101) (lf 3440993) (lf 91270471270436) (lf 15638012101)))) (node (node (node (lf 4630585349) (lf 1638544) (lf 3391869) (lf 134151828045866)) (node (lf 1761431) (lf 68725718556701) (lf 85768350105628) (lf 1044925280483213348)) (node (lf 31338833174537) (lf 128108541542600) (lf 94564443127852) (lf 31338833174537)) (node (lf 68723570745373) (lf 3187075) (lf 14093639762) (lf 68723570745373))) (node (node (lf 13355835527) (lf 51133264076869) (lf 6420169578360718196752) (lf 16375513148)) (node (lf 14698127515) (lf 106994141370981130044981282) (lf 900814488306286632) (lf 1044926379994841126)) (node (lf 59927477723173) (lf 130307833233580) (lf 819750798014988334) (lf 59927477723173)) (node (lf 109964384813188) (lf 3359023) (lf 738665109437841416) (lf 109964384813188))) (node (node (lf 909820593553129611) (lf 53332287348821) (lf 783705508321542160) (lf 134155183489116)) (node (lf 188431) (lf 7315693637) (lf 102262098051112) (lf 1098999263142838328)) (node (lf 12550856883) (lf 16309182643) (lf 102262903865402) (lf 12550856883)) (node (lf 40136939708425) (lf 3359055) (lf 1044909887320424456) (lf 40136939708425))) (node (node (lf 10403094675) (lf 120960977551514) (lf 85769423487004) (lf 990873288056700948)) (node (lf 88255274378863047984037892) (lf 7047274535) (lf 8322285608) (lf 9003074065242245660740)) (node (lf 12282380454) (lf 8389615731) (lf 8322416724) (lf 12282380454)) (node (lf 1663051) (lf 3539297) (lf 107763145932836) (lf 1663051)))) (node (node (node (lf 10000343173) (lf 102157552558725185994768402) (lf 3383707) (lf 13556596792)) (node (lf 10134659209) (lf 14832844956) (lf 963856088607408156) (lf 8707745998485074772004)) (node (lf 57728185999397) (lf 15906726059) (lf 963864884700430380) (lf 57728185999397)) (node (lf 516143) (lf 3490065) (lf 15838576735) (lf 516143))) (node (node (lf 1122313) (lf 48933972254741) (lf 783705503087001616) (lf 127556503011396)) (node (lf 14698111115) (lf 1876163) (lf 94564442800168) (lf 9002893904764476096550)) (node (lf 129753983303844) (lf 7584211023) (lf 95665565368366) (lf 129753983303844)) (node (lf 47834058006599) (lf 3359035) (lf 8560027915313891016712) (lf 47834058006599))) (node (node (lf 5301985295) (lf 66526426882121) (lf 79173159387152) (lf 7231871355800711905300)) (node (lf 2214830097) (lf 6778560549) (lf 113257214492712) (lf 127550328864828)) (node (lf 12013838485) (lf 16443654372) (lf 109959216529480) (lf 12013838485)) (node (lf 57730333745221) (lf 3178841) (lf 1044909887320457224) (lf 57730333745221))) (node (node (lf 12013756563) (lf 6241869909) (lf 774704905868115996) (lf 8560280123490093989908)) (node (lf 1026915284114751620) (lf 15503777959) (lf 7896026213243641315372) (lf 1044956066809086040)) (node (lf 1531963) (lf 8255135803) (lf 8322482272) (lf 1531963)) (node (lf 1053962173196812426) (lf 3285391) (lf 129753378816036) (lf 1053962173196812426))))) (node (node (node (node (lf 1106053) (lf 12322920488879339913230) (lf 3539313) (lf 127554489745446)) (node (lf 1286293) (lf 68725987057749) (lf 783712105122873372) (lf 8117315080136474017828)) (node (lf 1035927981531652258) (lf 66528037642281) (lf 837764096207568940) (lf 9003074085033454960744)) (node (lf 102816283967642) (lf 68726792364093) (lf 11409285162) (lf 102816283967642))) (node (node (lf 13221798021) (lf 64327403610195) (lf 13087014996) (lf 15838576696)) (node (lf 1212552) (lf 778327) (lf 85769423945756) (lf 8560280132286187012132)) (node (lf 102816082649227) (lf 7584194661) (lf 94566053838892) (lf 102816082649227)) (node (lf 1614019) (lf 3490077) (lf 9127264264) (lf 1614019))) (node (node (lf 900799099506311300) (lf 64327135043605) (lf 79173159026704) (lf 120960372670546)) (node (lf 85837127663781805736280084) (lf 1925315) (lf 837765192095219752) (lf 8707908129171172032550)) (node (lf 96218677297294) (lf 202317723713640) (lf 95665565597742) (lf 96218677297294)) (node (lf 7896134315035445444742) (lf 3178821) (lf 747672310840082440) (lf 7896134315035445444742))) (node (node (lf 149535729000462) (lf 103972048137830297584173128) (lf 774704900767809564) (lf 8117450179329202356244)) (node (lf 417827) (lf 16443613413) (lf 8322187304) (lf 990899676335767620)) (node (lf 16376021156) (lf 66528306077753) (lf 117655797940308) (lf 16376021156)) (node (lf 15638012103) (lf 3318163) (lf 9932570644) (lf 15638012103)))) (node (node (node (lf 1089541) (lf 13893181585) (lf 3449251) (lf 11409227818)) (node (lf 1237139) (lf 68725987057693) (lf 837755300651417628) (lf 8560054952304818077732)) (node (lf 31338833174565) (lf 108807751456828358694338600) (lf 900814490990870572) (lf 31338833174565)) (node (lf 33539064438813) (lf 1007727) (lf 13154115652) (lf 33539064438813))) (node (node (lf 11208302727) (lf 64327135158341) (lf 13087211616) (lf 14764703804)) (node (lf 10537361555) (lf 1585320401457348640) (lf 783720896249823272) (lf 91263492096038)) (node (lf 33538124898341) (lf 8389500973) (lf 94566322470956) (lf 33538124898341)) (node (lf 1613893) (lf 3326245) (lf 127552476479496) (lf 1613893))) (node (node (lf 11476885643) (lf 14430126230) (lf 783705506442493968) (lf 16375513176)) (node (lf 270359) (lf 7047258181) (lf 95665028186152) (lf 127550328864824)) (node (lf 11678351504) (lf 7718199347) (lf 102262098264122) (lf 11678351504)) (node (lf 1646665) (lf 3260743) (lf 74770817679368) (lf 1646665))) (node (node (lf 3422724115) (lf 121510733439179) (lf 963856087935942684) (lf 945837291514511380)) (node (lf 1466531) (lf 16443547813) (lf 119854284357672) (lf 9003002007648207601732)) (node (lf 93696104730989123407855638) (lf 13872496543863466164280) (lf 8053850196) (lf 93696104730989123407855638)) (node (lf 13490495625) (lf 3473761) (lf 93469494558756) (lf 13490495625)))) (node (node (node (lf 2483200005) (lf 1728595) (lf 3416479) (lf 11945836594)) (node (lf 12282159251) (lf 8389369885) (lf 85769423847452) (lf 1062939679261130788)) (node (lf 57728185999399) (lf 15638249672) (lf 94565516869676) (lf 57728185999399)) (node (lf 1423205656064114732) (lf 3482023) (lf 778328) (lf 1423205656064114732))) (node (node (lf 11208417415) (lf 64327672078421) (lf 702640712344371216) (lf 111063828348996)) (node (lf 12550627475) (lf 1892581) (lf 927836086473162792) (lf 1062940778772758566)) (node (lf 11611234469) (lf 15906717868) (lf 837765194645454894) (lf 11611234469)) (node (lf 1026930679425286276) (lf 3162419) (lf 738665109706276872) (lf 1026930679425286276))) (node (node (lf 1171471) (lf 66526426882133) (lf 819734302656217104) (lf 129757942218856)) (node (lf 1269911) (lf 7315693605) (lf 109956800512040) (lf 1062977062656868408)) (node (lf 16308953267) (lf 2007157) (lf 963880277192114248) (lf 16308953267)) (node (lf 57730333745223) (lf 3162451) (lf 1062924286098341896) (lf 57730333745223))) (node (node (lf 12013707411) (lf 1810525) (lf 85770228793372) (lf 1044916484390453268)) (node (lf 10773348921001831055364) (lf 6912794663) (lf 8053981224) (lf 1044943972181147718)) (node (lf 12282380438) (lf 8389615723) (lf 8322482260) (lf 12282380438)) (node (lf 99740291233317385788735498) (lf 3162467) (lf 11006574628) (lf 99740291233317385788735498)))) (node (node (node (lf 11074084997) (lf 1089988771729391762) (lf 3506559) (lf 14093533240)) (node (lf 10067542152) (lf 14832844956) (lf 963856090218020892) (lf 9002893903664964468772)) (node (lf 57727112224777) (lf 15772246187) (lf 963864885774172204) (lf 57727112224777)) (node (lf 565315) (lf 3522833) (lf 16375513183) (lf 565315))) (node (node (lf 22541129293829) (lf 64327403610133) (lf 79170474672144) (lf 129755526299716)) (node (lf 14698373275) (lf 1876131) (lf 94565516541992) (lf 990883183661350950)) (node (lf 1433647) (lf 7584210991) (lf 95665833803822) (lf 1433647)) (node (lf 98531217821735768226848834) (lf 3506491) (lf 8707601867903835865096) (lf 98531217821735768226848834))) (node (node (lf 11745222795) (lf 53332287332425) (lf 963849493416689680) (lf 747678907909849108)) (node (lf 6509830173) (lf 15906709733) (lf 117653516222504) (lf 891820484265033796)) (node (lf 16443138213) (lf 8121147479) (lf 963880277863219272) (lf 16443138213)) (node (lf 48933166948361) (lf 3277145) (lf 882780299661443080) (lf 48933166948361))) (node (node (lf 14161436819) (lf 51133398294557) (lf 774704906136551452) (lf 9003001981259928535060)) (node (lf 30239724216359) (lf 127558852591782) (lf 819749696624312364) (lf 1098999263142838360)) (node (lf 33539064487979) (lf 68727732019261) (lf 8322482288) (lf 33539064487979)) (node (lf 6241738821) (lf 3375473) (lf 11140530214) (lf 6241738821))))) (node (node (node (node (lf 1138821) (lf 13893198023) (lf 3178869) (lf 129753513033766)) (node (lf 1220741) (lf 53332555767837) (lf 783712105391308828) (lf 8560036937906308562980)) (node (lf 1035923583015338118) (lf 62129453998121) (lf 900814489111822380) (lf 1035923583015338118)) (node (lf 12550815914) (lf 14020088513050675347548) (lf 11946156082) (lf 12550815914))) (node (node (lf 1105927) (lf 48933972369429) (lf 13087211604) (lf 16375513144)) (node (lf 3959660571) (lf 778319) (lf 85769960816668) (lf 8707908128071660404772)) (node (lf 8633859947400709554314) (lf 8389533805) (lf 94566322274348) (lf 8633859947400709554314)) (node (lf 1630403) (lf 3178789) (lf 107761266884616) (lf 1630403))) (node (node (lf 5033517067) (lf 103367511432038939215151126) (lf 774698306382430224) (lf 14764703832)) (node (lf 10478164998020239958042) (lf 1990819) (lf 95663149137960) (lf 120952453562424)) (node (lf 1433773) (lf 202317723697256) (lf 95665834098734) (lf 1433773)) (node (lf 8486430125394151096454) (lf 3260741) (lf 8560036922513145774088) (lf 8486430125394151096454))) (node (node (lf 1224996691971784712) (lf 12691792317210438565960) (lf 783712100156768284) (lf 8560172037099036901396)) (node (lf 1351843) (lf 15906676933) (lf 117654187327528) (lf 1044942872669519940)) (node (lf 16376021140) (lf 66528305946681) (lf 117656066375764) (lf 16376021140)) (node (lf 13490512009) (lf 3375457) (lf 9932832788) (lf 13490512009)))) (node (node (node (lf 1409359877) (lf 13826064528) (lf 3187075) (lf 120957688315946)) (node (lf 1237127) (lf 8389369941) (lf 900805693824106524) (lf 90165859516452)) (node (lf 22542605918217) (lf 15638249700) (lf 900814491527741484) (lf 22542605918217)) (node (lf 68723570860077) (lf 974959) (lf 13288333382) (lf 68723570860077))) (node (node (lf 13355786375) (lf 46734814781461) (lf 702640709391581200) (lf 15570108476)) (node (lf 10537361547) (lf 1585320401457315872) (lf 819749693805658152) (lf 91265371144230)) (node (lf 59926403964965) (lf 15906717924) (lf 819750796135940142) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 3162407) (lf 129751499767816) (lf 97926681115941660810297348))) (node (node (lf 13624369291) (lf 14430027926) (lf 783705507516235792) (lf 127558113624156)) (node (lf 270351) (lf 7047258149) (lf 95665565057064) (lf 1044956066809086008)) (node (lf 1466419) (lf 16443662547) (lf 981886979791339578) (lf 1466419)) (node (lf 48933166964805) (lf 3342663) (lf 74772696727560) (lf 48933166964805))) (node (node (lf 5570453523) (lf 121510733373595) (lf 981870486713860124) (lf 8707809040083765051412)) (node (lf 1351717) (lf 15369543845) (lf 7516979240) (lf 8707908145663846449220)) (node (lf 93696104730989123407757334) (lf 13872496543863466033208) (lf 8322285652) (lf 93696104730989123407757334)) (node (lf 15638012041) (lf 3490145) (lf 11006312484) (lf 15638012041)))) (node (node (node (lf 4630683653) (lf 50033618231379) (lf 3506557) (lf 491576)) (node (lf 12282159239) (lf 1810650) (lf 85769960718364) (lf 1098968476816965668)) (node (lf 57727112241161) (lf 15638233288) (lf 94566053740588) (lf 57727112241161)) (node (lf 516155) (lf 3326217) (lf 14764728412) (lf 516155))) (node (node (lf 13355901063) (lf 51133264076821) (lf 702640714760290320) (lf 13154058308)) (node (lf 14698111123) (lf 1925349) (lf 94563637493800) (lf 1098969576328593446)) (node (lf 15906218155) (lf 15906668716) (lf 95663954755630) (lf 15906218155)) (node (lf 125357547602052) (lf 3424567) (lf 738665111585325064) (lf 125357547602052))) (node (node (lf 1140973575) (lf 53332287348809) (lf 79172354080784) (lf 134155988795496)) (node (lf 1237135) (lf 7852564549) (lf 109957605818408) (lf 1099008059235991608)) (node (lf 12550824083) (lf 68727597867093) (lf 109957605916744) (lf 12550824083)) (node (lf 48933166964745) (lf 3408215) (lf 1098953083654176776) (lf 48933166964745))) (node (node (lf 14161191059) (lf 53332555817045) (lf 774704904257503260) (lf 1062930883168370708)) (node (lf 10773348923200854310916) (lf 15638257863) (lf 8322416680) (lf 1062964968028831826)) (node (lf 12282282134) (lf 8389615707) (lf 117655798153302) (lf 12282282134)) (node (lf 120410416439435) (lf 3195235) (lf 120957285662756) (lf 120410416439435)))) (node (node (node (lf 13221568645) (lf 1089990970752647314) (lf 95660598951971) (lf 720952)) (node (lf 10067542152) (lf 1810588) (lf 981870487116922908) (lf 1044925280483475492)) (node (lf 57728185999369) (lf 1941613) (lf 963864886311043116) (lf 57728185999369)) (node (lf 581699) (lf 3293461) (lf 90169080578056) (lf 581699))) (node (node (lf 9740205152082650513412) (lf 64327672045637) (lf 79171279978512) (lf 13556711498)) (node (lf 1286173) (lf 1925351) (lf 94566053412904) (lf 1044926379995103270)) (node (lf 11142328850567594819598) (lf 7449731119) (lf 95665028595758) (lf 11142328850567594819598)) (node (lf 98530627489893313900199942) (lf 3277117) (lf 9002749773083725561864) (lf 98530627489893313900199942))) (node (node (lf 11745222791) (lf 66526963769429) (lf 79172354179088) (lf 9002758786880050085908)) (node (lf 6509830161) (lf 16443580645) (lf 6443139112) (lf 945863679793578052)) (node (lf 16443138197) (lf 8121147447) (lf 963880279473832008) (lf 16443138197)) (node (lf 57729259970569) (lf 3293529) (lf 891787498916200456) (lf 57729259970569))) (node (node (lf 1220629) (lf 6241869853) (lf 783712102706954268) (lf 747687701855387684)) (node (lf 88859811084653856798556166) (lf 1908841) (lf 819749697698054188) (lf 1062977062656868440)) (node (lf 94905178124558541550665754) (lf 68727329366109) (lf 9127583752) (lf 94905178124558541550665754)) (node (lf 7315480645) (lf 3457393) (lf 11140562982) (lf 7315480645))))))
set_option maxRecDepth 524288 in
private def p11009 : Prog := (q (q (ReplayFast.packedGroup 6 0x37c39a40e1859e038210bc2cd0e39066e13e821681fb066c07e44a380321c620cec191094505be0ce816e8e6f0074208416d86be05b20e2c037038900ce01980d881c70bcc071473580b20e561ca812684df013c13781fa8e3b074400b44dd89ba096426f4001800206ba012c2ef0049038608e80e08d73006435c402985e600a408b80e286e30b6c38e43598e560dc2040c2e70cb9017e040805f06b11cce06e872f05591cc6093872f876e0d12393c0bd0315071e17b81c6852f0c740fd40b3852e02cc14f424b8126092a38ec01901ed1c6600885a68247048c05c81848cb709b432d470d8e1a038a189c2c105720c4a389c3490e2507660ec803e8e1f0d3c31e4129858604a2382c2bf065d1b76172835b05860cba360c07502b11aee172835a8d730814070469d85be0c4234dc2f101fd19b60f581b08cc30d3c1ad465f80fa0d4c0ac464385da03ea0dac2eb003f007c0da464185c219722f3c02d0205065e0cb837907ed0c6e18d832e8a5b02f413844a3814e05fe1bc817e8933037c157448b851a139220ec4ab02f2122a1f9c2db035d0ee61dc83f28837106c34d852288371a6c1968578882b105436a83670e0910561b183690dad0dbe06085e686bb0d741b740ad815a03221d2c32b064e14b213cc289051609e4251437b83da10521b0c1ef06290c5e144828b05061262045c08b06c102ae1bd80aa80cb036c0324315862a0ad418b421981b60e6c1d28218881b036c1ca840c877b037420640c5877a031220cc093049d0d861b0816c877b0e941de4415803e06ca209c09101410f661ec83ea87c70f8c1f44205840a06ba032c32700c906060538180815f02b4057800a830306440c0440f869e190a032c059067a01921f2c19107c9103614682ac83030de40c043c387860d0a102c3ad0791016e02d820487cb029c14680dd07c909ae0488174815702ac135440585f21006016810687e30b9c0d8438b87160e341a143e58e3a031a1e1c3b7055d085e0548377042e09a21e0c2ad076f0fbc201439d81ae028a0fac0df03e90cde16e830e84331c6406341f5866e049a032c06506860e7420241bd851a0aa20dbc1a9036d068607483b6819b0d7406640c381ba030a0cfc2250e4d05be009864082a306840fa40ff833e06f207ac19902dd038e07180fe81c3038407a40f181c203c207bc0e101ed03960728150837f067c0df41a38346086210dc1a3043509ae151826a87730f0c1dc439d87860e721d2c3f107490e6e1f8839a875b0f041d6439787820e5a1efc3e507bd0ffe20083fe87b310341ec43fb882a104a1f1c41507c50fde20d83f687c3106c1f043d388360f4a1ddc41b07750f761fd83dc877f0fec1df43f5881e0fd21eac40f07a90e4620e839087ef10641c842b387ee0aca1fac3f50565197601181b482ff065c0bf4181832e0602134c2a304d109261528248840b0a9c10242a985420aa2328c0e90ca100960d280248cb706ac36e412781be0ab2075c0eb024d06c60d281b0821303a4084410581d20412085c0e90215040e07481028393069c0e4415981da0562094c0eb0251072e0d381ca838f069c0e341c5834e07120fdc1a903f5087e0d5821e8813008c38743b78de6042417c81f0873f196c32f86c104761aea00bc017035d08c620683b6816302c4064405f873e102202ec05f00ba002a0d7c19d035d00c605c8030844b08c4112823d04721982118c65d046208b4331465d8cda091436f421d8356087232dc65b0d72091432e465b847a08e432d43d781ce007432882b501f5091e05380c4819b0a94397821707c20f8c20d841507ce0f5c34e80cd048d1cbe055837b042e09a2157c2a1055d1cb612f825509cd1cae1f5840b881a102a155c2a101ba0a1c155472985f20c3a38fc2ef0e3d1c9e33586eb044e1b8a10ec35304391c9605780c8843b01f410e41b783e2081c0e54025804a06da36ec077043d194601681088c8706ac03b821c8c7b06ac10e4635812205da1e8c0e905f204121d9c3d10765080610086e703b21b72100c1df03a61bd20fec63503fa18e40ff865083fb18d410081fd0c7919060ef82cd035d080610086358c86190410186348e47024c126409f81aa027a390c0d501450e7e1f2839e8e3f009407d4709840616ba379c2fb0e111a7612f82aa855b0a8415643b5881e0ed234dc32b064e149a16cc69b05b20b54379469b8d360b4434e416d833205b2061c2a1055a030c38ec3e9074710541d1471b8126028a083c0e9020d1c2607487088e330344032413f867a0d1207ec33d01fa04fa1f7c3f107dd1c5e04880a2807f00ac01f471587260f12389c38106b1026604c817487fb01ac02243f98012001c022407381360362038c07300e203621d7c3f9075d06ce0d281b287a3106c1fe43cb881e0f421c9c39307951c461e583f9881e0fe22f9c09301b1104617180fa8733079418841b5834a06da006c013002200341cc85f3036a17e21d8c411076106d60d281eb03691c3e0d282eb036d03ee07380fa87330e642f982e10bf11c3620783ae87330b8c177863a866f01a41f6833588020e6204bc337056e0cd204ac097012a002a385c08f011a002a384c03902110e561f6839507320192383c631040618b22efc1d103be076c2ef40f381c203ca018c12303150056018803501b1003e00780150b3d) (q (ReplayFast.packedGroup 6 0xde01b80930395176e11283b68abf17d42af862a845f08bc2ff448f8c1204c430b435b856a0b041ad4071891e002c03880a089af04cc30b4277823e046413b865485b71a7c08f85b6825f18942f7812f0c110b5e06b80a082171c5c390810a81c30b5c16d80e10d550be611b867c82170be4085434d810e135a0e4c64906ca1932019c03303910896112834c8b83005408144158c8e0da432743cd882a0f322d9c61f06c6188a2d7c56d0aea0a3424b428589560a142534333848a090c3724237847608f411b86ec84e702dc13941df8c92077c31b415782ae002a173c2e7066516b61b286328afb02bc06c456980ea002a027c04f01b1159605b82708ac3014c005404b809e012c039455f8266192a284c5dd0a1e142412c850a817302e405ac0b500150b76393807c80bb020c043805c83d30b740f4455b8466099a2aac093014114b602e814489d7050407544e5803a190a271c04d01b10ece0f3824e869b0ecc271425784ae1592072c34d01c90ae615c830e87670ecc27844918926124412c849689bb09642ba42ab84be0aaa24cc11b023216b213ec28b04f904fe1d1813e806700dc019431d817a14b410e818881d7014418e80ea834b0a2424c4069834a01a205bc1a5016d02be0d280ae86a706941a944d7834a186a04ac1a50129123e0d2870a8017069400542c9834a0b22216c28d0e6110ae2fe81110c45069e1af81a6885316cc2e0405d834a039c02e422f845e17c2213c3a307d20ef2212c5ed0c15108e0898682857b1ad436a81110d2908d630885fb025a18c2117c1110c5d039e07680e70579011600d8044844b1cb426e419f844a067c247822e844308d411982210dc50dd62b485ae85670dd41b982b2861318e4322822d0ca5069e18481790bb506960d381a4848f06441234387870e0fa215dc0c901ab035405041a7834e0aec211842b04be10a215dc2bb04a6095421642bb884e096421241a98c96135c31b41a5834a06a426b82bb0c95135e0ff863e834b069431b422f8cf208bc37c439581be0e521f1c0850191066e14680dd04a6066c1f182a884970f941de41ab88060e6c03141a7834e06ac125406180c2082a24cc3270685104626b841109e2098426f441184c60974271440b85120a0c27243d98d3e0d9435143cd8e061bfa1d9c25f04a613aa1d2c66b046a19921b5c667047a1bc21a8c69306c61a5a19fc2db0d710cde136807c865f0cfc1e642e185da0d6a157c2e10cd9033e15c832e80d3006c157406380c6033c034432d85020cda082c10502060afc38c426984d2049a167c33d0e5e1262078c2cf01e10af615e8164858b0b74162832e85d70e94294832d0af90b1615f82b7061d0aee16282bb065d071e10381c6844f089c33b86e9045e1bda113c5df0476089c370410780421042079c10701e502de05d80b681ff0e4c07f42c7817a062215ec2bd058e0d6a0d8c2eb03610d2616f835a816f02dc0054039828200e218cc02101f5054609c8582808f0a9c1518047063205420d1c2a3054a0d240d14345854e0a9434d433f87ba099a157c07700150a5e01581be84930abc1ec82488303014414b410b802a042a062c0a7018a0602198c2f9021104fe06d8193018d03f61828059027e0ecc07e431f89320fac1f6840b07fe0dac1c783448623024404e42fb86a20562140c2b5057e0cc213bc68d02621a62022c02f008906ce01181b283d30bdc0f48310819b09dc06640e1863e0a0202dc33f00b5004600880e080730bec01c44d58aaa156c2b082530abd096e12d84d48c171b3434781110d5d17b62f6811b022a1a0a2f6c69f021a1afa2eac11502361a122aec6b10d9e0444348455b8aaa097c2ae45558aae156c12c85548ba7174c09881330bd9174e2f8812f0c15123e0cf82250476088c33842e985d203ea1dbc3b70c950f06249848f04c2129a1a1c3c106851726042809f019116862e485a10b3d172608981190bd5168608685a08b7b172434a85d30b7917262ea85d3021a17222eac5d5021e1ad22e9c11902261a222d9c10f0b650ede1db85f48b8f046408786b68b77044c34545b3823a1812102c37105b6006410245b18cd217042dd85b1022a16ca2e0c5c1023604342e345c18b82174a334c669023e044c08c86868cd319a433f81170d2519a608e810f0d65170608885c08abb09542ae44e78b9e1a3c08786ae84b719bc12d826309cd135626c872d09a9168e35786cd022e173a26bc4d909aa097c26b45698b4604bc2cf43b7825e1832165c2cb05a61b9a16ac2d505961a7a1a9c70b014501f61a9807c85030b4c16c4269876e0d1a054c37701520a04134427f852a09fc1488568870f0fec1c3407d80fa087a0a9c1530cd206222edc0df0e6917662ed81db03c217622edc6d903ba176a337c4f104ae13aa30dc70b0c36002a334c0d502e9077e0ef85a88c37020c04e417381d203b40b945df8cde088c334415582aa09aa2eec5dd0a4a095c28f45dd84c6096c28d430386060c2425e4197832e0e8228cc1530131080610085dc875f0a2428c43858c4a18640ff861a86170e141c086d2820f1c341d34035806a042201cc039020d0bce1798029075e0c2a2eec5e10bbe17720ddc4b5096606ec25c470386ca1c0a39ac26306b20aba0e3c1e9005e071a38ec4bd065a13da38cc00901d5033612c80cc84fb) (ReplayFast.packedGroup 6 0x20404f400b81d201e40b8804f0015056608482c102b106a61ad8164830309b40c0401f85de007a0d0c1690425065e0b48036811315742ea808883130d441b483670d5106160b4814c830718f40924141828211da0bbc03b0019050623c816908fa10c414480df055a0fb41ff832708ca050423d4157825600320a4c1570291008e1638022811b18ac1b7864681070234041416980d6052c006412d843a05a2070c0e105b1048e09183ae81db03b42154033825a0b0c1818032827318ec32a82030c9d0226044855c825b12fc18184b281131a9408686c280a3014404484aa825311dc29381910a05048e141828f0a4d03ce042829e816b061409180b481af035c02e80a0806f1b7401b40ed81e6178c08d85b8819f097c12a849a809b013409440cb81da15a2043c0870bed02be05780ca806f00dc04b4087825a18b2040c0430082002a01bc13902d6020416280cf030604e40b2816b00ea04dc0a380e7010e00dc3908188806f05ac043809b0082100401b81770069063e14581f48313039c0c481f0831b1c9c0fd418b871a0d0a0a2c5af050a0a1c149857a825f09e40978144831308440e08209040e15820abc291051e11d2092c3090442055c11f812482af088411486ea8293122c26f414584f209fa03ec72700fa061a0a0c305068d04be13d8291093d049611586de82430b7432f40fd892e1254244847f086a03f423541138ace13742b741078b3e047c2fc41058e12169a079c119023e1a92075c36706d2195a024c04909c5031618586d707061b42051c6190c4a080c310408f8e0e18a2044c18d0aa501460c9818f091900de0188157030d00d60b286c102d500ce1838528804712f419384c0801b025c2e4800d01d600d4390818b0046096c01984bf08ca12cc26084b10606064436d4033806a041a011c00d0e42062c38d8023006a029403f820d006610e425d8465098212c406f828d084e091a019c22504ed008e0068035014a01fc39087170e36028c0c58023020e03ac01a80a5006e176a011c4bb097e12f425a8465095e130425882a1067603741af828d032e091a006c12f01ce03ac1ce8035014a1c8438b871b01460414044808f0046096c019855f097612fc25e8465095e12e425984c1060603741af828d0bc21a7c37f86bf0e660924006802b05aa0bd419e80f28067008407d834d056a0144019820a8047028c044871b0e2e04bc073812101d600d4052807f041a05340a08113097612fc23284af0972130421c80df06be096414680c5049212c40dc812503e2008c1a941418e3e07c41038140825f04bc0758035014a1c5c38d80a304b604140e281bb0abe1c7c0b082010c3e13640ef83cc825f04840758035014a01fc39087170e36028c01b812f097612fc25e84b508ca12bc25c84c105420cec06e819906be096414680c5077a0f0c39984b107d60f9c0c4823107ee053c0af837d0b5a022a01bc71f004203ec0f882b5006d04be38d80350225041e208827681d703ac38b80a3011e0cc419680a5073a1c6c08382ff006a051411283b7097612b425e833d05f2021423240eb8e360cb418a803503d604bc0a480eb028308940d4412f814a1c6c196810705fe00d4112855f097612fc21c84bd063e12dc1ab84c0822708942af40358596068405287170146044c0828035056a0a0418c8141025e1422089c71b059606840528721022616c4284871f02b6021426a82570bb20f040c6819303121542165c1a1062906de17385a48343029438b80a3011e06dc165814102261c7c0d042cb820e0cc416541b78e3606dc28342e78c4604742f741b78146023c38d80a505e60b9c38f8021010a0ba407d82b5036e0a7c0fe42e78e2e028c04785b1020a068401a82bf05ce04ba179c2f3014a041c051808f0e2e0cc42d042f3865a0294083842285b70f940de42cb874a139a0efc27703be04f407581a883bf077c16586490c0216a419582f28227168c08982db0b89044e08a81130bc10b6e08f81130d7d09de306864b026218aa0a0c5cf05b6046c1f9412f84ee04ba082c14102090b4e16682d30da9123e24786248847108c312415980f20562211c4d70bdd10162d9862687e704642f043a58ba20e921bac5c70d2d09de13b8374821f043c35643a5884616da163c32b0e3905ce0b9817484ff09fc24942358ba608d2131c2c7053101e603c8262837712cc0dd84bf06061bd2161c4b30a1e0c142864183856a1c12094c18302520562122c6e70cea091438042b985820ae2114c2290df1033e16180ce82171014085425d85160972199c23d066506f606e81bc803300641f942c981ce0b2217cc28b0e6503160c880c485e7045c1794243851e12a211bc31704ba124a0b9c23302e505d60ba8237074905d637286eb0486198a0b9c23905f102560ba81730129098e03d80d88107020c050425d85220a542b7425789aa09741318256870f0e1c15643af8506144a130c3af0a36142c13085248a37097412f850e8a23144408c81130d0114462da810d0b85141e28385110a4a095428d45118a22094c28f45078a2e141c28945dd810e020c00545098e3614222e7c68f0d9a04742e745d1823204342e2451184be141e12c8510875f141c28b82630a250a0e14183ae825b04b4307448b891611aa215c5d10d9e0474348425b8e36096a0e5c42b0bdd))) (q (q (ReplayFast.packedGroup 6 0x2e40db409b8b760dd204cc327051209a2049c2750cc209c4097408b819e124203bc36d0e560ab201bc2df06b60c3a007c183024a01dc0074025804a158c2b88055012605e42b9816908ae075424a80db0ad6069c14682590156156404582db06aa00dc0a7854d04c6027a049c54b0ae6075424a829503aa12540a9854d014e15cc0c8857102d2115c06d80c707420e8c1dd83e902fe053c04c856302e215aa03ac28b0729016e04280b080b304c4319405580aa0754239405589c20154274806d04aa016426984ef05b613da02cc05509d2138405f84f709de066c276829f06390096104802480ab13dc2778169088201d406d81bd05b6134c1f6833507ce0f4c04980e700aa085412881b900d612f40a38031099a016402d806709b600ec0e185dd013901560de83e707c205a422080a909da02f42f98055081901d627784e104be01b2035c28d00e901160358041013601142ee40f583f20842067c0cf094e094c24e40e98e1e04b2065c26b0bcd02e624c8106816b02d40ea8140816b145405a851d0a4614ac059819b0496148418e8504816b148c28a852b0172032c0a0852904be0b6c282851909fe02d429440cb8a2a14a412f861e817302142aa408b81160ee40b8402f81ce00ba059c29f01660f8a05ac179097902be08f811701e9012618b8048815b04142d540ab84b20d743958170814305a4108409585c61ca2048c437094e049c1f383e1091a02ac250408982360af2043c0e7016901f6097808880db01b4278407b852a086203ac40d077a034409f83e8805f00bc390406d89f201b41448169088605dc0fa406d89f213d40a581470886133c034c0df067a0692025c61f04761792024c25d048608da023c04b0bb90116024813a804b024c012824e807f03bc288810f0b9900be0208043017100b60d583468057102c279828f09bd009e39b800c802b00542098651028e0f5c1ad816a802b00b40158085002a009a015c02d0036039c057802d005600bc1358102805f00ac0a3826b0ca20f5c0d4402b805a006c1fe809b02d2039c03a80cb02b6012c024807b04e6087c097824d010e00ac2838646802b00b400d83fd013605a40a1810304d60054024815b029a00ae01b813a804f006c0738073016e0a72012c16901ce024c38d8723014200bc1fc8068800300041c8401581960252009c01502110046048857c801f05cc0ba80e9037619ca001c13306e10006008800f0b020004204858c8003165415382a50542000c2cb82330026163c0e780010ab60ac407f83da80271654001859704660a9415080130ab60f741e380190b06003c2c081610021004e2ca81db03ba1664012857e800705a42ca800f0b02004c2c78003039a0774022857e8007165415182a5004e1664166802b07b60f741e583d5078e00fc2c98223035e000c10d403f801e1604008834f0cb616440ff80470b361614172831a8057004400785810b2a0a9415082670446164c1a7865b0d7607842c840278026163c17b81e50d3a0042009c595001e160415382a5039e004c2bf801b00560f6c1c98345037e1664013820c8057003c2c08595039e06e400882a50542099c11185930832103a009c595039e003c2c080110026074c1e78397007e05842c181190b1100960e3859103fe07a42cd400f802200ac2c681b1036a0abc01281cd03c615fc00785990b06163c08e81d8805700ac11d859480570044036858d005615fc03e858f026e16640e880ac826f07bc0f540ad82a2085a03ec1e70b2a163400882a103d616640ed8556805701b42c682a5054200ac2c7859503ba099c1ee83c7003205bc2c181550b3101b600881b1036a078c2bf858f005700ac2ca40118b3a01f40368581004a0abc1bd85830b3215fc00883ab07be165411e81a280db01f409b858300da02b42bf4137804a01f2036c07d0c82166408e807d0c8216642ce81370b360b440d98595039a078c1b1858f00da1c440c041a3854a0a840eb4181854e0a9414b407d80fa163409b859b0406165a000c2a7054a0a840e7826707b60f741c983c7000101f62c6807d0b26162c2ce822d03460f5420381370b360b44389407d80fa08142c8407d8b160a8c150826d03020cdc2c2807d0b0e05f42a74205826e07860ff859a83af0d8c0f0826480570a9c15282a103ae00ac19781be800300040df4137826e025a0a8c715068904de0b480370256167409b83f10b0a16340a88213041e16541d382390796081402381cf0b22081c2c7421386e216320ecc345079e0e5c0ec420d83de0ff20e9c2a7054a00ac0e981be809f0214027420b81360032104c09307661c6a100c5370a7214f4144853b098e0c140b4844b064e09a208dc20b021a046c36241cb83960804104420b8d4e045434442098bf204542f54201821a046c30241f183da00320f5c3130691077e0a7835500fe059a0ddc2410375075604282ba838b012403841c1847208ec2f441bb847e17a2098c1310cb106260c483d90d1d0336234846f08da033423841318262184a0b8c2590551030632780c10c5d055617b82e3073103a60ba833302e6090437e407b85820554084406d85e20754186405f80da0d2c02f404d80f60132064c16908710316280825909f501ae0358036815b07b40d9409f818a1b2c363837f0d9101e609a8608809f1c9407380c9015a) (ReplayFast.packedGroup 6 0x7c01781f1034100c600d80ef013900be0a3801b005e1c8438b85c0805f007c157801b0852002200fc01b001a051c0178185014e03bc00f815f01c204ac00d84a3027603dc02683a9077e00c41e882b9006a05ec004801b01de16f404d8057007d00c6017801b01de17042d88008805f006c38b401f814a006e1bd801f010a006c01781a1008200240cb804700ba01cc05b829d03f9007e0d081ed0062068401d801f06c200bc16b80d5032e073407785f30106008c0368039067e03a411340398dd20da43774031804e0682017c02f0342009c00a8184805f0d8407781ca805b051c0004027802e009c02284128017055c0d08005002e00b40058579032600ba005c03b00c60e6c201802d002e001409580a708360d1c30385fb0222002a017c1ef005d002e00584f2805f08bc02a402d8076036c031833507da0ab405f8149002e00141b081ca8053097c1298576802702c412c80e48013075400080550012004c098806908e9004e004800101ba015419e827d034a03fa004c001020a015427981d500ca11c2000c0010012004c01480a70a8a040c193809903aa12140c7811f0c4900a600485408027151c004c03100120c14017809901be004c01e803b03aa121c145807505f209a409380c301a60e3c19283eb00fe08c4188853302f205b4016802900bd00be0ea804a8013046c004802f014e00c42a183270c4900be05f803102f2150c297803902a600ba018c53f019e075424180130076037c1458075055a030c06983eb00fe08c4188853106be05e405780290401004e00980cf0a7e063c0ea848280270c14018811b0026150a018c1d50062012e09280dd05160ab41f683ff068e0c9c08e403183aa063c04c8486805f14d40c88480804f005c04181a1010201140188020801307542404001899608040ea84670266037c02a81850256107c2108287055a0fb41f7833500da134412f804b009e0d5c05584c5063e0c8c190834102a6130c000837d06ee0dcc15984c907ea0ec439380bd074e002409a85c101e21a0200cc315006e029c04f80270c6a006426f856d02f21522013c037000a02540b5807f010a042c0a38513025e048c0618140803300dc0cb809f004a0bfc013814703aa080407e80190232043c0bc810c804f0ae401b8027030a05ac01a805d041600bc06c4059804a15bc167811680af0e040ca40538982051c2684021804205aa028c1cd034100e6193829500a500b61828731071e01da014c25f06b20aaa010c2fb02c5004e193802c80170ca40358104801300a402b80e2800f031c1948106800b029c0038235000a1bcc00b8716800f00e4002c005025602840308184800b04ac00384eb0012190c0ae800506b609ac0844009825601c2003c12b00f2009c0958079000e13ac04b848f00b203ec15b82b503aa06140a180090202002c135400982561c7c04b84eb0212004c004826f03f61c9c047813906ca0142003c12b00f206140a1801709d600140038021062204240b382bf031a056203cc12b09d601c604b823480df0bac182802280d70a540c9805380f6100c20b838a809f0ef41f483fb07460f9c1dd828d06f206440ce824703be0e22025c30106721cca00fc0030b49007609e8184802f005c0d04019867a10b2001c003032e1892001c1cd003a00ec056801f00320f241d680030c2d007e00b85ee803b00ec025803b015a06b40cb804101cd005e0e68197003e013c00e80a3007600dc0b08017078a0ed430b82ed0cc201e430a806f0c39007600f8037009e04d400e816105ae028c02080d5010e051c06580710be6014c054801f02c203540ea804100d60bb400e81e705fa03d4164834f053e024c09b808b011a024406684928153007c02781d5003a01040b082d700e2035409a805301720282045c3690152022a05cc01f006e01ac0fb827905361052051c15d003d01ae00f815d00d5024635e81150df501ae0ea81450166007c0b080d5003a0b5c0278135008201c402981f300da07540a380cb030e00dc035834f026e02443018115015101ae170801e809f139400f4017815a0b4c2f2804b002d007e00f804f0e6e034200fc06b00da013c0c28737003e00ec02080150146012c05c8115073d028e04180d7003a082c060852c80d7013c28b81d50ada043424b806b0ae9013e051804f007607bc0688497021a063c2b640a3826a028c075801f033e04840b340eb8826028e0208047032e03cc00f81fc80fb0a6403e4067814604e2025c04b0159015e02b8066815b02b430c40e7808e0e12056c37b0b49028e056811f01450126024829f01d900060cc800081a3101407581c88187030c06883948103039c04040c181ce030207ac16901e901160738044812305a4048404781ce011a008c0e7002104de073856481fb05a407e407181ce01c205bc0e7016d04ce0b4843a826305a4217412f82d2111a096c169089104960b48432823b05a4229411b82d2113208cc1690879045e0b4845a821f05a422a410d82d21162083c16908bd04160b4843e820705a422840ff82d21112072c16908c5033e0b4844e818f05a423040b182d2117204dc5b1006e026c2eb80b10b7d026e2e3809a8183006c0e2400186be000205cc24503820daa058c10d0b9502ae0c5838680df05f403780e48153030433d40a38146029e0cb81a0813b)) (q (ReplayFast.packedGroup 4 0xaec2f9800700160ca401480248017004c005841c800f001c005801c8023029c036801106d2008c018401180aa029c0178049003d003e00783610019003e00680170012003c04180390022005404080030002035420985f300360064016401b808e0c140bc8045005d000601c800d002e02140398001017601f200cc00d0106005c01d8413031e00fc02d8020802b003400b8033006e00ba008c00d002e011c004803500a601b406f801b06aa008c01580aa801f00340238009004e00e40288015001e0c140018043008205e400c8153002200f4317401d814e129425484a706520da4018400980120072024c00900dd011e00480b4808b0024062403f80120502011c009004500f6004812880670024019400d8012003201bc00904c100d600480c8805b00240964027801212ea00cc00909f900560048524801f142c004c1a1001207bc0048037005a00240ea871b05720abc17f829f001e006408980588013005404280150012005c0224009802a065c0168009004e16c407c865d0166019a013c02d002a009c0ad826b0e4200d2013c02d0092002200ac0270149002609e800880030054000401b8036062201cc0d7000100d609e85c08063006c353402f80361a7a00fc6a10037006c00f80ef006e059200dc01b001a00c40a38008803f) (ReplayFast.packedGroup 1 0x2400781a1001a07bc00281a10106003404080390006005c05380110002109404480d50826))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11009 : (runProg 5 (evenMask 217) (s11009,get4 s11009 0) p11009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h38 h70 h76 h84 h88 h90 h94 h96 h102 h104 h106 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u128 := (R u96 (R (R (R (R Z1655 u80 80) u92 92) u94 94) u95 95) 96)
  have u120 := (R u128 (R u104 (R u88 Z2905 88) 104) 128)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s11009 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u38 Z1932 38),Z3830,(R (R (R Z6927 u6 6) u70 70) u108 108)⟩,⟨(R (R Z483 u12 12) u26 26),Z2358,(R Z5098 u112 112),(R Z7177 u94 94)⟩,⟨Z960,Z2652,(R Z5350 u124 124),(R Z7847 u108 108)⟩,⟨Z1471,Z3195,(R (R Z6031 u6 6) u70 70),Z1471⟩⟩,⟨⟨(R u65 Z69 65),Z2137,(R Z4195 u84 84),(R (R (R Z6978 u6 6) u70 70) u92 92)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u63 (R u15 Z2411 15) 63),(R Z5185 u124 124),(R Z7285 u108 108)⟩,⟨Z1023,Z2755,(R Z5409 u120 120),Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3451,(R (R Z6715 u6 6) u70 70),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u76 Z176 76),Z2154,(R (R Z4781 u84 84) u120 120),(R (R Z7012 u6 6) u70 70)⟩,⟨Z690,(R u113 Z2531 113),(R (R Z5207 u84 84) u126 126),(R Z7391 u108 108)⟩,⟨(R u88 Z1156 88),Z2860,(R (R Z5504 u112 112) u124 124),(R u88 Z1156 88)⟩,⟨Z1798,Z3613,(R Z6767 u92 92),Z1798⟩⟩,⟨⟨(R u79 Z346 79),Z2256,(R (R Z4900 u112 112) u126 126),Z7131⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2570 113),(R (R (R Z5295 u84 84) u106 106) u120 120),Z7757⟩,⟨(R u90 Z1334 90),(R u63 Z3037 63),(R (R Z5784 u112 112) u124 124),(R u90 Z1334 90)⟩,⟨Z1838,Z3733,(R Z6875 u108 108),Z1838⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u104 Z2010 104),Z3848,(R (R (R Z6934 u6 6) u70 70) u92 92)⟩,⟨Z512,(R u38 Z2362 38),(R Z5120 u106 106),Z7186⟩,⟨(R Z967 u84 84),Z2667,Z5376,(R Z967 u84 84)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z3200 u64 64),(R (R (R Z6055 u6 6) u70 70) u92 92),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z91 1),Z2141,(R Z4680 u112 112),(R (R (R Z6982 u6 6) u70 70) u94 94)⟩,⟨(R u15 Z622 15),(R Z2476 u40 40),(R (R Z5189 u112 112) u126 126),Z7291⟩,⟨Z1075,Z2768,(R (R Z5415 u120 120) u124 124),Z1075⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3493,(R (R (R Z6726 u6 6) u70 70) u108 108),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z2214,(R Z4797 u124 124),(R (R (R Z7028 u6 6) u70 70) u108 108)⟩,⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R u113 Z2540 113),(R Z5217 u84 84),(R (R Z7641 u92 92) u94 94)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u49 Z2920 49),(R (R Z5634 u106 106) u112 112),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1815,Z3641,Z6777,Z1815⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z2318,(R Z5061 u84 84),Z7135⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2574 113),(R (R Z5300 u84 84) u120 120),(R Z7761 u108 108)⟩,⟨(R (R u90 Z1338 90) u92 92),Z3091,(R (R Z5846 u106 106) u126 126),(R (R u90 Z1338 90) u92 92)⟩,⟨Z1854,Z3759,(R (R Z6900 u6 6) u70 70),Z1854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z3868,(R (R Z6944 u6 6) u70 70)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u38 Z2366 38),(R Z5172 u106 106),(R Z7234 u92 92)⟩,⟨Z974,(R (R Z2696 u84 84) u120 120),(R Z5397 u106 106),Z974⟩,⟨Z1510,(R (R u63 Z3247 63) u64 64),(R (R Z6071 u6 6) u70 70),Z1510⟩⟩,⟨⟨(R u65 Z126 65),Z2146,Z4752,(R (R (R Z6990 u6 6) u70 70) u94 94)⟩,⟨(R u79 Z647 79),(R u49 Z2509 49),(R Z5196 u84 84),(R Z7339 u92 92)⟩,⟨Z1085,(R (R Z2801 u120 120) u126 126),(R Z5440 u120 120),Z1085⟩,⟨(R (R Z1759 u102 102) u106 106),Z3500,Z6748,(R (R Z1759 u102 102) u106 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2241 u111 111) u123 123),(R Z4811 u124 124),(R (R Z7032 u6 6) u70 70)⟩,⟨(R u15 Z732 15),(R u49 Z2546 49),(R (R Z5221 u84 84) u126 126),(R Z7683 u92 92)⟩,⟨(R Z1260 u26 26),(R u113 Z2947 113),(R (R Z5704 u112 112) u126 126),(R Z1260 u26 26)⟩,⟨Z1821,Z3661,(R Z6825 u92 92),Z1821⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2344 u111 111) u125 125),(R (R Z5069 u84 84) u112 112),Z7162⟩,⟨(R Z886 u26 26),(R u49 Z2597 49),(R (R (R Z5308 u84 84) u112 112) u124 124),Z7767⟩,⟨Z1381,(R Z3096 u64 64),(R (R (R Z5850 u106 106) u120 120) u124 124),Z1381⟩,⟨(R Z1868 u108 108),Z3763,(R (R (R Z6906 u6 6) u70 70) u94 94),(R Z1868 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2104,Z3880,(R (R (R Z6972 u6 6) u70 70) u92 92)⟩,⟨(R u79 Z557 79),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z5177 u106 106) u126 126),(R Z7245 u94 94)⟩,⟨Z984,(R u49 Z2719 49),(R (R Z5402 u106 106) u126 126),Z984⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3395,(R (R Z6091 u6 6) u70 70),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u65 Z130 65),Z2150,(R Z4768 u84 84),(R (R Z6997 u6 6) u70 70)⟩,⟨(R u79 Z658 79),(R u113 Z2527 113),(R Z5202 u84 84),(R Z7357 u108 108)⟩,⟨(R u88 Z1115 88),(R u63 Z2811 63),(R (R Z5491 u106 106) u120 120),(R u88 Z1115 88)⟩,⟨Z1765,Z3579,Z6760,Z1765⟩⟩,⟨⟨(R u15 Z308 15),Z2248,(R (R Z4887 u106 106) u124 124),(R (R Z7036 u6 6) u70 70)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R u49 Z2550 49),(R (R Z5275 u84 84) u124 124),(R Z7694 u94 94)⟩,⟨Z1287,(R Z2990 u26 26),(R (R Z5771 u106 106) u120 120),Z1287⟩,⟨Z1828,Z3719,(R Z6829 u94 94),Z1828⟩⟩,⟨⟨(R u65 Z446 65),(R u38 Z2350 38),(R Z5085 u120 120),(R Z7166 u108 108)⟩,⟨(R u90 Z908 90),(R u113 Z2624 113),(R (R (R Z5312 u84 84) u124 124) u126 126),(R Z7836 u108 108)⟩,⟨Z1403,(R u63 Z3128 63),(R (R (R Z5870 u112 112) u120 120) u126 126),Z1403⟩,⟨Z1913,Z3793,(R (R Z6914 u6 6) u70 70),Z1913⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u38 Z1941 38),Z3831,(R (R Z6928 u6 6) u70 70)⟩,⟨(R u90 (R u76 Z488 76) 90),(R u38 Z2359 38),(R Z5099 u120 120),(R Z7183 u108 108)⟩,⟨(R Z964 u84 84),Z2664,(R Z5359 u112 112),(R Z7848 u108 108)⟩,⟨Z1490,Z3196,(R (R Z6035 u6 6) u70 70),Z1490⟩⟩,⟨⟨(R u65 Z70 65),Z2138,(R Z4652 u106 106),(R (R (R Z6979 u6 6) u70 70) u92 92)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u63 (R u15 Z2417 15) 63),(R Z5186 u126 126),(R Z7286 u108 108)⟩,⟨Z1057,Z2764,(R (R Z5412 u112 112) u120 120),Z1057⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3452,(R (R Z6716 u6 6) u70 70),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u76 Z182 76),Z2155,(R (R Z4782 u84 84) u124 124),(R (R Z7014 u6 6) u70 70)⟩,⟨(R Z693 u6 6),(R u113 Z2534 113),(R Z5209 u84 84),Z7392⟩,⟨(R u88 Z1161 88),(R (R (R Z2883 u24 24) u40 40) u64 64),(R (R Z5505 u112 112) u126 126),(R u88 Z1161 88)⟩,⟨Z1809,Z3620,(R Z6768 u94 94),Z1809⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z2259,(R (R Z4903 u124 124) u126 126),(R Z7132 u108 108)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2571 113),(R (R (R Z5296 u84 84) u106 106) u124 124),Z7758⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z3085,(R (R Z5840 u106 106) u120 120),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u104 Z1845 104),Z3735,Z6878,(R u104 Z1845 104)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2029 u111 111) u119 119),Z3860,(R (R (R Z6935 u6 6) u70 70) u94 94)⟩,⟨(R u15 Z531 15),(R u38 Z2363 38),(R Z5126 u126 126),Z7187⟩,⟨Z969,Z2670,(R Z5378 u112 112),Z969⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z3201 u64 64),(R (R (R Z6059 u6 6) u70 70) u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z92 1),Z2142,(R Z4688 u124 124),(R (R (R (R Z6987 u6 6) u70 70) u94 94) u108 108)⟩,⟨(R u15 Z634 15),(R Z2477 u64 64),(R (R Z5192 u124 124) u126 126),Z7292⟩,⟨Z1076,(R u38 Z2769 38),(R (R Z5416 u120 120) u126 126),Z1076⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3495,(R (R Z6727 u6 6) u70 70),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2237 u108 108) u111 111),(R Z4806 u106 106),(R (R (R Z7029 u6 6) u70 70) u108 108)⟩,⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R u49 Z2542 49),(R (R Z5218 u84 84) u112 112),(R (R Z7642 u92 92) u94 94)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R u49 Z2921 49),(R (R Z5635 u106 106) u120 120),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z1817,Z3642,Z6778,Z1817⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z2319,(R (R Z5066 u84 84) u106 106),Z7136⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2575 113),(R (R Z5301 u84 84) u124 124),(R Z7762 u108 108)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R Z3092 u64 64),(R (R (R Z5847 u106 106) u112 112) u120 120),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u104 Z1856 104),Z3760,(R (R Z6901 u6 6) u70 70),(R u104 Z1856 104)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),Z3874,(R (R Z6945 u6 6) u70 70)⟩,⟨(R u79 (R u76 Z545 76) 79),Z2367,(R (R Z5174 u106 106) u112 112),(R Z7235 u92 92)⟩,⟨Z978,(R (R Z2697 u84 84) u124 124),(R (R Z5399 u106 106) u112 112),Z978⟩,⟨Z1520,Z3318,(R (R Z6079 u6 6) u70 70),Z1520⟩⟩,⟨⟨(R u65 Z127 65),Z2147,Z4753,(R (R (R Z6991 u6 6) u70 70) u94 94)⟩,⟨(R u79 Z648 79),(R u49 Z2524 49),(R Z5198 u84 84),(R Z7340 u92 92)⟩,⟨Z1094,(R (R Z2802 u102 102) u120 120),(R Z5442 u126 126),Z1094⟩,⟨(R (R Z1760 u102 102) u106 106),Z3536,(R Z6752 u92 92),(R (R Z1760 u102 102) u106 106)⟩⟩,⟨⟨(R Z244 u70 70),Z2243,(R Z4812 u126 126),(R (R Z7033 u6 6) u70 70)⟩,⟨(R u15 Z735 15),(R u49 Z2547 49),(R (R Z5255 u84 84) u120 120),(R Z7684 u92 92)⟩,⟨(R u90 Z1262 90),(R u113 Z2958 113),(R (R Z5707 u124 124) u126 126),(R u90 Z1262 90)⟩,⟨Z1822,Z3680,(R Z6826 u92 92),Z1822⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2345 u111 111) u125 125),(R (R Z5070 u84 84) u120 120),(R Z7163 u108 108)⟩,⟨Z887,(R u49 Z2598 49),(R (R (R Z5309 u84 84) u112 112) u126 126),Z7768⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z3125 63),(R (R (R Z5851 u106 106) u120 120) u126 126),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z1871,Z3764,(R (R Z6907 u6 6) u70 70),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2105,Z3881,(R (R (R Z6974 u6 6) u70 70) u92 92)⟩,⟨(R u76 Z593 76),(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z5179 u112 112),Z7255⟩,⟨Z985,(R u113 Z2733 113),(R Z5404 u112 112),Z985⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3397,(R (R Z6095 u6 6) u70 70),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨Z141,Z2151,(R Z4769 u84 84),(R (R Z6998 u6 6) u70 70)⟩,⟨(R u79 Z659 79),(R u113 Z2528 113),(R (R Z5204 u84 84) u112 112),Z7361⟩,⟨(R (R Z1127 u70 70) u94 94),(R u63 Z2814 63),(R (R Z5492 u106 106) u124 124),(R (R Z1127 u70 70) u94 94)⟩,⟨Z1770,Z3589,Z6761,Z1770⟩⟩,⟨⟨(R u15 Z320 15),Z2250,(R (R Z4888 u106 106) u126 126),Z7058⟩,⟨(R u15 Z760 15),(R u49 Z2551 49),(R (R Z5289 u84 84) u120 120),(R (R Z7724 u94 94) u108 108)⟩,⟨(R u90 Z1322 90),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z5772 u106 106) u124 124),(R u90 Z1322 90)⟩,⟨Z1832,Z3725,(R Z6836 u94 94),Z1832⟩⟩,⟨⟨(R u65 Z449 65),(R u38 Z2353 38),(R Z5086 u124 124),Z7167⟩,⟨(R Z913 u84 84),(R u113 Z2636 113),Z5346,(R Z7843 u108 108)⟩,⟨Z1447,(R u63 Z3140 63),(R (R (R Z5871 u112 112) u124 124) u126 126),Z1447⟩,⟨(R Z1922 u102 102),Z3823,(R (R Z6915 u6 6) u70 70),(R Z1922 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2002 u40 40),Z3832,(R (R Z6929 u6 6) u70 70)⟩,⟨(R u90 (R u76 Z497 76) 90),Z2360,(R Z5100 u124 124),Z7184⟩,⟨(R Z965 u84 84),Z2665,(R Z5360 u120 120),Z7852⟩,⟨(R (R Z1494 u94 94) u95 95),Z3197,(R (R Z6043 u6 6) u70 70),(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨(R u65 Z71 65),Z2139,(R (R Z4660 u106 106) u112 112),(R (R (R Z6980 u6 6) u70 70) u92 92)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u63 (R u15 Z2420 15) 63),(R (R Z5187 u112 112) u120 120),Z7287⟩,⟨Z1063,(R u38 Z2765 38),(R (R Z5413 u112 112) u124 124),Z1063⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3456,(R (R (R Z6719 u6 6) u70 70) u92 92),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z190 u84 84),Z2156,(R (R Z4783 u84 84) u126 126),(R (R Z7023 u6 6) u70 70)⟩,⟨Z694,(R u113 Z2535 113),(R Z5210 u84 84),Z7395⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2884 u24 24) u40 40) u64 64),(R (R Z5506 u120 120) u124 124),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1813,Z3632,(R Z6774 u108 108),Z1813⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z2263,(R Z5057 u84 84),Z7133⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2572 113),(R (R (R Z5297 u84 84) u106 106) u126 126),(R Z7759 u108 108)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z3086,(R (R Z5841 u106 106) u124 124),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u104 Z1850 104),Z3756,(R (R (R Z6889 u6 6) u70 70) u92 92),(R u104 Z1850 104)⟩⟩⟩,⟨⟨⟨Z35,(R u104 Z2063 104),Z3861,(R (R (R Z6941 u6 6) u70 70) u108 108)⟩,⟨(R u79 (R u76 Z539 76) 79),Z2364,(R Z5136 u124 124),Z7199⟩,⟨Z972,Z2671,(R Z5379 u120 120),Z972⟩,⟨Z1508,(R u63 Z3238 63),(R (R Z6063 u6 6) u70 70),Z1508⟩⟩,⟨⟨(R u65 Z117 65),Z2144,(R (R Z4716 u112 112) u124 124),(R (R (R Z6988 u6 6) u70 70) u94 94)⟩,⟨(R u79 Z645 79),(R (R Z2478 u40 40) u64 64),(R Z5193 u84 84),(R (R Z7332 u92 92) u94 94)⟩,⟨Z1081,(R u38 Z2773 38),(R (R Z5417 u124 124) u126 126),Z1081⟩,⟨Z1712,Z3496,(R (R Z6728 u6 6) u70 70),Z1712⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z4809 u112 112),(R (R (R Z7030 u6 6) u70 70) u108 108)⟩,⟨(R u15 Z727 15),(R u49 Z2544 49),(R (R Z5219 u84 84) u120 120),(R (R Z7679 u92 92) u108 108)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R u49 Z2932 49),(R (R Z5690 u106 106) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z1818,Z3647,(R (R Z6818 u92 92) u94 94),Z1818⟩⟩,⟨⟨(R u1 Z414 1),Z2326,(R Z5067 u84 84),(R Z7158 u108 108)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2576 113),(R (R Z5304 u84 84) u120 120),Z7765⟩,⟨Z1364,(R Z3093 u64 64),(R (R (R Z5848 u106 106) u112 112) u124 124),Z1364⟩,⟨(R u104 Z1857 104),Z3761,(R (R Z6902 u6 6) u70 70),(R u104 Z1857 104)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2083,Z3875,(R (R (R Z6959 u6 6) u70 70) u92 92)⟩,⟨(R u79 Z550 79),(R u38 Z2368 38),(R (R Z5175 u106 106) u120 120),(R Z7236 u92 92)⟩,⟨Z979,(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R Z5400 u106 106) u120 120),Z979⟩,⟨(R (R Z1522 u26 26) u32 32),Z3335,(R (R (R Z6083 u6 6) u70 70) u108 108),(R (R Z1522 u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z128 65),Z2148,(R Z4761 u106 106),(R (R Z6993 u6 6) u70 70)⟩,⟨(R u79 Z656 79),(R u113 Z2525 113),(R Z5200 u84 84),(R Z7341 u92 92)⟩,⟨(R u88 Z1103 88),(R (R (R Z2803 u102 102) u120 120) u126 126),(R Z5450 u112 112),(R u88 Z1103 88)⟩,⟨(R Z1761 u102 102),Z3553,(R Z6753 u94 94),(R Z1761 u102 102)⟩⟩,⟨⟨Z300,Z2245,(R Z4831 u106 106),(R (R Z7034 u6 6) u70 70)⟩,⟨(R u79 Z747 79),(R u49 Z2548 49),(R (R Z5270 u84 84) u106 106),(R Z7685 u92 92)⟩,⟨(R u90 Z1265 90),Z2965,(R Z5768 u106 106),(R u90 Z1265 90)⟩,⟨Z1826,Z3697,(R Z6827 u92 92),Z1826⟩⟩,⟨⟨(R u65 Z440 65),Z2348,(R (R Z5072 u84 84) u126 126),(R Z7164 u108 108)⟩,⟨(R Z888 u26 26),(R u49 Z2610 49),(R (R (R Z5310 u84 84) u120 120) u124 124),(R Z7788 u108 108)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z3126 63),(R (R (R Z5852 u106 106) u124 124) u126 126),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z1897,Z3765,(R (R (R Z6912 u6 6) u70 70) u108 108),Z1897⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2133 u106 106),Z3885,(R (R (R Z6976 u6 6) u70 70) u92 92)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R Z2399 u102 102) u106 106) u126 126),(R Z5181 u124 124),Z7256⟩,⟨Z986,(R u113 Z2745 113),(R Z5405 u120 120),Z986⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3399,(R (R Z6099 u6 6) u70 70),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨Z153,Z2152,(R (R Z4777 u84 84) u106 106),(R (R Z6999 u6 6) u70 70)⟩,⟨(R u79 Z660 79),(R u113 Z2529 113),(R (R Z5205 u84 84) u120 120),(R Z7388 u108 108)⟩,⟨Z1129,(R u63 Z2815 63),(R (R Z5493 u106 106) u126 126),Z1129⟩,⟨Z1786,Z3595,Z6762,Z1786⟩⟩,⟨⟨(R u79 Z340 79),Z2253,(R Z4893 u126 126),(R Z7063 u108 108)⟩,⟨(R u15 Z762 15),(R u113 Z2568 113),(R (R Z5292 u84 84) u106 106),(R Z7736 u108 108)⟩,⟨(R u90 Z1323 90),(R u63 Z3024 63),(R Z5775 u112 112),(R u90 Z1323 90)⟩,⟨Z1833,Z3729,(R Z6843 u108 108),Z1833⟩⟩,⟨⟨(R u65 Z452 65),Z2355,(R Z5087 u126 126),Z7169⟩,⟨Z922,(R (R Z2645 u119 119) u123 123),(R Z5348 u112 112),(R Z7845 u108 108)⟩,⟨Z1452,Z3186,(R (R (R Z5872 u120 120) u124 124) u126 126),Z1452⟩,⟨(R u38 Z1929 38),Z3826,(R (R (R Z6920 u6 6) u70 70) u92 92),(R u38 Z1929 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u104 Z2004 104),Z3842,(R (R Z6930 u6 6) u70 70)⟩,⟨(R u90 (R u76 Z499 76) 90),Z2361,(R Z5101 u126 126),Z7185⟩,⟨(R Z966 u84 84),Z2666,(R Z5375 u106 106),(R Z966 u84 84)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z3198 u64 64),(R (R Z6051 u6 6) u70 70),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z88,Z2140,(R (R Z4668 u106 106) u124 124),(R (R (R Z6981 u6 6) u70 70) u92 92)⟩,⟨(R u15 Z621 15),(R u63 (R u15 Z2421 15) 63),(R (R Z5188 u112 112) u124 124),Z7290⟩,⟨Z1072,(R u38 Z2767 38),(R (R Z5414 u112 112) u126 126),Z1072⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3488,(R (R Z6721 u6 6) u70 70),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z2212,(R Z4792 u106 106),(R (R (R Z7027 u6 6) u70 70) u108 108)⟩,⟨(R Z695 u6 6),(R u113 Z2538 113),(R (R Z5215 u84 84) u106 106),(R (R Z7639 u92 92) u94 94)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R (R Z2885 u24 24) u40 40) u64 64),(R (R Z5508 u124 124) u126 126),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z1814,Z3637,Z6776,Z1814⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z2264 u12 12),(R Z5058 u84 84),Z7134⟩,⟨(R u113 (R u65 Z847 65) 113),(R u113 Z2573 113),(R (R Z5299 u84 84) u112 112),(R Z7760 u108 108)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z3087,(R (R Z5842 u106 106) u126 126),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u104 Z1851 104),Z3758,(R (R (R Z6896 u6 6) u70 70) u108 108),(R u104 Z1851 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u104 (R Z2079 u102 102) 104) u120 120),Z3866,(R (R Z6942 u6 6) u70 70)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u38 Z2365 38),(R Z5153 u112 112),(R (R Z7233 u92 92) u108 108)⟩,⟨Z973,(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z5380 u124 124),Z973⟩,⟨Z1509,(R u63 Z3241 63),(R (R Z6067 u6 6) u70 70),Z1509⟩⟩,⟨⟨(R u65 Z118 65),Z2145,(R Z4751 u84 84),(R (R (R Z6989 u6 6) u70 70) u94 94)⟩,⟨(R u79 Z646 79),(R (R Z2479 u40 40) u64 64),(R Z5195 u84 84),(R (R Z7338 u92 92) u108 108)⟩,⟨Z1083,(R (R (R Z2800 u102 102) u120 120) u126 126),(R Z5439 u112 112),Z1083⟩,⟨Z1736,Z3498,(R (R Z6729 u6 6) u70 70),Z1736⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z4810 u120 120),(R (R Z7031 u6 6) u70 70)⟩,⟨(R u15 Z728 15),(R u49 Z2545 49),(R (R Z5220 u84 84) u124 124),(R Z7682 u92 92)⟩,⟨Z1235,(R u113 Z2946 113),(R Z5698 u112 112),Z1235⟩,⟨Z1820,Z3651,(R (R Z6824 u92 92) u108 108),Z1820⟩⟩,⟨⟨(R u1 Z426 1),Z2330,(R Z5068 u84 84),Z7161⟩,⟨Z864,(R u113 Z2577 113),(R (R (R Z5307 u84 84) u112 112) u120 120),Z7766⟩,⟨Z1366,(R Z3094 u64 64),(R (R (R Z5849 u106 106) u112 112) u126 126),Z1366⟩,⟨(R u104 Z1863 104),Z3762,(R (R (R Z6905 u6 6) u70 70) u92 92),(R u104 Z1863 104)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2084,Z3878,(R (R (R (R Z6971 u6 6) u70 70) u92 92) u94 94)⟩,⟨(R u79 Z555 79),(R (R (R (R Z2395 u102 102) u106 106) u112 112) u126 126),(R (R Z5176 u106 106) u124 124),(R Z7237 u92 92)⟩,⟨Z980,(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R Z5401 u106 106) u124 124),Z980⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3359,(R (R Z6087 u6 6) u70 70),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u65 Z129 65),Z2149,(R Z4766 u124 124),(R (R (R Z6996 u6 6) u70 70) u108 108)⟩,⟨(R u79 Z657 79),(R u113 Z2526 113),(R (R Z5201 u84 84) u106 106),(R Z7342 u92 92)⟩,⟨(R u88 Z1106 88),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z5490 u106 106) u112 112),(R u88 Z1106 88)⟩,⟨(R (R Z1763 u102 102) u106 106),Z3575,(R Z6759 u108 108),(R (R Z1763 u102 102) u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z2247,(R (R Z4886 u106 106) u120 120),(R (R Z7035 u6 6) u70 70)⟩,⟨(R u79 Z751 79),(R u49 Z2549 49),(R (R Z5273 u84 84) u112 112),(R Z7687 u92 92)⟩,⟨(R u90 Z1267 90),Z2977,(R (R Z5770 u106 106) u112 112),(R u90 Z1267 90)⟩,⟨Z1827,Z3718,(R Z6828 u92 92),Z1827⟩⟩,⟨⟨(R u65 Z441 65),Z2349,(R Z5084 u112 112),(R Z7165 u108 108)⟩,⟨(R Z889 u26 26),(R u113 Z2623 113),(R (R (R Z5311 u84 84) u120 120) u126 126),(R Z7835 u108 108)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z3127 63),(R (R Z5860 u120 120) u124 124),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z1912,Z3767,(R (R Z6913 u6 6) u70 70),Z1912⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2134 u106 106),(R Z4193 u84 84),(R (R (R (R Z6977 u6 6) u70 70) u92 92) u108 108)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R (R Z2400 u102 102) u106 106) u112 112) u126 126),(R Z5183 u112 112),(R Z7284 u108 108)⟩,⟨Z990,Z2753,(R Z5406 u124 124),Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3418,(R (R Z6714 u6 6) u70 70),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R Z165 u12 12),Z2153,(R (R Z4780 u84 84) u112 112),(R (R (R Z7011 u6 6) u70 70) u108 108)⟩,⟨Z671,(R u113 Z2530 113),(R (R Z5206 u84 84) u124 124),(R Z7389 u108 108)⟩,⟨(R Z1154 u24 24),(R u63 Z2826 63),(R (R Z5503 u112 112) u120 120),(R Z1154 u24 24)⟩,⟨Z1787,Z3602,Z6763,Z1787⟩⟩,⟨⟨(R u79 Z343 79),Z2254,(R (R Z4898 u112 112) u120 120),Z7067⟩,⟨(R u15 Z767 15),(R u113 Z2569 113),(R (R (R Z5294 u84 84) u106 106) u112 112),(R Z7754 u108 108)⟩,⟨(R u90 Z1324 90),(R u63 Z3025 63),(R Z5777 u124 124),(R u90 Z1324 90)⟩,⟨Z1834,Z3730,(R Z6851 u108 108),Z1834⟩⟩,⟨⟨Z459,(R u38 Z2357 38),(R Z5095 u106 106),(R Z7176 u92 92)⟩,⟨Z940,Z2647,(R Z5349 u120 120),(R Z7846 u108 108)⟩,⟨Z1470,Z3194,(R (R Z5955 u6 6) u70 70),Z1470⟩,⟨(R u38 Z1930 38),Z3829,(R (R (R Z6921 u6 6) u70 70) u94 94),(R u38 Z1930 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11009 ok11009)
