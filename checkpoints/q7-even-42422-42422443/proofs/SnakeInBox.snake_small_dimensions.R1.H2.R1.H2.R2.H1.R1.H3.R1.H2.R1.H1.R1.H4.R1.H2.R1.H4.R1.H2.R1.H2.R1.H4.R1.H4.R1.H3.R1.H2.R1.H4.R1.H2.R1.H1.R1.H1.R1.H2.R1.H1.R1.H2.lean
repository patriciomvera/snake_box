import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 1044909887320457224) (lf 57349)) (node (lf 6509830161) (lf 963880284506996808) (lf 1062964973129056312) (lf 6509830161)) (node (lf 127008023060679) (lf 119855089664040) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 990866691188293640) (lf 16040960235) (lf 16040960235))) (node (node (lf 900799099506311300) (lf 3260777) (lf 882782498684698636) (lf 900799099506311300)) (node (lf 1351112876378849292) (lf 927820693310341136) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 13893181585) (lf 963869282075770932) (lf 13893181585) (lf 13893181585)) (node (lf 16443662517) (lf 6376063012) (lf 16443662517) (lf 16443662517))) (node (node (lf 10805715085) (lf 89619862355984) (lf 129753780928548) (lf 10805715085)) (node (lf 101167217918100) (lf 7084360458003596869660) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398278219) (lf 9150593969139103825978) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 122609103093820) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 891803990382575654) (lf 10537361547)) (node (lf 35738222026781) (lf 837768490630152232) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 117655261069388) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 134155384815704) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1098953083654438920) (lf 1597579)) (node (lf 2751766533) (lf 10939662412) (lf 945866977925742652) (lf 2751766533)) (node (lf 57730333745221) (lf 837765195719196718) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 1004418175020449804) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3252619) (lf 891794094777729044) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9150395787665754980368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668770955282) (lf 963869284625989684) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880247) (lf 1004411579695415334) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 129754720567332) (lf 14161240211)) (node (lf 100617327796375) (lf 9150422815860589019164) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 8265069192104676802624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 107758515585092) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 981891933230809140) (lf 93464394432554) (lf 85837127663781805736280076)) (node (lf 68723570810909) (lf 1008906378532012072) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 8265123242996786741326) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 7305541231908302716936) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 909804095509135372) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1008923977362178134) (lf 1062964973934362692) (lf 1035923583015338118)) (node (lf 43435877294091) (lf 1116988373153480750) (lf 43435877294091) (lf 43435877294091)) (node (lf 202318730371182) (lf 882786897200971796) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 85771571798154) (lf 3539325) (lf 828743701202665492) (lf 85771571798154)) (node (lf 102816619602099) (lf 79172354015248) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259268) (lf 9150449851752004452406) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445950943288) (lf 122607492366386) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 450583) (lf 109962102112296) (lf 1098986069003108388) (lf 450583)) (node (lf 4362543157) (lf 900805695703154716) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 981894675969966152) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 1044957722384859206) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 107214598438966) (lf 990889780730888242) (lf 270363)) (node (lf 12953526433) (lf 963875879145439272) (lf 12953526433) (lf 12953526433)) (node (lf 16577798375) (lf 1008926170815397978) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 74772696563720) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 1062942979943383052) (lf 13355835527)) (node (lf 1400875) (lf 10939760752) (lf 1062964974337015882) (lf 1400875)) (node (lf 51132458688525) (lf 864790089602433076) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 122606686879780) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 129752304910356) (lf 13892706443)) (node (lf 64324987412501) (lf 819740897712603164) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 1116992771199991862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 882806688410271800) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5973155873) (lf 136347495456808) (lf 1098999263142838308) (lf 5973155873)) (node (lf 136352328261812) (lf 1008892085954936860) (lf 136352328261812) (lf 136352328261812)) (node (lf 106390194929471084095537184) (lf 9150566955237920948296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 1004423677276291154) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 107214866972730) (lf 101160975827000) (lf 1269903)) (node (lf 11953940559313576148996) (lf 119852807847976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 122604673597448) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 7231925392399170682888) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 882780299661443080) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 109958679560259) (lf 1098979471933505592) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 136347495825448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 129751499661320) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3408241) (lf 1062958373106401292) (lf 1138699)) (node (lf 164930770993164) (lf 1116971880478474256) (lf 164930770993164) (lf 164930770993164)) (node (lf 123159128375440) (lf 1116991671688069172) (lf 123159128375440) (lf 123159128375440)) (node (lf 16443547829) (lf 127550328922148) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 783715955829489692) (lf 909824986230177828) (lf 1204243)) (node (lf 134152768102548) (lf 7896017197248293535772) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825608357357895706) (lf 8265042170506912530496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227422780) (lf 122610311200828) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698373275) (lf 95668451278894) (lf 9002893904764476096550) (lf 14698373275)) (node (lf 68723570860085) (lf 927840484519739432) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 119854284357708) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 129757942186079) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3342667) (lf 9003056017858387312648) (lf 1089541)) (node (lf 1368103) (lf 10939760716) (lf 134148203937852) (lf 1368103)) (node (lf 13490512069) (lf 900815590502498350) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 1044957718492545036) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3449251) (lf 129752304484372) (lf 1155085)) (node (lf 12886327440) (lf 837748703850086416) (lf 12886327440) (lf 12886327440)) (node (lf 16309248211) (lf 981883683135504436) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 122606687289382) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946329093) (lf 107212853608476) (lf 115454224334884) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 7600923335263932383260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 963875881695756352) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 1044957722250641476) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 98966986260532) (lf 1062957275608023082) (lf 121506572230805)) (node (lf 516151) (lf 864793387331960872) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1008919574550937678) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 666607514057605128) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 129751767613452) (lf 13221666949)) (node (lf 22542605918217) (lf 117660831416406) (lf 1098986069003272260) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 819754093328646196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986913395) (lf 1004413777510744084) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 3441023) (lf 882786895388966932) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 927820696397660176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134155184144532) (lf 963870381587398710) (lf 134155184144532) (lf 134155184144532)) (node (lf 113643749955257345633878072) (lf 1004413779524010034) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642899) (lf 13086851112) (lf 1044943972181000228) (lf 14429642899)) (node (lf 4362543145) (lf 1008892084881031196) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 109959484899400) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 1004418179181199434) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 864793393975787578) (lf 7305793456577180106802) (lf 221207)) (node (lf 565315) (lf 1116998268757737512) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1117015860944175200) (lf 16040911015) (lf 16040911015)) (node (lf 3506477) (lf 1098953083654012936) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 8117396131735627300876) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 6641530507245635469328) (lf 1062977068965101642) (lf 90068884532267569981440010)) (node (lf 1495245658989821964) (lf 8265006135112823734324) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16846315699) (lf 101161445556260) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 900827137522073616) (lf 1099008061383540756) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 85767007567900) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 864793390553235514) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615723) (lf 909828286174543928) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330573028833030750228) (lf 810743601377476654) (lf 765703200144965670) (lf 10330573028833030750228)) (node (lf 94905178124558541550600218) (lf 85770229383196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 1008916276016054344) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 129757339074642) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 927847087293972544) (lf 1098979471933276216) (lf 1564823)) (node (lf 1026930679425286276) (lf 8322121768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 1004403881100640264) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 9002812823478508863496) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 891787498916200456) (lf 1335429)) (node (lf 303139) (lf 113260637044812) (lf 891820483057057852) (lf 303139)) (node (lf 8486466157489704943750) (lf 810743595539005486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1004393985764278284) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033287691) (lf 3506545) (lf 129751768039436) (lf 5033287691)) (node (lf 11745452199) (lf 6862999522521609830416) (lf 11745452199) (lf 11745452199)) (node (lf 15034024080) (lf 8265069185507607035956) (lf 15034024080) (lf 15034024080)) (node (lf 8121147447) (lf 15839518756) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 837759151358033948) (lf 129754317864996) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 9150395794262824747036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139083) (lf 927847081589702720) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 15839518780) (lf 1056863) (lf 1056863))) (node (node (lf 33537051025421) (lf 107214061666350) (lf 129753512869926) (lf 33537051025421)) (node (lf 4362575925) (lf 98963563118632) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 1117015860944044108) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 134156258107508) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 7231790286609372577804) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1008919577168183374) (lf 129757942186044) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 8265069182209072152622) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 81370236092436) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167521805) (lf 3187075) (lf 6789203541226405904404) (lf 5167521805)) (node (lf 32439284441139) (lf 8043681215233716191248) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787605) (lf 1116991671688364084) (lf 14832787605) (lf 14832787605)) (node (lf 66528440295513) (lf 1099000915765919782) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312403) (lf 95668450738216) (lf 15838183460) (lf 10537312403)) (node (lf 31339772813353) (lf 864776898684125212) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057741) (lf 1008911877164236864) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 1004413780866187334) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 900827140072210486) (lf 1062977066817617962) (lf 121506840682637)) (node (lf 1564855) (lf 981886979388424232) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 981902374027870294) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1062930885046861832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3342681) (lf 747674507984289804) (lf 4764803079)) (node (lf 57727112241161) (lf 119859854671962) (lf 1062960576022003782) (lf 57727112241161)) (node (lf 129207314768011) (lf 9150404814656219037748) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896979) (lf 122605479329812) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723147) (lf 95668450910254) (lf 81369766526996) (lf 5301723147)) (node (lf 33538930286643) (lf 1008885488885170192) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 1116992771199696950) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 1004423675128807474) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 119857706909736) (lf 129755928674340) (lf 963870385950048390)) (node (lf 106115288719541) (lf 8265069172313467502620) (lf 106115288719541) (lf 106115288719541)) (node (lf 778319) (lf 9150512912042392404040) (lf 778319) (lf 778319)) (node (lf 17249018049) (lf 1004423676739420234) (lf 17249018049) (lf 17249018049))) (node (node (lf 516111) (lf 963877535123947578) (lf 9002920932959310135346) (lf 516111)) (node (lf 1614019) (lf 963880277192015912) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 122604673818632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 747672310840082440) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 945832893065166860) (lf 2751602697)) (node (lf 1053944579064422562) (lf 8264843985735028801552) (lf 1062977069501972562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 900818886621462580) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 122608700391460) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971784716) (lf 927848735286345744) (lf 91265370996772) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 1008892084880736284) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401673) (lf 1008908577555447866) (lf 5973401673) (lf 5973401673)) (node (lf 8255135803) (lf 122607895248952) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 864786796906020910) (lf 7231925408891845099558) (lf 1269787)) (node (lf 138001260044443) (lf 900815587817930792) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 963883575726948428) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 122610311200856) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 1008911880586788928) (lf 8560172056890246201400) (lf 270365)) (node (lf 47834057990151) (lf 113258019799080) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108541542600) (lf 891787499385962504) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359035) (lf 8560117987306438590472) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1062960571861254152) (lf 1335431)) (node (lf 1368227) (lf 117660831105100) (lf 129755525972028) (lf 1368227)) (node (lf 40136939708425) (lf 810743598760230958) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906717924) (lf 122604942229516) (lf 15906717924) (lf 15906717924))) (node (node (lf 11476770955) (lf 3195253) (lf 747678904554389524) (lf 11476770955)) (node (lf 16040452263) (lf 7896017190651223769104) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 8043744285419708792884) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 1004403883113906214) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 89620667269148) (lf 891813885987192868) (lf 14161191059)) (node (lf 101717107957911) (lf 7084387479601361141788) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 105560633081920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 909834883244310596) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 107214463926324) (lf 828755793951522858) (lf 51131384569869)) (node (lf 8389140541) (lf 864791188308672552) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 136347764326476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 6272523563778688778248) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 828739301008506892) (lf 2483200005)) (node (lf 127005875364007) (lf 113260637421646) (lf 8560181070686570725444) (lf 127005875364007)) (node (lf 15638012041) (lf 9150548926545760272430) (lf 15638012041) (lf 15638012041)) (node (lf 1076488969238724782) (lf 1004400583371014164) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321394720901) (lf 3416479) (lf 801722103438393364) (lf 86321394720901)) (node (lf 63225878470707) (lf 927820693310636048) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482309) (lf 837769593765707830) (lf 16443482309) (lf 16443482309)) (node (lf 66528305946681) (lf 1004411579963850794) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147990677) (lf 107214597963816) (lf 945863679390810148) (lf 12147990677)) (node (lf 66524816023607) (lf 8043681221830785957916) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861196) (lf 105561438683200) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105473) (lf 122608834773062) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084564) (lf 963877534855512118) (lf 9002839868166017318962) (lf 990879889489084564)) (node (lf 11806492703664705601592) (lf 102262903357480) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 1008923972597448790) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 828737101985251336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 7305676342096147333132) (lf 10134560903)) (node (lf 57728185999369) (lf 1117015863829921888) (lf 1098987168514900038) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 8264979113515059462196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111830139851395719213236274) (lf 1044957719029415956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 1098959680723976212) (lf 9731956871)) (node (lf 33538661834773) (lf 79173159616528) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 981884781841825846) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 1099000916571226162) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3825377289) (lf 123158389325864) (lf 15838412836) (lf 3825377289)) (node (lf 105565532897460) (lf 9150548916650155622428) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827023) (lf 9150548940839411433544) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 129757339009098) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 102265521045562) (lf 1099008063396806706) (lf 1319063)) (node (lf 1613893) (lf 1117002666804314152) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1004379691844468744) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162419) (lf 765686707470549000) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 1098955282677465100) (lf 79791760605864921497911300)) (node (lf 4093992997) (lf 819734300642836496) (lf 1099005860212703320) (lf 4093992997)) (node (lf 16040714439) (lf 900818889037381684) (lf 16040714439) (lf 16040714439)) (node (lf 13724936101522781798452) (lf 122609103093796) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956877) (lf 1008913528579162128) (lf 828755793682972708) (lf 9731956877)) (node (lf 101716973740181) (lf 7379481341585722294300) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967257) (lf 8265105217603160948794) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 1099000916973879352) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 95668450983982) (lf 828753596807315494) (lf 6107144219)) (node (lf 1126004372998013082) (lf 95665028186152) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876579) (lf 1117005965339246668) (lf 876579) (lf 876579)) (node (lf 3490065) (lf 15838412863) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 105564056027200) (lf 909828285704781880) (lf 270353)) (node (lf 98531217821732469624815622) (lf 117656066375720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 945830694914506760) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 891787497708158984) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 129751499374600) (lf 155653)) (node (lf 6510092321) (lf 981894683016511560) (lf 990893079266000952) (lf 6510092321)) (node (lf 118210990497927) (lf 123152819290152) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 1004423672310235144) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960357789828) (lf 3309929) (lf 8560172032700990390284) (lf 109960357789828)) (node (lf 164930771042340) (lf 981863889644093456) (lf 164930771042340) (lf 164930771042340)) (node (lf 15101190289) (lf 981883680853688372) (lf 15101190289) (lf 15101190289)) (node (lf 16712114405) (lf 14965997604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187981) (lf 107212048400400) (lf 828760191729549348) (lf 1187981)) (node (lf 134152768102578) (lf 7379508363183486566428) (lf 134152768102578) (lf 134152768102578)) (node (lf 50033349713947) (lf 1008908579434659898) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619420) (lf 122609640030268) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 1044926379994873894) (lf 12550643867)) (node (lf 68723839311931) (lf 864790088797028392) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1117010363385823308) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 1044957723861254236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3244363) (lf 8560280116893024223240) (lf 1335443)) (node (lf 6778331173) (lf 13087146060) (lf 129755928674364) (lf 6778331173)) (node (lf 48933166948361) (lf 900815588086579246) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 105012756414476) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624369291) (lf 3375481) (lf 945837291111481364) (lf 13624369291)) (node (lf 12953444497) (lf 810727106085814288) (lf 12953444497) (lf 12953444497)) (node (lf 14698602707) (lf 8265123228703135580212) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 1004413778718703654) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 1098979471933243428) (lf 14161436819)) (node (lf 135801968418967) (lf 837755300919853084) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 927847084676726848) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 122608700555332) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 1008913530995081268) (lf 1044928579018129450) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 100063074762792) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 981897976786665550) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 630578720528236552) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 945832893064970252) (lf 13221568645)) (node (lf 1035927981061849222) (lf 117660831318102) (lf 990899676335767620) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 95665834033198) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723048) (lf 1004410478975811604) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85771370446980) (lf 3359103) (lf 8560117993903508357140) (lf 85771370446980)) (node (lf 133602945179827) (lf 1116971880478769168) (lf 133602945179827) (lf 133602945179827)) (node (lf 120960373522580) (lf 864791192335286326) (lf 120960373522580) (lf 120960373522580)) (node (lf 113643749955258445950812216) (lf 882803389875388466) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 712727) (lf 109955995164712) (lf 909835981346619428) (lf 712727)) (node (lf 66524816023605) (lf 927827290380402716) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 1008916274136842312) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 129755660410950) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 1116999922186387510) (lf 1044932977064640562) (lf 270359)) (node (lf 17248559289) (lf 981890277923356712) (lf 17248559289) (lf 17248559289)) (node (lf 15638257863) (lf 9150593986731289870426) (lf 15638257863) (lf 15638257863)) (node (lf 3375405) (lf 990866690986508296) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 7231952416195958210572) (lf 11208417415)) (node (lf 3959808043) (lf 13087244400) (lf 1044946171204403274) (lf 3959808043)) (node (lf 51132458639373) (lf 7600923348458071916596) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 97862910623780) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 878304191582781456) (lf 1098959680724205588) (lf 11745222791)) (node (lf 33538930286629) (lf 837755296490520604) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951382) (lf 7379562422871689527354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 1004410481391730744) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5973155849) (lf 136352529055784) (lf 129757942186020) (lf 5973155849)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 981894678251782216) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 1044950569250971730) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 900827140743299136) (lf 990893079265771576) (lf 1564827)) (node (lf 11953940561512599404548) (lf 123151745384488) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751488355205487820872) (lf 1004393985495842824) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359031) (lf 7305712368694143107080) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 8560172030501967134728) (lf 1106053)) (node (lf 12953329809) (lf 109964249923656) (lf 1062970470687277112) (lf 12953329809)) (node (lf 7896134315035445444742) (lf 8322416680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 1099000913752653832) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3441009) (lf 1062960572129689612) (lf 1006739467)) (node (lf 1433647) (lf 79173159026704) (lf 1433647) (lf 1433647)) (node (lf 13826064528) (lf 98964368621620) (lf 13826064528) (lf 13826064528)) (node (lf 1117027414004498612) (lf 127558314950692) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422724115) (lf 878300893853155356) (lf 97862440861732) (lf 3422724115)) (node (lf 1499191) (lf 8043591149838238384156) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 900825486107148352) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824769596) (lf 127550328922172) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 1062958374851231782) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 963869282075574312) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 1117012562409111628) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 129757943160936) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3391821) (lf 1099008060578234376) (lf 872488965)) (node (lf 30239724216359) (lf 13087244364) (lf 1044956066809086012) (lf 30239724216359)) (node (lf 128106595147973) (lf 9150485876150976970798) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 129751768096780) (lf 7449960527) (lf 7449960527))) (node (node (lf 42333143932939) (lf 3473785) (lf 1098959680723779604) (lf 42333143932939)) (node (lf 12886327440) (lf 864770298393133072) (lf 12886327440) (lf 12886327440)) (node (lf 8929206034056095482002) (lf 1008905280094470196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1004423674323501094) (lf 2039929) (lf 2039929))) (node (node (lf 3557007381) (lf 1116999920441557020) (lf 5906071588) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 8265123235300205346880) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 129755526193220) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 107214464319540) (lf 1062958375119667242) (lf 121506572230797)) (node (lf 516143) (lf 900822184887795752) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1117005965339525198) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 6789068426640514777096) (lf 3260709) (lf 3260709)))) (node (node (node (lf 882786900221427845) (lf 3211609) (lf 6272640659568023879692) (lf 882786900221427845)) (node (lf 57727112241189) (lf 1008926176385433690) (lf 1062970471492583492) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 7896026217641687826484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255348851) (lf 945837291984273428) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973575) (lf 3473791) (lf 891794094777925652) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 8265105194513416765456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 981884780365316150) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1004418177570586674) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 113262784528424) (lf 129755660206116) (lf 12282159239)) (node (lf 8120705081) (lf 85769423781916) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 7896134315027861192776) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 111057050468426) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 878307492936286266) (lf 7748515314347014651954) (lf 221199)) (node (lf 581699) (lf 105561438289960) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 123153624727648) (lf 16577781959) (lf 16577781959)) (node (lf 3522861) (lf 6272640657369000624136) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8560117989505461846028) (lf 1122313)) (node (lf 102816082649227) (lf 7084252365015470014480) (lf 1099008065007419466) (lf 102816082649227)) (node (lf 1695823) (lf 864790092018352180) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 122607894986788) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 89619861962768) (lf 765703198936973348) (lf 1187857)) (node (lf 64325255864357) (lf 927827290380107804) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 9150449853951027707962) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 1004418177973239864) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330573028832359645192) (lf 819750800632234030) (lf 8560054953404329705510) (lf 10330573028832359645192)) (node (lf 102816351084699) (lf 1116978477817331740) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 1117002666804641864) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 1098993765584617535) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 927848738507571264) (lf 7453367412465659838520) (lf 1826967)) (node (lf 1630279) (lf 1008919572671741992) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 122604673794056) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506487) (lf 828737102253850632) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8560181037701221892104) (lf 1597573)) (node (lf 319523) (lf 113262784528460) (lf 945863679390810172) (lf 319523)) (node (lf 1646665) (lf 7896017207143898185774) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1004396184787566604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3539313) (lf 1062970467734487052) (lf 5033517067)) (node (lf 11745452175) (lf 7379508356586416799760) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 927840486801653812) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 134155384815652) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 1098976173398310948) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 810733703155580956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 963875879145537600) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 134155384815676) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 878301994975412276) (lf 8560280133385698639910) (lf 33537050976269)) (node (lf 35738221977629) (lf 1116991671687872552) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 123153624596556) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 5460866824533992112136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1062930885315297292) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1008919579315667022) (lf 1099005860212703292) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 9150512897748741242926) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 122605478903828) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167620109) (lf 3219847) (lf 801722101559345172) (lf 5167620109)) (node (lf 30240126951443) (lf 8265042144118633463824) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443400389) (lf 98964368916532) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122665) (lf 860288695306485802) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147925139) (lf 98966985670696) (lf 134148203708452) (lf 12147925139)) (node (lf 3825655861) (lf 900805692481929244) (lf 3825655861) (lf 3825655861)) (node (lf 53332555702301) (lf 9150593972437638709312) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 945864779774967878) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 100066497495094) (lf 828760191998033970) (lf 121506572181645)) (node (lf 1564847) (lf 1008908577555300392) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 9150566962934502342742) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 747672307484622856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 7231871351402665394188) (lf 2617368583)) (node (lf 31338833158153) (lf 123156241973344) (lf 1062964974068580422) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 819754096549871668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332435) (lf 990873288258060308) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723143) (lf 734172510832263184) (lf 990873288056471572) (lf 5301723143)) (node (lf 31339638579237) (lf 9150593946049359642640) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 8265069186607118663734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 1044932977064927282) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5972877333) (lf 123151745089571) (lf 129756465610788) (lf 5972877333)) (node (lf 136901614297269) (lf 927827293467426844) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843423) (lf 8043744296414825070664) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 1044946171204460618) (lf 17248821441) (lf 17248821441))) (node (node (lf 778255) (lf 981891933633462330) (lf 990889780731117618) (lf 778255)) (node (lf 1630403) (lf 981894675969933352) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 14965997631) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 8117315064743311228936) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899086345) (lf 3539297) (lf 76971720015884) (lf 4899086345)) (node (lf 1053937981793255562) (lf 9150287701274697891856) (lf 1044956066809086040) (lf 1053937981793255562)) (node (lf 13893198023) (lf 7896107282434980642868) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867061) (lf 108858027065380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784712) (lf 963877532305375248) (lf 990883183660941348) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 85769423487004) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 1116994970222952506) (lf 8120901719) (lf 8120901719)) (node (lf 16846315739) (lf 1044936275599810616) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 878307492130979886) (lf 7453286337776762372134) (lf 1946378259)) (node (lf 855786745484361882) (lf 95662612267048) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 981897974504865868) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 127550328864831) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 1008913531800387648) (lf 1062957276547547192) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 1008923970718318632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 1004411577682149384) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391803) (lf 1062950676256456712) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 1062964969907830792) (lf 1597575)) (node (lf 1400995) (lf 119857706909772) (lf 1098986069003108412) (lf 1400995)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941738) (lf 1004410478438940684) (lf 1941738) (lf 1941738))) (node (node (lf 13624254603) (lf 3277173) (lf 801722100888141844) (lf 13624254603)) (node (lf 16040452239) (lf 8043591143241168617488) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668972421186) (lf 8265105214304626065460) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 122606687060006) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 107212853313564) (lf 101160975794212) (lf 12013723795)) (node (lf 135802102669491) (lf 7379535384781250838556) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 1116998268757835840) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 1004413780731969604) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 927848737702264884) (lf 828755795830571050) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 900819985864507432) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8043744299713359953998) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 6789032397843495747592) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 76969840771084) (lf 4630683653)) (node (lf 127005338427527) (lf 113262784905294) (lf 1062958376864497732) (lf 127005338427527)) (node (lf 1044945627757707400) (lf 1008901981559586862) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200723048) (lf 828743701672427540) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 702640716170477700) (lf 3441021) (lf 8560090972305744085012) (lf 702640716170477700)) (node (lf 63225878437907) (lf 963849490866470928) (lf 63225878437907) (lf 63225878437907)) (node (lf 14832672917) (lf 7379562420672666271798) (lf 14832672917) (lf 14832672917)) (node (lf 70926621024345) (lf 105014769680426) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12147925125) (lf 102265520603176) (lf 107758045659172) (lf 12147925125)) (node (lf 3825655849) (lf 8265042150715703230492) (lf 3825655849) (lf 3825655849)) (node (lf 12839366271999406604316) (lf 1116998269026631744) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067577) (lf 990900776048754758) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084556) (lf 981884785264377910) (lf 882803388063383602) (lf 990879889489084556)) (node (lf 96718788228421268288241696) (lf 900825483422728232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 1117010363386036310) (lf 7449927751) (lf 7449927751)) (node (lf 3424553) (lf 74770817515528) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 7748398199865981878284) (lf 11208302727)) (node (lf 10920940896786378440740) (lf 1117015865977405536) (lf 1062970471626801222) (lf 10920940896786378440740)) (node (lf 8634058124478159274122) (lf 9150422829054728552500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 129752304967700) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 1062957274131628052) (lf 11745239183)) (node (lf 64325524299827) (lf 1116971880747565072) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164759) (lf 1008906379606097974) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 105015708975160) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5972860937) (lf 10939662376) (lf 134148203937828) (lf 5972860937)) (node (lf 1116998273120780468) (lf 963856090486456348) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843297) (lf 963880279742267464) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1099000918181838922) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 107214866874426) (lf 882806686598266936) (lf 1319055)) (node (lf 11953940561512800755778) (lf 109959484866600) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642313) (lf 666607518017028104) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 8560054936911655288840) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110510650499207) (lf 3342691) (lf 7305793435686459179020) (lf 110510650499207)) (node (lf 2885984269) (lf 837748699420753936) (lf 134156257230936) (lf 2885984269)) (node (lf 16040714383) (lf 9150485879449511854132) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250566708) (lf 115455096930340) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187983) (lf 89619862257680) (lf 93462515236900) (lf 1187983)) (node (lf 134702591025331) (lf 783712102170083356) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901705) (lf 9150548933142830039098) (lf 8120901705) (lf 8120901705)) (node (lf 16846119099) (lf 107758515421244) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644179) (lf 107214061273134) (lf 8560118003799113007142) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 1116988373152940072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 113258019799116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 15839256664) (lf 3522833) (lf 3522833))) (node (node (lf 532513) (lf 107215269625920) (lf 8117477220718175928376) (lf 532513)) (node (lf 98531217821735768159698950) (lf 1008926169741606952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 1004418174752014344) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 945830694041911304) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 1098953083654209544) (lf 155655)) (node (lf 10805813393) (lf 1008916280780783688) (lf 1044936275599753272) (lf 10805813393)) (node (lf 127008023109831) (lf 1117015860944044072) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1044909887320743944) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960827576454) (lf 3285391) (lf 1062957273594757132) (lf 109960827576454)) (node (lf 164929563033612) (lf 1008885487810969616) (lf 164929563033612) (lf 164929563033612)) (node (lf 15101141137) (lf 1008905279020564532) (lf 15101141137) (lf 15101141137)) (node (lf 136905641205941) (lf 120952655151140) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187977) (lf 89620666974236) (lf 97860561813540) (lf 1187977)) (node (lf 1098979476296319124) (lf 810733699934355484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104575551798932480008470554) (lf 900825483691229248) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619388) (lf 12818513980) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698127515) (lf 1008901984982138926) (lf 129753512640550) (lf 14698127515)) (node (lf 4094124085) (lf 900818886352863272) (lf 4094124085) (lf 4094124085)) (node (lf 1876131) (lf 117656066375756) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 129757136805980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1062970467466051592) (lf 1597587)) (node (lf 6778429477) (lf 136350381572172) (lf 127550328864828) (lf 6778429477)) (node (lf 57729259970569) (lf 7896107279136445759534) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 122604942458892) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 3408249) (lf 81369766330388) (lf 13624500363)) (node (lf 1573038) (lf 819734302119346192) (lf 1573038) (lf 1573038)) (node (lf 16309215443) (lf 981883682330198068) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 107756703416356) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7379562406379015110684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 8265105220901695832128) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 1004423676336767044) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 1116991671687872547) (lf 129753781076010) (lf 85837127663781805736230924)) (node (lf 532543) (lf 1116992771199516712) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1008919573745631310) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 8559919828922833928200) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 76971719819276) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1117010366271782998) (lf 1044942872669519940) (lf 8486322024707295297670)) (node (lf 50032947060747) (lf 7084369478396991160372) (lf 50032947060747) (lf 50032947060747)) (node (lf 202318730371176) (lf 891794096455729172) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 85771571798148) (lf 3383707) (lf 1062950677061763092) (lf 85771571798148)) (node (lf 6863008549520194945170) (lf 79173159321616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134155184259220) (lf 7896107283534492270646) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643491687329514818043960) (lf 1004410480989077554) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 109964249595944) (lf 945864778902454308) (lf 5838921751)) (node (lf 3825639465) (lf 963856087936237596) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 109958679593032) (lf 15101304989) (lf 15101304989)) (node (lf 8658034785) (lf 129757338976326) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 100066497888310) (lf 129754317946930) (lf 270351)) (node (lf 1153027620231119008) (lf 1008911876090232872) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 1008926171620704346) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 1044909887320260616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 7453313345080875483148) (lf 13355901063)) (node (lf 3959775243) (lf 136352529088632) (lf 129755928789066) (lf 3959775243)) (node (lf 1495237412451287052) (lf 7896071253637961613364) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577880243) (lf 122607492284452) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 1062970468271357972) (lf 13892706439)) (node (lf 33538930286613) (lf 864776894657396764) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 864793388137316410) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 891813887665029176) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450144256008) (lf 10939760680) (lf 1099005860212703268) (lf 10330428900450144256008)) (node (lf 33539064487979) (lf 1008892086760243228) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662432) (lf 1008916275210747976) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3350935) (lf 1044957723190165586) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 105564055633984) (lf 1044936275599523896) (lf 1826971)) (node (lf 15369576645) (lf 7516815400) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 801715506838388744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 801715506368626696) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1062957273326321672) (lf 1138821)) (node (lf 15100813457) (lf 1117002671837872200) (lf 1062977067757142072) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 136347764326440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 1004384090159480844) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3457393) (lf 1062964970176266252) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 6641611572038928285712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15034073232) (lf 7896134304032744914996) (lf 15034073232) (lf 15034073232)) (node (lf 2023543) (lf 15838208036) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 990889780730806308) (lf 5570207763)) (node (lf 31339772796967) (lf 8264952078723155656732) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 9150485886046581620800) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 127558314950716) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1062964971921096742) (lf 1286173)) (node (lf 8389107771) (lf 981883680853491752) (lf 8389107771) (lf 8389107771)) (node (lf 1892515) (lf 119855089664076) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 1099005867393450088) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 666609713080860684) (lf 1409359877)) (node (lf 30239321546759) (lf 963883583041880142) (lf 129757136781372) (lf 30239321546759)) (node (lf 110514274869385) (lf 1008901980485681198) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 129757338501132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 3506553) (lf 747678906030800916) (lf 1946296333)) (node (lf 1573008) (lf 900799095412162576) (lf 1573008) (lf 1573008)) (node (lf 14832787653) (lf 9150593965840568942644) (lf 14832787653) (lf 14832787653)) (node (lf 66528440393833) (lf 1044926379995160614) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836931262867980292) (lf 89620667662364) (lf 120952453562404) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 864776897878818844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 981890279399964736) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 129757338959940) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 837769597188259894) (lf 129753781305386) (lf 88521223348365)) (node (lf 1581247) (lf 102259682132008) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 113258020077646) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 666607515668217864) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3277145) (lf 6567788564747913576460) (lf 1105927)) (node (lf 31338833174537) (lf 119859854573658) (lf 1062977068562448452) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 8264961099116549947444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 1004418175557320724) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 3506559) (lf 909808493555843092) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 9150548910053085855760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 1008906378532192310) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 97862910935090) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642887) (lf 117658683621416) (lf 1098987168514752548) (lf 14429642887)) (node (lf 8120639529) (lf 1116978477548535836) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 8043708267617806041160) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 122609103208522) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 102265520750650) (lf 1062957276144894002) (lf 188431)) (node (lf 614467) (lf 109956263641128) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1117015861212676192) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 6789149491433807593480) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 1062950676524892172) (lf 1140924421)) (node (lf 129205167055019) (lf 7379400270195359711248) (lf 1044950569250914386) (lf 129205167055019)) (node (lf 43435743043599) (lf 9150449850652492824628) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 14965768228) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 107212048007184) (lf 828753594659684388) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 963856087935942684) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 864793391358541882) (lf 6510288983) (lf 6510288983)) (node (lf 8389615675) (lf 105015709204536) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330573028833030750216) (lf 878301994572759086) (lf 1062942981688213542) (lf 10330573028833030750216)) (node (lf 138001260109995) (lf 810743593928343592) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 109959485194312) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1099000918718709842) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 981891934036115520) (lf 882806687940509752) (lf 1826959)) (node (lf 47834058006599) (lf 113257214492712) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 882780300131205128) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522871) (lf 7231952413996934955016) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1062958372837965832) (lf 1138823)) (node (lf 352291) (lf 117653516156963) (lf 107758045659196) (lf 352291)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906717924) (lf 1004400582834143244) (lf 15906717924) (lf 15906717924))) (node (node (lf 9597722763) (lf 3424627) (lf 1062977064804352012) (lf 9597722763)) (node (lf 16040452267) (lf 810727102864588816) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 9150512901047276126260) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 1004396186532397094) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 878307490923020316) (lf 101159096746020) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 819740899189112860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 981890277923455040) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 891820484734795844) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 837768497676632116) (lf 1062970469479317542) (lf 51129237020685)) (node (lf 68723839311925) (lf 98964368425000) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 136347495825484) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 630578717038575624) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 747674506507878412) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 113262784806990) (lf 134156257230908) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 927837189072076846) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 747678908379611156) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 7305712375291212873748) (lf 81000833945388945089052676)) (node (lf 63225610018867) (lf 900799097828081680) (lf 63225610018867) (lf 63225610018867)) (node (lf 14161584277) (lf 1116991671956865076) (lf 14161584277) (lf 14161584277)) (node (lf 66528306077785) (lf 882798991828877354) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339626117) (lf 107214463729704) (lf 891820483057057828) (lf 99516339626117)) (node (lf 66524279136309) (lf 7600959364060951412764) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 1008911877969543232) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 1004418178912763974) (lf 2023615) (lf 2023615))) (node (node (lf 720662262378037388) (lf 107214598144054) (lf 828760193877082162) (lf 720662262378037388)) (node (lf 1581121) (lf 102262098051112) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611204) (lf 1008923971792142422) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260711) (lf 765686706262540296) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 8560036924712169029644) (lf 4765048839)) (node (lf 57728185999397) (lf 123158389456992) (lf 1044943972181147718) (lf 57728185999397)) (node (lf 981897982089117834) (lf 7084387492795500675124) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 1004423673115541524) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 1044916484390223892) (lf 5301985295)) (node (lf 64325255864371) (lf 1008885489690476560) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 927841586313281590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238713) (lf 1044957721042681906) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972877321) (lf 123156241842216) (lf 120952453791780) (lf 5972877321)) (node (lf 136902151184567) (lf 8043744272225569259548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 8265105225299742343240) (lf 1827035) (lf 1827035)) (node (lf 141303889002688) (lf 1044957722653294666) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 86441664369572614215221262) (lf 1008908582051905594) (lf 129754318176306) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1008916274136809512) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 127558314950719) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 8560036922513145774088) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 1044912086343712780) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 702640715028725776) (lf 129757136781400) (lf 1053944578863022218)) (node (lf 16040714443) (lf 8043681235024925491252) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250681444) (lf 122608834625572) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971768328) (lf 981874338628845584) (lf 1044926379994693668) (lf 1224996691971768328)) (node (lf 64324987297813) (lf 1116978477548240924) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 102262903504954) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315707) (lf 1044957721445335096) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 900815593925050414) (lf 1062947379734790182) (lf 1946378251)) (node (lf 1126004372998078634) (lf 927837185984806952) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 1008919572671742028) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 127550328922200) (lf 3440913) (lf 3440913))) (node (node (lf 4362346525) (lf 107215269527616) (lf 891813887195267128) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 117655261069352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093896) (lf 909801897895477256) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506491) (lf 9002839845076273135624) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1044909887320686600) (lf 1204363)) (node (lf 1466531) (lf 119859854393420) (lf 909835981346619452) (lf 1466531)) (node (lf 48933166964745) (lf 819750797209681966) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906717924) (lf 1004411577950584844) (lf 15906717924) (lf 15906717924))) (node (node (lf 11476787339) (lf 3309941) (lf 828743699055018004) (lf 11476787339)) (node (lf 131403384971431) (lf 8264952072126085890064) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 963869283820683316) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130743) (lf 882796792805621798) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 990893079265738788) (lf 14161207443)) (node (lf 101717107859607) (lf 837755297698627612) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 105561438388288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909375) (lf 945863680263340100) (lf 909375) (lf 909375))) (node (node (lf 85837127537679366701088780) (lf 963869287243235380) (lf 8560118005998136262698) (lf 85837127537679366701088780)) (node (lf 4094074909) (lf 100060658843688) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 8265105228598277226574) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 630578718649188360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 882782497342259212) (lf 4630814725)) (node (lf 819750800901554310) (lf 981902379597906006) (lf 9002902928456405270596) (lf 819750800901554310)) (node (lf 1663051) (lf 9150593962542034059310) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 1004403881905946644) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 702640716170477700) (lf 3473789) (lf 9002812830075578630164) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 981863889644388368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482261) (lf 864791189114060854) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 129757338746922) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810733704834072708) (lf 105564055535656) (lf 1044942872669356068) (lf 810733704834072708)) (node (lf 66524279136297) (lf 900805694897848348) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788972978204) (lf 927851479636213832) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067569) (lf 1004423676470984774) (lf 8658067569) (lf 8658067569))) (node (node (lf 990878240020267148) (lf 1008913531129298998) (lf 909824986230259762) (lf 990878240020267148)) (node (lf 11806492703664705601568) (lf 105558217064488) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 117656066588758) (lf 6912794663) (lf 6912794663)) (node (lf 3522857) (lf 882780298319003656) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 765688908372852748) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 123158389555296) (lf 1062977068696666182) (lf 10920940896786378440712)) (node (lf 51132458688581) (lf 837768495059386420) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 129757338566676) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 878300893047848976) (lf 1062960572666560532) (lf 13892722831)) (node (lf 29140480991253) (lf 783712100156768284) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 9150593966940080570422) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 101161445589048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5973155861) (lf 13087146024) (lf 1044956066809085988) (lf 5973155861)) (node (lf 136351858475188) (lf 8265123215508996046876) (lf 136351858475188) (lf 136351858475188)) (node (lf 12987084341976450695256) (lf 8265123239698251857992) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3285391) (lf 115455096979538) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 1116999922454822970) (lf 909828284765143096) (lf 1826977)) (node (lf 11953832472922519257092) (lf 113254932774952) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642281) (lf 1004384089891045384) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 1062942979674947592) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79174032212100) (lf 3178857) (lf 7453367388276404027404) (lf 79174032212100)) (node (lf 4093992973) (lf 900799095143464976) (lf 1062977070173061212) (lf 4093992973)) (node (lf 8781650092016033906830) (lf 900818889842688052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 122609640030244) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940489) (lf 107212048302096) (lf 93464394285092) (lf 9731940489)) (node (lf 134702322573461) (lf 8264925057125391384604) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691900407449987498056) (lf 9150566947541339553850) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1130536563082215610) (lf 122608700391484) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 1062950678269722662) (lf 6107389979)) (node (lf 35738222026805) (lf 95665833492520) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 981902372551442508) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 15838470232) (lf 3391763) (lf 3391763))) (node (node (lf 794657) (lf 109964249628744) (lf 1062960575082479672) (lf 794657)) (node (lf 118211393167559) (lf 119854284357672) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 74773166751752) (lf 8255266891) (lf 8255266891)) (node (lf 3408193) (lf 74772696760328) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 7305793433487435923464) (lf 155659)) (node (lf 12953329821) (lf 109958679560227) (lf 129754720829496) (lf 12953329821)) (node (lf 118211393151111) (lf 123153624596520) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960827576452) (lf 3375473) (lf 8560181039900245147660) (lf 109960827576452)) (node (lf 164930771042316) (lf 79172353720336) (lf 164930771042316) (lf 164930771042316)) (node (lf 15034073288) (lf 98963563315252) (lf 15034073288) (lf 15034073288)) (node (lf 16712114357) (lf 122610311200804) (lf 16712114357) (lf 16712114357))) (node (node (lf 1319057) (lf 107212853018652) (lf 882803388063301668) (lf 1319057)) (node (lf 134152566751380) (lf 7600869292068403839004) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357961242) (lf 7896107289032050409536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 14965997628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 1098969576328626214) (lf 12550627475)) (node (lf 33539064504349) (lf 98961147199528) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1008926169741606988) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 1099000919389798492) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 1062977064535916552) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 136352529055820) (lf 15838412860) (lf 88255274414891845003001860)) (node (lf 57730333745161) (lf 8265042160611307880494) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211023) (lf 1004423672578670604) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 1044916484390027284) (lf 7453250302387237781643)) (node (lf 1425552) (lf 819734305340571664) (lf 1425552) (lf 1425552)) (node (lf 14430134419) (lf 9150566944242804670516) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 91265841168422) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329107) (lf 89620667564060) (lf 108856349261860) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 864776895462899740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 963875880890449984) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 1044942872669577284) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 1116991671687995444) (lf 1098971775351881770) (lf 86322065875085)) (node (lf 516155) (lf 100063880069160) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 9150593980134220103758) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1062926487000285192) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 1044912086343516172) (lf 13221601413)) (node (lf 31338833174565) (lf 1117010368419266646) (lf 129755526135876) (lf 31338833174565)) (node (lf 58829979639883) (lf 7379517383576880857140) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 909808494965243924) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3408255) (lf 9002839851673342902292) (lf 1171471)) (node (lf 8929061901273753084066) (lf 9150512881256066826256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134154513055892) (lf 8265042165009354391606) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445145505848) (lf 1004411580500721714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 10939367464) (lf 108857557303332) (lf 12282159251)) (node (lf 8120639541) (lf 981870486714155036) (lf 8120639541) (lf 8120639541)) (node (lf 123160135155868) (lf 1117002666804346952) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034753) (lf 1099000917913403462) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 107214598537270) (lf 1098976173398392882) (lf 778273)) (node (lf 1597507) (lf 105560632983592) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 119855089844314) (lf 16040911047) (lf 16040911047)) (node (lf 3440941) (lf 129751499177992) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 828739303156154380) (lf 13356032135)) (node (lf 7181131819) (lf 702640709391581200) (lf 1062970471895236682) (lf 7181131819)) (node (lf 1495245658989871116) (lf 8043645206227906461748) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16846315731) (lf 105015708942372) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 878307490117713936) (lf 1062977065341222932) (lf 13892968591)) (node (lf 64325524332597) (lf 900805692213231644) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 8265006138411358617658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 1004411580903374904) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573015638220111880) (lf 13087244328) (lf 134156257230884) (lf 10330573015638220111880)) (node (lf 94905178124558541550665754) (lf 1116978477548830748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 9150593976835685220424) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 129756465717330) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 107215269232704) (lf 129754720600120) (lf 1237135)) (node (lf 13490495621) (lf 136347495530536) (lf 13490495621) (lf 13490495621)) (node (lf 108807751456828358694338600) (lf 1004400582565707784) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 1062947377721524232) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 9002893888271801679880) (lf 1204357)) (node (lf 15101075617) (lf 109964250021960) (lf 1099008063799459896) (lf 15101075617)) (node (lf 8486466154191170060422) (lf 7379508373079091216430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 122604942032908) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3482023) (lf 1044912086343942156) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 6715425569931664982032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159128375440) (lf 8043708256622689763380) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147479) (lf 15838470180) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 1044932977064558628) (lf 5570453523)) (node (lf 65424633258023) (lf 810733702350274588) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 900825486912454720) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 15838470204) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025429) (lf 95668451377198) (lf 1044926379995103270) (lf 33537051025429)) (node (lf 68723570860061) (lf 1008905279020367912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 123152819290188) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 134156257230943) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 666609714691473420) (lf 2483101701)) (node (lf 56628540153895) (lf 981897981551394894) (lf 1098999263142838332) (lf 56628540153895)) (node (lf 15638012103) (lf 95665028431918) (lf 15638012103) (lf 15638012103)) (node (lf 16040943823) (lf 1099000914021089292) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3539321) (lf 1062942980480253972) (lf 42333143965709)) (node (lf 1466419) (lf 7896107262643771342864) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 1008905280899776564) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393817) (lf 129757338714150) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 99516339626131) (lf 107212853706780) (lf 127550328635428) (lf 99516339626131)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 981890280205271104) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 1099000917779185732) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 878307492667850806) (lf 1062970469747753002) (lf 121506840682645)) (node (lf 1564859) (lf 927843783054671912) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 8265123247394833252438) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8559955857719852957704) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3293529) (lf 6789149493632830849036) (lf 2617319431)) (node (lf 57728185999399) (lf 1117012567442522202) (lf 1099008064604766276) (lf 57728185999399)) (node (lf 129207314800843) (lf 819754095744565300) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 81370236518420) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 3539327) (lf 945837291111677972) (lf 5301739535)) (node (lf 1482805) (lf 8265123208911926280208) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 100063074943030) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775456441) (lf 122607492595762) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 117660831105064) (lf 945866977925742628) (lf 14429905047)) (node (lf 94300641436780481776877608) (lf 85770229088284) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778327) (lf 927851481917931592) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 990902975072010314) (lf 17249018081) (lf 17249018081))) (node (node (lf 778263) (lf 927848738104918074) (lf 9002893911361545863218) (lf 778263)) (node (lf 680003) (lf 927851479636181032) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 136347764326512) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 747672308961034248) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2751537157) (lf 3490145) (lf 891789696731414540) (lf 2751537157)) (node (lf 837765199679471754) (lf 702640711807500304) (lf 129756465659986) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 864790092823658548) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867123) (lf 107758515421220) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224988445433233416) (lf 927831143100301328) (lf 91263491948580) (lf 1224988445433233416)) (node (lf 33538661720085) (lf 981870486713860124) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882121) (lf 900822187572265018) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255332411) (lf 101161445818424) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330573028833030733832) (lf 837765199141748782) (lf 801731997163995174) (lf 10330573028833030733832)) (node (lf 138001260109979) (lf 819750793317302312) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 1117002667073142856) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 120952655151192) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 1008911876090232867) (lf 8117450199120411656248) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 1117005965339246632) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355080093924) (lf 1004410478170505224) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178809) (lf 828737104132898824) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 9002902895471056437256) (lf 1204359)) (node (lf 417827) (lf 117658683621452) (lf 1044942872669356092) (lf 417827)) (node (lf 57729259987013) (lf 9150395804158429397038) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906717924) (lf 1004403881369075724) (lf 15906717924) (lf 15906717924))) (node (node (lf 10403029131) (lf 3178869) (lf 1099008060846669836) (lf 10403029131)) (node (lf 11745419407) (lf 7600869285471334072336) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 927840487606960180) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 1004400584578973734) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 882806686598234148) (lf 12013707411)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 1008911876090331200) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007711) (lf 1004411581708681284) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 98961147322420) (lf 1062977066549182502) (lf 51131384569877)) (node (lf 4362575901) (lf 837769590141796392) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 8322416716) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 6124949611188743929864) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 801717702841630732) (lf 4630618117)) (node (lf 100617059360903) (lf 1117005970372755534) (lf 891820484265033796) (lf 100617059360903)) (node (lf 13490495625) (lf 8265105211006091182126) (lf 13490495625) (lf 13490495625)) (node (lf 16040714415) (lf 801722103908155412) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 3391869) (lf 7748434233061047418900) (lf 86321394720907)) (node (lf 32439284424723) (lf 900799098633388048) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400341) (lf 8264979114614571089974) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 1004410480452206634) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 100066497314856) (lf 909834881834975268) (lf 10537312389)) (node (lf 4362543159) (lf 7896107269240841109532) (lf 4362543159) (lf 4362543159)) (node (lf 68725718491165) (lf 1116998268758130752) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445859000902036996286) (lf 108858027212870) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 927848737836482614) (lf 1062950679075029042) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 1116994970222805032) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 9150593984532266614870) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 801715503818375176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 1062940780920094732) (lf 9597689991)) (node (lf 57727112224777) (lf 1117015860944044067) (lf 129755660353606) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 837768491838160948) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 1044916484390510612) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 107212047712272) (lf 129752304680980) (lf 9731956875)) (node (lf 33538661834789) (lf 1116971880479064080) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038389123694614) (lf 8265123229802647207990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956185273) (lf 129757338812466) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5972959253) (lf 123151745310760) (lf 127550328864804) (lf 5972959253)) (node (lf 136902151184565) (lf 8265105201110486532124) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827031) (lf 963880278936961096) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 129755928846410) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1008913531397734458) (lf 9003001997752602951730) (lf 1319067)) (node (lf 1728707) (lf 109958679560232) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 134155384815679) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 1062940780651659272) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 129751767810060) (lf 4899282953)) (node (lf 8633913991695749628042) (lf 810727101253877776) (lf 129757942186072) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 8265042163909842763828) (lf 13893197967) (lf 13893197967)) (node (lf 13724918087124272316468) (lf 111057050353700) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 129753512460324) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 85770228793372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288969) (lf 927843785336537146) (lf 6510288969) (lf 6510288969)) (node (lf 16846250203) (lf 129757338861624) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 900827139535339566) (lf 828753594928267302) (lf 3959660571)) (node (lf 1126004372998078618) (lf 1008901980485435432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942187) (lf 113257214492748) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 127558314950744) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 1116999922857476160) (lf 1062958376059191352) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 1117010363385823272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 1004413776705437704) (lf 136355080077512) (lf 136355080077512)) (node (lf 3522875) (lf 882780298319200264) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 129751499603976) (lf 1335435)) (node (lf 3557105701) (lf 123158389325900) (lf 1044943972181000252) (lf 3557105701)) (node (lf 57729259986953) (lf 8264979110216524578862) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941732) (lf 1004413776973873164) (lf 1941732) (lf 1941732))) (node (node (lf 13624270987) (lf 3342709) (lf 81367887282196) (lf 13624270987)) (node (lf 131403384971407) (lf 810727105280507920) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 9150548929844295155764) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880279) (lf 1004410480183771174) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 1044936275599491108) (lf 12013756563)) (node (lf 135802102669479) (lf 8264979100320919928860) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 7896134310629814681664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 1004418178778546244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 963877534721294388) (lf 1062950678538158122) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 963870381587218472) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 9150548944137946316878) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 7231754255613330292744) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 891789696731217932) (lf 9463472261)) (node (lf 1035927981531652258) (lf 1008923975214694486) (lf 1062960575887786052) (lf 1035927981531652258)) (node (lf 50033081294923) (lf 1008901982364893230) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723713640) (lf 122605479100436) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 79174300680324) (lf 3506557) (lf 828743699323617300) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 1008885487811264528) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443285653) (lf 8265006136212335362102) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943320) (lf 1099000916034355242) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 107215269134376) (lf 129755525972004) (lf 1237015)) (node (lf 8120639543) (lf 9150485866255372320796) (lf 8120639543) (lf 8120639543)) (node (lf 15101305051) (lf 963880277192048712) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 1044943972181205062) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489035404) (lf 100066497790006) (lf 97862440943666) (lf 990879889489035404)) (node (lf 11806492703664705568800) (lf 927847081589604392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1117010363654537302) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 891787497707962376) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 8560054939110678544396) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 136352529055856) (lf 9003056051943247773766) (lf 10920940896786378424328)) (node (lf 42336231399437) (lf 7379562419573154644020) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 1099000914557960212) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 878301992559493136) (lf 990873288056700948) (lf 11745222795)) (node (lf 64324987412517) (lf 810733698323644444) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 1008906380411404342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 122607895019576) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972959241) (lf 136347495235619) (lf 129757136781348) (lf 5972959241)) (node (lf 136352328261814) (lf 981870488995971100) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 981894677446475848) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293443) (lf 122609640079442) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 102265521143866) (lf 945857082320977976) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 117653516156968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 74773166325768) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 6789203534629336137736) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900799099506311300) (lf 3211625) (lf 7748515293456293724172) (lf 900799099506311300)) (node (lf 4093943821) (lf 79169937801232) (lf 1099008067020685416) (lf 4093943821)) (node (lf 15101190345) (lf 927840484519936052) (lf 15101190345) (lf 15101190345)) (node (lf 136905641320629) (lf 12818513956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 1044928579017981988) (lf 9731940489)) (node (lf 134702591025301) (lf 6862999529118679597084) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 1008908578629353530) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 122608834625596) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 882796790993616934) (lf 10537361555)) (node (lf 4362575931) (lf 819754091852234792) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 1008923970718318668) (lf 1925349) (lf 1925349)) (node (lf 3522835) (lf 15839518808) (lf 3522835) (lf 3522835))) (node (node (lf 4362346513) (lf 927851487487967304) (lf 945857082723811384) (lf 4362346513)) (node (lf 127007486189767) (lf 1117012562409111592) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 122604674023432) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 990866690986704904) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p32943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17142f7535980b6010403e5357852209c2675c3d707a2131a590cceb165e0dfc59053558aae1a8c20084e4a6a7258c03888fea6a30f543088598a69f01140434377875e0dda3e0c7f90f8133066608349066e2e92660cbc9067633029a6c013003601f29a5c01700f94d2602d8242a68f17342e48736857b085c15e4ceb87160e5c675476b90ca1daa9a2c2190b8a08fa952c0cd075218a43a492f70c861f3695287cca68703341474379875e0de29a0c18303754cfe30880a504e94cf639d86730e0d49562cf85e6a48b18d43188598a46f4954922841f246d4956212841924a94cee27d8d54a67313cc27684f11acd4cde849908b08ba421299ac4250b3e0f82999c72b0e421b82998cd891b2e149c6c7532f88c2117c925481190ca20423c1c8650f051e163fc8784a65b161c2c486fca527173c949532b875a1d4c10783c4a65318a41d580cd05194c9e39e86eb0a561c24992c641264722dc45c8888877b1cfc1d2820307320ef2990c6290c814c7e3a083baa63b152c3a48562a63716a489f531987a615642ab8410a62f1b3c36b8736a62b0a8404f80e708ad1f6645887d8a62744fc2d2924ea623048c255431387520c4a3b4c76910154b961d292e4a61f00c41ef530d81361152985c5570c3e009c0bf81eea61323143e653078a96158c0ce930590d21e5645c8794a5c31a4497040c5a54a20b2060c0c1001a0312120c21904814c0e04d8456a527086494953018c1a115c229801f0de6166297fc5ab0daa17ba97ec1cb01e14bee0bc8508a5f318a432152f78c5208ac14752f581361162979c5a925e3181430c52ef8a96080c972856325cf200c437c87110dd4b9610183bea5c30ea41158629051e073418a52df808a4ac401352dd8de205f41b352d98aa615142b552d58aaa0ebc37d8736a5a701241f441bf8cd6048c16441bd837a075c0df51ff85c2042c0964cbd86920cec65e51f98b42089a8fac5bd00aa0fe2421c0790f521da64598768902b10e404046e38dc648142d492068ec300fc07f80bc8dc74b943714759820602fa371d1ff1fde47b421288150eb247e41e6859b0dc61eb43b0881107c11b8e8ff8fef2236095c108881525c248242cd92dc8dbf1b8c39186de902b00bc88d4759a5b2160c2bf8759079647d423984568eb31d649734787908623143c34759a5b247fc7f7842525a620243ac88150b0615fc96f8456a5a7166c1f052cda54220228ffd11b23fe4b34833809923374bc48cd52cda236480e13f91e087b70f241ed51ffa5c2482496a911b240647fc97352038b0a160c17a82df218246d40208117004d47fe96692e12412160c2bf92d30f4e1d6441b92ef007e010483390c108be118c8fc920323fe1162977d2d30f5a1d8440892cd223600f41e492d50b36160c2be83e10826105c8fa807f081a03fc239906708be47e2969d11b007a084496a859b044e4b4c8cd827b20ce4b8e01f92e2a59b446c01e83c904224b5497092090b364bbc01f804120ce430417a92cd10221d843d6822704f64b4c8cd52efa23600f410892d525c248242cd85850b06009c1f188110ec21eb4978919b25a6089c17a92eea5e309e48f052ef85be430408b91b487c70f241f152d5a5aa446c01e92e6a5db02ec0d381ad03dd4ba607e8086a5ab4b54974911aa5d70a2c07582a6a5d3016c8bc821325c248242cd824b25bb4b7411352d580ba47d496a92e7a3da4b962d89206a5c703f405f52d58f5a1d8440883cb0b36105c1f047bfa5aa1efa970c5af240d4b4e2c2857d04964b4a96fc46b08e647d42db805107ed1d763ae889b0cf14b7617891e0a5b71a9c0a78328a5b3029404d919b20ce09ec88d52d7820a0202410c82125ab22c440452d3a2f20a4412052d1802a0034967c0ff00fd4b362d1803b07c54b2e33486fb05954b26086812ca58f1a9c0a784e2a3ff13fc28591ff258b0f3c326810d09414b0e36586d10e6d4b0602383e8a57f050c347816d257b1b1c456c78f10e222b2043c09901750216043800b01094ade1ea92b6a577171418e806304854ae6958813ca56f18440528456a56b02641488272a56704f400e92b1020202ea958c115022607ba957c4dd0d514ab63ec88b1112d47ee2ac863708f91ee610e82fd23f51d963b287b8a5571edc40ec86510394aa614882a6a54f1c7c32188c3254b231444352a391622082950c759102920f63ae883c90ff16dc1fb475b8eb621fa94fc5ad253d1f6e3ae87da902f1d6c40b47b391661eca94fc3d1086a0fa2413c761104d4a763a186c28f6322c43d8529b83fa152c0388563253303d494bc86d0eef223c3bb461f82920534013461b8c3e15fc30d52958296051c013529380ce090a948c1d103961bb41b48709251f1fc446288b4a51b0e941de528b85f2045c1645289815a03b28fdc1170cc20b228f7c1d903be06ea8f5d1eb23de117c8fd51eb88c2118c8f552879b2213b46c152858302061422c51b9a3fa117c8f9501183b607840dd42d5882e1094210901085a30b4494282d522660b4c8e342d1a3720b9c16882e322250b5616a82eb22094a1694291b9a3720b6c1789102a373448c16b91b8a50b44548d982df23d13e4e394872700be018c0f743dd87920f72019c0331f2600ac017902c9f2700cc7d480351f2500ce016803300723e52941d09108c649d2940c2030775) (ReplayFast.packedGroup 6 0x5b298ac741251903b63bc879b262a03b29f3c1850a3d4f96313846ea7c7173c20753e18dd614229efc7f9117d4c160fb9304a7b31cf49ec9386a76f1bb4465862904c6221c98487f1276e0a32948c6ed0e124a4445a930905191c3e0c486fb0a3d191639884e48c7f1914387863ea7bb07dc2b153db83ea4f5a9ecc86910da226c44693d4a7af1d2c94653d58e121c5432053d38ef2200a9e8c74d25194c169c3930503414e463a69390a79f033c23753cda77a190a9e5c88d0c854f260bb81a0a78f189c1f68470a78b201444953c3841a15aa9e0c0b305114efe3ca8788a77b4ebc2b253bb841215aa9dcc78f10054ede0e58368a76b177c9d9c6270c854ec62b193af90de22429d6c77b01e54eae4168770a753041404253a78c5a0a3a9d2c5c526914e8e079877b0c854e8607a939f8eee1e629cec83d101d4dd641b9374a7371bac28353998ac24e5e3849395913621a29c9d387252e03ca9c8d38d25194e3e1dd938d90064e2e4378562a71320443cf536d828605a29b1c185194d4d7603880ad01e94a6610080b12532158a9abc05700b207ba3afc75f0f3d4bf697e81a0a6874a649c3533583aa21e298fc0f10c821dee3bd8892a62b072c0d0530f807e02ec983c01500f94c062d19370a5f708ac87652ef8dd622a2976c0cf01e54b860a786a7258e1294196812305954afe29a8560a56b223432052b3824619ac1655281808a4aca8ffc04525d947e60fb930699830f5498a433d867a4b82467c4f3257d233610c936c91971cf499048c9874a4bba463c3b326c523160189334918708649ab48b987564d0a45bd35d198122ce1d2931e91630f2498748a98a9a4bea43fc3cb10fd228610891f8911f0f549804871807647fa432c21b25690efe1d283be851b0eac1464269842a09a2226c3cd0899158e2a5856287e70f2c1f943f987960fe218ac3a9062908d610982348467084c1194231842608c2147c3ab051d0c461d48310844f084411342bf842e0afa42dc3a525010eee1d283ba87730e941dc43b7874a0eda1efc3c907bd201e01d83dc893f0f3c24f43f587960fd21fbc3cb07ed0fee1e583fa89370f3c24d449d879e1272282c54d0a0914262a6850888df1544237477f900e1dfa088c8070221201640388048fef201c3fb47ed900e1fb23ebc8070fad1f2e40387ca8f7b201c3de4791900e1e423bdc8070ef5075643881d48f3721c43cd483390e220ca3fcc87110b51de643887788f1f21c43c740098ff200223d7c7f90f5d1dbe3fc876e8edb1fe43b647df8ff21f7a3afc8650ebd213e432884e907f219441f488d911e2232418c88f10611f4e44787d28cb322a432c47e191521f82422c8a910891d8e45c8762913722e445b485591722152415c8b910551fce45c87f28f8b22e43e24875918a21d23bec8c50ef9214e4628852905b231441647f1918a1fc23f1c8c50fc52216442889a90c72214431484d910a2132430c8a110c1208e4508822909722cc42547a591621e923abc8b10ead20de45888368e3f232c38f4895919e1c7a43dc8c70e3d21e6466871e90ef232438f487591861c7a32cc8950cb115ee43b857a8f4b21d42bd47a390f615ea3cfc8790af507563d181d48eff1e940ea477d8f3e0752088c77f02211d8e3be811080131d8c004475f8ebe00223abc75700110d9e1d3836686d30e9c1b445078a9a141a269c54f09a5135e2a784d689ab153c26a44718aa211c2224c3cd0891112e1e6844a89430f3c25045618a9615822aec54b0ab9157e2a5855ea6df086c9b7536984064da29a4c21926914d4610d9350a63716b498d538784024c72972c74d25c94c361ea930ca62319ac98852f587aa4bd296cc20925b14b2e10e92caa5bb0e9c96e530387aa4c0a8fac3cb23e94b4e1e892d2a5830f4496042a187660a8223ec55908f909be10d826e84e7086c1394271843609c21f4c3d107d114662aa851888b70f5422d445587aa1152229c3d508a54a2e10e928a864f0ec4193432b87620caa196c3b106590dee1d7837a86eb0ebc1ba4373875e0dca121c219048508fe10c823e848b08641224275843609d2162c21d05890b2610e82c889570f5c255423d843208f2207c3d3081d139e2ab84e689cb155c27244e38aae138a192c3b106490ca61d88328859b087416642c7843a0b1a165c21d059509de10d827688230f4c208440d87a61032204c3d30811102e1e9840a88af0f5422b445987aa116226fc55709bd13862ab84e0878b0eb41e2456b8aa615aa290c5550a4114762aa851c8a37155428d451f8aaa147a942c3d52509038e1e980e2a67f086c99f52c78aae4b1a0dfc21d037d4b6e1d892daa70b011c94f52bb84324aea9c1c041269604f29c0c5ab0d154dfe0b4937d90d61e2e454878aa51307cc05692890396066a3d0c7a103a94dee01d83e0a6f316ac2f793778b121a2a9bac8970ced1eee45487ba908f21c442347e791521f9a9b9c18303694dc633b83e1102222729b7c293013a09ca94dc0b125354db602f80df0481038e03385cf0821037e07180df004d0f861e483e0a6d7162c00d8240a6d3152c3a68560997732ec1a48337173532ee65d833b17754d9e0fa838126cb05dc0cf45f38b5217ca3cec8070f394d8e13683748acb152c2b253618b8a17ca9afc86b114f22a4453535d869a0d2c19f8b98a6b7)) (q (ReplayFast.packedGroup 6 0xfa2a7ec6b50ced53ee091866b059953e602183e8a9ef108c1f04aff96022bfc1c18b12a9eb107c2db805107f153ce20b85b724a953c601e94c4a9df195c087849ea9db19dc44287aaa53f010c94f54eb8c9e19da155c0eb055553a619d83371705532627994c8a9cf0e5445954e5874e1bb443a54e38e964fee0ff93fa8ccb19a433254e18dda1c22a6fc5b32581510606a9440a8e351c438154dd88424952a6dc1fd02d21e2c4358564a9b3062437d851ca8eb1cfca3a54d78e9e1b72a6ac0d701b2009aa69c54527a71d3c9dd4175a7a60efa055c0ab02ea0682a68c1770dda0d9aa67c73f0a4e158aa66c201182d1a561008564828b1a540a28314a9970e8c1319424a993050c34784d2a98f0abc3368306a98b169c1f053f1871e4fc2a61c6c70e3218eaa60c4f909da36faa5fc6270c814b7e04c821b25bd52f6348833f0d8152ae19f94aaa9770cfc0a0869106294cee99d920d0d7249fa99dc6b50d7a483a99cd339267636daa57c4f7295d52e62ed8c0ca76717749d954b78a4e36faa5ac14f09cd50460fe9410a9671bac9f654b183fa05b2a57c4ed09f23562a56c68f0d8552ae0a09498a95305fc0da54a7a66e4cbc93354a589f24a1aa51c121023a07baa50cbb518165094579549fa4ca424422f924696bf14c4299852516bd527625184dea50704e40da5243a506490aa4dc4390be933260a08143199152663a281fd09f25042a4bc1fb072a1d041a083baa83f1d04375852b283d52561d7818303dd524e0c18378a85f01cca17546d828a51b2a48c099289b181c13953d184064f42a15c1f30e7a02bca1545f790ea51322fac5f50afa17da97ec1f30ef21e6c97e5427a84e523e94b80f0a91b1d241008b10a91708042a580f30ee21ddc3be886d02a61592a44c4a309c54e869d0819aa90f013c11a548580e605b2a41c12b03e2067aa40c1f7284d51fe3758708a8c351840cf547da8fa2d8c29b8d90a8fb14d42988b4ca8f7010403f5479906221b296ec2b125b951de0a784e4a8eb15849ca8706a8e707e4588529184c64a429f6c73f27d951c69ca8562a8df0f5c1ea851aa8db1a54189546b90ce158aa34c0170279519e39e81f3015a4c7a41ac77f106951960a2869526694eae9d580f299fb1bb43758cfca8c71e740d054618f361fd29f8c1770dda4fc40d0545f8eb615eaa2ec4a3258d05ee0bd83668edf1dbc409545b8e2a1c22a2cc5e728af1d6c405543f875e50faa2ac27f1f8d513e0209423a6ae01f29f9d3950ac14f1e1bc80d504c250f29dfc78b0ffe0efa97bc493098d32d68019185049244c20ced3bf033932c60c285410375329e139826f0c224fca64fc84510d53256446863e99131fe42844c7b83f231b603880f298b74a340d08c518f36200a60bc0cf01e12e4ea0683e09623189c067931e892b305c24a8cb1172631b43a58b11090632543138641112620149eb83991969305e5c981fb18d92e4e24a8b111912120c64a848518f608342a98cb1075a0a8c07d8c1717260eac06a85df0c7e2244443883326124f1ca2192f7287a327c6538c5104c6053c62d818903dd4e4605c930a995b05dca114b11995a07f458853638c524bdc3e68640962332246588cad0e9212549c88b11040a040c9b1856310da2234320863f0c4e32542409454a86305fc0c08026a72350c46368533272150c63a48495041650c458881030546305c3148641112221bc2b193638a4614949b154318e9214cc2b1886d111a0a8c9908c16a8470e3ca11542f828205b2550c18503751256a17849504122a84a1881ff18da1d4ca27856aa86332c4a18873d1969515663d85df172550c66448cb1092a2a840589431019e325423f8c7b1726177c03a863f0ef603d2a18caa119623224058849528622e4aa29c1ef06420a82a28c855105d513e24a8545285d51364438640a897177c03a93a2934f05b43ba80f2934b09f49184495954232b465882a719121234248863701ce12542988cb4892b104c23580b10e9208044d389a5270e4a64435886910da21144158777111a119c23480f10c8218fc21e80310b3e073406487190c46189423e83eb07fa327c26b83e110124a8c3d28495089951262b2937d02dd208641083e0a88f18a495ad2b510d950663a083992831511634f8736a88710fca20c62d08dd50fe37a83770ccb199439b543d8c5a0a32a1dc207268150e62f3875b0f5150de942847ca86b200ca19c86f0ac94d8e9b181baa85f50bc65a543181e24c7c3bc86271122325431f847f0bbe31eaa17cc8915422c4405780c10c3650b61d19076a8570334314931ea85305dc1c081a0a62b0e6c98a5391872e4e42a13c5350e7e158aa12c17728471bb41b454218e82507e946941d8e12506e44d87fca83307fc05893faa78f12142418c7b278e3252a0bc07301e550561019390a8274ef432054118aca4df40b647758f161dd2a07c1cb27f550363d78812a81701cc27b80f5252e1592a04d3090ee1501e378843f0a1150161dd93b902d9500e06a8470a80314d498253ff8df61482982c1f7015a4e1c982886d03961ddc07853fd894614829e7c627279d4fee94693f9a7a603c29fbd3c50c814fd639e853702f21bac21f870927be14229f9c1890a3d4fc6384879d8f3a23029cfc1a1273e03c29f7c05b04814fb69cb8562a7d7171412053e98286) (ReplayFast.packedGroup 6 0x571c40788630a4607740f2818d0a7606e432a8555096e3d942808f552a1a3e2aaedd5b52b8e202441b92a30caa1554ad984b71eca3e2ca868f550a02127424d80070aee112a77ac65503d61c9c0ee873305fa0bfc3438ef5078a0ca445b55c79daa3ca4ae483dd007a3a2aadaced51e521174ada55b38aaa148c76a84c30aae195432f84ab002e39640ad8e07284b00fc7c6c0ff00f93b5632a8f77097e39640ad95011c0d0fde02a85bd07ed215e0fe83cf021a054cae3877f10e6533a32aced51c0e215ca128f290caa56cc7aa845f1c5211747c185530aaa576a76ad4251e521954ad98f5508be38a422e8f8301fe56dca128f290caa56cc7aa85590aa6117c71480ff0912578c2098f8d0b4637542ab85490aaa39642638ceb0076124c98883e11daa2024409880f0fb2221402954259f16156432a85552bd638a49868f550b6253fc70395e5284a3e0aaf5d5b31eaa11847c58f830b6253fca128e06abd313e46cf55e782061222af2cf772bc6056c2808e59096a3d92a12c4bb10af3ddc0ad8e588fef4d7c36346558caa154c2ab8f7709e613e46bf46558e4e154c2ab87331eee1b6494340538c9e1e142d183c905c221c408586790cee07c40bc8655057e0af42978507071e050442b885d0fce1fdc3bf94bb00a65092af1c7270aa6155c39985551eee1b64aef95e1aa2a36caaefc5530aae1554279951a919f0d3446755dd80ba4c62aebc5570ab2575aa94c5af1eca13347a0805d2a524c62aedc1b30a8d1d763ae880eab93572420a8f40abb3570c26055d780ba10b420555d588be0f8aae9c49309815746745827f1e19573e2ab85550ab21154229801d0b1e12aaae6c5550ab20294308845aab97198416555c98aae156420984230816017470355c781a2034c3ab55c5a8361c12ae1c5570aaa566aae0c429098556fe00e8017022e4c6476a85872aaa116c2808f54ab7b118c1f155bb8aa656e62aa8546a87b0354a1e55a38aae15542a98daf0ab236746bf930d2b4556de0d980c0ab6b3d54ad9d5911f1556c63a5862703fe56a41df55afa75e190aad6c74b077156a69e58800ab4710fc7aa54e784061d343758527072a539cac7d41b0e0d562e005857d07d1562635585530aae13e499c4e138aae1564714859f2b1e389470995a32b5a562435586bd0d76385c17f95a907c2202440987b10f5e383c113958b1bb2565470e80e31c22521c185835cab170bfc020958b1c2a0b5c70c558b83ba079408b813d097a06eaac4ce132b4656b4714958f0b3e562c441881107b65644ac484bd1c4d56b67148e0f0496095c70895991bb156ae02095a7820a01f2ad1ce131c4a38a4ac7859f0e4e1ccc71786d90d6a568c16795a726e256a601e8e0eab4f155c2aa86470c9a3884ad2c1190955568e24a8e1905e2383a709ce251c52563c2cf87270e66383401d83e11026203c3c288851c2638bc36c86b52b4612541798e18ab471ad4ace82cf0cf604b41d18e189c2716bc70c8e0f04f255bc70955a1871633e2acfc4f3193556762ab8555021204340858e211c2a19ac255559b87ae4c42accc10526b1565e17a8226ab2b202c3ad88130eda202495085b72abe01442f2947300f1564e70e80e31c2156462aa85590c0a114aac7c5570ab2104c21284171bb23874ac6c05d0815562e2cf85570ab253cc70e80e31c2216e42f38413084a102c02e8dd8ab1311742318e1ea81f1cfc3854c5b8a6e02bc0f9873d0736503c62d55878d1e050c3a3834b077e1ffc3c58845114e05b426a841f0d8d561637d818906f1560e2b683e08cab195437682beab0313e429886c326be15829f1c06727c555fe9af86c295972b2c56654fd8b3a53f241fc83f09e6127aabec055046555762e2955c846b092c11a557b85220902a9fc08d08c254faabcc27b1fb955de2e1840caaeb163c13a5573906e1e023eec83f0fb955c6a8b849aaadf181c30c556d85225132ab5c60508ad55a635a85e2aacf09ccab2c5870481558e3088458aac30614290555f8b6e107c02883f6aabb0c5c12154878b72521aaadc317059152d635394b48f6715fc2be8473081a005422b47a9a73a0f8a3afc7b30f5108be3a383bb2aa61b0a116c213045a08bc3af555983ea316aaabc1030181555608786570941554e40288ae8f470afc3ef87a2aaa31d1c36188af100a0efa047c747077d014e109808f00a60022aa7c00f003a1d62aa6c42f0bd94e262dc9388aa97005405f5509807e542205ec00f003a02f2aa4c3e1273a127aaa3c54f093d55162c0858f0c39550e007801725ad5506007801d020602f2a9fc501089554f62db85e4aa77089ca0683deaa73163c13b553780620f843b48078aa6b4a84a99c80907c154c63ae881aaa5f0ecca96c3ad054954ae2be95298b0e1862a93c143295a54964568168a9d353a45bf55238b1e1a2aa90c03d1725547e1d783b10766547c11e4b939726089aa8fc017059a162411f545fa8be179aa52d51f294a35faa8fc4cb09e64a1aa8ec58708ad50cea1987eaaa3713e46d7550f8b3a0b84a87551987f2127ca8bc83d103550e62d09439114154562768dc2959713cc27c8aca959b2b342768ad2aa27154406a81d4aa231a1c36c550f8c9e53f2a86c60525e9542e2d6843525a5542603f9507802a02f2a82cc51033d540e2db83f2aa0316cca7fc043086e))) (q (q (ReplayFast.packedGroup 6 0x38c74c4f8b8aae1564ac940c3802a030a7c3c7b10ecd3e0e12582571bc53dde04c82729c273d047094f658aae1564ac6476d8eda207a7b0c5530aae3d5627c959e9ea3155c2aa86bd1e8f13346d94e139c26386a730ce0d00563d047304e0d805638347a0c5530ab23ca222dc5550ab2026c22d4f3d81321d62794c10309193c36726959b1c713c062a985592bcd3bd620d84171e453b5695091f49da308049a140878206021a730ce13097e386a015c02b2b22398275ed45724a939867308e909d57193433b40838aae15642dc85b701053a2e00e813c9cc300ac73095cd04f63af2730d5910055395608b813c9c93043c15f4e29a8ae0f826ebc1050919367e21288b09acf06342a346b38b72013c128823281073d140718eae8057020c01584bb0d6600d46b346b39bae38a42588e7d0a0612ec6cf8e6d097a1acc749880f0c9a22147248677073e19d2724c6b51d0538a625e827f1bae140c25d8d9f09621acc78985030976367c405875b0aae1564724821f1c5253cc77f80e31d3616e4a6e8f069c9312c4781864d101e221433b8e298d6a3c1a6ebc4bb1ce2375613f8efc9b3f16842cf8e709acf00dc7384d5985e20b7c76046b38a06154c2ac95d507c21acc2098489820a122241ace6101c639d2359cf491e3637dc1e788c48933080c3a683bf25ce4da211ac75709321e92041c02b0aaa154c0ee81e5015206d42a3402b815207740f282350056395472481b708c2397c28187270aa61ccc72886d90d6a359c5a685291b2100ae11a802b010620d43598461096a1c9c39986d91ab2154c2ab92869acf15546c54d5988c215547af85011b151ace0158235010620d423084b50a06155c2aa8d591ace1ad43598f5f0a02367c0fe8d7d0aca07f4197886b0f164db26cfc5530aaa361a6b3c5530aaa3e047b685011b0e155c2aa84eb1af935666ac86b70d6a3bc26accf810d7a3be241ac5031eb6356441a86b51e99356639387330db120d62818f4d096a3d2441a8d59084e106c6fb95d71e6135662a985571ace13b46ac48358aa6155c2aa84291e6213346d994b71b6d1ac641a846e892f3a7c0718f16810700ac11a85030e4e155c39985590db2020c78d8f2f1e461ad43588e9f092e14046cf8f1f0826106c7148f170b12102224bc4971e45367e2dc82130d6a16741e685011e3e38a46cf86470af61d6c2f3824b1ce11ac67978f230d6a16741e685570aaa15640718f170b6e125c2808f1f07ae4c447148ec51b3e191c10b87a5112e19dc16f8e70892f154c2ab85552bc1020e39982350e4e1b6401585030b3e00dcade88130f5e1ac424b86b501063a0c12588a105be576476740838a06155c2ac8ea901c63aac35d8ea901061f5e6ff87d704ae3a0a3ebc051082e167c2a98559091203aca9b44979d16125a35dc5570ab23aa40718f388d63140c35885b90b6e3962358c5031f02108401b859f2b7a20249518f5b1baa202c3ad88130eda4a841e487330e4e1b6424b86bb0d62130471485890fae0fac6eb8eb11d565622041c04100b6020a755d5990875375e27991f48faf375c3d885030aae15242ac8e591e8e084c3d285ff0bf617f444a87d708124c64218804d1c1609442f28079265208ca745c59f0aea16e42db8e59006e155c2ac95bd101e221433a87011d36038c77f4e598aae156475880e31e8d125e23180370b3e0f242ab8555092e3d6c7c095bd10124a8c6ea84c107ae4c4476c82170f4a362c6cfc5530aae15642238da709da367a714c5570aaa56926eac5570aaa15dc323953f2b4a3db224bc0370b3e56f440788850982167c2ab855507ae4c4408c84ab0c8e163c2c08677092e0b7c30b8ed6892f185c748402b846a140c2ab85551ea23e1c046859d0056125c7928dd51ec20f5c9888ed11ee2193c21086b526e20b7c7434dd59ea208d404685031f0e00acae984978a063e1c2ce87270e6612d47b086d91ee21ad424b84270836380caeb8f3c892f37541e685530aae15542ac8e07099a3cf407195d71d56380c109804f04a2179c43e8757092e5452703c5570aaa15646d98d9f087e360a015cdd50002000c01b802b1e4a380c25a95d71ec23dc479e864d099a106ca8c4dd58aae15642dc85b71d56038c79e4235846a38fc13f8e32942b1404aaa453d8cc2045c17e82ca846b12dc25f80a90a0607740f28555046a39c47438e7d1cf2167c01b84632b7a1404404880f106e218caaa8e6505fa06ec73681990a7a0e7c58542358a0612fc25b823489430c5c3dc4235806a16842ab855904fe3bf47848f071e063c0428095bd10121ec495188372a7e55542b985771d82128424d87b9000a13341858eff01c608d474d45038a0657447144857801e4d2a281c5031eed1e062aa85592619195635f88a710ed140e76a8f290caa154c2aa85592b923bd47c184bd095e39647b2803b02b60434703950d031a4c347868f551f16140c07f848908623d0442b8781025a0bbc7454857a54220dc24f849d0aea10fc1f945039dea3e0c7c595a30ab215549868f551daa3ca432a84bd1cb200ec2578f651baa155c2a495c71afa361450a8d711012140c42b4f8b9dea3e0c32a84bd1cb2056c70384af2a523e2aa86cef52b763e0a77ac6550aaa1564ada95c7101220dcaed950d2b6612dc0228f65099a3bd47a095bf02795436aed84ed2b6a) (ReplayFast.packedGroup 6 0x562295ec691257a5002abfc3bb2aa61b1a804c6732afe159216ad01d05aa4022adac4f709f235aaad9c1fd09f21a440a087450aca21acad1c78b0fce229c885816905c21b0aacfc73b0ce61b0aac9c69102824cd2a83c74503fa13e42b247e18016541a17bc7ff0fc20bda40ec7b7103a47d2ac4c31d048544ee89d95891f7a10547df5589883a108c89a558789e64fa2a93c2032a4d55ee3f38144a2773f0489d8419228d53de3a194f6aa9307ec27c9526aa7f045c16453cba79622aaa94c41f084a48ea42dd36925ce216aa93c74d286a216aa8cc6b724f554562a2848caa27528c25547f789ea1fdc2b2550d85f206d23b4c0310ed110ce219805d2aed22c621c80848ed301e43b488b0a6bf4d7c2b254f78d2218ec36388a7111553ce22f9268902320446cf429d853a18e2a6ec45f20ed49ae04c80bea49f493c935845f212d3e1e0188425009e1acc7c38078a9a308140da54b797960e345d454ad80ba1032a43cc0b07322f1aa3cc64f02160afaa3bcbcb07462b92a35c701204937560858dd4a8af00541395449814209ca644c7411911510e2799526a85f07f4a24540b83f2502a9aec1f326b950a62779586a80f149ca59540183f250ba9dbc38d276d33061d98cc09e4b16fc7924e298a5238a2763c5a11d8d4fbe01b95d48ca7167c32953718756544a9b6c0d528854d3e0be9406a6970e8ca005315872e4f6a988c251290d4a1e1c794d0a4e707d498a4cb1841232c2463c6f9118d23161e488c490b71d3442d4d9f8b3e367a936c5a329ed498e3539476a47b16fc2e08736a3931714abd4f8b8a863e2a885c691062542e62b1947908e13e2e2518f509ee3498c939850124d93d460c2851c9e6b162c2c185ec881701942054f3183be07640db4f258c0216a42cc4f0180c207ba77bcef721720b5c8524ef785de0b648854ee78b7208ca75cd23d05be4722758c66505953abe2ac80dd03dd375e0fd816894b313ac6eb4a45948a13b452c4ea98c5e1662464c74d11913a9639e86409d47033c31384709d43083c3a9856a9d33026413a4c898a561baca3f941f117e07046444e97840e0f1274ac6870dbd38a60bc8e0e9c2f07dc0cf4e0f83ee0682701c1f52851375e3a294ac9bab193c15e4b9385ea0b847324653882e4dea2a4c1dd03ca15542e9854909663d043298e251ebe00ac09284b9036e3dc40ca8b931e9a56447bf4b938a0211845a346538ba6152432985b3097212fc706815b29fe380a329c45b1e8215242a9855703ba07942aa85231726133425f81b716aa194c6bf852d1b5d194e2ab85550ca52d562a985570aaa2d145aa852516ad2e4e7a08549096616cc2e98e21005653fc0ad8dfa8a93174c2a48e611efe37542e985491c1a12dc0158b930b3e116c77a8dd71c2a38847078657021e133401e95489baf3c0422d84a107d6174c74b4dd58ba61524706845b1dea39840158b9309421ee418b8f7f1bae167c0418e0f1c2e00f412a86bd1ba9375e2e985491cc2383425087b9062e3bdc22d85d3172615247068ef51cc212dc25087b9062e1e047bf87330e4e1b846eb8e7d1cf23d4428084bd1d0d375e35e859f010600f412a8dd59c5253723ebc2fb0591194e29985291af9194632f84aa8bc7389413f8f068a93375c5c9845b1dea167c01d83e110261ebc3c281250a92148c26185570aaa0f5c98885e31bfe3b3c74182dd1d8d178e2aa865f0aae12ac08483d72622056c6f38de105ba04b40cb8dea8a9315242578f7102b6380a2a4c45b07d6174c21d8b931dea167c01d83e110161d6c40488372542154c2ab85e302b637ec266810d0a9235522f1c7d708b515260fe80830a9213e40ad84ed0bc637ec6e883f3093e189c3a486510ca621d4a354b939e463a545c9815b1bdd2e4e7388dd51726386a74acf2308b63bd425083eb0ba600ac7068e1b096e3c7c26684bd1e4a3a5474bd32908753a562ab85551aa614043c08f1a9cb319843454e119c2239941778ec09c230b7416c8e6c894312847544e0789661b62250c4a11bc7154c2ac8486800300041f044a188b612842e983eb0876375e2a985591bad2e4e07f86bb8aa6156424644a18d763a8c22d87270e66174c21b8b93096a12fc75286d9094213347034b939bc6174c41ac15b1c191aeeae68e950f02384413e8e9a89433ac435a8ea888b7116c2ab85591069116e74c925504ae16842ab85550ba63ae4706845b1e6a0f5c98884b7096a3a5c72c86bb092e0b7c5c9445b8ba63ae40158f8b1d32495401785a10422020c1e784a11cb219347578ea108b61e943d38ee688b717e422d934b1e613abe2ab855901c6186c7574ee7a50e3b1a250c3cf1d72174c70684a1097e125a250ceb90ba6383474c9255005e16844628e6110261ebc7638eaf09423b9a9a1c103269d125e2ab8559092d3ae635d8e9902b6495274ccf651dfe3d949a185871cea09fc75c8f8a89430b5c1718e9709423a6275ccea110ca09e475c4f6588623d929a5c5ff10ca3ae2974c03f25d14d0eaee8ea127de4d0c73a52cf807e4b3a9a1cea126863e2c148827b1d714d0e750932980b65092943c2f11dcd3a5e2ab85591d2d3b1e12b82268107186c0414b93807a10845c94e979d8e038c74b4f358aae156475280e31e6949562ab85591be6038c6f14ee79dfe155c2ac80e31d353a662ab85591dce)) (q (ReplayFast.packedGroup 6 0x3ed613e8fb49f973e5c13d8fca9f2f3e5c1258fa4a1eb411c1289034a1e7457412890f2a1db13b45ef494d929a13b44aa4fd5a1ee09448b14fcd86120c5c1834fb3a1da3f347e28fb3049e3ee27e6cfcd04aa091c7ea4fcd9f9a3fc2876d0ed04b2093412990f4a1db45ec8768251223d45ee12b824922f55b4e2cf9162ada316842d3924cad9f18dc15256cd8b920a641204fcd84963f32b65c5b92d93092ca1c56c780624c027c3c2511f0d5ae612496b89f973f6c1258fcaad8b193433c5183a30640047dd824b1f9d460e8c1912f04a243ba8c1c24904ae460ab61c5a90be15b067f7911b049245e2b5fcbd909f22f52b5ec4f709f63012b5dc5e10bbe36528b5d16b04a2095c875516ba1fe09248b551b184f646c2abccfa72af23f1ab5cc04f10855ade85281592235210e0178843044d5ad613c9226ad670144027918aa81b00ec98047698b461da2671d003246244c490c80311b3e50347634b1b96362c941c58ce2ad63182c31c566983f659a2ad4c7492b5d4f6e3a595a927b52c6e1cb837f1635504e3a481fd282559a60fe9668ad5f41dc8d2827b2261554e3a39553077d5ab6aff85db2b5d58d62ed864293ef1cc42e39635295d26be4d789f69c2f05e42948e16ac7726f45198925143e275c52586910a5a58eab55c74b077d26be1a589aead5357f49d7d3af0c7d5a9ea1a92e4a10f106484356a58e92504ab51c4f909f63422973c2030e9a159497393d0ad431d2c31e569f82b642fab4ed3c527ad5a6e3a58640ad330f4c1e8843aad2f5a5c1c1839b163d5a5e681838116c95a5609184c6a94f1bac0bc852f0a0d4d7ea448546a0131d1480453378a62158a52cc74509d64d7c52c532f8c1211d4229523fa66e529c9978463247d554eaa986c4ad2704e40de52bf8e7613e495f56918a7e3a82b47c1d90ad55a361c3838916615a2e2a093e6acb71f4c3f4559f8742340a99ed33d2b3d29ae0fd81f114d516f6160965b06ed015602a85bcad1300fc03f56878e7e42e2b42c40700d15a0e20c9258987313b461c4c3789f213cc61b5681823213024fbc9f7066e270aa86c1832a1a0ddab3fc747077559f65958ce7071e34d2188c141062136ee6dd84f909e636d2b3dc45f21b559e633082c8aaff1d1cabf5677894e138ab3acd0b069635aab39d6730842109c7fb5673a42e108c8005671a44a48542128ffcacdf498c99c54af8b8e102299cd4af267159b60a1814119891b26b1986c8acd70df41c98395164559a60f88b2aaccf1d1c3a58d6aaccb14dc2978d86acc7182422b4097812e02540f754338d1e0fb4a1984d4acc3182c139565f814207bab2ed27b05d64562b2dc1df0651030e00580c29f4710947d15659801a09caa65d4cb251e5382b2bc5310a4e320ab12c6730e8a5892b2ac60b04e1594e4238802aa4b1a3c0a195250d8d568e0a086912b4526be19f89aeaca30cfc46f564f8b7e17c2b26c5890b1e18e2b1dc551269e1bc4b1d564b86821252b24c17726e11e1e3c394c88337067c0cd84612881591ea7287faa8930dd4a248376a7971d0c33993cb0d81591626f84b30875590e1fe84deac83011409e563f83060b041bb563d843208741935625ac4a1582b1dc85510f558e62df85eea8c34a1c1c7817728c158de30086189d5318cc754537da6fa059aa6ed22329ba4862456c8ad1bad52f645294bcac6b138c26f814d081958ce1eb83d309bd58c610e83d70cd61662b17c2f322b558b68a48419227958ae0ad90988d93187c27246c58d921c343625629894a137ab13c4a5258d157639f855c9c0702cc701455d8a621572b12c86b10d2229c44d86c3267b1c4c99e5623813a09cab10cd4309f63642b0fd34f2c3b51449b6561b83fa05042af479d8dd605e4383879d033d50160a19404ac1f229c44d960eaa930d2caa4560f8ce6583aac0c73f282151d639d853109f207f4a3a87132b014fce29881fd27e54e363a681fb0a624e34a4b470b8a6e068c3ce870aa6ff1d142b2455fa6fe157ab0cc2c125b5503e0a7832ca7e74fcca0756178e4a1cc436c561583fa07e454256138e8a3022b08c4ed17ed1db602894f50eda01e2b07c7050e261b0ab06c89b281d53de2ed94f6903b2074abe560b83ae1472adad5b51aca13ec6e45609840a3aba42dc5350736216ab03c1fd279958160ef832cac07050488553c983ee0e2c9e4538f8e9a4e3a91bc745246d580634784d4914b226c452523783fa48daaffc7490ac957f63a4855ca86707342385237a97613e4a1942d5a46e0b52afdc425083e44d2afcc5b7287157de01e83e2abeb4ac40a855f389ee13e468655f18d220cfc36353cd8e924f32af7c3e50d1216d2af6c11f03dd46e68dc906cabd7403480c845f1f4d16f62de83faabcf053c19546bf914e1afaaf2d095210a105c84455e3805e00d47d355e189ee1a52aeed027249a106492e557d8b7a55f2934d269212a117c92655db83ea57661cd88b2abaf21543fe55d582f2518ca3f55d3aba2407c80a841520195746ae8923b083a491aae8c4190846495a0d2c4232431068e0d181c1034905be25792c682d705bc0e1816a9b7737242768dbaab9b018c12155c9978e0cdc5d155c7a2c63f1c212913ea80b07eca0255bfa5660cb2aded13f2092117c8a855bb82562b9a3fbc7450fed1f2e3e58892ab13019c120540180c6) (q (ReplayFast.packedGroup 6 0x5ea612682510d8d1f2e39e94e085070a0c3e5863caf4f08fc11e858728ad5e9606a9362af470e7c9ec47ed8fda224abb6d3af270d597e3a8976ca81309bc04e965e917308ac06686291172502407957a186a25652bcfc3552f3b1a74370579b89ee1592bccc749288e1a52bcbd797092a0d345c35797868a0d1c5f3579593ce2794013564b8696592a0b5c16b277f07ec9df573d821e5cf2afad5f503dd1dbe824827920c102d63b780b4af270e641bf8cf48c2b16a4bc78614af230d2469b4c89887e3222bc7c5870afe17babc6c58b0b0617babc5c58d0b0a17babc4c5930b0a1852bc3c5910b061852b88c21b2e215e1693195892b2957b61d881472bda1a7419448ad8e8e050c456971caf0750c40da51a9a35244fc13d9084af0311cc2194e87875e0ec417c82c49c4f389c743577f8aae156421597729e1316a4ab74e279e1209fc7a08e26aefb16a430b57218e825c849fb560f8e820d0c45987ff2c1e1ff2978c5b125e15dee0c282090a8206e2bbcc69b09bd5dde341867d0b315dd61d986350e6d5dce2e1840891832304382480d901a14eaa31d4630e0d5dc627d85db1ee95dbe2d78614aedb0d5474b576b86a24caabb4c54f168950760c486fb06ed230646088052519114625195e7293a138439586a303be187c2cc84510a414af619f92bc877750741dd576783c214829ffc18927fd1bce37986f70b315d962518d86aa2f545c1fa57518b465d4234fc5c10d3e1662bb1c2912b115d86ba38195104a218c29d45ff894635ca049c5510a9a024c2ff844caebf15442a6854f0a9636bc1fe8da0aebb1d3cb8d575b9ece12c472d575981365d5e02280beaeab0bd476357478aa21534ba3575385160a9aba8c3e1273a5d3e326854d0a9e126aba6c83d2e855d2ea8b9742ae93213440d55038aa2153ca815747811a1122ba2c1950a755d0e2a6854f021a1272ba0c4492546217ab9fc05107e95cf632b82bc993f57fc64f84d4adef0354b7b538f84064e3ab9dc3b10d3a1cda95ec4fb2579233e0fc8071119d58b627d95f0aac70294ab145cf80ce173aafdc011003e02fa7decfbd2bf658b2b9cc07314ed5cde0388a928b9f173c2064fbd9f8a3ef420b8fbeae6b1a8c27257338cca0b1a7f2cfe51fc610547f0573180e22b9a872d0e521b6117486e46638cce198c39b44e78d3e1cdc33384e6ae5f16c41f4528f8b8a090a556c73b0dda32b494787068cbb2ab40388bcc8cb7197432d8736ae5b07cc1d180ad03415cae97a86f90c220de2b94c39925194e9e098813701bd04be097813501bd3bc606a93a69c2f0e6c70b4eed9de23bb40f756a78e9a5a9ab93c74b2d4f080cb5357258d321a5c2cc5723877e07343ff878b29095c8638a8704ae3f1d441ab8e9682eb07fc0ba571d8d1e13cc363571b8d361b620bac17501e558060a184f32c015c669de92f8a90b07e4a4253b9a7725aaa34ac7490d295c0e2189702ae2f0d2c97256838d361392a57c409295e50ce2e58736a4934924b41902089df13bca1957158e9e15aab89c5db17215c4610c82a0ae1f4cfc150465189921944261570d83fe4a323e6c6290c821f3414756358e8658d2b85c2632df15bde31694412dee0a3aa19c6270e86176c321888b11222114a1948a5914a1c12a19c83328655c26b848c5f073231f2b84c391073e343ab83c62723415c1631393f6ae070174040570183e60e8c05695d4adff0e543a0958f292d5bf63068452adf7180c30b56ad8e865ab2adfc14f24c64b1cac495beadf350f4a2096f790661f52b7ac5490a054fde3a593f707715bce2d485870c064c5c2f75279887e189c39e852b0dd618ec44887f910661424237c1cb08dd496693c841f24b1472e086810b23955bc61c18ae2addf2b945e5838f17515bb63a4873f1a715bae603852f15e15b4e2ef863e853b182c14e56298b4e5b4a535c1f914d5580e19f9602abcf1a7cb1454038c5a500a936c03124d93b1e0178ec6ab2b1a9caf355898b9e56221e7c41f2b2908d61e782348d63154435847a3842e1e8a41fc10d107d4d8e1d59362a8a70ecca29537d8e8a1582522c1fd26f928fe52284f909e628fa2dfc5bf0b5a17c2b74c60908a546c68b191b121295afe60284f317e518e62df8638aa770ff4931486183be1472406c861101943ae2d3803d2a75417e81a827d21d5414e13f82792046092c82f503da0a640f41259082a56b5af4b5f519383ea412a879c749256a57f27e1cfc321e6095c1249192adcf07f49d845c98b9208faa14d4292d55349e2768d26adcb13b468953b18e924ec4320561189f25842825d04b2d5556be3a495af0ac50a762e4829cadc72eec4648bd4adc3168420f805110855b7e5de833717395b767f9917d23e63e1c90656dbadba4484b6d8fc6adbb5b74b6d82471fad5b767f9824922f95b6e129824d21ed5b66890906d04f6467ab6bd01d1fa2092c7e056d5977a23245f15697a35a424413d91589fab3f548cb91630492409a7eacfd51f8e092c7eb4fd584ae3f522afc1fd0abd59f6b4b967ca31f463c1249156ace359ccb38569b872e2bcaa14d3c52d414f5e5dd839715cd468682593d6a2f701dc0b64fa19f42105c7d2507383f650a2825d3c52d35408e13f827920953f4e839912b04f646827ccc2791f313f0e7e98fc30496408a8aed047049241527e5cfcb1f2a) (ReplayFast.packedGroup 6 0x1de444886272896266c32185d313425c7c9958a5a93430f441e9843b122d24e60fc97d5121e26dc4e3971f13861cec49c80711382266e06786270bba4e8a4c9c6272761259ebea9514926b0c7c12148fd84024ec247cc6550b2a160c47c88fd0d561a2c49a83470d564d344b3893906ba01c410f8fb892cf0d1c0fc852307a60f5ca5a896700e2241c4a7839f09e658942a2895892cf19cc1cf9004926b0d1c0fc97d507a60f5c51d89c7019e52d45248967028613cc03889a691fb23e432a934d11fa271c4b38a65043e01c41a283551f7123f647c8655269a23f40389353126a241a47ec8fd120e258c49ad65f127123f610f839f1f7523e632a97d507a60f5c485899b132652d44cf893511f2597c24a48f980e2050c06781f909e60d344d348e3a032123c2c185910c2e1954056818d0042004c05d81f30a465f541ea83d711c628d453180cf01e21dcc3ca972d1d7605e44ed93ff1499238e32a80ad03e6148cbea88f911c623f451d89e1019e05dc1c5939e91fb02b40f9873d27e25fa44e748f992965fa44b348e387ae0f549ff8655015a07ccbea88f911c60e8c51d8a51019e03c43b8882d27ca10fc51548e38caa02b4bea96af11c640ec148932b20a20d5c124934d2f1a3e5a47cc0ad03e65fac4d589a10e7a0e8c73f48e3815a148c4719305149a298cbfc8e2891c7295452e8a4b0e7a5c0246ed0f504ae457232ad7d511e2195447c88fd11c6235447e890307462372471c6270b0600842c883d100260f542a088ed0c3a02fc48188f72b7a4c9c21f827f2115237629f88ed27ea23da32ac8fd0caa23540fb85230e92158c43487951ee6238c46e83a3120523761eb83d527fe23dc0bc852311ba383a7b9c5232792237605988ec91af075c1e24655afaa23c42a8852307aa0f5c32a88df0752235c47f87450d2223f4313950710ce21d4372956111ee1bac48148d791ae5c7c46e89030b06164430b839f1ee3087c89846558caa597c47f465587a60f5ca5a88f32faa23c427588fd0c4e43ca247d01928ce5f5447888fd091e195475088f90e92189c0fe934d2d32174c321889110de159427697d111e51956bc688ff11fa19542ee88d68cab23fc47e8743091e5f5447886270aa20f441e983d71d4223e426096990cda01ac32a88f3296a52ac46f465587aa0f5c275868f1ee23dcc32a97f711ed123ebea8ea1091d519e80c97fd28cd5ffebff8a5b0e92297abffc7430e8a2952bfed7fd2faa0f0c9dd848c87670ecc14b940103dd5f862ca858307a20f5c26197e109815ff60098021040e3a5c3a880bf004216449a0969304ea160c2c883d107aa185c91f97972db125167ea894b12c624e44a286271e09519e01080130176519abfad7f514b95fee01283d100260f5c26184c10d0e04f2bfcc1f30f321e543bb88692902305c51957f78dca1462bfac52914a15fce1ab932a9f333e747cc8f94afe31d0c467c5dd119d5fbe34d949cafdb189cb525467af0e5f541e883d5247e284c48d80cf1446189ca338a2aafd7087c1ce903aafd3033c3139466afcf292c4eb838f0f395f96bf2852f0a6a292abf2c9250a4e2482a28d3e528a222a2bf1c3d107a6496c20c924aafc304e434557df8a8251bab56c4f52d595f4634d9632a0335f544f588e7269a5f444fa89fb0e7a0f441ea978713ce403480c94bf08be5f76448877901dd5f6e4e597d9871e5382bebd2792f295f5631b83d307aa039c23e57d383be07640dc57d191ce01c449f57cf83b60a82be6d22d22be09e48d7546f830a51ba8fdc0e723f55b361aa869d07620ca419381eb02965b3439b57cb840e06e242dc85b17c558661a99618a227435c89882f52469426e84d82f11ef5426e88990ab05b6426a889c2d905e6444abe4cb8f09ee2e12be3c4fb09f231daab5c4732ad544de2a3923e90b72ba442d8be8a0fb14d40fb93eca08341f48208037226d41f601a803d20f92e661a083331731583629a95d9073658343fe57c58c02180c39b54b189f2050419f94b0af870d1c5c157c185d60b8c91457bf85fe0d82a91c57f2a45349e6938d30af7b048c96357bb82925c62b3bc69b2ced5b4639887250dc158a6b689629227d5ee68ab86b722b55466a8c9276af3f1d44bcf57b798120d1c5c856bf95e213e457a5611ac225afabdacbe309f22f9abd9c69b0d4e0d72bd8c27304de183c1bb57af8b961a6c208510f8d3a0cb2853d0a705b2443ab13c3d30802589c2cc4ad189f22b4206bc0dd01ae115abd6d11f0d6a448aa90c5a72a415c6634d84e2ad1b07dc2948562acd714cc9d855d590a6072c2835571aeee5c6aa8ec5df0e9213dcb8c537f84024dfaa07d3230c793af6353940e9b3f109475e8d9ea9eb55c4a7a55178492441a205c47308151846306851108b111de052861104e5027e04f847708a953de28896fc8ec71d8c3d047b38f6611cc1f4800b001a5474206549188e610328e3c051083a1334a8b849ca17b0b7c17882f521653dee7bd82dd05de471a7bdd0d905ae42f2782c33f09f653da75dc177071e068273fc52f2ba92bfe57f966b2d1a2c62711ce7f1ef60eccbd68e2329223aec13c8f04af5b09fc78254458aae5112ab2c665059955660599558838b08140dc40f58522559443240ef81de071407a57ab8e861ffc40088a7111a530aa71c0cf29c54eae06793ab1d45))))) (q (q (q (ReplayFast.packedGroup 6 0x453a0c8c19309d20f4c0c884cd07e212f413f90a087e313341e883d307e209fc89a43f1811a0f4c01b845f07ba202440792a3110a112c2b7857707e209fc8a643f1a6020e8433a419187a60f5c4c384bd032209fc8a241918326064427481f709a20e8c1e883d707e209fc89c43f1811a153c1e383d7006e117c1ee8809101e4a8c442844b089215bc2bb857907e211b433a87571ed61d8a4c3c19307ae09fc85145fd89d207dc2918509011a21dc01b845f07ba2024951844b0bfa4fb4515487787a20f4c1eb887692db0f441e983d507ae292c9ff89d7143e29741c785090f42117c43bd213099a48423f9c39728291e861e983d720de133483844cf8a9a07543d0887910aa133a3e9c4ff1acd14261e983d507ae4874266922083830f4c1eb94b52c661384be8872303b2259c3e997d107a60f5c27081e707aa58cc398847d146e077c3958521149e1a3409f88df06261f8c3fd87eb10661fe42918a65144e4db4375843f131a142407981c10e820efa3f4c1fd299e29923e9c4f90fa658cc34683d307ae52d4be8872309c207644b3813f11be0c4c3f187fb0fd6079c1ea873108fa077c3958521149628cc3f4892503e205e44c89371130d1fa62ca802507aa06d49418a1f097a0b244d1843f23a246f417891088fa758cc34683d307ae52d4be8872309c207644b3813f11be0c4c3f383a903ce0f54398847d03be1cac29087d30a8a248448e892f0a9a1bac39d88770c4e24a23f2c54512351f4eb19872307a60f5c27081d90d1a52d4be88967027e237c18987e30ff61fac0ef83d50e5614840f387310fa60f4c1ea847d143a284c0f8817913224dc44bd47d3ac661c8c1e983d709c2076434694b52fa2259c09f88df06261f8c3fd87e90fa61f943f987eb10661fe43f383a903ce1cc40ef872b0a460f4c1ea847d07ae14840f8899112da26c439d9287136a28bc9e389d2936b15349b686eb10ee18a451a49b194764db45284991811e03ca4b6c99112fa260c487c43f25dd237e1e983d72c661c8cbe894b5138613ec27c89b1137a121496c89c111be243c4da89c718b650ac079896c92cf0cbc4b349f58d3a1b724f6c3d507ae4d9c4f689d127fe28f24f9c741077127b60fa8179033d27ae37587410e0d278e4978a490256278a4f3ca3d14921bacb7f49e387a60f5c85b84cd216927864f0827f04f241724f0d04504fa43f24edc52307a20f5c48d8a1d1456131c0fa817924e60494a8249cf83ca1cda3d4c03d0b4e11743d48a149397041415649af8d3a0c9a4d3d2a310124fba4d0c18306e5266e082934c92e70024414844c92cf0f144d7496394ba14ac525495d85e20bbc8714959a36a0b7c904494b81e609ca4a4c25704a243c24a2c5a32a6d24fe314862712f65f5450949398e561c8436e4915855a0a9c1da80f292171d64bc3969700421644139829107a20f548c8901f22b2527c12489488eb30084009875887670ecc4fd44cf899e141a483d36d105f10fc417882b08cd0ece1d989f491cf0804471d48f0ac5233e1c692908767233c4f983b30a4603cc4b9848f8c525b9a1d9c8cf13e60ecc48a946f13da149c47197870206123a471c0f312e618a447e88e6919f0ecc48a854513ce5e1c24780a907662454bef89ed0a5603cc4b983d524ce10fc4f5848308fe27d447389e30e7a4c84bf197dc87675e1c1d988e3119e27d2471c9f303ee1cfc4f3853701e625cc1ea83d713d6158c4338869105a226c9b689ed27fe5f6a467c3b313e607dc39f89e70a6e0634079897307a20f4c1ea83d70c5250ac98e88e72b5e21a4240889b13c65f644e593ff0a8e496c20b924a8767279c079897307aa0f5c1d9838f13964ffc46789eb13ea50ac24188e6919f27b44f3853701e625cc21f961d25dd0ece4f389f501e625cca1588e70766120c4f543b381e625cca1588e70c521cf429b83d107aa0f5c9fa89ed27fe272c3e588bf117a20cc44694030c7612144f184170836491a079d7d501e60ecc15189eb122a27ec4fa86270e7a233c47189cb13ce14dc99287ca91c703cc1d982a313f627d41eb83d527fe27b448a88cf0036004c01280212faa27ac9fa9794919f03cc1d982a313f60e8c48a4583afca5fd449743b381e60a8c4fd89f52faa27ac2c185910c2e08141ea83d7127e238c9ff818313da279c467858b07aa10fc93c8f5922a2095414883b302065b62471c9fb13ea1cf431389cb071a279c7529327111227b444d946f0a465382467c5830b2227ec30b8105119e27b42a1946e919f24fc4fa8025003600840098fd50ba65f5a247c3d107aa48fc4f340f3a032123c47188cf12ce03ca32ad0bd1ef503ce07980210026242c05d8907043e160c2c883d107aa246c30c95bc81e7195429197d503f224e448e892f12521cf49a6890700e203cc4cd8357125524e618597d50036160c2c883d10b160f4cb8f8617269a090cbc689390876251249cd78d00360c2c2c582430b06164430b8fd512b923e63a1899a919f238c80c848f0caa148c47c83d307ae24e4a5a8351269a233c494895d14865c7c74b80710286297c995873909e60d34a088a54919f5f544d38959123a28b44a5971f119e28da4acc9a703f2189c0798907129e5c7c4b1932b09e65a944ac40f3819e07e403880f3134226de3bb886d0ac5269e39c873d1d2e24ba4d0c0cf01e6) (ReplayFast.packedGroup 6 0x49433683d50e5614640ef873b2fc2160c49281f106ee5f9a0c8c01b042e0644520834327a65f821a1c01b042e06445208ea1076600941e8801307aa0f5c48f84c109865fec09e8a4705fe0bf41a58a490736476c8ee91b323c644543d491de8323006c1a197fb0686064400d8ea1076613cc2788a0d14ca24ac2428a5f11fe316c513434380365f8400d83d107ae4f4c26083c709e20ecc1a18a04878f006ca3783d107ae1304a6985090cda292c4d18a5d0dd65bfc4b18a1e842f13b427b821700360f5c1e884c10cda13e452397fb0d0e51bc524899f147a149c4f383b30687081c3a883d107a6134210bc4ed140106462798a5a80371d6400d40f3890e1244068c0dd08f900863a081748037008400d978701a1034e1f6940280430084274801a81a30f4c1eb80d107e2117c84684cd21110086010801a81a30f441e983d72482133491d4021804214fcbc380d109e2280c5078a0b03220fc421f89ff2faa120c4bb942b11d1034627889fc8043148c242847f0286151429f9787004228ac48d8a2311da07c450e8a130e7a1bac0bc893f019e133c1d283ab01e625ea010c021123a28d42368a3a8043008406888f680430084068c43f07e100864908a510a0a293200dc0212fa2006c06987e501a1034e1e9963307aa0f5c27081df0e5614840c680d30a8d070631395ae81a7237c0f883d32c661cc41ea83d709c2079c23e81df0e5614841d497d1144e28745098a2b09f615340bc873b0dd627f42428a2311da24fc067959281a3287c27c8a2680370f4c01096330e620f541eb84e103ce11f40ef872b0a42237c1d4813f2fa252d400d8523078e0f4406997ff068607c40e08a5b149e28dcb46843f10ce410442980d0838306341ea83d70a420abc27c8a3314aa189c1bb963a81a7008406996330e460f4c1eb84e10e620f540f3847d03be1cac29088df07521a34be881c109f6064424292d912422474494892f11aa153421f873d0c4e1bac067887910664f92069c021003658cc1e983d709c2077c1ea872b0a4204fc46f97d1296a148c10b80d314a21124526848511ee1416a158c5b01e6260a10bc3d32c661cc41ea83d709c2079c23e8a351476085c242846d91e250ac62d80f312f9034e0f883a9078e0f441ea843f01a6410424280d110b221744188805288211b427d833f132225da236ca65131a297c9fa839b01e511261e983d709c2077c1ea96330e561484be88a4f09f6280a069c3d107aa10fc82080d2842f0f4cb19873107aa0f5c27081e708fa5f444ff84fb146d034e0bc854d078e034442c885d106220143bf9441019e236c47f9651132103460bc82171152141438a810f29de1ac442080d101a600221a1c3d307ae13840ef96330e56237c157834309f2249422489a305620ddc4eb444983b2077c941434387a658cc39883d507ae13840f3847d03be1cac29097d10a46296c5278a370fd2219c429934f06ee27720e0c545125506462a28916804329240e080f312fe00845238191123e286427d84f914022904242846c8383064448f8021148e29241cd801b0a46070451e853f282a29020e0c39b03ea1d1c15781c12bb60cbc35c83430f3a267c092830083830e6c3fe889b28fd00860c8891f0036148c01083b314920abc1cd81c1133e04aca4b8c5113d907061cd83d107ae1a1c2638303024a0cbc4f68c512bb500860c8891f004a004c1da875101e625fc52481c10042075c1e2835706aa267c09e894f26d626e41d0812b045642b20e0c73d148500860c8891f076a2924079897f00360abc29180210b2209cc1d18373299627420c8c01b055e148c01085910a8a292452081910a12267c0e080f30766597c4dc82b113a2060c139837283830e54a0a41918af2290200dc1c10322112448f85451482006c2bcc4f9148d006e50c854514822924284899f271a1654012801b07a2162c1ea80f3076625fcb2f89b9059209144a7822b22e245cc22f904c89a30f1436a899b087511260c884d1089213a62768a1e88930644268844909d213cc2768a5b14ba14241cf89a28adf01c445c450982721a1c67544e989da24921f8c3d307aa0f5c1f844d187a60f541eb85450a7e246c49084f1122e11fcbc3891d087e0fc693084cd24a106460c884f307e1112628487a108be21da1f8c19103820fc45208745148207dc0c6852307aa0f5c524854727fe2744a30838f250e1bb4224444b85de56f21f8ca490d560f441e983d514320fc44798a432f0e12145008f350bb64934a7995e487e3290ca158c5b01e625fa0c8c1c103220fc4523853f1432292451e844b09a228b49fa8a4289a35f54241897f08db23cca158a4288970e841cd899f2fe60eca1f8c44b032206340e083f107664cac1d18595004a004c532835706aa26ac09e82c913c50fc61cd8a2b09e2283c1f88485015e240a225c1910a121e8443b845f144e11b425e8687133204ac1e983d7089511b629f818d004a0f4400983d7098e11b41d9932b06ae04f2236c18d13b5112e86584cd219d06460e0852307aa0f5c3e98191148228f40fb93ff13a2292437692870e7e0e3ca3084498fe2049445a8ceb0cda1c1a0c8c7d312da06443d083f1804216441eb83f1099a410c1cb827901e609cc82d43f1804216441e9903f04f20e5c4a59058832317f40c8827f07a60f541eb9143099a)) (q (ReplayFast.packedGroup 6 0x99e13385930b0a57ec30c821b056e0acc47d42b784ca086c15b8325016241848248279067228e4a7189f8867302c4132873d067251cc4f44339a83207fc06391a10c425c42192c8ef11ca240415cc627073207ec8d042b784ca1d4c15b88ef1202189c752889111121fe444d82b925b2234a15cc73d0a6e243c1d194e111ea165447042b784360ace0589061209209e483b42678b26099400f84570206164c2c286190b1a086c0088485020a0fa42f8949f04ce25048d484232af1099e10c8fd482fb16142c982190b1a05f430c8947090a04142f88fd482fb23ac00c817d14422464514801904ca5fa4508417d84ca15140be8a2084cb039c31b971082fb23ac00f859308ae28442a88627019e09940be97110e4a4eea0bec21d04323af450b821b03c2079c196868d0e561a74b45837b144a286c4e68743028607e41d386f102fa4cd2132ca110c4e154410488eb043a086410d89b304ca0a840f0856b27a63a8439c8721145228944f2837b0d2207fc19c83bf2c8e2732132c72525b108b621f9450833f092c83a4019af120062094c6270406468200cc01904365abcafd80190436040cb574019803225c41cc898e811748bc89682df23810096299941480471d4c96c401992620c944b58023011625bc468833b056600640118357033e25a200cc023004a008c00c821904360044116916904923f64094807c845b088411188d1011625bc011832512d6099c13285d9049617ec15c82b7045917ee10e85850b1a17bc8e145d98046006410c80110252236403e80711f9d0ace10e8219043644548d99199056645da192c32506a225a4498821f064a0d540118024864b087410c8327064a1c8c222c1d907890c1639e87048567099c13282b9056e088c110822c8047022c4b7830505660d444b5835713161a44498832f0046022c4b7821904360a9c4c4978b0e86177436088a30fc6580c1b2916b21fe3f6c07e90528567022c4b7821d056625a42228300860b0e144b44023804619b4045896f043a0c144b48307088b0e2c09c8908866307e40388164860b008c159c08b070a25ba011c02312d2263c339898b033e008c4b4898f0ce6262c045896f043a08644d7896b056224c410e8331043e440a0cfc931043e022c4b7821d06aa25ac15891048047008c484866d043a04e418341299262262c10c821b13125e2c01285dd2306468c13d80fd20e902460b287890f1a1e543bb9288804b24c44c589892f1617748974023931e022c4b7809103e2008c0928129004a1e6c45f87cb131104a629185351d422612011c18d0cda022c4b7812906ae008a094c21d043226bc182896b12d20ccc158812b21610246336898b0ce625a4048853712f10246498898b069a07c439d808b12de0874181830706a204943c8896b004a26140a087970f161c240b284fb00e225d424288d88117234410e8219043616544d08981121215340bc82b3131e0dcc1ba852f0dd6075c0ef872b0e420cb41e2896b065e0d5c1d4898b12621cec34881f10282022c336866f0ce20c1c0928129033e1e5c3c9878b0fce214c3be887502ca580ca5d92ef273602442fd806f021e08b2094c21d0436268448483a3131d022e10e821b13422424159837303ae0dd439083c50432077c395832d12d6263c1ab898b12620cbc2ca898111a20e8c0a081f10d221cec1d486eb0a5e05e42a687070f3a518c45d88bf116a04a409387e7114e1fe40ea88752c0652ec36092ef2736022c2fd86570bb208b2159c21d0436268448489690256087410d89a106e6075c0f081e506ea11144c780230432077c395832d12d624244b483a10b2a260429782b2888b0eb400892b88887461c899824920090ace4b488d1043a007c10c90d321b242cc84f90ad0c2212e415a82b312f243348648443088a24c401e85a70459008e4848969074208740118011027a04ac85e909e8b2b06242ca47918a6a07dc092821b0f2221cc3d089712bb2200c3cd80251c2e25bcac289808f4307dc1ab92bf13151e460fb88050f22576c4b8835106ae25ac4c5814109f205a23bfc63105411d8e27c9624899f07c494385350fea5184437815d099d1d66395872311ae0dda384c69102821e2c3f388a702d2580c3618125298d1ba61bb83730c1e3dda373c29105491ac62dc85a10496179a33ac6990ba10206021808087731d04ac783b88bfb0e545a74595843a086c37d837a8b2314d4384458b8b163fdc20f92168b17106420b90008b0707ec9dc8dd68af7168c1f04013802624522bcc74929b514263a8850584160f12274c7511d2d134634e832a899f1cfc2b0446f84e60de2236c6e90dce15ea224d1eb20d10fc60bc852d072e55621f6d2232432117491643d78e86176c95e43d583f65aaa1e9d02320bd0f4639f839926d24e54a3f4013820a004a1e3c59d2a6221fa1d9c345069a1252009c01312150d0e101873f286a0ef210bc8330ff210fc23793e0832354849234025871e4d9200dc1832f95004e01283d100260f4c1ea83d700360644a5a963309c25f44391872b03b215ac28c84c109860d0c09e82ff0b06085c4b391e3078a0e641d94217842e0644be884f914c90d0e00d81912fa25f8210bc3d307ae064427081d9003658cc391856b14ba006c1eb83d103220f4c27081d92c661c8c2b597d114b61304a5a84c30f72) (q (ReplayFast.packedGroup 6 0x38923acc7590cff15542ac95910cfe114a4b3c96712d33c6c2318f411c3d259e2a98559090e10dc6fb8f4d1e82387c0ad802a8eb3154c2ac8f290eb1258e603867318092546005954a929f19343278f1f2b863b123acce2d08c23d6233fc57f0b0e15542ac95cf261a115433f800d002a0fa498c87590cfe148c71684350056049426247598cfe148c0ee81e5097e06dc7bf8e5d1ed238b47a284cd032a2d5233fcf2d08c638b22dec5311191164639887250c6618bc33f86dc87a70f4c8b4905104f643ba222c73d07461642194c3510eb216f419487210889252e01f94228d0b14c49c7467f8d0a19fc2cc4947ab12498a4a0c4ed2bd124fe2d586d51cb124f60c486fb2b0a0ddc23b81bf27fd24eeb2b8c850a56328a49bc0ad284d24c63148902925f14c4a0a43b7a7f20eda496c69b0db924aeb8d87211f1524a62799404924f07cc056939e921b14bc48647958f2a5cb2492c0651e0124862f585e90b31247e2979700923b1d249ee491b815e4bf248bc5312639245643988052e2d244e89982e12209244611a9532921f0394013490d82f24e6caeb95da921708049c9458d8b1a17142e18069004d085e2958627042d24260fb966a920b14fc2b581d92911240e29893b0920307e403993ad2c69171e2e3943291ff4aacabe4013802655c247dc0132eed1bce00986f288a3004c228469f80261a7a47bc0132f0523d600993a691e7004c9c848f1802650c2477c0132e4904be009812e91db004c75448eb80263c92474c01329a9239600992de91c3004c92248cd8026233246fc0132615236e00992948c3f004c30f40278026009a2ccc0130b31236629586270e7a1bac10b88bf0e05235e1c492dc91ab150475048d3843e199e7aa84948a1b199c28684aa91a3004c961860f2eed1e8e085864f0f4522ee01b83dc9173413c125906a9157078c4e748a9843a086488745fb874617ea3e5c38d0f951fa61cc89f28f6714ac48747a98ea25b323d0c1fd2f351e760fe951c8f271d34b76479188521eca06fc1171d0d0066009828b0032037a029c54d00a51db61d495928e1714bc3ce4709866a568a30cc73f27e517ee059870a8b2b107c3b645938c4e581a1d5c2572dc10dee1a395b2861f10fcb7c426789f2541c0cfc33f0e1221aa00fc01f04365e24b5781032bf5007e0cf801f043a086c1cc83a306f62684489419f803e087410d89f9033e0dfc1cb85fb13bd067e0cf89010032164c10d8965061e08ac4e288b913be098c87d826704963f648d180fd2efa5aba187c965033e24042c98219043643bc8b4827b20a2461407e977d2305067e00c801f05160aaa0bec19f2075007e00f85850b261fa430b80190432086c1878595117605f411583aa8b2b0c3c00f85850b26185c00c8219043625944ef822b04c645b2187c01f115616142c986170032086418789650456461400c801f0fd216142c9861711560c3c4b2822b043a086c4d0892d04320e741e989a901fa1e44bc58fd4861f087410d83750dca26842ca830b003218a410c873d061e18641d5d0f704f245b2187c0190756087410c8f0f230a4714115830f12a2241443a852f116a51fa00fc019115618a42c285930c2e087410c821b003e16544d088b91376243449b89c50a5e0e8c39e91852262092c454401f8b0a164c3f48617003e1e4c45d4301843a08643d4401f8b0a164c3f486170032086410d88d112ca277c13183012d5e45a487d8267003d0c0646889df043a1e841c58351060204e449648d18b0a164c3f48617043a22ec3d083a3071a0d441808139122122ee00c821904365abc8c29131234a03f41319003049224ea455c5850b261fa430b80190436256c53088ab045626fc45c89d904c60e3487d82672d5e007e12380fd003d22e610e821904360dd41b9872b2c0922ae10e8219043622ac4ec89a1124e0e8c8c248ab8032086410d8263071a45a22afc4f90abd22a6a07947e90ef081c55047e9aea600623d4c355135d1e4e4e2838d1359186600c817d074608ac48645fb934224b2133c219043645a412490fa82fb087410d83a3071a24ec4d08904803f16142c687a91fd60d542f7401982fa007c13389f100320994151848c84cf05f400f8a5303f605f400c8265003e28c431391a1003e05f400c826713aa17ec1bf89f08bf700641518792803f00643c982a3003e099c1bd837f0732277a00fc7e90f26006410c821b0546040c0828265043a161400f85930b1a21dc454841308ae279430c85fb1faa5b6c2f7843525fe1aac8d495bd249e00c4124821f2602193c8ba48a98b0a08642c685f1230521de00c879301b65c4408181050b0a21dcb1b85fa90ef00643c993d110022234a0a874d0fd2036cb88862110ee190c510853114c121de2c2821904a2095cb1b90f68fd300643c980db2e221884151895b127a099c101893b06fe46823f2c24d21e11f4e2ee86428f5308648c14791843a0d5c3c847a18f4226541c689a88f430e7c1c289de8f2f087410c8ebd135e28fa3c9c01904ca05f424647918d0e0c0a3c6c0cf02e91e268be920d0496448239cd6a1278a56b2338c5db27b517ee10d95788bb307fcb5543a7992a22aa1bdc9f9071a2722133c21d04360dcc1ba81e10e5a5c420bec01904ce05f219cc8dd1f2e3e52192c62723250ade827903904923e6a159c1ff2e0d) (ReplayFast.packedGroup 6 0xafa0f2c1eb1bc607741fc85bb106a08c42208e271372079417f84bb1e263a4c797952104ae262c28141e587f220d4397855703ca26f40ad8e5f05f636fc71f8377071a33ea4dec3f9106a1cbc2a981e502b613b472f82fb1b9a38fc1bb838d1a0126e66f181dd0b7613cc1fc88350e5e154c2ab81e509f2056c4dc82f905fe04e478983772b422d5a4dcc72f0aa6155c0f28e5f05f636e471f8377071a33e241ac2310aa6155c33345bb8aae154c2dd823103ba378c1fc86668b7707746f185bb0272154c22095b91c4d16ee41a855307f2155c33684c70b7626e4b0848358cda110471384b12b860c1a2ddc15b1c65125e2c085ee87f30fe42dd84970c9e193441a815b0aae155478648358882389c25882f91d9516ee1fc85bb0daa272474945bb8e4e1ccca88449787f20d5c35587270e6619b436c843503d608c4b638e71005e169433b889f0f5e089c1248e9f055a1b9c75b810304f6386a1fcc6ab03d608c42208e270aae20d42e986d5137a00bc21a89c90b4a27344a78677112e227444f92a1109e1ebc1138249092e01440ad8e4309623c7c266815f07f213f464e931d0b7656a24e6c6ab0daa272401782312602193c32689858c3626124e4c98b1e2526f60f582311d26260c4e48e332d8e26f473849c9930607ac118940d086a39c241ac7270e6620d436c49c786ae270e2768d06936308c42a9855712ef31cc2768c7683db03ac15641eb8aa61564209848683bb07740f589b103da07944bb8eec9383095ca9049b984ae10d428149b183da07ac0ee81e51c7a3bb42208e2709623bac7358de9005e08c42a985570aaa12f425d89b11df23b8c209864d26023d5409c8546936307b40f587270aa6155c0ee81e50e661b744d8497982c625e24d5d35b065926561188def2602382a4c7c5570aaa379cacd8dfa8cff104c2ca8503132a37cc2118f168b2b104c210898e8463110471382311356165433f82ef138919fe33f8f109347110425c8e268cff16544d582310882389c4e382ef1386165401e82310b5e26acb7a85030496168404189a3059e3b047838e5908421aaca2c83e08b2b08c44dc8e8313565bd42ca8e7d0a06110471384b91ce210842cf89c700760f8440492a10cfe27024dcc2310882389c4dc8deb1bc20bbc4ddc4bd1bb926e611884411c4e26ac4dc84bd1e0e3a0c1778e0c937326ac11888358882389c25e8834935708c44d589a3059e26e449f8e64937308c44d586d5059e154c2ab89b911a626e44d582310daa154c2ab9610937308c42208e27097a3c1c1778e508557110471384b91e4508c611882aa931709e47c88f091d7d0aae30d8f90846326ec78389bb1392268c7608e6d05ea38fc4dc89ab059e11047138559046201042198e551dfe06cc25d8e191dfa00d420a94c510124a8433f8e9b00b65572118c9bb1cda0bd471f84411c4e08c425d8efc846326ec7368deb084649b440487b10b4a268c76089ab0aa6155c4e6830b062e3a6c4c5804f04625844a9b828b06aa0aaa4e6c9bb1cda0bd471f89c913463b0408b82cf0592163cbbe8f109393268c7608e6d05ea38fc08b82cf0882389c0158e19036659024ddc2f10c363a424dcc5951cfa3db41788f028b2b11047138493095e12c42ca49ab937226ac77c8edf05e239aa3dfc7bf07c126d600e8274935726d44d549a393460b6c16c82d71d2611044dd8e26938f110471389c5897a38324d1c2af1c22268a4e1c4b91df927067b28e7493470abc4d149bf801651a24dec4410976389a4d1c9bd134639b24dec9b51c7d26ee25e8e3293730cbc4d589b5137226d474982e71cd926e617582e31e2526d622084bd1c4d26ce6338c690a4e31ba4d8d3391dd926be3ec973c935b26b401d80311bb926b6721802d1bdd26ae4d589ad1c7a0b8c71f49ad85d20bbc76f49ab9cd638cc1728e6c9163041445849a9868a0d045dd497983da07ac0ee81e512f104f6020813c9347356478982d71db1267e2e285f0933725f46b44999810655a24cac5570ab25dca4c8c6d50be9263e77a85570ab23c8c78b84272b1a37ba4c6c52715dd262e74d82491bd519fe26691f48b2b15542ab85952b3619fc72649838c9a193c4c18e7c9313155c2aa8ec92b363d224c3c6ab0be926162ab85551dae566c7b44983ab8639924c0c01d095525fe2ed85df15e925f627684f71ab525ee08182a692f33bb46ff81591ca125de0ad815d1bd125d61148f8304a237824b8c0392d9125be68a85271a3925b65f4852717c11106220852303ba07947a081ba92d7050ca6d496983fa0d1c52c44418882154c2aa89671b26361c2978b4892cf1d9c5a78527168d1d9e29485351b191d6649d8c8a8cff3db417a8e7c8b2b165472f8e3305be38e22cacb931db20b7474944418b2a19fc4b48441086a378a2cac5530ab2121c22e84610b2a3d0470d4595886a110633f896708c21d64709867f12ce118422085530ab2121c2148f411c39110633f896708c2154c2ac8441090e10dc7a08dd888831d6433f896708c2140c2ca96f51cc200b41288213083e01441e685530ab2123407580790ece4a84aaf84410eae3d04ace45958cfe259c23085030e4e154c399855912da383425a86d9091a03ac4b5896f04ae00bc2ca8f41099a38824b7c5570aaa3a4c73e86b50a023d1a4b6c67f12ce11840ad896b9e82)))) (q (q (ReplayFast.packedGroup 6 0x69c0f7494f814207ba4a5c20726e524960f788f11069239634d86e0913b2274468c8d102c6056c84e48d19f7205747d4489dad6e3f02015c02b12492266015942290e300ac4a545c78056171a427c02b2e6520d601592b88fb300acbe24787805657d23c0c02b28111cde01595648e6700acbba472f805657b2273c02b09cd1c9e0158eb0812f00ac04b46638056198a32dc02b0cb51aee01594ae8cff00acb79466580565cea2f1c02b247916ee01586648b2b00aca4a4559805623922abc02b29451556015944e8aa700aca294549805650fa281c02b26ad128601591fe891300ac9a3445b80564c5a223c02b2585110601592b0886700ac94043f980561cda0f7c02b03dd0f2e01586632a2508c647786dc83d700ac0d392b883bb00ac492840c821b00ac30588d081072d7c4b340538b3e0f82015c1eb03ba04346f184390a06014c7af802b07965bd42198e82805704342208e271ca200ac71280ff2b6d014e6f1810d03ba10e428184311e72374c041806b0462110471385530aae155424984af0962570c7c08e511d9e00ec329864f1012204c407940d0fb21e1444286b700a6375443894ab028207c46d7878702d90f2e041812507b24bda0eec10d11623d041e581dd099a110471383f91c1a00ac2588e2087f3020c1e5841503ba133422d85030462194c4078885088e122474986b507f1122613f8f1301060f2c329880f110a0774266950f1309116e28184411c4e12bcb7a84331cf9111e2208e271c4212bcae18e2f2a1e38521e5c3cb021a3d9428180830842116c73a8433810608c412595208797156408684390aa612220eec083021a154c2ab841508660f2c0ee8d550872154c04184150aae0f6439387330a06111c3c095cf09421b642638db7024a1ad40158e2e8943140c04184410942389a223c503010610542208e27088e1286b7a91f52542202432989c4888f140c39385530aae1ccc36c8f5b0d6a36da0eec083082a10cc1e583d9021a154c2ab81dd088e140c2ca96111cf2092c01e94c509421524407810526b2131c7ad88851c1a124ca8789888b2b15642aa8455002a0034ad3810c888f155c2a981dd0b764ce20eec083082a043411887270aae1ccc0ee86dd0dc210e43438c7283bb10cc1e582310aae111c2ca8c6506aa2e2c62585e318260a8c64e81dd1531178e11596f68b2b0cbc22088c8886708c422087270aa6155c3998559191a367421986870dba0cbc1ab88c91a3d0f2e2a98557079652941e582310aae3204223c10d0e4e1ccc34388b10db10f2e2ab8555087e0f2c6d985570aaa154c6d7823119321104393873303fa1a1c36c85d3038236c21e5c5570aaa154ca8d40838796020a219c5530aae15642ca8d9c879704342a98559086e1222041cf2303d6020a155c4130be9020e04187270aa6155c39982ab26721b744d883cb0e4e020c39985570aa60aac99c86d9021a550c2ac958d1e2e15546aa84cd1e3e12ac1f7c5890b0217c21e5c32f0882155c46489c685570aac0418f2f129e043403582310e4e154c2ab87330ab20f2c6488d9d09e6369c36e86d906a60d5c19785d3086636945f593a51a423c5c74f874b03f60efc1fb87ff10361eec442825f0b4a19da1e5c2ab01063cbc4a7810d04621c9c2a987330aaa156421c84310a061b6478b859d0d6a295c1e58dc30bf2111c2298f1a87970f2c33b8897113a1e9442783ef09f90aae041810d0e4e1ccc15584390db10aae0868439055516562ab855912810aae0418f2f129e08c42ab85590a06167435a867711321d6c4cc894101063cbc28186b5021a154c2ab81dd020a2b320eec10d00d61104067890a8107268c08685530aae3c8c0ee93390872155c2a989a305563c8c0ee9339082639c42208e27097a390c01c84af1e3e08c428196f5010616841258971044e3d543d384f305f620dca778ec483bb268c2208e27055612f472186d503b90aae15589a31dc6154c2ab8595267216ec28196f5049e58422ddc4390219165634389a30882389c2578f1f021a08c439385530aae1ccc2ac8f61092a1b842198f17099a326c27b8439136107764d18f230a06165404196f504621aac4b88e70821b110471385e303ba04346f741dd8bc637fc0ee84411c4e0f6435d8e0b0d7219fc25885ba8d77178c0ee8dff0882389c0ae89ba821b12e42f18dff03d60434705467f8bc6382c0f58dfb0c9a19fa2f1c1dd02c607742f18253065e08c42208e2703d6548479184bb12f1178e6f08e8302c607721fcc9832819079621289c083bb077435d8e830206178a0eec1dd03ca0fe233fcde11bde00f44ca43f99bc208c42208e2707f219b42d281eb021a37bc01e94c52a42202440787d9110a16ec2588dfb0c9a5b144ca867f05f237ac6f3838d1c9119fe3558de10aa6155c46945bb9bc219b40f5810d1bde00f4a62880f110a20243ec88131ba237742638493131e193c4ca80532bbd04366f082310882389c25d84ad1bba37ec01c864d021a16ec24f84cd1be64954bbf850301061ad44ba94388b7708c42208e270aa6155442087851ace4b221fcc4411c4e382c25e84b91bba37bc4d683f9082a19fa1fccde10882389c70584af1bf6043411894c52a42202440987d90f0a04b41fc85bb0daa20d22ddc50312ea5bd21fcc4411c4e12bc6fd823105f637ac6f3838b0cae) (ReplayFast.packedGroup 6 0x5260a496769d7f153ca324973879a25ca75dc3992e413ae63a193b29d6f07dcb064eb387665eda456c4f311592ab635395be8cff0e3c55646018c0219fa758d2db047258c2754c2ef05e2431a74fc00d260d3a6e17882db22193a4e1a08349171d3a4668e8535164d1d5e3ab95329d0f161c00a82409d0726a45c2451f8a4212c428f4e7d97c6549c5de4e79823e07ba73ac01f11d10e0673a96ef07360e045dc4e7595ee5bc45724e7183f60e541dd4e6d8a6e2d5a1ddc741077539ae77b90d122560b748df4e6795fa03545a84e658e8257144594e618e7619cc3604e5f971e301c1d08af09a4b13c46924e5d89e22d5a72ac4f11afd39461b683069c9b187c2714e49840a150c0dd4e3d8a6238f213bc0a104ed33966728b27071e34722abc4c30aae1942286c50d0991390e5818c5f073631f271fc5310a662cc271ec73f272e157271cc73f28e12c8e27b8b22944b28941fc4e3383f60e54b074e2f81461152716c0b70172009a714c14d11e51d363a687a09c4f07d41df4e1984563864a5d4949adae25248c74e259c4a389c89782532001389e12a82591f7538968f2911504ae3faa710cfad215a092484f4e1fa002106c7fc4e1da236481412b8fee9c37094c1238fd09c33596c7784e17847e1226a97848887731bac1dc4947928e3af270ac7410e0a506ca4b4e1397b62f5429a8ae69c2344b47ff82572455383e13d8fd8816b00dc05a88ba9c1b2e4c580839916252c761bf8397163937ae2988dea9c17460c46ecfcb22d609f446e4dff9db63acc13c8e669bf70dbc08f82cc830f0de40c389b906e927864f08fd299872f2c19d8cc29bef1cfc9cc4df3a80e2f0a530ca61178937be5fc84ed180d279628189e49bd714dc57844e789ce5cd42cc4de9a33a41ac13d911e9bcf00ec81645d18d461742531c14914c5286e3518a1a917322e481c485b90b62ef26f1c3af03dd37867e38dd59baa3f726eec5870821376646d835e8edf5abc3b7827d04fe44020bec17d20a1375613c90029ba75ad48d64c678c3e236c6334c518806009a591c4ed1a7d2c666288b2316320e345984dd180a2013c8c04db7a03e094c8ac4995a44e26548ac4db384fe41b26d8c49509f232126b3cbbb2d4e2f52520c3af06d629026acc259236134ce5ea84ed17a134a660392e71795341e1d8814f0d4e07bc1b883f899f32e541a38c0c99d7455c12c8fc08757407c93b91590756495a651c23f2b1608f2646cd431a922ccc29a8d43282a341257fcc5115fd136e26d84c698e7053c35382c10659143628684c698cf17043544b2386fe0e645914c5baf2633941c68d1c98a30e5c1d1838b19d92f0603488f08cb7196c2dd830697270e441ce839f16612d7e34d815096ab5a8c6994acd9a0a5a9c6a14aa18846107475c4a798bc617c2532c0a104e9298e25384e094c313b45e046f98df21bd44904a5f8bc64bfa52ecc371879296e5d986ed180d1b1e3a186c694af1d1439d8dca94ab168c2d3916694a7026c23e4a5188ba4992527c7310e4a1b72526d7bd25b5292e2e19734949304cc01347dd8fba53ba523d1f31fe610648fb4a4591de1b62479c0b711e5290e0958b60948307bc51fc11b137128f62d795230c2d28ee1998a7894070054501476383fa1d8a0eec5c703b928e63a88664946f00ac2074a3580c608f2519c205036d28c6574812b170d289e5138fa1084a421a506d121141a4312517d5412c8128b619b8ba6945712241214a27a0f6420c20f8f9e943b287469a4a25a88a1a8c2cc4a238a6a2c1219ac691066a40221e8c52707a1288639d891e943f287c89a841b2279287e2108415229128762768d28943710042e84a0b8b0e282a4fcc9f91f62057480f4a19a676546250bd67b21b928562e3840c8d431a943508598942709d42c782cc942318341fc4a0f948a1e82506c2dd236d282e2c786a8940b1b3436983f8940700740a84a018b764a2a4e1c9c31a1127ee4fd8a0124661ae49124a018d6e1af491449ffabba54a480684172029260e4c191e693bf409c20d90148b17162c4ef921093fb423c7d1908093f747a48f286b523c118763ec861c8dd30264374826e926b173449a49f982c6056487049f39fd65a7c8f049f1970a0e7c5ed49ed83c2076c0dc46db8e561c8436d49d993da276459249ed87320e5c5a049e9979213ac5e041b1836206ac0f749e7a8ee0e5c1cc8af6808f011c93549e582a207ba4f1c5b92301277e90f84251ff127768f482f5217d276e08b89b88b6316c4a7c40bf808e02fa4ecc3a31a1d0bb6176913293af045c01349d5820203dc0f7432ba092168484a4147ab960b1c0a3832a93a7025c01349d1af8e12522f6c6f30a310cae268832b0b8217b24e7c5a50072565a24fd375093d273630f84e093931934a7649c7ae9213f234fc69f09bd271642684fc93831cd439486dc937b23ec11849bb85ea48a24dcc5bb059126c68a5908904f646aa4d6c4f11b71268e1b882748a3f1bcc28f499986e209da4cac27f2121263e16e82e9236924560c3802692272454a8346558caa244c84f498b889e1bdcbb3847c86530b04194498982f21cf41d1852f28fe4f7c9cd49858e4615aa335c5a72bed006600c82a080c7018c02f81ee8247048c335955a9307435c0ac900292f3400c213923092eb016403d8057094125c62d1937a92cf)) (q (ReplayFast.packedGroup 6 0x17c42e28f5b2db5232e3a8979f0546385a11cc2b70472388c46589a9170a0ccc5cd979f147716ac2e98b850cda593c5eb84470dca413c5ed48cb919608e451d8b8f20a329dc0398fc100e62e443a4940b04fe3ff251dc8cb04720adc8288a3a860b0e7c1828ea4947719b4b0a8341066640c45b78a0f8ea25e7c3708a3b0d3601cc50782e91f81414615b88cb047210ce828843300e62a12828cfc105c63ff2219ce230cda0d0482886cb0da216ac30e8e231d2e0f144ca81db086627e2828d61516df2f2c1cf9050919708e45b78b8f172207f4aff886d10e6223440283bd972a2e4446583bd16da0a8c5c14b6f84720adc826866d06820ccc8188b6f073e14245e55031a0622f125b7c333068207f4828979f05462e8c8048b6ea0a32f1c5e595ff10d25a9444d83058e2a0c12827c39f060a4c8c31f504d9c461b2c3688f5b0a120d045e59045873e489a11cc2b72f9241144d48d330ea21a6c19986e1173616ac11c5045af9240ecbe490418b5613c427b833317e62e8411cd7852b2a08e42f846178b5e3bf430b503b89ee0ccc8169031af3e2e82816c34109ee2f12811c6e31c3a4d84b604e5f9f72397c80ccfb9084e447a804c6292d493d867b08bd8a00b1d44156500180ee3fca72fc423083a445c88c8e558b5a32f62e185f0974f0ccc5cd4a0f866601cc5d38ba1173e1cfc0a18a0e994713c419d8c4a8fcb1f947e0411f823e0de25aacc4706762e12523d7c122560b9c8ad49dd93ba445250fc3912229134688d91e105e2482215bc2b70921112608d82ca8817142427480c0856f040c2488a1f0a121b7c77e977d0ede1b9c20584490b5a4b4c0de91e70bfa279c70680b3056d11262058f9b143e1b7c2488efd2efa1dbc28486e707de13442248c7100ee2e1a224c44923ce121c2398a472e1113463b789950a120b442688b232b2a0b240df97ba89a311248f38107267e4d045c9440b943e1b7c77e977d081616b496989f88817124450f850913521b7c77e977d0ede1b9c4ca8b552b2a134459191ef247e102cb6d95d113ce400a5aaccbd247e558c99f94d9037e507250fca1f1e8217d41528e5f19464ad44e88e25072257cc5aa4ca38dc655bc4f04a1f892217d4151861b132a4ce495a89d11ffe5e147128fd5043e0e7c9498ca32f5a287c6b74b239caa2c8a7ffc3b325693fe64dc81bf022e13127cdcfb91fd609fc7cd4e5f932a1dbc95a82912db5191672f86449fbb41240c990a8922b40d40c9909886eb24541ba4fdb890a0ab248ac37704d624527ecc4531fa7131c28584c89fa331641c18cae9f9f1be41ba43938726343c1d08b249cab104c72a4fcba56e1dba7d6c01f1e361dba7d1d1d321be0b748aa4d0d9a9234141cd8b32968334342ee8d0a87270e541c98b409ab735546ad85271aa53e8667383891a6937de1c68df69f2f3b647bd8f452b623e5244cc041035e06a444c4e6d9cda36e27cacd1309e6346a7c8c24b21293e0e36c866312413e062d2927e9eff087c5e24f7b9af213cc6b845fd8bfa3184582839b19153dce7b982f105ae473a7b9d14105b6441a32ad09b0ca917f62fe8d1d07422c9a2fec3930bf93db6765912e9ed702cc1434ec983be3b22287c4c90a1e131a498c1fd126139e62be9376924b12541a68495067e2dfa08dc11b1cf11cd610c831d12491ca639a87290dc13da63a7979c9ecb0d841ac874f1e4b1a7436c4f2396162c4c5838b0f24f22c12322cb8f1806301c5788bfb0e7a07c43224f1b9e4a23ea224d1eb08923c8c22e90649a6f34dc78d4f61868e2e125ccc3451731285e50b90329ebf2a742768a98993b32ac2768c9c8ceb08e433a4f55868a3d527adc7d92edd3d665c196a7171d1e766428c870f3a30427aac34918c12b365918acc9bc7047c08d8de3058d3d3624a8f4d170a177463c4f4d8bc25c4a6a3cd472d762f942ed8be68a1f143c2554f49942211627a3c3b306662e927a2cd8109e63652535ca6b0c891826304860d08b65e3a741ce9318d128463048a1093533a0c4d4834918bd3d061d9964b2f862f2279cc4ed17153cd63328a2a9a3f13b468f4f2f87460e5c6374b239646350a796c1172d293ca68768be29e4b183c3058a048c8b04ac38544e78c8a139a791d1eb20c53c7e2a29692806b00f401a4eeb8a662d0269bc5e11dd634da78dceeb178d3c5e2ed8bb69e271c54a104f119dfa5df2786c74f0db13c1eb31845708aa1bdc50246018c025df2781cbd515ce2f6c2678baa945b28b46614f0186d654e41664eff9d3e1b22776ceff1dda2f1a77fc34d2f213bf62c3857f0be139565918e549ca3183c72882749bcf00dc6f34035806a00e48184ef98e561c8436c4ed79dae2d2a505ca0b07f1125e2c48496895312a42f6450d8a1a116a65eccbd2dbd3bde31494129deb25fc5b385e115e5351e5e68d470bba3512776c34b18113bae2ef85db17913b8e5a585dd169924a63a389289dbf2f9c2798bde9db7366468d839b16993b6656184f315753b5e6cb8d19121a3622767c5dd15853b2e76582ef05ae42ea765d1c305ba4352764c1d9036925d600a897492d713b44b54929869624a247bc01f11ed172e2e592ae947f07a451f47678a661d9a762c3a3278122b61a588ac9d831d2c9da4a578e86295a4c5c62f13151f5e33087d6927f0bec49f4dfb8cd237ea2d8c4370b61) (q (ReplayFast.packedGroup 6 0x36c0b48c69195e1fa43fe889b195619b475d8cae81b705a403c80db0dbe1d4436e869b193a1a3449c8a4f0cca17a42f585d30ac213b44ce8c4b137a32840a0874909da089460982a31ebe01c4bb6934b1fe6148c2938b090c0a4f9c64c45618d361a346268141193a32bc39e8225182a0a8c7af84d180e2186c7f942258c5208ac31e87ed0629036e15680790dbe174c5278169044a13b415b82a501b617a42f5837b077a0a84ab796da877b4a4cae6968286f710bc93142b7993a319411cc16f25c908962e98c69195632bc3f4816f992a20020b4c21f02bf186c89041458dce040c30d96d880f301e4291814502d24ad40af8495171e1d140fe856110e62014b8b8b83171e07f45c28495256a17d45c88f4d203a5ab4039862914ee0a8c5b6415f82de05140b492b502be291a0b7c14502d24ad40af84d082d3057c0a2816913a2408c24a837b0bc227442fa901d04a65ee20b4c14502d20ecc8114169828a4ce410f80790bea23447d984b10465057e0a2815f256a05a40b78b8482d305140af92b500f205a40b7c6bf0bea414a0b4d2b50a460dec5ec8bd522361d140fe85cd26fa2f44435870902d1057e0a283b3028a01e48119339095e08cc2fa8fb2828b01e40b786df0ba608940a297c9171e2e4429196a8828b08940b7815f028a291c527893909ee0ccc8168a39174108960b786df02be0514112823900ee3f0470d85c50be216a46db4239949e24e427b8349067631a451c8c4c844b0d140a2416f82be051403c816f044a08e4be48b8f0a462e44afe886d10e6223440283bd20a108e60a2815f02de089411c82b6886703044ca42b786820ccc818866d049a1424507424d83fa0d045b74239a07608961268e83194505be03c85230ba605bc11297c9171e5aa45c8422582de057c0a29041209a10ca0b7d04f0289057e0a289a90ea205bcbcf869d02be1b720b7cb55068a2e9a0afc1451352057c1d68a3a82bf057c126814482bf05144d4875102be24e452786dd0cca1a6c5aa83451a65057e0a2807902be385c699833302d305bc5cd415f96aa05bc4bb414582d2051482981690dc6051411c8e2300f2148c322893909a22e3c24c8b830ea229e20a2c1690dc6446c10886ab00f2148c00f8239170a250c5ea822503fa12645dd8751056e1b7c90281452f3e1b8435885b9173623bc43e85f902be1e9215bc6e32236388cb278733127248244ac866505ea16ec1648117218108e637196c1133e38720b4c0790a4608e40b497c9056e24e452786df1382174c72f84f709e22fcc34d83f90ea2301c7bf8c03073e07ec39442b782d25f2411c80790c8a13dc25c8c07073e59ca0b4c23902d21b7c788900082d308e403c864520323ecc10f84f709e205a464d423980f2148c11c8d3317aa1a6c0fe8bdb13e20adc36f86dd0ba61d445dd872917ad0ade11c89f100f212f44f9423980f2148c11c86df0ba60adc4bb8c770d3607f436e875118be5c2463c8c7d0e5350a438a83ba856f08e410f8fb900e21b7c10f8a4f12720adc55987290ea20a8c3329345184e4bec6634729943e342215bc6df043e293c49c84ed056e1d4436e86650d36331455782a3268a4bec61242b7ae12445211cc079141a3ecc25e889d043e25dc0b4c4af046501e603c82b7047205a47ff824d0d7f19b43948495171e3d345c8874503fa1e84b56886b0e321afa394c66d068e3acc60281fd2bfe21a4436889b111a0c1467c4169847205a403c9053256a274410f9018847301e411c837b87663d8211cc2b700f205a411c902306f517360fe8bd90e8a2e14371866d288639644c7437b970a2f64371866d0b9a2f445c28bd906f62e6c72c92da86f70dec5ea45cd92d22f5211cd339256a274410f8fb3046612dc44e4233a58e4a4c26f84e10b9a57320b4c0790be9057e15a91b50f72430474b95ba80f3292c7f682390d560adc0af8fef223638749028bd517ae07f403c81450ea2359a0a2d179170a1ca499996d10dc2199434d8b9b17a259b40a28f350fd6005c3c79679131e05a203cc02f0d62013c2dc887d11061ec43b582332f3201e20afca4b26663fb411c82b70cda057c6998b8517aa1a6c370875117b62eeca738eb717a63e2c573415f94963fb40af821f12ee1a6c82c86e085ef4b94a0d8eba82bf0adc11c8fb914963fb4336807102be056c6ad8d6518ee2acc4658d0907221d2c17b83be9ab70adc4688239223a292c7d98fed09da356c82cc7512e1238926adc72926665b443708f350d3626fc25b8f511ab5292e7f68239056e283670b8a0c947f12dcbbc4a0d8b5617c42e185c52c9e1ccc36886171a662e1452595952ef228fc25b8a0c9fdb0adc11c86451fda414e3718fef2236481421291ed2582480c8334fed856e08e432286831fda109c21191f1258237a4ab7920c9fdb3fc42108fed25823e6a322c7331c2e1912399c6cb0da2388c7ad92068c8b5f242d5964f0be21ccc2e186cb0da219b437284f109ee414c5f9949d1d2e1912829c66d09ee2f141c881fb1cca301a399c6cb0da2111c399952c99470d1415687512f3e1b8434d8ca284730adc11c904f89223a0e1268e83209d232e7d993331195413e28489a8849b093470d825304aa413c80e424d9f820964126915721e2413e2d5899e9d070d1470b8fb32666232c27b8e829c2f54bc2d586d10d96) (ReplayFast.packedGroup 6 0x9346038a3d038102fe017824d017e186c08640bf8c3602fa0a2c02f049a584403c814506f60ad2169c34718090ad61a38f46849b125427c8b8e828b00bc0a2415589f230220a2c61526f202fc086c4f90382303205fc963241d00be086802f017e05145c783430dbe2e540aa83a309d22b7a0aac66d0c322e1a0a2c145021a00bc36f80bf02aa0ad4336824c856b3a4c5e24155828a043401786df2f3e186c280414585a2043601786df017e01e40868b95171e13b45c588e50d362e443a8964517060ff41cc81291711043605f802f021a05145cc8161068229845e28bcb073e51746f941458ea25e7c4728154821b00bc36f8683021a00bc30d86df1fe6056c15282ad218a0a2c0758145097e5b72086c02f0dbe186cbcf82b509da04347f9815b218a1ee425b84bf236e48048f994ef273a231215ac079005e1b7c3a888e5017e1b8430d894d11de17e4bcf83b512a6255c818810d1fe644840ad85a1218a1ee425f91b7087647cc15a9293118a4e248be410d8c364832017c0bf00f2043417b82d3171e174c2f5802f172224cc71185e9172a164c5c4834f17065b3c1e884470de62e321a7ce230da217ac365861d13f224cc2f486ab076a128418585cd069e12dc2b087ef135e49ba250ce2316fe1ee48ea830d23224a3c9a295cd05220a5c00a82a309425a5a017c02f06872e0c1a18b94805f1d4449c8a4f0cca1aac209861b24f6456480f89f90b4a00bc11387ab110a49ec2d28e232a4253ac92391d509763fe2169c2f7021a01e42f580bf05a62e6434e87290da2388c30e866d068213445e5839f0c322ef2394c2f7021a291a169c079021a0bdc5238e230d9617ac3a8861d0a0258f42e6915905a615822e6c6cb2c7a17ac39445619c46111c37c89f90a7a4752280d15913f20b4c3dc91d489a3411460342f7821a0b4630d920683d302640a4c2952cc1043603c80bf021a05240f48b8f29d213b41bd8b8a83d32e641a0837b14c1052608680790bd217ac05f83ad0ea207a45c7893309da058c5c5869b137a052436e858f0fb215841de8b7f05923f9c1868fd683d31d441d6810d00f217ac05f81e90d9618740b182f70ac20b4217bc9f91f8e1ee41698fe685a3058c6f7839f200507a63a88939149e1b74332869b02ab0ccc5d084ed173d043603c85eb017e104c086866d0d961b440aa8b8f17222e5417b8b83075a18748908ff32a42056c8f984bf218905561688155021a1b44365866d00f217a42f580bf09da13444ad8bc718162fd447d94e717fa1bcca4481df03d228449fe44d182aa0b44086866d017e01e428086d10d9617ac268956f1bfe1872280ca6105ee37ba168c3ad021a1b2c03c85eb0da2187405f82d109a33fcc0ad90c5085e28fa168c3ad0d961b4430e8def03830e7c8f34155821a19b42e980bf180605545e28c0703f60e4470a8715285105561d680bf00f2043436886cb0bd217ac30e8ff302b6431425e920b12aa12dc47d9201142217b48fe850117f504360e087510dba1a6c05f810d1e722e3a086c9c1149e24e40e087510cca04340aa86dd017e1a6c2e98def05a213b45fa863f112221bca408e9715d90b4605f81c10ea21b743468939149e19942e98c03174218fc44587e706260abc16841c18ba602fc0e08b8f172208e45c141c180f202fc26881fd03822f1c605938d17c9070649c85d30b9a29845e5839f0e662efc0e094070a6a2f0c7c58ae48e671a6c1fe949d1be517362e9823889a3174c5e28c0302df07ec06dc16f2d5502fe03c80db1c4613449998e1d1f66173494986b108761d444658a2b017e0a9a2e6d79f054a0a44156810313c1134606d807909a20c042e693450d620a8c2e9834506762a3c6268c4f0e5f4ebc34a46b1868a0d2419d8c448b9b036c03c84d11c461a742e687510dba3d6c6db45cd8d3a036c03c84d10bd6388c15685cd0da218746db45cd8602086415286e7046e0a5c52389e102021cbc7169641069222746378b0104a60e8c7fe44d18bd65b0488d84d1268a0a448cd44d1a2361a7426886d11c46187490344d18d3a1b743a886e723350c0670d87e4821b3ee47fa82df05ea3f7c4ed8faa81b713443a883ad01b601e408693332f3e1b8434c8fb311964a4c515823f087602fe00a8291017e186c15bcd592af1043615b80db09a20eb43a880790bd617a435886cb021a17341de861d2db5043606d816300f21ac426883ad0d9617ac3a8861d075a0c042f485eb0ea226f40868de08e531cb43d4866111c21c2628482a68d7f079c3bf46b189a21d4406d8939149e1b74332869b068a1732322d3af2639173619d8c4d09da312a268c0db00f2173436f82b706920cec2688c69188a095427688d118ca18c625b92c68b9b174c06d8079056e13461a4833b02c231a46358c4509da3194a9d945d18c626cc0e042b7868a036a112c61b2261036e15b84ed044a1d440b480db119623942688a9881b70adc27682250ea2036ca97816900f217ac36585e90c3a1734a9786cb0c3a26744de810d1fe65b64038810315310ade11280db02d201e415b88cb09a22a7215bc7512a5e17ac365861d1fe601c42848a9c844b08947d981450559089611284ed01b654bc0b480790ba617ac36586d10bd20adc30e85cd8ac20ef4b6d45618bd61e5caca978525b629349638eb12b9618c437c8446844b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d646df84cf19f5088635c86bd04410ade06180c71f6600bc184802f031604e4aab82538c361dba0c5c2912f4d055600a818b00c50406aab82b68187031c30d825302aa030c30d96db018d030e01781c10c36094c2c885c52f165e3ca978865069e0c241818045022e23340808103054e030c74b8207034e3e4c2a98242818700bc12981c10c361644a97978b06060c2402281170186040645b82ad054a08dc190810113a51646bc7876f23920a44a2b4253805e1a1c0178253149e164428085932e3e08e22c9d343061116460178253149e24e42b0823904a515863a8971f0cca4a3c9a282a30fc1030e06080c305464faa280c15f0ea214241e297cf054d094e063861b0ede5b6c37382910e11070606381c104a5011e0818046849b186c1bd41c18c3607042d580c7049a0704343802e89a316ac36586d10c3907060e08309005d13360818490888b16ac2f7434f853225ea122c9210c16183c22341c1888a031c0e08445018e3ecc0178245069e128609c9556848b181cab6956f11861b9c14880150afa0ca41224445805e04e422286152aae0dea222c61b06f60f46205823886f7479c6d99120869f38946f48f9b04ae40e413e90f88687046c16642d381ee0404220415f855a057c152410d818e043430d82d302c6409c12a8fc685a7031c08682538c3607020d1c233267105760b1815d03462272110d16504a640a20b0c07103f223e20afc0fb0541051640786b5138904360638221028a04340aac5ab049904361698221018e00bc184810d069a058c0b0410d805e0c241698221028a174c06381552db6479c890810d052209e48cf4155827204946dd82f702aa13cc5ab815f29490bde6e684f31b710b4e1108145018e16b4126d35b2db508e608182ac844318540a2c02f028a3a520e0d20d1fe6095c89041a384aa3eba0afc3a30e7a02cc29b81a30f321e6c44688bf28b618f20a2c0c7005e05140af4161a0565b6c7e3900d0442088c0b08415202a5d8c6ea415f8d561a1c0af41559fe6448403b806f044605520afcefd2efa057c0b189f920565b6c7e385c50442088c2f885ad201a058420a8491202a040cbb1957882bf3fcc03b815b1ad2431409c8b3b0746479a0a2c02f018e070420986870d56186c0af84cb0d3613f436e884d0ea2203c698834902890706209802f0d0e1aac063861b02be132c34d84fd0dba21343a8880f028a0d2419d89f91a6a32fc09c945d258e2cac0e08d2a828b3fcc0a2815b0856431425a977882bf186c20986870d56057c0b189f920563f1c110822302c210d48064161859e4c041f0864d101e406c44284b10cf651ac801415f8c36104c7f9806f02b6431409c815f0446055421584b5097647dc900920b099a39b46bf4155a41e0b3c8f981452602203c3268885240219ec25891e70e02482a0a2cff3241e49b48f940c7828a031c0aa9611256a00bc27c82392f6a186c126816113f10936299890901662474313862910d22fbc5bd882b07fa47ec21e8466847305140fe84f9018e05540178c0d2f6a186c48b89031fe621a438a815b11364314222816182722bd20a2c0c72c2230140a281610d721af419f816302ba3ebc5d08631205105860a28c03018e30143a1802f180e5ed430d933b1fe619b40ad85fb218a04e457840c5a97e03147514145818e5844b5e92b5005e5e3c4aa8c050c2a051435c833f02c627e45d08631205505161678ff302b64314890952123e616b40a240c7805e3a5401780c702c208e477e84f71a661a6c34386dd2efa1d444fc8cbb0272586496d82af1e0508e620980c7005e0b3c30d843502c64034a908fc682c300bc74a85d3018e058c0b08c0317c608e431f8893100a300c5f18c070c361cf4b948103178a3e9c3a88e9701662bc211ccc03150a02c4bee863e82df1cf448f40c7805e3a5401785d3018e05bc27b8d3317ae1a6c34386dd0ea208e45dd416f818e174c0178bd5180613c45f986870d361b743a8816f1789031e2e9802f085e10d416980eb003e12342c880c701d613b412682f72eda14942988def0d36527460042f79e521a6ca4e896d2ed9031e07585d318062f8cb0a80b10c7e22444498779100a03c42ec80c7178a11f43a88e9725e6030483642d3882600bc30d86871fe647dc8f9920f00a22512126cbf50d361a1c80286dc8383124c4c4416982762922086d785268902fe29394cf1216219c0e58853273501e6129901c805f00bc0868495017e0ecc03c8cab09f21b8c0e08e1c80f300bc0868495017e17741d9807902d248147d98ff10cce13e4119807102b62a7486184b508765d8c0818de882d302fc01783b302d21b8c0e0d35b2d8105a601780bf021a199c24a84f9076632bc30a96db1fe608cc0ad84a3218a12c449d920a821b00bc05f83b30219051625a842b0d3d04360b480bf805e01e405f810d028a2e3cbdb841319f2070451e89f922b212fc0c841c18382093430d927a849b125435b87012d51070624a89fb0c2a489a0a2c10d005e02fc1698cf9073e186cb2e866d0c325e5a086c2d1017f00bc03c9611049a02fc7a082b505a654ecbc2926328ba05541f582a30e9207f427c8bef17fe2a2431380cf2172149c60640bf805e043405f81452c2228f427c8c0d241a3fcc0ad90c5097a12dc25f920b046647cc298917d0b72367a086c0bf005e) (ReplayFast.packedGroup 6 0x39324b7cf2d1371256e7b9895a8f3325bc29887989303260422c43bb87320eea4eec399284127465c989dc937327444dc4a4d86ae0ab2074c09501d1292e1ce839f15ed29263768df6948f08ac91b4937994213b465747598eb224da342d47d0d0a366249dcd2b0a56345a3ccc96f0a4a34ba3acc7591276149465447678f322e3a0f5cdeb03d62bda041c76701062d245b2852b16b927a69c789e88d0b51f45b585331b9913ae29986c109d61a145ad4a458a6214dc5864a3f98c24e3c64241eb8a66301a0f1c1e303d526ce39e8b108ec70d1c3b1412f803e04ba3b3c76713651ae695b86b88ceb028478046358c6a19d24fdc1851c911a8e35189fa8ba318cc2e8490f8ab6243a472c74f11c9275e3a09728853f182c14f46618a4648fa10ec21d13ad051e33081468a3f1bcc28f41eb83ae07aa3d1c2e10f4528ee1d48ebe94730d047384a37872a385250cc32f143128b631186250f4928ae83c91a704f644ca512cfb51f75287e47881ba941f02b458649dd9e5e38324acc00d1d150b261c88385073e33b2163c1370262009a08fc2c9023e0b1a3f7c1172a7e256416244dd89ba07ba176d1fb054d0b9e3f783f8853f0a7cb1142e5a02247bc5e081ba85c7277417182e505da427a172c2e705ca42aa4eec9dd1d52448c179909c85d710bc23e42e385d20b8c17590d8941b1c8cb4749fd82360b124c7c071282125764c7895d2c5e42924d9d665136527ee20084de91df23bc89349bb958a29bc2978abc814f0604053498fa1a226ec89545d9931e17642768b3693e7016c04049f195e22bd42758aec8b934a4c8fd85c893c7124c48649dba4b240824e0c9c11635274e9fa8b8c93a30ebc16249c5a06e53bc82149c3898226a425549c189f62c824ded00f05be3f8235bc1ad0d6d26d639e93629367364c2968dc4935f297461b8c3893571be41bb49a9ad021322097c12f03b5268e0ef852091ef1c549d84389840e23da1c3c389070e567a133c1fd04cd26763a186408d871d1436145fb8e9e291213bc1bb268209da169d64105a617ea360ce3f1d21076e0f081db03690dbe18c831b06de22ac0f743a78e8617741d386c0931f13dc72e45c9ab1208f42e4805f08f92636949962701c5243e52b873f0e92373a070c0e1121d25ee2758bde8e6f046c39b497789164f0c24345d1880a1742499c6290c4e2dd22b7c1f90add0b6e4ad893305b625da2d4c5a9197906be0d781a903dd25de7f0951722e125a66798b4d071e36624add12523760b7c90d49598cd2524a1b7c1ef06de1122427d7ab07a911ee162884f058e046c23d964c92af594cb004955a972302a350c6a11355254e9658f5086fb254c7d0839506fa340a465c7231195254e7e88c6889cf4a4ca9784e50e46139a4a7c5dd0c7d25362408b429287177497c4937927632ba492d51f124924ce8a0900f04924622465c72b0e622892045c8cb0115249611f8a351bf6122248ecfc905b63eda47fc0af01dd23e6b26865a91df487c125918091a30d5c4e5438996ca0e2458f48cd898e06fc32a48cb9d36458416b91d69187378c16448c186a2272a44ec10d252647ea441d61713721952432cd0d191918363069302902302844d147ef8c1e0db44da87368a431bcc29047ed963a33923f2cabf015a2d223f0c7e11a6a0e8c59547e187320e5c5b247d9840224da3d4c09d129d1c9e08b87268f4327f43d08fa508423e7a3d0c423084e420a3cccbc5072a301a1e3c64d078d1e5e2db89e28ed71d04460450186da1402110c22115d202b453f475f87462f6a072c14d01c91cce04a8a5281cb0394b4243f791fe0fda1c9c3931c851ca62988e388c7b18f45ca4709980e5a9c5e5469f8d3e2f2c1c88b948dfb2bc41d18c068d73524cac296fc8d6f04c40d3802b004d1ac68f9920b08ba47f234fc39f07322e0a33dc6ed1c7918f61d18ade8c6314d44c64619938613dc6924607873e0e4468e45fb817a59022fccbd909e62f4215ac2b51249176672e8b3a82ab1ac45cc94e8802f005c0aa45cda6a2152499f402f8c3600ba2dcc4b91d4116466618349145900be01782ad020626542c8837a8b2709fc7d3459182c6158680194551f4d00be995802e8aa74cac7ed45018c1e1bf2268cbdb27ea2f4a11cd32b0471133e08d82c887a3109c803434faaae1dba190c1030edd0c0e31b848c8603100c03441918b8628da080c63723f6039cb8740c38852498a017c191005e3a54180802f06060644061810106422782181c0c303220c0c18043219c46134452789390606158411c43039c4613445278f090a010c06061899507a2064215bd44d13c1088605980b114cd07063598f870f6e02c440841918c36030c4ca81910206030c01781c10202068a0e0c2a7051600bc06182cf24ee407c8c891591d8e1d7c35941918bea10d430a80c3132a040c01780c3240e07046e985f508260b3c9548301032107060619158821b18dc08640799c3a33ac12a80788347374c8ac415d9f82107c8a3410d81ce0a82080c29103160a9419482711d0e09ba063cd3309ee13c45f940c383820404061815d018d0406086802f0186031c7d981c10272068c30d97630201068e34384bf096e10ec0d1410d805e0c2406180c71f66031c0e080c304420adc017830305820abc36f810d027213b40b1832124c65d8c30d8de08643)) (q (ReplayFast.packedGroup 6 0x10402484f7171e04dc578839d2ce23bf41f786d504e64a2c3b785a91155103650a840d193a2e7a18cc1df04de5984bd8854905f20c64461413b890227dc00680450092010421782a3001603ec240813b08222f7c2c38a2482770f0c02282a304160eb4129800d04de598464e8d0707f21a6c09d424180820114151800d00160904ac4840f085e2d02207c2a32b12103c64e8e0b0b521dba207c2a32b120f0c1d6840f142a11e45ac83f923061a9c46e4169802200340058168827704ec1ae424184820114020848109060a8c008800d00162afc505966f056f0adc4ca4abf85460d5411e8c6b157d090602282a3001a27dc1208c6b9dfa09cc612cefd2efa1dba120c041008a0a8c00682411683382ca268fd484830114151800d0016559c5cf8240957f23748c149f78082012421d8045054600341d6860113ee0d54bc78a2584e61dba505c16906b927de1d68601008a0a8c006813b06ba1dbc139860f1331277e2179576924b0d544e549059eaa2ef41a08b86806b00d46f348f983fa07ec68b476d8eda490a009c5eb00251db63b6924691c323845788c0717e6128c55f48e191c214d42948bf909463002470caed15ee128c31847fba52e03ba3b6c46321211bee2e1842f292115062a093ba8ceb14fc25189050ad61cacb0542e185c251e22c5c4230b15172e067876c8b171054809423f863e08fa133c74504cd13ae7cc8a2504fe383a24cc2512c550f9e5e3849918050e0659a80d515f10db69498a3503be5a0a161ccbb0836109c80b40d982ba03647e2411b8236040c1b68f1f06a20a94a68818503b61d5400f83071f9a0b0c18d83810542043447095ef090d0e0614a850086db046c081835f0546076c1028c650edd0b061f3804a83bb2f8cbda8ae916e62d045f241c1a30a070490c411b83ba0b3c07583070582082c1a882a306da104c24080fb0786046c47c8925059a0e04041854724fa16846354381ab0a1bec0c484770cea4ff4505436d85820d440ee810312f64ad44ca42c1860e077400f832f06be1d547e682c305820c6418d8381054a03ec08381ef09d616d4470836c89d7120406184eb1632460a1c0c30705823f343aa848701ba5b3c08381ef06db057c1fc860f14c907761c0835101f6040c3a982a3090a120c106830711f2046c49282cd0ff6172c3b7858b06d60db40ee47fb984a3f545ed8ae7016650b22e5c30705461d4c24188f901f6083408184850ff63a8425689f70ede19d42e582e68ff70b3c4ef438182060d7c2428483065e0c1c7e682c1070227648c18b0887030e048c192310ff62706130876e870312144e089490701330e5d98beb16ee587c5fd4cbfabd6095cade4cbda0e62fd265dd25f083a40a2656c4a30105328e6aa957b198d0b1e00f82c6993b183c1394c99a3de4d043c041a5834a400a64ad41d0a8d1fde38c87f693fb16b41f446f5816604ac81746e993fa230c0c186f50dd20de25ccd12522fe5ae47fb4b2f973234ec1d18b2e991b01940a84c6ba04a457cb5c919498d346c4213957898cb3b243c08ec90b29311618c8c4503dd277e0758c6513bd282e5018149141609ca4efc9df075531961d58427083a497206cc41d2291035e06c80dd1bba035a280c5bb0a020fe2631cc4b293d317e7e99562989757ac0ad8a1697bf120421d952b082119a673a81ae88df27f4a9f86690b1e11ba46ec97b289a2372522ca451709103e2e3840e954302840f749bd81063f0a4ccc5e92d62116a455d13b154226f2277c4ef1799145e6b085dd1abd028e23a80a30a2e22aa277cbe717ca2f7c2778bdc81430284455860f13312cfe77a8ae7167e177459e46c58bb61b12584cae7179e2f5c5dd93d716111ba67bb86e90b1e230a52aca552625019e10c8067004d284e05184568a2f145c22c436b8142046c1b58a12988b02841b595750891133e08d84ce9873101c9314b759f76247648e82d705e23fa2522c39d15cd288e5118a4516e9288e6458a2319092d060fb9008937b3f9489d89bd16820b7c20a9248899f133cb2689b896372dc45738bd716362f52486cd731a2224346bd4c379d96429c7b643d384560f4a289c5131c5d309e23b876e984b25ec5e64c138dce1dba5e0d4dd249e0bc4ade461d8b5e1b4c366861c8ebb168c3ae4ba7949618f2286c6d50a192e7ea95876e97371b9c7ea4a278e561c847ad458b9f7a289c13f858a936346c4abc841f13612e661cc839716d52e4ea9781ee90875acc42145a18b4216748b34b75962614cc6574b4196823efa5b7cd911d7235d25acc45b0be91bdea6c933f04ea1bdc28c4b55ae5e26525a0cfe305be405a590c5db2f5527c669b8b4093d317842ee8d6491672e0c5ca839b116513ae1c0922713e227a434284eb17c614dc60349e993d22f146018b1dae0a2faa268c53f09a125ee3b7818b1fa913ae275897a82bb0574213841b1f7d2c6e314890893a73e0411348b397122e1c5ca89d3172119d60f7811b0ce9047e2679623023d13465e78bd715ce13445e647fb9a6e3bd44aa81f511661fec3f894a1195a3c5a588ce1f084e107490f4b0983ea5c1a580c21f073a4f02052c0a50edd2afe297853517f52ace44c9382955f5ebc4df81a900552aa61c2839f15512a6696a831b283929e61bf839917710e2e1c583a319e929762638a53a9f60c1a253c01d094e) (q (ReplayFast.packedGroup 6 0x26321d7c21909cd061e1d7818691e708144794a1f803e287a4d5c01f135512a62c084a88cf70e3433d4375803e0dd252fc01f1f9d29161068a3d8a7e5c5251ac3a90e761a4438f4a2198fa2a4c5818a2118e928ae3a1873d1add2896b838bea94171a0c2f586de93ef27dc3a587411b2d27de68c873d1a3927d630d90e893ab11cca5649b981d61242392c0ff00ff010c03f46ef88b600ba334c6690a6e14c459d46699dd635a2042c4052ef1015eb44950900ae01640d8407d80820414042807d2a5e25d402081051d3e215c9ac84bd0cd20ab4a1d86ef04e919a61568e970e4a19a2377c4e92d26548a0bdc6ef057605ea4b7c015091255dc26f495b9d3229940da437f8592256c637837f18b9256e1c6839918a9020621b8080928b2514603852b17c52516292896c853f027414f8c9d08b5137626e83f886b70d6c0174915820a0d8401746678cce2652483c24b064523a678d86d891bb24548774089875a022463240b586de311405a45bb8d36381cbbc437186aa498ca52436f8b760dba191c371230907be0f7837906460fe2352d71f17211a660f896488913280c3d443898d321a941ae423f8e561c8c244823e80d3076c1c48ec900d10c6e391831b1371232e3a8835513e9230e29689069157232c26f4019803a003413580188b7f10d42df484f865e00ba2d7c5af2df658dc5028a3c80ff0174216807e906b186c8ec479d9d3e4b8a3c3c05b259d1e060c695568ed3026cab54503937e015c00581e3035a140a3afc063251d1b26376838f20f916365d496a71765129e36484a718a105fe0f0817f0b191bf60398a7e8d9b153c2a68d7c8cd3006415345cb8aa2189c2e542e5803e0b92089c11313a9199600f8e2923dd18769868e2f036d0b7e8c390ef05be45ba302c1f3015a4e82300c6270c5230ca2d4cd1701662caa09dc3ad027620d22afc105005d0c8e19187368a933a8424844eb95a22b5a09ac13500950dbe1b788c289a31cfc298929a891f077c10383ad091e06d407e8870891f01640f381df040e0eb43c380890aa911be3328b5e882310fc9e7440f86920efa1e5c14309e2521218fc1fb09e61a3c1a595508633050c278917a85b71cf4a5f42b78c4e412a13bc34b109d05d60fc807309f61d1c1a5972302e907761f5926282631d249de8eb8823301ac01740a58c0a5dba03dcea10276082c1d680fb106a009e09d801f026223a4044813304160eb401380150302287c3c384bb06aa186c4ca94a511a60294ade402785460adc151820b075a009c25d8c9904a5009e00f813b0262009c04483c3054604cc10583ad023212f464c81dd0e561b3452f835d26720c7c03d8b408233007c09d813111d204641e182a304160eb426086690632094a0eecf5b0edd046604483c30546007c09d820b075a046425b88e9096a12c44fd89c319320f2c2c080b5ac6e1dba044c1050276007c09888e907860a8c0c6813304160eb407581dd0112005405b8181037607bc0a78a3504ee0d5c34d84b109be12ec25e92d90db218044ef86fb085e11e44b78995080e103410f82db16ea108c05a9048881b1e746384407abd656f4a6e824906e309fc82b4277829e04e41ae41dd8276007c09888e90546082c30f859503ba04e4556835c83bb082c1d6813b003e04c4474861f11be0f0c96c96830806101c243413382760eb40ee820b01f620d41518133020647bca1d878104a507761ab813902663a840d796bf02065ed4059861b212641dc29986fc835f040c0d2c61b132904ce0d78139034a04cc241848504ee1d7c5734133835e0d5c099819f833e1d24b09419f98061d0c602413386e21bf40d783570546148c1a8819f081a0494197813315c205042af4133835e0d5c1518523026605c409291f901660772206cb7b15ea103c60241338a4606bc1a88357033e04ec09983710546049419786fd081a2dec57a840f8c5224245f3440d84160eb400f88e903de04fc291855e833f30246018ba309f207f40cf937c86e306bc17f8357059e06940758371097612c41198105059e10347dd913321de44940278944881b548490d85a517310dc6b08912b0976548490a4277890a13420d7c13b0962148c0d2820b075a0b4c13b835d0ea20a8c07d8835035e534c0d484bd0c360dc4bbc971b085e2f5c5b8848f17a90dc610583ad140611bcbd8876e84ef0d541d682d309624b1c13b85450c3658444ca42778276082c1d6827685a706cc16940a18f020dc4050860b2891069620981a5096a12fc25d8ea1081e040c206440fa56a031c3a8971b1caa5de2206c41302762d540d24241820626520d2c4130276082c1d682410bea0d5c0d2827781f620d20d2c103082609042fa94d3020a0a8c10583ad081a031c61294d308263bf413b84b11e22121cbbc81a5080a17c4207827f2636108c7e3440fa10a108c7d3440d8c022652120c1052ce2040c3d0827f02d3186cae3413b875a002c00680450092010415183c30276103c24181690c361034ae94169881e3a8424181690276090409b8a4509a1103e006804500820a8c15b8169027609041e1804900160eb495a80c706aa1a6c11e840f170a04dc58d8a4508221b6425e861d1c2648b2208c0eb1dfa0fbc36a827325161dbc2758a2b12b616a46e88768881f0904006804505460adc09d92b506aa05a40068045056e) (ReplayFast.packedGroup 6 0x133c081819b268a022412080f78caa03dc09d4241981e0f4c623408981a6066c3678efd034a0a8c1d6820b0ea2034407d8355099e040c1388273127a25bc2448493011204ec32a8c7918fa31d44c48b02833704cc0cd80d2826704cc0d282a3075a082c069875101a203ec1aa84cf020619545c4825316fe05045b6826118ca50f456f87d503e21a649b88b8102f224f45c641a585460eb410580d30ea2034407d8355099e040c08286d50b5e0904099828f034a1dbc63282c50c7a25e2162cc371496109c801428f970a2f6c3b7839f18ca56ec86b4241875a16bc06986d506aa088e081810512f5077636a819b8206041430d8442823f01ec28240d3848217d40cd80d3020a01dc30d840c81a70a8c06882411266088c0cd811f0ea6040c06996351122221c419930903ba0a3c165943d058a098c574847b17590b2e3a98aeb08f62fc49db8bae858b50f49b6826104c60b1457188d517610b163a9810308f65614577428f8ea60a8c96c8adc83bb0a8c11181030bea07741c08b7283bb066c12082a301a224cc08f822301a658d444888331116229c3a1828f17ba13bcb16940303ba2e72147c223020617d41c040d38ea6040c1518bef16f62f9c1478af50c7e02cc44888c31066034c5ff42238336090408f810301a20a8c2ef85db17de2dec147822312fd0a3e3a9847b181a4edc5db42239a8e1d4c05988c317fe088ca1e87d51066034e069867517ed088e13082632b0a2eda0cdc241023e034415182cb06da351c16280b30c4e066c5b88bd9118626741478891110e20cc9849441287a10f41318bab0a7e1c3a0cdc3ef01a209041b682c51a8e0b2c15185dd185607c41118495043e0e7409593c10f8e1f243e1878b0f3620cc984819b1de20724128816484470db408181051a8e0b2c05983ef0c36088c83643ef820a213a1b6c2cb0482040c2fa80d1054618fc443930906da0e0605983ee86db34f430d8c23212a2694a1e42cb820617d41658d47061f186c13e42cb848204142fa80d10546186c51582cb167e2be45738381204e1f341249162859709045158103023e186c3a985f501a20a8c13e82c50c4e19044488833059630ac2ee8b7085974db42a0828e858b35442ee8bce851f145c5e9427da462425413f91628483040c082811f0bea034415182c5048235146a7828f05962cf430d9095196209f491842cb81660b2c83a428f8546041408185f5023e0b1406882411a9e03543168bd71a8a0c3c12b8251051e5bdc3e7843f0f8a357c46a8b3d1d8a35b2187cd4506da2cf430d8fa71962400c13ecd5f04fa0c3a1b6c0b31f3a0b2e1d18d6c8483041408185f505963654604807704820db459f80b30c363e9a1b6c023023d0b2e15181050bea047c16280d109f60b2c5f6836d0206186c84843ef8c3642521b6c62d02062f943a980b315e611ec5da8c0b2e161cec23088ce859713ec08285e107dd0b165bc8c291882178403b82418c36409a08fc48701a3186c24181050546082c1d6802f05960d5412080d1018e0414081876f12f6122463540d18546034430d8241020a00bc16583550786007c081820b075a0db43b782c50d3600bc3b78477023e101a165c5f5020a186c24180fb02060a8c10582cb0481127e99c824088f73a5c099894a88f30d5c284444386aa25ea206c5df204d0fbe03b901c85974ad499c802f075a1dbc111897b188a251a162c2a308ee0414017835503160d5c00f83c301a2120c08183ad0266031cbd98c4b023f047c77e965913f9047e2e888e881a30a8c24180d1023e2f32068c61b0546120c08181050abe088c06882c484470d5c1a885f512f5047e5f18b7317ca13dc77b40d1865e0a8c24180fb0206041410583ad0ede034439696552cc218bc08f94490f5204cc5f18bcd17ca02d409f84f7146215e2068c2a308ee03ec081820b01a20b2c111813a823f1dbc39696550c5e5124622811f07de25ea165c3c3090603ec08182a304160eb4ac4847906de195416586d51cd62c8c2e8861b1f590b2e2fa8d47186d0b162068b86816b0f0c10594a926e60b14165858103b60eb405a43118546082c1d681db047b3194129422380f6009e2a2802681ef0b3c1e182a304160eb41aa94d30daa03dc081802681ef0b3c32a80f726e611ea07bc0f70dd1049e58f8abf047a2b444e581f1065e33fc67396ab0ffa1f144df8c5906a632dc0a08bb303e20cbc67f96ab0ffe1f9c3c58223024e04940b2825704920c5438c8738824f31641a98cb702822ecc19786ab0d0e0c1c15794fb062251b4189822904921a4c2218e211ff6049c24f4ad1976608f458f81f1065e33fc67396ab0ffa1f1455f821f137f4f04678423d957e0d5c1aa8c591766087c58f8c5902562ecc65b82a3183e08ac877909f137e08f255fcb1f073a59f4284835718b11f4e3a187d2955b16dc20d85e6940303fc060411581fe2802089c115022602f2500c437107f51eca8481390a051eb63d588850f5a0bd4326883f1d55037e06f8a0085a754bc1694503aa5e140a207c1fb081d29ae1d18f6a895316242544975aa5e25d20f1c1e103c51566a97855893ab3274653431b8e620c6a040c1050101263621889d4806b0f6401a4967808a02ec0d6952f12cd220e16788828e6b0ec439a48cd874229aa35bc2cf1199051e2d5814689cf011435b42198432)))) (q (q (ReplayFast.packedGroup 6 0x28e468240df865e4cfc13a92d90376148c25d837f29ba32d4b6a4027853e037c14f860b052a3ddc01340df8dae54bc17c81170636037c3938a990a010a7e17c829f070e54bc622978f26dd0a7e1e08360804f54bc36b82f9054a0a7c01382a6870f125c945427592b209d21c2c1fd03e22d221c0d6ad0bb61fda1b8c34b2cfd0db696c848c86231b0468b40d38d365222021c04301a50b2e30d90d6858b1b549bc42af8b5a170c21585f0853b0a9403482a6851f425c91a827f22cd0a360568af2850707e49dc9484845b14b41164273a4c656246394263840e0d6212dd3bf1bad09063a58e26847b42a413c90ae8457409493e842724e9088e56f807114d1082e03b865c83eb0f2402884190ead046e2fa811a83bb046c1d683b106bd06964aa8bda8277081c0da413383ea023a098cac11d9e29fa093c75d0af5047eb988a6c81ab558ca0e933e81a7017421692d6816b03f43ce40698c36034c0448485020604140348435085200bc05a899506e20d744bd81271e5102d608f810301f6034c082808900d200bc1e18027086a02d424084850546082c1d6876f132a110c4bd80c3188a199c46989af1b76250461b8fc701aa1d2412887cc823f040c07d80d3020a0224034802f0786009c05a82a304160eb40d784ed0ede319408f812701860d72093c0890852041401783c3086a16ea08fcaed024e2e2a068cbfd2b0a2ed2034c2a30206157c07d80d30786009c0348105184e318a034c069020603ec069855f0786009c00f80b501121204242810505460eb45c380d106aa047c79486b70ede1b5478d84010875047e5f281fd03490346034808917ca0a8c5b9848117ba040c5f38273138250f2034c55f016a034c0448481090a01a408f835501a2321c63f84951b6207f409840d18112120415180690abe047c1aa80d1020603ec06983c3004e041410583ad043e1dbc7e38311188a30dc1288ee311ba08fc14e831d1541047e2af8069044603461e180b501a6022424080fb0546082c1d6813b06ba133c36a80d1190e31fc6088c490e925e92034c10301f6034c2af83c3004e02242408485020a0a8c1d6811f085e012c09d934500d204ca09dc0d3011210bc08180fb0786009c24084850546082c1d6835524c65e3c333863906de4de432a4133803e0d742f585e9026626643b741338de6223c89b411f81120414151843b2b123f5205ac105005e034c044848501f6040c1e18027016a2e3c5f1811f15e2049e1ce86f4823f022424280b517c6040c07d80d30786009c24082a3041611ec0de81b50a46061466140b5820603ec06983c3004e022424282a304160eb405a8c2d182a047c37a823d15f9047e1ce838515fa4dcc60f40b5820603ec06983c3004e0cbc0448481090a0414151811f1b4a3244314821f024e0d546d387d30e86177444588870f76229c984825b2e3a08a409d8d9d05060a3475e839d016a399a093c089090a120408f80d31922087c0818cd30456186c3b7818b21ed047e08180fb01a60f0c01380890902121408282a304160eb4093822b023e09041aa81dd099e1954626411f8416363c099811f2e164dcc67f42418c5a04eca1e9309110e3ae47528dcc827708a41308e0b0c2a1dba093c62d1de25bdc3e793090f8a221c08180fb0112121406981331d723a940938d93087e3712093c10301f6034c1e180270416049c0c281b4824f034c0448481090a04ec30d8089090a0a8c0698355127a049c1d6820b0786120407d84cf19be32bc1c382b1238904ee24a8b6f16022d8a099cd8f087e37044fd811f9956082c5b0813b14860e74059902e81a7022424084850546034c120811f1806369461d855f06a2386466d411f820a04cc082802f065e0904069808909021214151811f12662fac5bb8be3174203540a0899d1116224444387e710664c24885936d051a0abc5fd8263283a2eca08fc0d305460224242848104820a3c348814107520cbc3a186ab129e222c44387e7023e442c61882af0aa2189c43a86e5058a307ca24861b2f1e088a162d4e5187d0a3e6668cd31836189c75c80d51122221c419930926da0a3466b826104c6561465b42738c4e4c24443899c8483034c0448481020a0a8c0fe950709f221b4446824104e60b2c1478c2f184219ec621428faa0e219c984943d04c62ed414782c4859735dc6d6867b19ed0b16a1e8263026632e2139c94f03490906a83886d111a219c416930909f207f41948241129e0a3c60e8273199d0a3ea83886b114e13e43a292370d225ea4a554273aa0e219c416930910d61f9c1398a4719aa4db466c4273ab0a507413082af287a580c66a4241834a2fb45bc8be5287a4db4130958517f9069649996a483370984ac240d3820a034c0cd8089090212141518be71812301430081fd120630320cdc105026602242408485020a0a8c0cd80d31b9230f466e8da71b9a03544da419b81121214081819b08f2148cb4986848337022424081050546034c0fe819b188233846d58141067608ac77887d10faa1f9c43783150e1a158a0cdc601276104ce1a8802e823f4c243f1833c81a70d5c0174089811211e406940898abe066c04481330546034c1aa8103020a4d1430d80771f8e164c65a40f78206094a013c20b0276009c08f40d1841603da044c133034a0a8c1d6820b01a61d4406880fb06aa) (ReplayFast.packedGroup 6 0x2b3a0a3c03d0eea16cc0cc84130a9e152c2e292f1253e12cc4fe84b9001a004415586870daa1b4436585590a2e536447d8457133e051c04283270b725b6c5f945b9807a16e49e9815515fe3b72155c2ab0331171601e8775097e1ba425c861b1cb63d5c0468f848af71714b6144618e420e1a0ccc1990ee910162a8854d0a7e2ce46a68d41090602bc55841998ca600f425c81bd007a16cc37494ff033210a421a84b9096610146ed8df11bf25d2c2f34405880a026c0ad8f368137026c0ad881b2e9a3d72202c03d0b6615342a7854b1c9e391472b8e531c96026ca7a84611036191c71b884d02c613f471d86ab05f61a2a0ccc03d0b6653fc25c83e909660044202857b1ca6066416544618aa215340879555238e20ec72288230f22391c23097468af706547b7815b1c01101601e84b90b6615442a6854f0a962cd459d8b37167215ec20287910bd9194e01e86e9097e1c32301c4bf1e2901362a8854f01360fd46f6804d00821a4a2f3d503013638122cdc4b7007914e625e803c87df195c0879546828b029401e40538842014a08ac41700af1b0432940438c060fba01ec0430c3638ac30d8f7d022a015c30d803d1cb61a640a288510f5e186cbaa8e8e807b1a6408a85e707c6186c704872500790f8e30d8f42822b00f49c2861b1f11015e01e93850c363e2401e811500ae1d7430d86992e9e20e44258f7d028b153c2a5859a813715442a7973e80af186c7b384b5007b00f404d861b0eea00c437a814500ae5d647ab845d07c5015e02b861b1f090f8e34c85a307c6203c431861b0a9a152c29c87011e1d1dd630d8f2a828b015c264403d8c363cac39c861b0d323824747803d028a22c47c4409b82061bd2049c09b0132024a02bc61b1e56015c39c403b806200ec6ed405780ae1a6430d875d0062108c0ad97512eb51d7630d8e088e73186c7be40578c363df437a80ff2b6e015c393c61b1cb5015e34c86f501fe186c01d814500ae10e47c446f580861ba630d8e2a8b371ad421384fc8af7527439186748ae715342a7854b2eca35fa02ac5510a9e0152046c08d0aa215342b940438c36010c7be457388c25d0437a40438c3615ec795869900863d0c2b98e090bce3e242d6859a8bcf153c2a5841b0e4d15ce30d857b1e56010c7a186990aa2153c2a5841d00a20fd440d884d09fa1ad40ad8f892a16396a021c61b0af63cac3c88f570ae6010c704459b8c3615eca7f8f2a8ae7186c2bd8f2b0e72186c2b984271f1216b43744573811a186c34c85510a9a153c2a5875d0b3616b47c48e8f0d6a095c27e8849109a4a8c440844d0ae6179a3afc15b1cb51d7630d86e982b64b4c72d457b8e72186c34c85a3006e3df40a286e91f123d5c2bd8f432f0210247048f6708465d422bdc61b0d3210542bd880925421a143abd3a91c1110262a8854d2f02170c2398e090812108c2518d4c8e731ce4209861b0d323df47958429086a10dc7a18f891c12540c2ce86b5254221f455682571d1d1ce630d8699006e1ce43ab80370826186c34c857b10124a847c48f4308721a1470445ff8aa215342a785ff1ae11d5e30d842f1f121a6401b861b0e7305147be47378c363d9a393c6b5138e540a049ceb501263c6213cc2791cdd05162a7854b02891c3677d827f1cdd1bd62a6854b08c25d12377c54d0a9637d470084612ec11ba622f89a72e8d1b069669502828b10840a2857a84f33ad413c8efa8d77105ca8146998c363e3a349c43925ad1a162a8854f00a210641fa458b860e0c241a9834288932944923429f8e36112468c416780e60a7c3ba816688931544688854b1a2e153c689847f1a0a153468a81d30b162aac48084491a35162e2a88d110a96120c68b44498e9e19d21e8c59508910b5616a83d10842162a1e8c3d1083a106c80543d187a248e20b6c07303f221ac436878b0eee05b40e6829e8ccf00acabb4665864640d2331d0e7084e438232dc8a113a50d9e0bb83668c830e7431ec12b0595093e31e88b8848f093c1238255232d18f631e824704aa4152127d163049e43da31ed047049e40d208dd52f0235044ea978112868754bc1a141efaa5e07ba31cd52f2c111376a9784dc80af54bc02b40a1aa5e0282316d52f11551856a97875e8c1354bc3324601aa5e31121b7d52f06dd0daea97836a8bc754bc78d45d1aa5e2aca2e3d52f155d1436a97850c8b7754bc5ac42e7aa5e0b9a273d52f09cd16bea9788828b2754bc39b41b1aa5e06c2224d52f089115e6a978898802f54bc00b4559aa5e3d222abd52f11e51556a9786088a8354bc5134517aa5e2842282d52f1eb51406a978f0689df54bc7c144cfaa5e155a244d52f13c911eea97865a88f354bc50a4477aa5e2812031d52f00c500aea97802a88b754bc4384447aa5e171a04bd52f012d110ea978662888354bc35d443faa5e3aba216d52f0bc510aea978554881b54bc22d43f9aa5e237a1f7d52f088d0f4ea978440876354bc1fc43ad820a4e0a1c3d48909462182122d52f0436091218dc0ad16790a7e0fc9416832307fc15b414badc62f6c5e6853117a9045e4f88d371775037ea9786ee809354bc013821b13960a94149829106c20d6436786d708b63af419686e50c1e077c0ec814b0ab2186c06f89ab04d6064446d804901aa47ec08b94dd2bd65744b84411792ee148cae98d4918e2)) (q (ReplayFast.packedGroup 6 0x17cc021859881270294049409b820600da049c7571efa026c04940a5812610e430d8f7d1c12026e2cd875e8127000439b408d9032208c04992e280a737b425b815b1c810136026803d0b664b0401b404d886e00f400084bf0966392c7ae815b1bf1000601b803d0926013400085b3097e4b0472794ff0826026c6fe4001809a0004790404d800200dc0298839102e015402680a51c823a740ad808d1bda540c01f80ff00b6205479340a580a620e440b8037007a16cc9c292c129fe104c2f3404d9072205c000803d097e015474e808d2a060134793408d806e104c20e87871bd9014e00085510a9a153cba183ef093a126c00281090aea191c1fd881f103620643b2884d1046014c20d80a5006e011420e803d097e3b0c049808d1bd9029601b8e41270a395a029c037007a153c2a584fd00a6390471b85b3270a395ca7f86bd1bb638ec3eb82fb2ab60c2c02bd3111c69014e01e84bf1d86000e3dc84570a7900062a8854d0a9e014c20a8001093a126c0018166800315442a78839107a205c40783f307ea15b4000405380ae2024950805280af15342a780572e860fbc24e849b000615c41f08413083200dc01e8e4f1bfa3b3402292d1011b0bf4281821c80af20e440b80538d0a015435d80371bfa3a9c7ba84390f0d00de0a3814500ae029402980371c9e5d0c08a88391eea205c34280551bfa3a9c7be84390af500de0298057014a1ba40a380370aa215342a78415011a127424d8167800a15c4a9a83f4811b051c02b80a5082a1ba401b85510a9e20e441e8817101e560c1f9405380ae029401e8053095e05140a38e4b1eba056c08a84151bf23d8c21c816680af186c7be861b028a396c02b808d08e6014ca7b8567088e186c4c6815b1c110296046803d014a3d0a0b3c05700a6159c37492d90809014e0468145028e014c7278167084210542118e571c8a5e046ed4167832a1ba40a3814500a6394c23181670a9a35020cac14500a602340ca8e5725e6396a0cac6e9028e05140298e5308c6393c0b3808d00ae15442a78421032a391423084731a95014e0298167811a015c01e85510a9e11fc05285b90bfe194c6b84053839e014c01e80a50119014e3748147006e15342a585b91f0a3df47c48167101a014a0e7c08d028e15342a592f30b723e147be81670a76217c4318837101e5d0c4038f67082a10247a14195828e167c3748037082e1b041ef408d8dd2073c29c81952e8e4a8c4048145028e19ac0468e30832b073c29c8145028e1ba42a6854b1e9e391c0ca853b10c6203c3358e76839f015c29f86e9028e1ce40e7845f0c363d5a0e7c057028e1ba438d85510a9a071c0e987111ae6151423f8483080a362455e842108464e8a02bc54d0a960a7c02b8d5d028e1ba46c38463039e0ac202bc54d0a96015c14f8b5d0aa2368437484810556361a0e7c54d0a96154414f8da108e6153c6d78147007a104c1b384af2ef20c9c97981ce86cf3cec20a8f6e85630a7c02b854d0a96361c2a38538853f015c37485510a9615046ba829f09021f9214fc54b0a82153c6bf8519053e148c01e866d0e361c5c3888d430a1612bc9ff92c719e233346c9838f0e0e22d445e87f1111a0d9c1588c850d0e3644b1a8d8e8a17152c2a08d430aa235d42a78d7f053e1c6c388850b08e652d466697791b22363c2ed96351116588445395f08a83146405986e88a330a7c02b803d0e3615442a7854b16ae2d44491851914e212045b08b3b095e517458b8f0516c61a0cbbc9719010a11cc4d145198dd2152c02b80b116910a7e2a5829f00ae2d2401e85830ae614642a081668b07152c14f8057169200f40528166853f00f429c80a50b71059e0a286e91cb606547c24057828a06f430d816700ae150c0e7c1470dd215342a58d871aba117c7ab84731e8610547be4057828a051c2a1975f1cb63d0cbaf854b0a9a153c6d784130a4600f433687170e22371425792c72ef21c0c02b8cd7297a370a0b3c5510a9a152c6d085430aa2152c2a68da1030a0514519848c828b073c0b38145007a153c2a584bd096e14e428c851b0e56077ca448d7e839f059c0a2803d0a9a152c25e85391b0d059e0a28125028e00f42a684bd096e3a8429c858308fe120c14f81670d9a36246a092c7039e0cdc66541678a9e1c3c28c84610e4234fc6c081671575160e0a2803d097a14e42a8854f0b0611846b84583828a00f425e85390aa215346b94539828e1ba422f84631e9d051629c81450b72049401e854d0a9612dc2e286530b0611cc26f84e10e56077c28e8d868b0714e40a285b9007a12dc09285c50ca615442a58d74839f1c6c0e381cf0b061084a1446538aa215342f684731ae6118633a872308c117b626f8a0d09c117160a3871b0aa2153c2e28ea11ae236043668d1308fe120ca6c8d3f1576059c390874f1ea2360cbb487ed0ce1059e750854f1a261c6c0e381cf03a64eecbb487ed27b610840b345c58a9e152c6bf45b9828e1ba42318f8488af00f42a8854d0a9e152c25e84b729b24b1c6d78d9b08fe354a0ccc05d28f50236742808d1ced051e0a3803d0eea16cc0cc84130dd253e425c84570b723a2413f8f0a8b7300f425f84270836376c6f887910ddd115e01e85b3082612e4a7c84bf1c9e37f47b78f75011a107c7a587911e6d0c9e2a6854b1b865dc46e042ab815e) (q (ReplayFast.packedGroup 6 0x2d1427b8b330332246434d8385065e2d2c3a486430ba62d3c0e988c90ac62c9c4348357113607fc58240bf817e03140e784f716662d2c313894c83ff1d4434d86d90cda0c120ccc5eb0d060f9430d85b4817f2ba40628b4b14de2d340e784ed168a1a6c27b8b330ab605ac197891900e202fc5a18199019e2c9c48587510026074a05fc071018a2d2c5a681cf09da2d1434d84f71666156c1c296430926128c5a380bf169d073e0b5832f018a073cb538b2683ab0a8c57d41cf82d62d345748357160a186c10f9158838f1d44009869b03a5004e2be857f002505ae0e381cf164e2d2c062816b162a0cdc1ea880310de1d34599855b070a1d245a6891909da2d1434d8a0b0ac6074e2918083070e128c35186f2838f071c0e7cb4d0a122d343a8816b162a031453780c1039e13b45a2869b125a13dc370867d0a0a1a1c5998b05048a0cccb6c41cf818a2d2c0b58b1502821d24574833b131d05ae0b5802f0c3604149878994838f031459396a706922ba20b5c0c50ab60e145a584ed09ee2d145999263258e5174a9d83eb09262d1c5a18b4f01061bac31394cf2d0e575443340c5969a2d245a580c515d205ac156419994de2d2c3a5878d168505ae0628b270e96103c400888d090a2ccc7608483168503160b58b4e80032d2c23f8b4300020ae4593400188fe2d0c313873d02d61214b488b4d14de2d1ca5f80c50dd622341f5800124c62c520cacb4d069a3b8c38c86270d8e2d0c27c847f169105ae30d816b15d25fcc7b88b0482d70e7cbf98b0482cf059c27d85db0e8658b43628b15169e19ccbb58b0482cf2d241c2838082c70d3457441478e8e13ec0b5414595be29dc5c88b9502de2e3201cc6b500720bd44e794390f5615d444294fc824710bc2fa411587d647ea089c1ff045d043e3fd937e821314c45fd40e98982110c4e1405f80be0a5c07440a5a91212bc1f0845521ca204c3c280a481ff03fc2118421204d03fe926842720190296096815b02163f9a04dc51f2b49024e100874500e213e41a693cd293250bc38e81cd0392522a046c101054d01f6242808880f31b541b04067852609ba032c2952ca900060008a3480c300042fb405780024a9a02ac00103a9014e000877c809b000438f40438002225201ec00110f500ee0008878806f000443a40078f3224ea002c44924e9000e1b786548003010c000842f0b8600f42d585f08003000c0008f37000e000c01d80371eea0014740403780063a0401e8007009a01ac0018079006e12bc7b74037809a000c777803b000e000c01e8f75084a00dc87582e9011900de001803708ba3d2c3b48f7c809b00ec00380031eea3a040268005884a0012026c003007a023400188c503ca202416782dd0f623b340df812306164c4475340078006001c6fe403b800600f479085b30006000401b8f3700763c82001c0070006056c3ae4007806e001c021c00107c5001e07f80428007000401b803d0006001c7208e450b6600ee21492c0800f000c0038037013200f425f8278800f00f401d84bf007a12dc0268f1d059e0bf417f8ec31dc2001c01b8045021e195c1f788410fbe0af4186811300ce3a72026ca2f006d00ee0038037003e139a003c0010c0600f2001c03d000612dc3934003800200dc0018e450136010c0018e4b000239142a7854b0076376c00384231cae014c217898709f9001e0018ddb1c96001c0b18e3a808710c402e9688800f00f42a6854f118a20243d88837093a0fbc0848e370fae0c2c18b8056800700dc081803d000616ac021816308460134000854f0a9653c4404880f254620dc42684fd0d56001c79985c32a99001e00080370aa215342a7849d0936001c2bb8647089a01547728ee900c21bea02ac03d05fe4e02001c04302c6108c0268003006e011401e85510a9a153c7b18ef305fe12f4a7881e310124a8c41b849d09360fbc00381090aee3b4cb20844d0a7a254cb958f528087000c000809b00ca010c79f843100a9010e0328003013610e402140658006026c0008e051be210bc021c001007a007c02a8e051be2170c70495450085018600a806500c2259a02ac83f006d013600180010a9e152c7448e731cf610bc2e1804d1bbe00c4211805309fa1aac2f98e8e80a715342a78849109a20dc407849b0ae20f82026c001006e03fc73984310331000e0018037007a013417f80fd00fa4c3a026c003006e01142818f8d006d000e210803d009a37e46ef94f1101220dc1f780031bc90136210859f00620f84404883702c6001401e854d0a9e39ec734849d07de0424731853d08ae1f5a002c59f00620f84405875b101220dc01b80a90e3615340e381d30e22153c12b8737093a126c00285752a6e4c7c2f2400187d60004026809300a6015416a85e7254220240528df9118a3d8a052c59b00aa014c01d8093009a0fac16a85e7254220241f0859f1eea395c0ad8e0480ab024c000803d00aa02947b184b71cad029602986bb25422024052841500020454a788e7a822b014c05284150d764a844048055007a12dca788e30814b0154000803d1eba023625b8e4e80ab014c0498055022a3dd202ac053012604547448053022a1054049803729e22024950805526523ab2029c04d1e4200f40008f1d00a6013479080931e4e106ca81808d006d024e01e80a50c2e024a021c8eb0b56) (ReplayFast.packedGroup 6 0x4b64b4881a5167e05bc5ff426d8162351a10ec21d2e6e2e120fbc3a303ee14d49d8871520f9097e30d80c120ed00ae23984870a2653dc2b48567005611e201bc037110d0976849827b235d090e305860f0819059e99681668483498c7cb4221ac2e18bc31988fa83df2f8c1a48d1682ab3a540aa416d89ee05b4af04193884e527a0bbc73d0ce6064c9e5863b0e2605da0c9c6730e321c544528e6082ef4c8c382413391a2230435440c59392273a052c2910539020631f877b11fd017e02d8080806b4aec014c8b1005d001623f80350806100400297150d0619f434d801f095e166427189df258e079c47285e325261dfc14e40058052001413c84bd059500a601a824508fe049401496fd1c5e5ba404f84dd1726159c26c824080ab0b3c1ae402980aa00a401a8429000a121430d83ed0a8a030202ac035000a10a430d94dd0053049401a843104b9001601a84290c3611fc2188245000a1d4c75092d9097a017caab8c6329ee38bcb74809f09b90016002835f0aa500162a980350852186c201847f13be58a4218801f048a104c0a786a7258e12dc2578ea100aa06340dc861d0302060c47882c918b60dfc01490e5000a0bec0ad80a52019015696384af0ad61c8475084b70aa600d42188485080603044e88b1905820bec1ba8272806b0a04242801f02661a2431684df0e621cac2f6856704de079c0ef92632bce298c01a82fb059a07bc995825e806b0a0424281330d1217b425e84b90a8a5de41379263048a0884aab800103e2007c31682cf09be1cc4395868d0bda148c351814d027e19b423f861b0996104c14f861304c200d486d91cb239a0154136907e80ab000432b80c529de0ea442087df057e0d8c0bb8d991af22b0c4b48cfd019e01520bbc1770cfe365c6c68d7b158a1d0c37885ca806b00d41ee8809254220dc12189c50556428c0c99128855753bc888426d815a2b045618abd158a2ae455287430dd6189c1d4806084870b3ca9082430bde0a9c136838b064647d4477429f88fe186c7e542218502091423f822108aa1a8cbbc85ed097212142228e9f087508861408485003e04cc344862d09be1cc439585ed09721514bbc86a324c6186c3098445082610ec97493492b7a0b3c11095bd29ba09fc7c8866484430884a90908482670a042f684b90a8a5de42429263048a11fca91845302660ad430d80c106ba46e2099c2810bda151429184850cda091423f8132850312bc13ccea11fb509be27084e5095e261212fc26d0551097624282ad00bf017c34386810d12186c3a98ea1090a4b6425c84af003e000435185992656097415382fb118e0e2a12ec2cf0bde338a02fc66d048a11fc02f87531d42121496c8523026700040f881331916321c641816f152904ce095839d026636346bd8ac502f20972099c13302f21c2c39e8ac11aee097606789268267362455e8d73015a26ca02fc47f02660824a698545090a0974259865f270210ec26c835b06c24b6caca81bd00be0f4212ec545048357042f64133826612bc96381550a4617f4000866d048a18f46308c8b0772320a099c9f70bfa0004336824508fe04cc24297150d36076427284e307d6100c4ef849311ca0cbc76b890d04ba200c1208d1d1a2a2334630425d8c4e00043cd883308e23a8c0e589bb29062a52099c5fd0002091416589f70256097c6308c8b069604cc3fe889b0e8e0e6c12e834b03e209146c4826f1a8211fc15b8d7284df09146c4834b026613ec590425f831a346c6cc8edb24e61ff444d8d8b04bb14bca3f42458a7e1182105c65d04161bf2117d32d085903ce2d6843501e653e401741ffa06642a413d90ae81e710d42fa84350b5a267c15786d70daa07fc1f4800d29f24b4c2df8efd053a037c07984590c22145437b8cc081e7037c14e85d301e647eca69848b020e03ec0448a4500060a8472889d11e4632d4459421d80ee5ce20ffc4351e21075607e845a821325145f081091801000e167800305c5074e1e18754839f494c938841f2035071e17990a883330bbc17889f4832b243c2b24167885a111c21d41639e52216a076ca79296d03163ee973c80ab05dc02a87f506d1005e00b824280ff02b414080ed0f9100e6062843702ce12cc0b18195020a27cc94f85b1241a1e249038039083601fc8fb41958b6244820b5c4372751059e21b810513e64a7c2d880c524024834a8081630b3a53fc8908789139e1eb4371416382323fd42d8920e818b186c86240bf869a0d2c5e5400180022d1405f84f3017e2ba45a58001168a0314bf88a6e818b2d2c06280bf00022d1434786ab15d23b8c36388af100a058c0348b2682c70f54062c163017d00060628b27017e0d2c3a381fb077e000459984fb16422d2a062c0c5162a000459980bf1696058c2ed8167115e1ef4574807704be097411497a1043e2c12062c001017e1a4459984fb067e2d2c2ed83d70d8e29bc457880507aa2c9c0ea8b33017e0cfc5a584fb0d22176c36388a30fc64c2419e8ae880032d2c0008b49018a29bc05f86ab15d23b8c049400180022d3a062c0bf16961aac06284851692541c43588a715d206543e940c5817e22444379507090a2d2205fc919169a03142ad8b4b0e92073c1c284ed09ee2d145998ae9017e2244449886f100a4c7420781c7164d02fe05f8b4d018a156c0b581cf09da))))) (q (q (q (ReplayFast.packedGroup 6 0x300c14183e683232f9400981910c3648b20c8cc0b076a0e0c0c88183176907160e28bb503f6302c376838318162f940099420850713e414141c5838a0a0e13b8088838b302c1a5818303f60a0c09c963f038a1b9429183ba85070d2c3558b910ce60e54a4b87ff0ffa229c44d8be5002651d499e89eb180613ec24282dc84ef09dc2af409786be02245eb85f509f6025a13bc277065e12146018be50026232213bc32f0506120c5f68be504ee2174a698a4515e6302c3d98bfc85072f5c60184f7065e5a9c601427783f620141df8741181509660fd8957011d094630788108387265474c81a282ab0ae436f8088812f025c0aa82d08373006c022943a836f14dc48d41a5936e23fa0cbc25904a20c520bbd3a9005d02fe016932a8027148c0098ea1017d004e00982ac805b081c0c2802d10ed04260ea802e817f004c29180bf02120ab40bac185040e045e43b81d5040e00bc016c0450371004e05f8523005a04240c2811712ca301c0bb806903222f2c0ba95491bde02242518f8b0d461c8400986f282ef301c0fe8c0b17b613dc0ba900905462df20bac1911a51045e0168109017e148c2988117030a01a40c8411782ea2f546018185022e02240348bc503f646844eb97070e321c543ff880117d61dac3c58845111a18e4336863f027e174c4958bf3018e1354269841f09264fa428e832f0db5045e0ba8bd518061cf40c286ab0bb6045c034817682eb01a46018185178a06440fd84811449045e04482b30ffe1ff4422889b0616536452d87050cda258c5c78139098900b603e80bf090a534c044802d18162f2c5ed81a5032d00b605f94d30112148c242807d031a14ac0ba8117069606dc122818503220acc3ff878b108a229c0e18bd117ae17e471981430d1e24a4a64929d1bae00b496495732589070e15987ff108a176c5fa8929083e58020dbc2fd17a505d6a698089090a01f40ba8bd317fa2f0c0cbc4fb04ed05d6a698089090a01f41228185032205dc39d82b3069605d43ff880117a22fd4453888d09f6530a0bbc1910bea02241028bbb178e05dc09c81b70c3602a4180417781123d040bb8b82832308140dc81390d3d05d64568113824a5dea05fc1eb022601f424280bf0a5614dc57782f315e62b945738a4509e23bd413b8088817f07ac089848500fa2bdc6058bcb0a5a1d2c0f88c0105d22914044868f09e602fc0d2957f032e5492089c1eb0a46044c57b852b15de3a840ba411383d6148c29b852d15160ba460081f3015e06447508bcb13ce070c5ca82c3022616441db41918a4602245458ea11796279c3a393fb2e1a033c4008bf1111a11fc60581a50c7d05d6572817503220d0419b8adf05862b820c8ca6709fe0bcc57983d503221ffc575878b08fe0f2c573417594ce0224579834b02ea0644573847f15d5070e5e584ff05d22a2c1a0828317e2538c605411397960b3c54580cf17e20c3408982c30111044e06580cf06960acc34784f312521ffc40181132afe01cc42281c3078e5802186c5910507050c5e58a8b08fe2f6c60584f105050c2e24984a329922fca182ccbd178d0c062ed810321290bf62ed8bfc85e72bb41228aee85d330041228bf885bb2f542fc824517a50b562c0858f0b1257341d742cd8786272a06fc6f901bd0b0e34e868706a6535a0e1c8470ef2134c0e681c301e109e608184830c3609e42fa82c3161248c4801825722610b0e2fa9231084e158213cc9d909f62cba04bc8b706be0b4204ad78f0d4101160819757008a06b404b8095257602dc04c81b327a60b242464095816e06b404b8099003e06cc161804527a61234110873307fe5004164404584f202dc0d68099012a0054022848d02720d7439a82c9821a0a7213cc2c3036609e2161c1b3058602dc09c854906c10b0e05b93d309210af601387ee84bb09748af42b9a67628641684281897206f2009c5850025024e2ee809283b31d0c4a1414d829a0c020bfc1df02fd02760ec828080cf027403342b5820a5c0a159c1fb06e109ce0f082728563165c25441e3808a078a157cf250b5d02860eb80a0855711bc1d8429f84ae1262123ca410b250606123878882ff06040bf428183ce1822051c517014509ee16189da843308642e7427383ae0daa10dc21b0bc509be1a18306833f02b454a4119816202cc5394089823230140cf826f17ce09cc57a80b3181207c4606861b074614dc39e8e7f17fe14fc8498089018109ce08c8c050046067a137cbe7023230140cf875304de4b6457a426f823230140cf827316f60a8c5448c09016230340f989b304dd09ce08c8c0525d61214544419f979230341cc827315122f2408c8c051812067c159826e84e704646028485033d09be23f8bee833f2f246068399033d09b678991a0833f2f645e48c090e96046460281fb251a200444691a10c7e189c0cf8bef09062a220b6c7d92902072c3ca8868823304645e48c0d073250542988be6823330345f38c0912c2257c39f861b04da0e7c1c68495176e0ca45d28119065e07f40a0890303da1c6438a86250c4618a4435886d0e522dec3f3888d0cda0a8c189863f0b422a24327816d28bd04665f385310e7e302408c82a312622dea08cca8902324a62136cbe70a62302403493d9151107b639f9336833f067c13781ec833f176c0cf8c0504da502a137c7530bb6) (ReplayFast.packedGroup 6 0x2f67b4869d00f2535a05dc0f309725d7204fccbf24d10076a7b851308aa4cbc04f8b93002a0074155409b80fa0a9405d8103020a01f404d84850c3609e44ca40bb820601f404d855f1e3e0d8204dc09b020a040c242807d090602ec106802f0e9e4b6430d80bd0b9e057c06c80c102d21e8413f967081b316ec1288666817b1d3c96c861b04a61b9cae989d9196a2c2205dc105041a040c017861b2e2a1d3c355848500fa120c07984b909763d9477c975d00660b3c22092d9095a02ec37380bd018209ec32680df02ba03648ab40df8b4a19dc7ea889f0f5e196a060cfd5161102f68a981cf24e25b2c8c640bb83fe5a5c0ad9578814307ec15b409b852a03da04cc0452655022e04c81e9054a32741e183b080f707ec136402996d20e5c69c4027805201a403d86cf06ae0d54013807901e61d4400f84c7037e022c04d824304e20a54277409b813603cc013807900f6132426383550c36007c1e082a70c2a043405080c101762e4c14d850d2a2a02f43b740bb803e131c060810d0992047450181510016545405d876e81831294b4186bf12410286217807a81370d541ab802700f203cc03d84c7037e022c2f481e102420a9c04d80a10b1e1dfc1de850e814303cc03c802706aa0d5c03d861b098e06fc045875101360a9c367801f09de18dc24692d9069d026e1218a64811701ec3678751003e297c4d586f903be028414a840c80f70d54013807901e61adc30d80f300f2295403493a906ae0d5401386ab043a131c0df8de10ac2090c74c83631f6240ac7f382e1255a53ac7f34027805201ec1ab82d300f601e403488b10d9e0d5c30d80f30ea2022c96c853f12b2156404d80270edd026e4ac861b0ac2030404d801f01be052452f40c1843a2f04105409b8c361dbc1218274811701ec03c88cb053a01a41e083570ea2007c04582bd2a2a06a42a188f509220c0c0438615135608bc2f585cd0541022e1ab807b0c361dbc1218027192a09d203dc09b06ae01e407989a901d201ec1aa84c1037e3a8430d88b10d9e1d4400f85d302c2124424685e9085e05e491f85c923f603040bf808b01060ac437988ed081905fe6248c11190e2a545c392a51909030613180c082f3145c23a84ee82c33a842f58069092103a6022964081374cac284809b0bd6124204dc751078a075c284932b00f203cc00f892d1272293c36e8231098203a421686970136113c2464159852a0b9a060c13705c902560388096801b005400695a6810f039c1754079916200bc002c079000a06ba03cc61b02b210cc002c6d526f2264421a8095010e00140ac861b00f201a4060923e80f3025417f84c30daa021c22285c30b825e3c340893f132205849aa8079293a077cab1837282c3260428a8178812b1b5404384450b564d6c00288b1012a26440ac84af0972151c35181610a2205e61e1842c82c3584430d9557080d025604380051322056436a861b1d42121423f8435116212f429f978f08a603046314087855a24fc2d586d526b6272c0028991003e0564bdf835f2c720254240816102be4adc152801f0c3637640438019163210d4a6e416795aa13e456d4079803e16ac34085990b861704a4e83c3045d00164c8842f13221b5419785d3000a01e4750848508fe09041af40798daa01e425994a524c6128c1af88b10daa529449f89910b561114b1c935503be079c0e9806902ce12341b9956305d501e6002899100f20bfc21a84c280f3001436a93812bce52947508078800b007c0ac86d50b5612bc0028547294a18b4228898b097a2644458848d02c3040c16040058daa056400081f113220cbc2e9853f08fe12142b480051e8a3dec76c86272b62033c0b08f951b06362c6cc81790dd64bfc39e8a3b1cf20d44668416193221b547a28edf08fe12147bd81611db1056616286d50bea0bfc0ac8ec9003e0bec36a85ab01e622c402585ef012a05fc09d835e82b303cc17f815904125dec2a2800513da133a0acc1030daa5e3c2d59639085e0bfc17d848d02b209bc2a192f505d909be00f97d32f9602541af423d847a0b2a12cc7430c8501461a8826e80870964ac3805100850a8e249939a851b1a4419f86c2850f14c494c42838e7e14c447140438e820e94b8e9601063e1a3c2ce953d0b6e19bc43e875b25421e94236887f0c56010a13bc6191cca099e4cd897d135907b60228a2e838b0e8431e41918a8e26f20acc1e1286d043e07e803f1dfd03461e0836e812f06446018097150e302c0b68c0b0322300c0688bc7290e0712068c1ed01a202240c88c03021e0d441338ba2821f043c0c88c0301a2022427c82d0821f025c0f68af304ee04e40688089181606446018a8709f20cfc5d18329176a0e341658159021d09de04b8a8701622f920f6c0d101122e441a38c0b17220e7c06880890ce606446018097150e080427c87630a4e2ff419a8a59174651745fa41c5925e2f92068c1911806302c39f8097150e08045f28013016207b40b6886915e61f1444d81c5050e51fca70826101a105b629a816c838b302c1cf86a5290d06460e2854503222bca0e2cea1012e0ab20c8c18d18160e8c04b8a87051a097a04bc09700d22f1a04bc19115e60ed40e28277090a02247768bd7012e0c141228c0b17fa278c96341c598060a0c0c8969b25cd06465f28013076a0714ae481910a8a)) (q (ReplayFast.packedGroup 6 0x27a4aa981471fe219b4092861b023500d6012800f010a01a404d87e12cd2041430d809f006a2f142d48d0900ee040c7d340358e964a348d088010e2a223401a96d3180e37ac136409facd207bc5f18d1710ca177c06d4085804a003c005809b020a186c2408069020659a404f81ef010a000204fc7e1013e02846908b2b13de16a431385371f4e42147528031112222243cd88330f8a06840558ec5039605cc2d381f508e1028613697070a6e2d4204fcd352e0e36a2042cd17064a35d2012c069004a003c04d9669005607dc1d194810a6a1b2443487f319d21f1468c940714d6066c696402b813659a40158ae5165a000448189170c4e21b4594888d09025b4c592402b873200aca0a4025801e002c04d8069010a02840128b310692244c46496a716d6148c2768b5b0d0e027a050c0291a7100960078069010a026cb3480250f2615944368873111a201498a80a12da6343a050c4812fda348a012c069001e002c04d84f709da13e40128481014214cc48487f30c4e348a050cd1d1b3236143f986870a46027e65684c0804b343c4ec802510c902164f38af7179600945f440359a8635a433489dc805300a41cc94150a6a00ae298800080532da401480251b2d003e0348085053a003c240855f065e00d404d809701da052c01580c70e1239f42c680130cf601ec5e2402b8abe04140058481020604d430d826501ba0cbc01a8205013600ac08080e508e623c40dd852329ba5b52015c291005608dc11d83bd06bd00ae09a861b07f223c405381bb172600ac95d89fe801f157c19780350136025c076800f163a2f12007c0970136003c04b88c90252004c5ee4085820608140c19282806b04140178103020a00d409c820526e601a430d8c5b018900d609c861b040a002c082808502064dcc07d829d18c600140058205267e15549428b93006a04347ec40858206186c102800b020a027c9b9933f0641004627f96eb0c6214a457b400b801606bc042855e801f2ef45e28bbf002607f44c9400b81e6002c30d800f0022030c214841300d21b7c1ac84cb02060b3c355810501d60a74145832103163f5405095e302be49fc81385a51085057eafc96cb231502868a5881d21ed0046079800b0c36003c0d786df00d20cbc08280110141057604d812102ba07ec825415d8c4e18a461a41219b7a13b46e540a18902026c04b8f2914c2004c46480a117d50476a6082f681d301a41b040df82560002062c2cb132a056c2b0400f8136003c03484bf0c36041406289830fc2037c4fc82d081bf274427c8687165d03160818069001610a430d80f3132a0a94042868706b218d410d8320810b01a400584290c3603cc04d810506be498cb08801197360c82007c103097e0a02005c0f30abe037c06294df097212cc2d984bf0d0e0fa4005800f002206f404d848704421b4c06e810706de11dc372866d0c3603a40ef811d2ef20214239821b0a42020cbe6411d80d20cbc04d810502a20c7408e89491eb23e8c0f5885a823b026c0ae80c681d301a404d96690c360cbcb8c89d1132a026c13b40c581d204742af806901e6041406283590c360cbc04d84870206041c0af816102422c8c30c82670b7a07ec63b83951faa507c18e8d5d030a10fa0b0c15f01d2047406f855f00d2041406283590d3a03cc197809b07260574432814f0cd24d7c708415f81d2047406f855f00d2041406283590d3a03cc30d832f0136057c0ae814f258e4d7c656822a82bb026c591815d04cd057e074855f00d203cc08280c506b2186c0af831d1fa9057e04d848701ba157c0348105018a0d640798103020e048408e826716460cbc30c85bd01d216541be8b1127c6460a090d2c7096a12b40de40e9823a157c03480f301be041406283590c360cbc04d848701ba031c0a78c39258e22a407482050aae16549598ebd02961b9c63440e981d204762af8069018a186c197809b023a025c7ac81210026456493d927505ea12ec870411d80d203cc082894902061b9c4f040c58abe041406f861b01e603ac1678353023a03144a49293075503162af8105012e03cc06f811d01360b3c35580690c360cbc6b38121002608ac93b901f22b249ec25d85d70cc60314256926e82432f8cb938bbc823b047408180df0abe0d4c079810500d2186c197809b02422c8c30c82670b7a1fa47ea815f0ffe08a4651415f80d2186c07981051faa4a4c37389b082bb026c30c87410b7a59a42ec83bf0a6e0e6c3ff826d0f16359418c8db48243047406f855f06a60414079809b0d3604840ae96832e324d7c9498cad1f850576090811d020e037c2af835301e63be408280690136121c06e81df02ba12d42568cad1f860b5437383790b150576bbc823308e64ff40c84121823a041c08181050c3603cc09081df037612b41198fd48243157c07980df023a0d4c082861b2d064a4c7ea411d820e026c06f81030abe0d4c0798ef9018e03a4a86811d2e3212d4529411d83be06ec25d8ec881d3157c19780690136041406f80f3018e052c34d84cb1df2186c08e812109be12b4074412183be121c23993fd0a8e020c115411d8d36132cb8c935f01d3238411540df8abe01a430d80f30136041406f80e906c2077425a92c7093d03a606f861b0136537c25992c72672265206fc55f00d20d7a06cc53f003903062ed85df0111) (q (ReplayFast.packedGroup 6 0x3a5c0ea8723030a007c26740398072186c8f94039805e16c401c84bf253e017c36f82b903020222021c39d00e204ac021807102560d140fc8090833b05bc6414193832649a20b2c19d02c9077603880c683af31b404b41d3802625b20e7c61b2d5d002e28b800a8393168cb6241a18e7e0a1a043c637010d01fe0f9807e8327064caf5411983421252071c119000202b407141bf92c62e3a0d7d027086e49a2074cbdb00e203a2003c00709d5059e0038166821f001c10e401f803e043a08cc007023106b600f8220833f001c0cf41a9800e2932046c007011905160038144834f001c1b64131800e04c20d0c0071441066e0038222823f001c08f4191800e17420bfc0071551038600f80e082f3007c2fd4173800e25420b4c0070af1058e003820a82c3007c4e6415f800e3d7a0aec00710ad052e00f8c66828f001c5654137800e585209ac007085504a600382a88243001c548411b800e2a8a089c0071525041e0038a8e820b001c54e4103800e29fa07fc00714ed03f60038a6681f7001c53d40f9800e2a3207bc007150103d60038ac881db001c56340eb800e2b4a074c007156d03960038a7c81c7001c56140dd800e2a5a06dc007153d035e0038a84818f001c54a40c3800e29a205fc007151502e60038aa6816f001c56d40b3800e29c2055c00715ad029e0038ad88147001c53a40a1800e123204fc007158902760038a9a8137001c541402d8a8600b204cc08300d2095c1124011802230043188bfa812b578c113408f920e09f2045c291047d0216003848a8107186c801407d8bea009c010407b940200ba03bc2ef05b23eda021c1c90c09009605882828043001c1564015802a006e0038490802b351403d80151a16599c03b8d5f00360fc459e401b804a01ec6b580151a1607ecb3a808f10061fe43bc87ff0f1635b42a280771abe281c504801b1aae4b643918095004203bc0e581cd015205940928d451e6214ac15184e2803707ec04787ff114e21143c588052b0e01c4021401580ee357c00a854500fa2ad46b68d450c3614ac05890930132006c677838d245901eea698015967a00546b640779ada01ec1228d570a7e01dca698083017e342a041cd6b09e61cec0a1834b0226096a03dc9b9004901de00a8b3c80d3186c9184063808203f441f89752b4d012603180f4806b0a4411f808a805706b40d381d480530bfc0f64015802a00960038ab4802b0e8c0c680eb0636097a007c8f71c71002e0518a12800f00940038069001e2412003c069001e001c4e8809b2cd200a4012861b000204ac16580150056002c04d8083001e256403489d10206009430d810506f60c844ea86f7052a0a4465680492306058a005c7f3001500ae188922c802b01a4007800713a2009404d96690206186c2918547001626541bd88c906b25174b724007804a01a404d807b11f2001c291800b1192347468c88f727d9002e68b800b1b25001e03d861b244e040c00a89fb000d005608181bd026e041c012809b1b2628a427c84f709da36646a48d850d36129c00a8a1e800f026c012806911f201ec003800b1a2a52cc68b400b919209b46c7400781f6041c0818069037a0f4c04d802511f201ec014861b001604149988007234200d438a85d3146e03fc33684c100ee00ac5668f29095616d4240843b1faa163c10c407780d2003c48a402b820601a400786df0d360d64015814f00ed01ee014802500d2181a014c02500d2003c04d8c61190a00a4511875912265a9c291849509da02746404029947e31841cc8c8a804b157c034800f06b202140158103004a186c00581050d3a00a403b831d0ede0354203407780d2186c609832c8057041c07d80690c36003c1ac8601064100a6034800f01361d9c5e28c07002601ec04b402582060094014861b00161db2012c025005600a430d8543020601dcab196968053009401580290a86027a015c0690c36003c4e8810320ee02cc0158b30813f00a403480250136027c50e86191a4e120468f862703fa240a04fc09b0a8e027c07d80a1040a01a430d800f001653741bf8595029e0d62050c0f9017202dc0d8801f0c3d027eab180f680530094042861b001600a42988103247e028404f956304b90286005861b00d200942988103247e026c30c8481256e097204fc00f00161a6c251809d293a130c260847312b21402014c069013634e450e81fd09ee343c2408d230c4e24249d88b31013a1e62012c085065e01a4007809b2d4e23242de85230a4a00941c889d11952027449b4025865e232429985250c36009429196a70b7a080c042800b020a00a49fb970501b618842e980ff013e02846d184811ac5028634d809d293a11cc5a9409f8016026c0828267090210ec0ae92b701c6035c150402980d2026c09080291b8e027634d809d2911021600780e8806300c41f040778016040ca4f4035ad3a18fa012c00b02061982007c00f0136009401a8dcb16c20e8c0f880691a621d0494688030ffa1e6c3e28077090236946c78c890a6e29ac7018dc104c2561467f4077806a009404d8dcb001e2d841d181f100d234c43a0928d10061fe43ff878b012e0d2400581051aca01dc18c8db5010a027c66d83531fd5027e0f8814102ca049434384c70926128ca538dc0810b026c04b8d6500ee0d240078b6103e204146e495b50bea) (ReplayFast.packedGroup 6 0x2c2c31388d90dd6104493c86b510621ab47bc804c8087002401096910086002401080230289010e004861b0072008400b84950bba17d40218c7118ea14ac93e85450231010e01980090042005c2fa84950bba186c03a805280730024010875325b200240108017092a32cc5ca85dd162600cc6458039010100ce0198009002e0082019c0ff0042186c24a80db0bba00cc08981ef09f649da019c021018e036c004811b0c7e2244750853f013a11fc10b80dc804b48dc9c38869113621ac45387e70f161d2427c833f2c0652c4b0d828d2be2193c085806d0baa1acc3db87b50f0622143ed812d0cf25f6415f40098012036c0218097190e134465940098086009408d82010012288c29180330d2a5a94435886d0e3221143bb80830e56322c3ac80b11f163d440788ca10926073426940838086009408d80330d2a21b4446863f0eee21a441582012fda325cb5287192f32306404180090e9202a46508143193e0fac8fd8c8b087a02c423280ef0b3e01b44628071079d02a61fe949d0eb100ce01280091446020c291804309f224dc24a87590d3652242518387006647bcb21860c81070094021811b01d2020c24a85db09ea1cba041c02501d2186c5ca802103c2177c0138052801300240128c8a80130094021811b0e924e1c47e976d01624a64435886710d221cca2387190e2a189c312862311ce1fc442987c51056072c0e680c9019601b42338469079a10942cf808b0132141c22689731052209c041879f057605ec004865881332444410844c8117084410a82848013167c21283cd01161ebc0418ec7050a08541b280090132113441292a3110a20240e48971022102662838235112e0722045c829113e11340e4850681071f043d782691d8e0a12012c0430e9207dc04182010042022c9c393d911fa5db4007886b10d221b4a23838d0e32189c31286230b3a1e2c3f387c51056223404c80b10342009423480c900da109405481e5050902a63df8268813300044cb8c1118ae04ac10380e7170e16544a7813f092a13a4b2f832f18920cc43d183128117148c51181750eb1020e0108043018e020c29881fd09f2057c322800f092a174c33687512e35020e29881f70186157433d90f32d5221ac43681210e32189c31487e7111a037407c80e70042081c2ca80ff027e253c24a84e92cbe0cbc08381972b01010e0108043065e32ac0828caf01162e3c2748b0d03ce4d741d180828117010c1d98b8e81071dcc3bc87c511220a2412a863e8087008401583c107860a740828b8f0116010c30d80710106378464880a5052a0a4c1b780d5010e3f52045c02b195604145c789cb01163054066856f18f631343bc83551122076424a408b80562e3c0358043195604140418c91011612541ae97f12a76326a045c02b13960f0c1e0806b171e020c648863701ce0dbc0218cab020a186c4928c4d195e0504045878f0ef20cc407781250152079c3b7894b031610c4046408b8fd622447528719062a08a40868431010b03548fd4083820a07e4655862725da1de44488ea5195d010e0218c7719562e3c2ef861b004207bc029d3a9204d010e63b810500ea2e3a019c4a301a6077c28d401da936005e995801d06aa0d5c10794d32e2a0004aab80e1004e005c0c881cf0c8200cc0c5819f02f9005e30d8357041e5c5400b801d29a6555c00080e100a6009c0f8847f010a010a029c43709760312021c43b07d600cc0218c87018e04a49d58c7e80870714021809e80672fa40e28b86803b0074a699556803b005c750847f06ae186c355820f0ea6014c07994d3147a12e425d83e5003a3c34b0b8ef902f2184c0458437006610a42098083044a02640348797222650e2041c437017a020c17781fa810700cc20980bb035e3f1c7ea8082817b42a47d881990177066c1d1803880a7005c750847f06ae083c0298191004e021621d84bd0b8e3c32029c0171d4211fc107875301b2186c50b94dd0896186ca6e8a17002e11fc1aa8357010a036c6278c9303f2033c1d4814103ae1dc40298171031e04ec58740858c3656f430d94dd142e005ca4f847f06aa0d5ca69815b02ae054c04280bb01860e8c08d40bb819e4bb43b8877911220b6c6298b130752063c029408585de2c1c1d18c968107025c01195f9171203fc56f81f12755005e00b81ef017a020ca69820f010a28f405d83572aae4ea430d82c92ac657ac0c994dd021e047c1d080e88177186c2e49563069d005e1078085004e06b451e971529a60d5c05e875309723c3477c83890176558c2398187002e023205dc20f017a5c5405d84b90976009c04283570c3617249d48fd502c6444c0cc895d03ea42a20b1d3a9021e2e145c584f1203d020e0b193a906ae020ca6981ff81c2000205ec355017907ee854915903eb056c7e341ef804e17d2060c5e1018107ae7508020805700ac12641e7941e04120f0c11b00ea2e52074c02102ee186c00a8bdb275203a40f08d6f0bea177481341e181d24ea45ed861b06ae31f410f8fc68183030404b41dd85ae20d20d2c2490645038e35a80e282570e7c63f412983ba2e1a070c3a3073a322a048c91d0105017e29981a480b311ec028403f9d421514aab4039823601c45ca402b805e00e41ec803f056a08e4050803f001a0574a1293291e7a1d840708059021a00ac0d88129040e)))) (q (q (ReplayFast.packedGroup 6 0x9430d82f9005200840d4835107820f0c01c849705260a54139815900a22e4c00c8023009500f6007803b8c3600a400d8fd48073006c0294025805e006e007816b0036566430d80b51162023a00dc61b016a006c03c8029011d006e00d861b02ba02d4184830713960b3446083c10ede0a740ac82730526122426d8b928037087c004401793960b340ae9599027a56ac0c8805d037202340d340139d2a0022007c017001e0a74145802100762bc41038097007a1cf430d8013004a5c7c01c802700122fecbcf839f28fe2e8445a87f111ae2ecc0c18023009206ec034907702d212ec00d8560804b004c0078017004200ec57882070c3600945d981830046012494181bb097a06fc1474025802e003c14e80150052025c01e873d0c360d8c1c687cb244e22f4b08888d297e2fac1fe81008027005c007801317c5003e01d800f0026000400780210072074a007c03d0076005c09b861b002a104c0108097001e03f41038029053a0a2c01280092e3e022427c97ed1492464407b83f701f6039c92b8049065216541e983fd1919009609b861b073e48b42a194070135003e01e8021002e186c09b8097270e21b4446886911361cf4bd187cb288e18fc004800f0ba619b40aa835706a2022427c8025132a008c5cb403d8076005c30d80150042025c6038af70e92081c01e8029053a010c5dc8183004601240dd812502d200bc197896b0ede2fe41358075029a0b1a021c29d005202fc04b938710da1ddc435884508260d8c02694cd17e204041fe8be900862fe2026c0bf01622fa201ec01317d100ee01d8017002202fa01dc0170022025c0fb80d6802f008400b808903d6151400a853f0c3611fc01d8523012e00f405f8be918022fc4057882f082100f60108017011207ac2a280150a7e186c23f803b012e00f4081816f17c100f604b804f009a00f446c404d812e013404d404f812e013407b403d8dd61d0c31387b324f208b442a86ad03a200f201dc0970e86000457b8aef15d61bac3138217007649e201ac351001100460508021002a02b43c080110052186c01a805f06560ce413e829d0ac200a4332804f05163b9c3d8907720921e9c1ce809480bf00a40798027085e0a74073863723f60064017978f092e11641e083c303122a6496a941d17264a2c025c04b029500d600a878100be00a401a842f011900d600a8011015a00a430d8339132a1dbc0338065267e11f41fe861b006a02042768bf880bf0634aab8011015a186c7d380ad0052415c04b82492091004600a80ad005200440368dcb07461e0402f406d80d602b40778779112200440c695570052186c31f90572092092c01a405f887205f404b4035806a301a008c06b002a02b40f980ef02da1ddc4368011121e065402f84130052186c0c6806d0862047450084cb086e22c4b14903d07b609f43328809049601da036c4f9011100460108015004e01ac05680ef0eee21b40b68029031a28042188011049e0d5c036817c8023025c768869500225fbc6f74081815a50b201dc8d90d5a1ad47bc803a80f70d5c00440779daa40fa039c4130029017e100805e808f024c5b4403f8786034201ac0d7009a2f8a00dc61b0052070200ac021002a006c35585f500e60c3c01f84cc802b00d403b802102ee006c35583c3256a4b6400a4035808e008200ac0e901ca00d400a4077804203a430d8047244e26541c68023175501ce35580c080db0e74004405982720022024c0231295006e00d8021002e0224023d3a90c3600a40f78fd4806b2b9c0268bcc8053029430d876f008e012401480350c364ca4029cde1047a056c0d14049a65200ba023c021053a01140118299052e014c1e183c10007000c02c8008808b12840f681e3145e081c08440238046060caab4023804600bc022820703a9011603d8023aaae011c004806d008a06e4103804903aa0d7403a81b10c020c740a786551cd6001401180732c2101d6149829c808f01b414e829300da0f0c0dc81b106a20114aa7817302a2011c1bb83070e5612bc03a92d9003501d6b2181a6808f553c1a8817302a2011c1e1829d02b20bec26d406d80da0d44a498721053a561496c972b113a0282036d4930e42081c39689a106de4b6414e80e70141012600b875108160d541ab81ed00ea081c0dc80270092553c0364049853a07b4004804903d20a4c0d880032a9e05cc0a8821b1436006a03ac40b06ae07b400483550ea2005caa08a0100da0a741e081e9004e02941498247283a39ac3208073174e004457b8af101fa4f6404b4073986e460c14f821f00ee3ea2036c35700120d543a8802706e61f5c157405385c60c24004404d8e7a14dc1d181b7112222fc9ea4043a91a08043a493870c8a4a6447388fd10d2073406480cb00da1c6431286230f8a20ac045846908ce167c04c843d022a135a01cc207030a150c08b4033836607b435840098086002430d8021002e125401981f90072324c23f801509f601cc9d4901e8073010c6438039001200843a9803308d6069c7508b0f0a7e02bc65287b310b21ddc60b40438012010c0198039009a0084750853f0339010e026800900860084750853f08fe005c24a80390e7600cc029891f191d014e019804d015e00e40f989b2809b002402180211d4214fc3a992d908fe186c00b849500721cec0198001160e) (ReplayFast.packedGroup 5 0x3c01d801b003e01c400484f30062202495092d92aae1dbc00a92b7074600140004009815603b401c800d002e1cf431386ff2d8e19240304007804201ecbc780f30ba600d430d80070012004400cc02302ce2652008c16703850026010807b001e00d400c8011001200b40238b648013008430d81ef006a00840798009008a1dbc99f803f0141006605b8021002200640168b6a803303cc01e801116d5001e010801b000e006427c800d07460e34059802d005d0066010801b0022006427c8b6100b2012400440198042004452b803b0792006c0148a550072003400b8033071a1c0437f86af0cde084cbb6802f0046006405888bb101228b401b8258805f00f458f4007803600bc0758007121e07f431f800d002e2244380938a805f0084008802f00460a3c025802d16cd012e00680190e0202c4bb68d90805f00440178b67007b0164004402f801a005c1c687012eda3402016c05900910056010801300f601cc30d80032d5e048c052801523ea00b2009c02f116200a4015861b0026060430d808900961af401e404b8c36006a021c39f0019002e167800a801329740044041859e4b8201fc0870539001600295bc807b00148b1403b800a44fa01cc0051d1900ce00290f6805b0014877401f800a3f1a00dc00522b100660029048802f00148b34015800a449a006c0052261000e00180148017001401995bc8007006c00182cf0076003400b815d005a0f04167800b284a075402e81ab086e1944bd9801e80170f0c96c83c1129606d40ed829d00164cfc01c80a080170a7405082c90c6e10c402d8935001611f2006c01b00060b3c1d6801b001a1d8414e801b007a003401d8003059e1dbc1498149007e001416780d52b7a07fc00c403d886e006a01dc9cb0035009600281c722cd006e0148fd5001d006616594dd01bd000e007800900420d5c1a880192752000c17c82ff027256ac02e804100c600841e081352b320034035832f086e006c14e80a1010a0b2200dc00502e20494750847f0a4612c428981612b7a332400081f104fa265414780e302c9000e00c80b50042006c024801900120d4424793a907860f0414e812f037a04ec3b7829512b6094423d80030b0e0ec425781330862138200dc00900320a74010816b001a1d843b7827d275201ac1ab801b0142009401cc43123f5009606a82fb18bd006e00282611d4211fc95b85232b7a00040988fdd00fd00660148fd4800b186c012800f0042006400d80290076001401c801900120c1c022801b034a158201cc0390122092416f403980320bc40ee4019803203cc01e40198032002410f800e803300f403c829d0036)) (q (ReplayFast.packedGroup 2 0x3c038801e8013000400783450055001e30d80430001001603e800280030084009832f0c3601ec0078035000607bc03985d301e601e4003801d08fe000400f807100de02dc05380b901ea1d0c1d486910c4e0e9c01d80570c96049a000c0210026186c00181ef078601ec0398079000e11fc00e80f314aa) (q (ReplayFast.packedGroup 1 0xe740bf802501461ae400540118042003c30d80090006009c00c80210012000430d8003004e0154007978f0052070c0208146801f186c00480031162) (ReplayFast.packedGroup 0 0x10c3600241978003000a03cc03c800f000e004404f847f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32943 : (runProg 6 (evenMask 217) (s32943,get4 s32943 0) p32943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h54 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z6836 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z4568,(R Z7676 u54 54),(R u15 Z767 15)⟩,⟨Z1799,(R (R Z5306 u84 84) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2727 113),Z6015,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3797,(R Z6996 u108 108),(R Z190 u84 84)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4776 u84 84),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 Z2063 104),(R Z5553 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3001 106),(R (R Z6215 u82 82) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4046 u126 126),(R (R Z7200 u54 54) u82 82),(R u88 Z393 88)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5104,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2300,Z5703,Z2300,Z2300⟩,⟨Z3196,(R Z6504 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),Z4350,(R Z7344 u94 94),(R u79 Z646 79)⟩,⟨Z1503,(R Z5223 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R Z5804 u102 102) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,(R Z6688 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z6877 u108 108),(R u65 Z30 65)⟩,⟨(R u22 Z876 22),(R (R Z4610 u102 102) u120 120),(R Z7706 u94 94),(R u22 Z876 22)⟩,⟨Z1832,(R Z5451 u120 120),Z1832,Z1832⟩,⟨Z2806,Z6080,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7044 u82 82),(R u65 Z237 65)⟩,⟨Z1181,Z4824,Z1181,Z1181⟩,⟨(R Z2108 u42 42),(R Z5576 u126 126),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3057 127),Z6260,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,(R (R Z7236 u54 54) u82 82),(R u65 Z450 65)⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨Z2347,Z5728,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6551 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4404,(R (R Z7439 u94 94) u108 108),Z695⟩,⟨Z1519,(R Z5243 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z5828,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,Z6722,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z6909 u82 82),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z4680,(R Z7757 u54 54),(R Z966 u84 84)⟩,⟨Z1875,(R Z5506 u120 120),Z1875,Z1875⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6131,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3879,(R Z7113 u108 108),(R (R Z297 u86 86) u102 102)⟩,⟨Z1262,(R (R Z4873 u102 102) u120 120),Z1262,Z1262⟩,⟨(R (R u106 Z2183 106) u108 108),Z5606,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3093,(R Z6408 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4214 u84 84),(R Z7256 u82 82),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1406 12),(R Z5156 u126 126),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2378,(R Z5756 u102 102),Z2378,Z2378⟩,⟨(R u63 Z3268 63),Z6592,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4460 u120 120),(R Z7584 u94 94),(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),(R Z5262 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2622 113),(R Z5863 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R (R Z6759 u82 82) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R Z6944 u54 54),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z4726 u120 120) u126 126),(R Z7806 u54 54),Z1023⟩,⟨Z1933,(R Z5533 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2947 113),(R Z6172 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R (R Z7165 u54 54) u108 108),(R u79 Z341 79)⟩,⟨Z1298,(R Z5060 u84 84),Z1298,Z1298⟩,⟨(R Z2237 u108 108),(R Z5650 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),Z6455,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u12 Z584 12),(R Z4247 u84 84),(R Z7289 u82 82),(R u12 Z584 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5187 u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2477,Z5781,Z2477,Z2477⟩,⟨Z3326,Z6660,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4512 u126 126),(R (R Z7638 u94 94) u108 108),(R u79 Z748 79)⟩,⟨(R Z1736 u42 42),(R (R Z5280 u84 84) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,(R Z5964 u82 82),Z2667,Z2667⟩,⟨Z3566,Z6808,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z6843 u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R Z4579 u120 120),(R Z7681 u108 108),(R u79 Z788 79)⟩,⟨Z1812,(R (R Z5310 u84 84) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z6023 u54 54),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3827,(R Z7007 u54 54),Z194⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z4782 u84 84),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5557 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u106 Z3011 106),(R Z6223 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z406,Z4130,(R Z7219 u82 82),Z406⟩,⟨(R (R Z1340 u82 82) u94 94),Z5109,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2319,Z5713,Z2319,Z2319⟩,⟨(R Z3201 u54 54),(R Z6520 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4358 u120 120),Z7361,(R u79 Z660 79)⟩,⟨Z1507,(R Z5227 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2531 113),(R (R Z5808 u102 102) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,(R Z6703 u54 54),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z6882,Z35⟩,⟨Z917,(R (R Z4618 u102 102) u126 126),(R (R Z7726 u94 94) u108 108),Z917⟩,⟨(R u104 Z1845 104),(R Z5470 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2815 63),Z6092,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3861,(R (R Z7051 u54 54) u82 82),Z247⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4848 u126 126),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u106 Z2115 106),(R Z5580 u126 126),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R Z6276 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u12 Z470 12),(R Z4180 u120 120),(R (R Z7242 u82 82) u94 94),(R u12 Z470 12)⟩,⟨Z1390,Z5140,Z1390,Z1390⟩,⟨Z2352,(R Z5742 u126 126),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6560,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,(R Z4418 u126 126),(R Z7451 u54 54),Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5247 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5834 u126 126),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R Z6731 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R (R Z6915 u54 54) u82 82),(R u65 Z70 65)⟩,⟨Z973,(R Z4692 u126 126),(R Z7762 u108 108),Z973⟩,⟨Z1893,(R Z5512 u102 102),Z1893,Z1893⟩,⟨(R u49 Z2914 49),Z6140,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3883,(R Z7118 u94 94),(R u15 Z302 15)⟩,⟨Z1285,(R Z4882 u126 126),Z1285,Z1285⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5619 u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3097,Z6420,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4220 u84 84) u102 102),(R Z7262 u82 82),(R u79 Z551 79)⟩,⟨(R u12 Z1411 12),(R Z5161 u102 102),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2401,(R (R Z5760 u102 102) u126 126),Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z6608,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4470,Z7588,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5869 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3533,(R Z6763 u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z6978,Z139⟩,⟨Z1049,Z4754,(R Z7815 u54 54),Z1049⟩,⟨(R (R Z1950 u40 40) u54 54),Z5538,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u113 Z2956 113),(R Z6187 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4012,(R Z7172 u54 54),Z349⟩,⟨Z1302,(R (R Z5064 u84 84) u102 102),Z1302,Z1302⟩,⟨Z2247,(R Z5660 u120 120),Z2247,Z2247⟩,⟨(R u63 Z3126 63),Z6463,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u12 Z588 12),Z4314,(R Z7296 u94 94),(R u12 Z588 12)⟩,⟨Z1471,(R (R Z5191 u120 120) u126 126),Z1471,Z1471⟩,⟨(R u104 Z2495 104),(R Z5785 u126 126),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3352,(R Z6668 u54 54),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4522,(R Z7642 u94 94),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5284 u84 84) u102 102) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2681,Z5984,Z2681,Z2681⟩,⟨Z3577,Z6817,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z6851 u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4590 u102 102),(R Z7688 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5422 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6040,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R (R Z7029 u54 54) u108 108),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),Z4814,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5562,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u63 Z3025 63),(R (R Z6228 u54 54) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,Z4142,(R (R Z7225 u54 54) u82 82),Z429⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨Z2329,(R Z5717 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R (R Z6528 u54 54) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z679,(R Z4368 u126 126),(R (R Z7390 u54 54) u108 108),Z679⟩,⟨(R u22 Z1511 22),(R (R Z5232 u84 84) u120 120),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2535 113),(R Z5812 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3439,(R Z6712 u54 54),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z6891,(R u1 Z39 1)⟩,⟨Z938,Z4634,(R (R Z7730 u54 54) u94 94),Z938⟩,⟨(R u104 Z1851 104),Z5484,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2847 127),(R Z6103 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z263 22),Z3866,Z7095,(R u22 Z263 22)⟩,⟨Z1236,Z4863,Z1236,Z1236⟩,⟨(R u106 Z2169 106),(R Z5584 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3079,Z6292,Z3079,Z3079⟩⟩,⟨⟨(R u106 Z492 106),(R Z4194 u84 84),(R (R (R Z7246 u54 54) u82 82) u94 94),(R u106 Z492 106)⟩,⟨Z1396,(R Z5147 u126 126),Z1396,Z1396⟩,⟨Z2362,(R Z5747 u120 120),Z2362,Z2362⟩,⟨(R u127 Z3257 127),Z6572,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4432,(R Z7486 u54 54),Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5253 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R Z5854 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z6746 u54 54),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,(R Z6921 u94 94),(R u1 Z92 1)⟩,⟨Z980,(R Z4708 u126 126),(R Z7774 u54 54),Z980⟩,⟨Z1917,Z5519,Z1917,Z1917⟩,⟨(R u49 Z2926 49),(R Z6152 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3915,(R (R Z7123 u94 94) u108 108),(R u15 Z315 15)⟩,⟨Z1289,(R Z4898 u120 120),Z1289,Z1289⟩,⟨Z2198,(R Z5623 u102 102),Z2198,Z2198⟩,⟨Z3108,Z6436,Z3108,Z3108⟩⟩,⟨⟨(R Z562 u76 76),(R Z4234 u84 84),(R (R Z7270 u54 54) u82 82),(R Z562 u76 76)⟩,⟨Z1421,Z5168,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5766,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3297 127),Z6616,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4492,Z7611,(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5271 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z5874,Z2645,Z2645⟩,⟨Z3539,(R Z6774 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3763,(R Z6986 u94 94),(R u12 Z158 12)⟩,⟨(R Z1071 u86 86),Z4764,(R Z7840 u54 54),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5542 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,(R Z6196 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4020,(R (R Z7183 u82 82) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1306,(R Z5069 u84 84),Z1306,Z1306⟩,⟨(R u12 Z2251 12),(R Z5676 u102 102),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3140 63),(R Z6476 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4326,Z7322,Z618⟩,⟨Z1493,(R Z5212 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2511 49),(R Z5790 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z6676 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4538,Z7649,(R u15 (R u12 Z759 12) 15)⟩,⟨Z1783,(R (R Z5291 u84 84) u126 126),Z1783,Z1783⟩,⟨(R (R Z2696 u84 84) u120 120),Z5995,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3589,Z6826,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R Z6861 u54 54),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4600 u102 102),(R (R Z7695 u54 54) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,(R Z5430 u126 126),Z1822,Z1822⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z6060 u94 94),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R Z7037 u82 82),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),Z4820,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,Z5572,Z2102,Z2102⟩,⟨(R u127 Z3049 127),Z6248,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4154 u102 102),(R Z7229 u82 82),(R u65 Z441 65)⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2342,(R (R Z5722 u102 102) u120 120),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z6539,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,(R Z4388 u102 102),(R Z7423 u94 94),Z691⟩,⟨(R u22 Z1515 22),(R Z5236 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),(R (R Z5816 u102 102) u126 126),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,Z6716,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z6905 u82 82),(R u1 Z43 1)⟩,⟨Z961,(R Z4646 u126 126),Z7738,Z961⟩,⟨(R u104 Z1863 104),Z5497,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2855 u120 120),Z6120,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z284,Z3875,(R Z7102 u108 108),Z284⟩,⟨Z1248,(R Z4868 u102 102),Z1248,Z1248⟩,⟨(R u106 Z2179 106),(R Z5595 u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3087,Z6316,Z3087,Z3087⟩⟩,⟨⟨(R u106 Z504 106),(R Z4204 u84 84),(R Z7251 u82 82),(R u106 Z504 106)⟩,⟨Z1401,Z5152,Z1401,Z1401⟩,⟨(R Z2369 u42 42),(R (R Z5751 u120 120) u126 126),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3264,(R Z6584 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u94 94),Z4448,Z7577,(R Z720 u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5257 u84 84) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),(R Z5859 u126 126),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z6752 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,Z6937,(R u65 Z116 65)⟩,⟨Z990,Z4714,(R Z7790 u108 108),Z990⟩,⟨(R Z1922 u102 102),Z5528,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2935,Z6160,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R Z7127 u94 94),(R u79 Z331 79)⟩,⟨Z1294,(R (R Z4902 u120 120) u126 126),Z1294,Z1294⟩,⟨Z2230,(R Z5644 u120 120),Z2230,Z2230⟩,⟨(R Z3118 u108 108),Z6448,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4240 u84 84),(R (R (R Z7285 u54 54) u82 82) u108 108),(R u12 Z579 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5181,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5777,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z6624 u54 54),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4502 u120 120),(R Z7632 u54 54),(R u79 Z743 79)⟩,⟨Z1712,(R Z5275 u84 84),Z1712,Z1712⟩,⟨Z2662,Z5956,Z2662,Z2662⟩,⟨Z3553,(R Z6782 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z164,Z3773,(R Z6991 u94 94),Z164⟩,⟨(R u22 Z1081 22),(R Z4771 u84 84),(R Z7847 u108 108),(R u22 Z1081 22)⟩,⟨(R u104 Z2009 104),(R Z5548 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2990 u42 42),(R Z6204 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 Z383 104),Z4036,(R Z7190 u82 82),(R u104 Z383 104)⟩,⟨Z1317,Z5092,Z1317,Z1317⟩,⟨(R u12 Z2261 12),Z5694,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3165 127),Z6492,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4334 u102 102),(R Z7338 u108 108),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R (R Z5219 u84 84) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2520 49),(R Z5794 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3397,(R (R Z6681 u54 54) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4550 u126 126),(R Z7662 u108 108),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1789,(R (R Z5302 u84 84) u126 126),Z1789,Z1789⟩,⟨Z2700,Z6007,Z2700,Z2700⟩,⟨Z3613,(R Z6830 u94 94),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R (R Z6837 u54 54) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),Z4572,(R Z7678 u108 108),(R u15 Z768 15)⟩,⟨Z1800,(R (R Z5307 u84 84) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2731 113),Z6016,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3799,Z6998,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),(R Z4779 u84 84),(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨(R u104 Z2065 104),(R Z5554 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3005 106),(R (R Z6216 u82 82) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4048 u126 126),(R Z7215 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5105,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2313,(R Z5704 u126 126),Z2313,Z2313⟩,⟨(R Z3198 u54 54),(R Z6512 u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R Z7350 u94 94),(R u79 Z647 79)⟩,⟨Z1504,(R Z5224 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z5805 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,Z6692,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z6878,(R u65 Z31 65)⟩,⟨(R u22 Z877 22),(R (R Z4612 u102 102) u120 120),(R (R Z7710 u54 54) u94 94),(R u22 Z877 22)⟩,⟨Z1833,(R Z5464 u102 102),Z1833,Z1833⟩,⟨(R u63 Z2808 63),(R Z6082 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R Z7047 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1216 88),(R Z4825 u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2110 106),Z5577,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),Z6264,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4174,(R Z7237 u82 82),(R u65 Z452 65)⟩,⟨Z1383,(R Z5137 u126 126),Z1383,Z1383⟩,⟨Z2348,(R Z5731 u126 126),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R Z6552 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4408,(R Z7441 u94 94),Z696⟩,⟨(R u22 Z1520 22),(R (R Z5244 u84 84) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2549 49),(R Z5831 u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R Z6726 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z6911 u82 82),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z4684 u120 120),(R Z7759 u108 108),(R Z967 u84 84)⟩,⟨Z1879,(R (R Z5507 u120 120) u126 126),Z1879,Z1879⟩,⟨(R (R Z2884 u24 24) u40 40),Z6132,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3880,Z7115,(R (R Z298 u86 86) u102 102)⟩,⟨Z1265,(R Z4874 u102 102),Z1265,Z1265⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5607 u126 126),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3094,Z6411,Z3094,Z3094⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4215 u84 84),(R Z7257 u82 82),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1407,(R Z5157 u102 102),Z1407,Z1407⟩,⟨(R u106 Z2381 106),(R Z5757 u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3269 63),(R Z6595 u54 54),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4464,(R Z7585 u94 94),(R u15 Z727 15)⟩,⟨(R u88 Z1650 88),(R Z5263 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2623 113),Z5864,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3527,(R Z6760 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z6972,(R u65 Z128 65)⟩,⟨(R u22 Z1025 22),(R (R Z4728 u120 120) u126 126),(R Z7809 u108 108),(R u22 Z1025 22)⟩,⟨Z1942,Z5534,Z1942,Z1942⟩,⟨(R u113 Z2952 113),(R Z6183 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4004,(R Z7166 u108 108),(R u79 Z343 79)⟩,⟨Z1299,(R Z5061 u84 84),Z1299,Z1299⟩,⟨(R Z2238 u108 108),Z5653,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),Z6456,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4248 u84 84),(R (R Z7290 u54 54) u82 82),(R u12 Z585 12)⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨(R Z2478 u40 40),(R Z5782 u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3327,Z6663,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4516,(R Z7639 u94 94),(R u79 Z749 79)⟩,⟨(R Z1737 u42 42),(R (R Z5281 u84 84) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2668,Z5968,Z2668,Z2668⟩,⟨Z3572,Z6809,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z6845,(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4580 u120 120),(R Z7683 u54 54),(R u79 Z792 79)⟩,⟨Z1813,(R (R (R Z5311 u84 84) u120 120) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2739 113),Z6028,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R Z7014 u54 54),(R u1 Z195 1)⟩,⟨Z1129,(R (R Z4783 u84 84) u126 126),Z1129,Z1129⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z5558 u102 102) u126 126),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R Z3013 u126 126),(R Z6224 u82 82),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4136,(R (R Z7222 u82 82) u108 108),(R u1 Z414 1)⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2326,(R Z5714 u120 120),Z2326,Z2326⟩,⟨(R Z3203 u54 54),(R Z6523 u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z669,Z4362,(R Z7368 u54 54),Z669⟩,⟨(R u22 Z1508 22),(R Z5229 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2532 113),(R Z5809 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R Z6704 u54 54),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z6883 u54 54),(R u1 Z36 1)⟩,⟨Z922,(R (R Z4620 u102 102) u126 126),(R Z7727 u94 94),Z922⟩,⟨Z1847,Z5471,Z1847,Z1847⟩,⟨(R u63 Z2820 63),(R Z6095 u54 54),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z256,Z3862,(R Z7052 u82 82),Z256⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4850 u102 102),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2135,(R Z5581 u120 120),Z2135,Z2135⟩,⟨Z3071,Z6280,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z471 12),Z4184,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u12 Z471 12)⟩,⟨Z1392,Z5144,Z1392,Z1392⟩,⟨Z2356,Z5743,Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R Z6563 u54 54),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R Z4420 u126 126),(R Z7459 u54 54),Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5248 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5835 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z6736,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3726,Z6917,(R Z87 u82 82)⟩,⟨Z974,Z4696,(R Z7764 u54 54),Z974⟩,⟨Z1896,Z5515,Z1896,Z1896⟩,⟨(R u49 Z2917 49),Z6147,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,(R Z7119 u94 94),(R u15 Z305 15)⟩,⟨Z1286,Z4890,Z1286,Z1286⟩,⟨Z2189,(R Z5620 u102 102),Z2189,Z2189⟩,⟨Z3099,Z6428,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),(R Z4224 u84 84),(R (R Z7263 u54 54) u82 82),(R u79 Z555 79)⟩,⟨(R u12 Z1413 12),(R (R Z5162 u102 102) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5762,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6611 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4472,Z7591,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5267 u84 84) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z5870 u120 120) u126 126),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3534,Z6764,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z6979,Z141⟩,⟨Z1063,Z4757,(R Z7817 u54 54),Z1063⟩,⟨Z1977,(R Z5539 u120 120),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6188 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,(R Z4014 u102 102),(R Z7173 u82 82),Z353⟩,⟨Z1303,(R Z5065 u84 84),Z1303,Z1303⟩,⟨Z2248,Z5661,Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z6472,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z589 12),Z4318,Z7304,(R u12 Z589 12)⟩,⟨Z1490,(R Z5192 u126 126),Z1490,Z1490⟩,⟨(R Z2503 u108 108),(R Z5786 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3357,Z6669,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),Z4524,Z7644,(R u79 Z753 79)⟩,⟨Z1765,(R Z5288 u84 84),Z1765,Z1765⟩,⟨Z2687,(R Z5988 u94 94),Z2687,Z2687⟩,⟨Z3578,(R Z6818 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z6853,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4592 u102 102),(R Z7691 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨Z2750,Z6044,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R Z7032 u54 54),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),Z4816,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,(R Z5563 u120 120),Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z6232 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R Z7226 u82 82),(R u65 Z434 65)⟩,⟨Z1364,(R Z5114 u126 126),Z1364,Z1364⟩,⟨Z2330,(R Z5719 u102 102),Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z6532 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,Z4372,Z7392,Z688⟩,⟨Z1512,(R Z5233 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2536 113),(R (R Z5813 u102 102) u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z6713,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z6899 u54 54),(R u1 Z40 1)⟩,⟨Z940,Z4636,(R Z7731 u94 94),Z940⟩,⟨Z1854,Z5486,Z1854,Z1854⟩,⟨(R u127 Z2849 127),(R Z6104 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3868,(R Z7096 u94 94),(R u22 Z267 22)⟩,⟨Z1238,Z4864,Z1238,Z1238⟩,⟨(R u106 Z2170 106),(R (R Z5585 u120 120) u126 126),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3082,Z6302,Z3082,Z3082⟩⟩,⟨⟨(R u106 Z495 106),(R Z4198 u84 84),(R (R Z7247 u82 82) u94 94),(R u106 Z495 106)⟩,⟨(R u12 Z1397 12),(R Z5148 u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2363,Z5748,Z2363,Z2363⟩,⟨(R u127 Z3258 127),Z6579,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R Z4434 u102 102),(R Z7567 u94 94),Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5254 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z5855,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z6748 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z6922,(R u1 Z100 1)⟩,⟨Z984,(R Z4710 u120 120),(R Z7785 u54 54),Z984⟩,⟨(R Z1918 u102 102),(R Z5520 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2929 49),Z6155,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3978,(R Z7124 u94 94),(R u15 Z318 15)⟩,⟨Z1290,Z4899,Z1290,Z1290⟩,⟨Z2212,Z5628,Z2212,Z2212⟩,⟨Z3110,Z6439,Z3110,Z3110⟩⟩,⟨⟨(R u12 Z569 12),(R Z4237 u84 84),(R (R Z7281 u54 54) u82 82),(R u12 Z569 12)⟩,⟨Z1424,(R Z5171 u126 126),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5774,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z6619,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4496,(R Z7623 u108 108),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5272 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z5934 u108 108),Z2647,Z2647⟩,⟨Z3540,Z6775,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3764,(R (R Z6987 u94 94) u108 108),(R u12 Z159 12)⟩,⟨(R Z1072 u86 86),Z4766,(R Z7843 u108 108),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),Z5545,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2978,(R Z6199 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4028,(R Z7184 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5070 u84 84) u120 120),Z1307,Z1307⟩,⟨(R u12 Z2252 12),(R Z5678 u102 102),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3162 127),Z6483,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4328,Z7324,(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R (R Z5213 u84 84) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2514 49),(R Z5791 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z6677 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),Z4540,(R Z7650 u54 54),(R u15 Z760 15)⟩,⟨Z1786,(R Z5299 u84 84),Z1786,Z1786⟩,⟨(R Z2697 u84 84),Z5996,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3591,(R Z6827 u54 54),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R Z6872 u54 54),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4602 u102 102),(R Z7696 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,Z5439,Z1826,Z1826⟩,⟨(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),Z6064,(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R Z7040 u82 82),(R u65 Z227 65)⟩,⟨(R u88 Z1165 88),Z4821,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2104 u42 42),Z5573,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),(R Z6252 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u102 102),(R (R Z7233 u82 82) u108 108),(R u65 Z446 65)⟩,⟨Z1371,Z5128,Z1371,Z1371⟩,⟨Z2343,(R Z5723 u102 102),Z2343,Z2343⟩,⟨(R u63 Z3244 63),Z6540,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,Z4392,(R Z7429 u108 108),Z692⟩,⟨Z1516,(R Z5237 u84 84),Z1516,Z1516⟩,⟨Z2541,Z5823,Z2541,Z2541⟩,⟨Z3456,Z6719,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R (R Z6906 u82 82) u94 94),(R u1 Z44 1)⟩,⟨Z962,(R Z4648 u126 126),(R Z7739 u54 54),Z962⟩,⟨(R Z1868 u108 108),(R Z5503 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6123,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3876,Z7104,(R Z294 u86 86)⟩,⟨Z1254,(R Z4870 u102 102),Z1254,Z1254⟩,⟨(R u106 Z2180 106),Z5598,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3088,(R Z6330 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u106 Z505 106),(R Z4206 u84 84),(R (R Z7252 u82 82) u108 108),(R u106 Z505 106)⟩,⟨(R u12 Z1402 12),Z5153,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2370 u42 42),(R Z5752 u126 126),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3265 63),Z6587,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4450,(R Z7578 u94 94),(R Z721 u94 94)⟩,⟨Z1629,(R Z5258 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2606 49),(R Z5860 u120 120),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3510,(R (R Z6753 u82 82) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z6940,(R u65 Z117 65)⟩,⟨(R Z992 u24 24),Z4716,(R Z7792 u54 54),(R Z992 u24 24)⟩,⟨Z1923,Z5530,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z6163 u54 54),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R Z7135 u54 54),(R u79 Z334 79)⟩,⟨Z1295,(R Z4903 u126 126),Z1295,Z1295⟩,⟨Z2231,(R Z5647 u120 120),Z2231,Z2231⟩,⟨Z3119,(R Z6450 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4242 u84 84) u120 120),(R (R Z7286 u82 82) u108 108),(R u12 Z580 12)⟩,⟨(R Z1443 u76 76),(R Z5182 u126 126),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2454,(R Z5778 u126 126),Z2454,Z2454⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R Z4504 u120 120),(R Z7633 u94 94),(R u79 Z744 79)⟩,⟨(R Z1733 u42 42),(R (R Z5276 u84 84) u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2664,Z5959,Z2664,Z2664⟩,⟨Z3559,Z6790,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z174,Z3774,Z6992,Z174⟩,⟨(R u22 Z1082 22),(R Z4772 u84 84),(R (R Z7848 u54 54) u108 108),(R u22 Z1082 22)⟩,⟨(R u104 Z2013 104),Z5549,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2991 u42 42),(R Z6211 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4038 u120 120),(R (R Z7191 u82 82) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1318,(R Z5093 u102 102),Z1318,Z1318⟩,⟨(R u12 Z2262 12),Z5696,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3166 127),(R Z6495 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4336 u102 102),Z7340,(R u15 Z630 15)⟩,⟨Z1499,(R Z5220 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R (R Z5795 u102 102) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R (R Z6682 u54 54) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4552 u126 126),Z7663,(R u15 (R u12 Z764 12) 15)⟩,⟨Z1791,(R Z5303 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2712 49),Z6008,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3614,(R Z6833 u94 94),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z6838 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4576,(R Z7679 u108 108),(R u79 Z786 79)⟩,⟨Z1808,(R Z5308 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6019,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R Z6999 u54 54),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R Z4780 u84 84),(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R u104 Z2074 104),(R Z5555 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3006,(R Z6219 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4122 u84 84),(R (R Z7216 u82 82) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1338 u82 82),(R Z5106 u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2317,(R Z5708 u102 102),Z2317,Z2317⟩,⟨(R Z3199 u54 54),(R (R Z6514 u94 94) u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),Z4354,(R (R Z7351 u54 54) u94 94),(R u79 Z648 79)⟩,⟨(R u22 Z1505 22),(R Z5225 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2529 113),(R (R Z5806 u102 102) u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z6695 u54 54),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z6879 u54 54),(R u65 Z32 65)⟩,⟨(R u22 Z882 22),(R Z4614 u102 102),(R (R Z7724 u94 94) u108 108),(R u22 Z882 22)⟩,⟨Z1834,Z5467,Z1834,Z1834⟩,⟨(R u63 Z2811 63),(R Z6084 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R (R Z7048 u82 82) u108 108),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R Z4829 u102 102),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2112 106),(R Z5578 u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4176,(R (R Z7238 u82 82) u94 94),Z459⟩,⟨Z1388,Z5138,Z1388,Z1388⟩,⟨Z2350,Z5739,Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z6556,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4413,(R (R Z7442 u54 54) u94 94),Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5832 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z6728,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R (R Z6912 u82 82) u108 108),(R u65 Z66 65)⟩,⟨Z969,Z4686,(R Z7760 u108 108),Z969⟩,⟨Z1880,Z5510,Z1880,Z1880⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6135,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3881,(R Z7116 u54 54),(R (R Z299 u86 86) u102 102)⟩,⟨Z1282,(R (R Z4875 u102 102) u126 126),Z1282,Z1282⟩,⟨(R (R u106 Z2185 106) u108 108),Z5611,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3095,Z6412,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),(R Z4216 u84 84),(R Z7259 u82 82),(R u15 Z531 15)⟩,⟨(R u12 Z1408 12),(R Z5159 u102 102),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u106 Z2387 106),(R (R Z5758 u102 102) u120 120),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3270 63),(R Z6596 u54 54),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4466 u126 126),(R (R Z7586 u54 54) u94 94),(R u15 Z728 15)⟩,⟨(R Z1655 u94 94),(R Z5264 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2624 113),(R Z5865 u126 126),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3528,(R Z6761 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z6974,(R u65 Z129 65)⟩,⟨(R u22 Z1031 22),(R Z4732 u126 126),(R (R Z7810 u54 54) u108 108),(R u22 Z1031 22)⟩,⟨(R (R Z1947 u40 40) u54 54),Z5536,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u113 Z2953 113),(R Z6184 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4006,(R Z7168 u54 54),(R u79 Z344 79)⟩,⟨Z1300,(R Z5062 u84 84),Z1300,Z1300⟩,⟨(R Z2240 u108 108),(R Z5654 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z6459,Z3124,Z3124⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z4250 u84 84) u126 126),(R Z7291 u82 82),(R u12 Z586 12)⟩,⟨Z1452,(R Z5189 u126 126),Z1452,Z1452⟩,⟨(R Z2479 u40 40),(R Z5783 u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3328,Z6664,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R Z4518 u102 102),(R Z7640 u94 94),(R u79 Z750 79)⟩,⟨(R u106 Z1752 106),(R (R (R Z5282 u84 84) u102 102) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2670,Z5979,Z2670,Z2670⟩,⟨Z3574,(R Z6813 u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z6846 u54 54),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4584,(R Z7685 u54 54),(R u79 Z793 79)⟩,⟨Z1814,(R (R Z5312 u84 84) u126 126),Z1814,Z1814⟩,⟨(R u113 Z2743 113),Z6032,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R Z7025 u54 54),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z4799,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5560,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3018,(R (R Z6225 u54 54) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R Z7223 u82 82),(R u1 Z415 1)⟩,⟨Z1343,Z5111,Z1343,Z1343⟩,⟨Z2327,Z5715,Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R Z6524 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4364,(R Z7386 u54 54),Z671⟩,⟨(R u22 Z1509 22),(R Z5230 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2533 113),(R (R Z5810 u102 102) u126 126),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3436,Z6708,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R Z6884 u82 82),(R u1 Z37 1)⟩,⟨Z925,Z4628,(R (R Z7728 u54 54) u94 94),Z925⟩,⟨Z1848,(R Z5477 u102 102),Z1848,Z1848⟩,⟨(R u63 Z2826 63),(R Z6096 u54 54),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3863,(R Z7057 u94 94),(R u22 Z261 22)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R Z4859 u102 102),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2167 106),Z5582,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3073,Z6283,Z3073,Z3073⟩⟩,⟨⟨(R Z484 u42 42),(R Z4186 u126 126),(R (R Z7244 u82 82) u94 94),(R Z484 u42 42)⟩,⟨Z1393,(R Z5145 u120 120),Z1393,Z1393⟩,⟨Z2357,(R Z5744 u120 120),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R Z6564 u54 54),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4422,(R (R Z7481 u54 54) u108 108),Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5249 u84 84) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z5836 u120 120) u126 126),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z6737 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z6919,Z88⟩,⟨Z978,(R Z4700 u120 120),(R Z7766 u54 54),Z978⟩,⟨Z1897,Z5517,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6148,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R Z7120 u94 94),(R u15 Z308 15)⟩,⟨Z1287,Z4892,Z1287,Z1287⟩,⟨Z2191,(R Z5621 u102 102),Z2191,Z2191⟩,⟨Z3101,(R Z6431 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z556 79),(R Z4230 u84 84),(R Z7264 u82 82),(R u79 Z556 79)⟩,⟨(R u12 Z1414 12),(R Z5163 u102 102),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5763,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6612 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4478 u102 102),(R Z7595 u54 54),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5268 u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z5871 u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z6767,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3761,(R Z6980 u54 54),(R u12 Z152 12)⟩,⟨Z1064,Z4758,(R Z7834 u108 108),Z1064⟩,⟨Z1990,Z5540,Z1990,Z1990⟩,⟨Z2965,(R (R Z6192 u82 82) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),(R Z4016 u102 102),(R Z7176 u82 82),(R Z374 u24 24)⟩,⟨Z1304,(R Z5067 u84 84),Z1304,Z1304⟩,⟨(R u12 Z2249 12),(R Z5662 u126 126),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3128 63),(R Z6474 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z590 12),Z4320,(R Z7305 u54 54),(R u12 Z590 12)⟩,⟨Z1491,(R Z5208 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R (R Z5787 u120 120) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z6672,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),Z4536,(R Z7647 u108 108),(R u79 Z755 79)⟩,⟨Z1770,(R (R Z5289 u84 84) u120 120),Z1770,Z1770⟩,⟨(R Z2694 u120 120),Z5991,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3579,Z6819,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z6854 u54 54),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4597 u102 102),(R (R Z7692 u94 94) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z6052,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3837,(R Z7034 u54 54),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z4817 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,Z5564,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6236,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4148,(R (R Z7227 u82 82) u94 94),(R u65 Z437 65)⟩,⟨Z1366,(R Z5118 u102 102),Z1366,Z1366⟩,⟨Z2338,(R Z5720 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z6535,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4374,(R Z7393 u54 54),Z689⟩,⟨Z1513,(R (R Z5234 u84 84) u126 126),Z1513,Z1513⟩,⟨(R u113 Z2537 113),(R (R Z5814 u102 102) u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z6714 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z6901 u82 82),(R u1 Z41 1)⟩,⟨Z941,(R Z4640 u120 120),(R (R Z7732 u54 54) u94 94),Z941⟩,⟨(R u104 Z1856 104),(R Z5487 u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2850 127),Z6107,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z269,Z3873,Z7098,Z269⟩,⟨Z1239,(R Z4865 u120 120),Z1239,Z1239⟩,⟨(R u106 Z2171 106),(R Z5586 u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3085,Z6311,Z3085,Z3085⟩⟩,⟨⟨Z502,(R Z4200 u84 84),(R Z7248 u82 82),Z502⟩,⟨Z1398,Z5149,Z1398,Z1398⟩,⟨Z2364,(R Z5749 u126 126),Z2364,Z2364⟩,⟨(R u127 Z3259 127),Z6580,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4436 u102 102),(R Z7573 u108 108),(R Z718 u94 94)⟩,⟨Z1606,(R (R Z5255 u84 84) u120 120),Z1606,Z1606⟩,⟨(R Z2593 u82 82),(R Z5857 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3503,(R Z6749 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z6929,(R u1 Z104 1)⟩,⟨Z985,(R Z4712 u120 120),(R Z7788 u108 108),Z985⟩,⟨(R Z1919 u102 102),Z5521,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),Z6156,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R Z7125 u94 94),(R u15 Z320 15)⟩,⟨Z1292,(R Z4900 u126 126),Z1292,Z1292⟩,⟨Z2214,(R Z5629 u120 120),Z2214,Z2214⟩,⟨Z3112,Z6440,Z3112,Z3112⟩⟩,⟨⟨(R u12 Z574 12),(R Z4238 u84 84),(R (R Z7283 u82 82) u108 108),(R u12 Z574 12)⟩,⟨Z1427,Z5178,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5775,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3316 u120 120) u126 126),Z6620,(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z741 15),Z4498,(R (R Z7625 u54 54) u108 108),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5273 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,Z5942,Z2658,Z2658⟩,⟨Z3542,Z6776,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z160,Z3765,(R Z6989 u94 94),Z160⟩,⟨(R Z1074 u86 86),(R Z4767 u126 126),(R (R Z7844 u54 54) u108 108),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),Z5546,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2986 u42 42),(R Z6200 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4030,(R Z7185 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1308,(R Z5071 u84 84),Z1308,Z1308⟩,⟨Z2259,(R (R Z5679 u102 102) u126 126),Z2259,Z2259⟩,⟨(R u127 Z3163 127),Z6484,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4330,(R Z7330 u54 54),(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),(R Z5214 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2515 49),(R Z5792 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R Z6679 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z761 15),(R Z4544 u120 120),(R Z7655 u108 108),(R u15 Z761 15)⟩,⟨Z1787,(R (R Z5300 u84 84) u120 120),Z1787,Z1787⟩,⟨(R (R Z2698 u84 84) u120 120),Z5999,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3595,Z6828,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z6875 u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4604 u102 102),(R Z7697 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,(R Z5440 u120 120),Z1827,Z1827⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6068,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R Z7041 u82 82),(R u65 Z232 65)⟩,⟨Z1168,Z4822,Z1168,Z1168⟩,⟨(R Z2105 u42 42),(R Z5574 u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3051 127),Z6255,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R Z7234 u82 82),(R u65 Z447 65)⟩,⟨Z1375,(R Z5129 u102 102),Z1375,Z1375⟩,⟨Z2344,(R (R Z5724 u102 102) u126 126),Z2344,Z2344⟩,⟨(R u63 Z3245 63),Z6547,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z693,Z4398,Z7431,Z693⟩,⟨(R u22 Z1517 22),(R (R Z5238 u84 84) u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2543 49),Z5824,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z6720 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z6907 u82 82),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),Z4676,Z7740,(R Z964 u84 84)⟩,⟨Z1871,Z5504,Z1871,Z1871⟩,⟨(R (R Z2881 u24 24) u54 54),Z6124,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z295 u102 102),Z3877,Z7106,(R Z295 u102 102)⟩,⟨Z1259,(R Z4871 u102 102),Z1259,Z1259⟩,⟨(R u106 Z2181 106),(R Z5599 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,(R Z6344 u54 54),Z3091,Z3091⟩⟩,⟨⟨(R Z506 u76 76),(R Z4210 u84 84),(R Z7254 u82 82),(R Z506 u76 76)⟩,⟨Z1403,(R Z5154 u120 120),Z1403,Z1403⟩,⟨(R Z2373 u42 42),(R Z5753 u102 102),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3266 63),Z6588,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4456,(R Z7580 u94 94),(R Z722 u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5259 u84 84) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),(R (R Z5861 u120 120) u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3515,(R Z6754 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z6941 u108 108),(R u65 Z118 65)⟩,⟨(R Z995 u24 24),(R Z4720 u126 126),(R Z7794 u54 54),(R Z995 u24 24)⟩,⟨Z1929,(R Z5531 u126 126),Z1929,Z1929⟩,⟨(R u113 Z2943 113),(R Z6164 u54 54),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3996,(R Z7150 u54 54),(R u79 Z335 79)⟩,⟨Z1296,(R Z5058 u84 84),Z1296,Z1296⟩,⟨Z2235,Z5648,Z2235,Z2235⟩,⟨(R Z3120 u108 108),(R Z6451 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4244 u84 84) u120 120),(R Z7287 u82 82),(R u12 Z581 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5183,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2475 u40 40),Z5779,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3324,(R Z6655 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4508,(R Z7635 u94 94),(R u79 Z746 79)⟩,⟨(R Z1734 u42 42),(R (R Z5277 u84 84) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z5960,Z2665,Z2665⟩,⟨Z3560,(R Z6791 u54 54),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3793,Z6993,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1084 22),(R Z4774 u84 84),(R Z7849 u54 54),(R u22 Z1084 22)⟩,⟨Z2029,(R Z5550 u126 126),Z2029,Z2029⟩,⟨(R u106 Z2994 106),(R Z6212 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4040 u120 120),(R (R Z7197 u82 82) u108 108),(R u88 Z391 88)⟩,⟨Z1324,Z5098,Z1324,Z1324⟩,⟨(R Z2263 u42 42),Z5700,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3175 u126 126),(R Z6496 u94 94),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4340,(R Z7341 u54 54),(R u15 Z634 15)⟩,⟨Z1501,(R (R Z5221 u84 84) u126 126),Z1501,Z1501⟩,⟨(R u113 Z2525 113),(R Z5802 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3403,(R (R Z6683 u54 54) u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4556 u102 102),(R Z7665 u54 54),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1796,(R (R Z5304 u84 84) u120 120),Z1796,Z1796⟩,⟨(R u49 Z2717 49),(R Z6011 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3615,(R (R Z6834 u94 94) u108 108),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z6839,(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4577 u120 120),(R (R Z7680 u54 54) u108 108),(R u79 Z787 79)⟩,⟨Z1809,(R (R Z5309 u84 84) u126 126),Z1809,Z1809⟩,⟨(R u113 Z2733 113),Z6020,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3826,Z7006,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R Z4781 u84 84) u120 120),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5556 u102 102) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u106 Z3007 106),(R Z6220 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4124 u84 84),(R Z7217 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5107,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2318,Z5711,Z2318,Z2318⟩,⟨Z3200,(R (R Z6516 u94 94) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R Z7352 u94 94),(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5226 u84 84) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2530 113),(R Z5807 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z6700,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R Z6881 u54 54),(R u65 Z34 65)⟩,⟨Z888,(R Z4616 u102 102),(R (R (R Z7725 u54 54) u94 94) u108 108),Z888⟩,⟨Z1838,Z5469,Z1838,Z1838⟩,⟨(R u63 Z2814 63),Z6088,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3860,(R Z7050 u82 82),Z244⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R Z4837 u126 126),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2113 106),Z5579,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R Z6275 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4178 u120 120),(R (R Z7239 u82 82) u94 94),(R u12 Z460 12)⟩,⟨Z1389,(R Z5139 u102 102),Z1389,Z1389⟩,⟨Z2351,(R Z5740 u120 120),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z6559,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4415,(R Z7443 u94 94),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5246 u84 84) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z5833,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z6729 u54 54),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R Z6914 u82 82),(R u65 Z68 65)⟩,⟨Z972,Z4688,(R (R Z7761 u54 54) u108 108),Z972⟩,⟨Z1885,Z5511,Z1885,Z1885⟩,⟨Z2912,Z6139,Z2912,Z2912⟩⟩,⟨⟨Z300,Z3882,Z7117,Z300⟩,⟨Z1283,Z4881,Z1283,Z1283⟩,⟨(R (R u106 Z2186 106) u108 108),Z5613,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3096,Z6416,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4218 u84 84) u102 102),(R (R Z7260 u82 82) u108 108),(R u79 Z550 79)⟩,⟨(R u12 Z1410 12),(R Z5160 u102 102),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5759 u102 102),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3271 63),Z6600,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4468 u126 126),(R Z7587 u94 94),(R u15 Z730 15)⟩,⟨Z1659,(R (R Z5265 u84 84) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R (R Z5867 u120 120) u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3530,(R (R Z6762 u54 54) u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z6977 u108 108),(R u65 Z130 65)⟩,⟨(R u22 Z1032 22),(R Z4751 u84 84),(R Z7813 u54 54),(R u22 Z1032 22)⟩,⟨(R (R Z1948 u40 40) u54 54),Z5537,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u113 Z2955 113),(R Z6186 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4008,(R Z7170 u54 54),(R u79 Z346 79)⟩,⟨Z1301,(R Z5063 u84 84),Z1301,Z1301⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6460,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z4252 u84 84) u126 126),(R (R Z7292 u54 54) u82 82),(R u12 Z587 12)⟩,⟨Z1470,(R Z5190 u120 120),Z1470,Z1470⟩,⟨(R u104 Z2494 104),Z5784,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3351,(R Z6667 u54 54),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R Z4520 u102 102),(R (R Z7641 u54 54) u94 94),(R u79 Z751 79)⟩,⟨(R u106 Z1753 106),(R (R Z5283 u84 84) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2671,Z5980,Z2671,Z2671⟩,⟨Z3575,(R Z6816 u54 54),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z6847,(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z4588 u126 126),(R Z7687 u54 54),(R u79 Z794 79)⟩,⟨Z1815,Z5421,Z1815,Z1815⟩,⟨(R u113 Z2744 113),(R Z6036 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R Z7028 u108 108),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),Z4813,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5561,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u63 Z3024 63),(R (R Z6227 u54 54) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R Z7224 u82 82),(R u1 Z426 1)⟩,⟨Z1356,(R Z5112 u120 120),Z1356,Z1356⟩,⟨Z2328,(R Z5716 u126 126),Z2328,Z2328⟩,⟨(R u63 Z3234 63),(R (R Z6527 u54 54) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z677,(R Z4366 u126 126),(R Z7389 u108 108),Z677⟩,⟨Z1510,(R Z5231 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R Z6711 u54 54),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R Z6890 u94 94),(R u1 Z38 1)⟩,⟨Z926,Z4632,(R Z7729 u94 94),Z926⟩,⟨(R u104 Z1850 104),(R (R Z5478 u102 102) u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2846 127),Z6100,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3864,(R Z7080 u54 54),Z262⟩,⟨Z1235,Z4862,Z1235,Z1235⟩,⟨(R u106 Z2168 106),(R Z5583 u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3074,(R Z6288 u54 54),Z3074,Z3074⟩⟩,⟨⟨Z491,(R Z4188 u126 126),(R (R Z7245 u82 82) u94 94),Z491⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨Z2358,(R Z5746 u126 126),Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z6568,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4428,(R Z7484 u54 54),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5250 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z5853,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,Z6745,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3730,Z6920,(R u1 Z91 1)⟩,⟨Z979,Z4704,(R Z7768 u54 54),Z979⟩,⟨Z1911,(R Z5518 u120 120),Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z6151 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R Z7122 u94 94),(R u15 Z309 15)⟩,⟨Z1288,Z4894,Z1288,Z1288⟩,⟨Z2192,(R (R Z5622 u102 102) u120 120),Z2192,Z2192⟩,⟨Z3106,(R Z6432 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),(R Z4232 u84 84),(R Z7266 u82 82),(R u79 Z557 79)⟩,⟨Z1416,(R (R Z5164 u102 102) u126 126),Z1416,Z1416⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5765 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z6615,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4484,Z7596,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5269 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z5872 u120 120) u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R Z6768 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3762,(R Z6983 u94 94),(R u12 Z155 12)⟩,⟨(R Z1070 u86 86),(R Z4759 u102 102),(R (R Z7835 u54 54) u108 108),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5541 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2966,(R Z6195 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4018,(R (R Z7177 u82 82) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1305,(R Z5068 u84 84),Z1305,Z1305⟩,⟨Z2250,(R Z5669 u120 120),Z2250,Z2250⟩,⟨(R u63 Z3137 63),(R Z6475 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u12 Z591 12),Z4322,(R Z7321 u94 94),(R u12 Z591 12)⟩,⟨Z1492,(R Z5209 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2510 49),(R Z5788 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z6675 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),Z4537,Z7648,(R u79 Z757 79)⟩,⟨Z1782,(R Z5290 u84 84),Z1782,Z1782⟩,⟨(R (R Z2695 u84 84) u120 120),Z5992,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3581,(R Z6824 u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z6855,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4598 u102 102),(R Z7694 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,Z5429,Z1821,Z1821⟩,⟨(R (R (R Z2801 u86 86) u120 120) u126 126),Z6056,(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R (R Z2801 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R Z7036 u54 54),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),Z4818,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,(R Z5565 u126 126),Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z6244,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R Z7228 u82 82),(R u65 Z440 65)⟩,⟨Z1369,Z5123,Z1369,Z1369⟩,⟨Z2341,(R Z5721 u102 102),Z2341,Z2341⟩,⟨(R u63 Z3239 63),Z6536,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,(R Z4387 u102 102),(R Z7395 u54 54),Z690⟩,⟨(R u22 Z1514 22),(R Z5235 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),(R (R (R Z5815 u102 102) u120 120) u126 126),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z6715,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z6904 u82 82),(R u1 Z42 1)⟩,⟨Z960,Z4644,(R Z7736 u108 108),Z960⟩,⟨(R u104 Z1857 104),Z5495,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2852 127),Z6119,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3874,Z7101,Z275⟩,⟨Z1247,(R Z4867 u126 126),Z1247,Z1247⟩,⟨(R u106 Z2172 106),Z5594,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z6312,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z503 106),(R Z4202 u84 84),(R Z7249 u82 82),(R u106 Z503 106)⟩,⟨(R u12 Z1400 12),Z5151,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2368,(R Z5750 u120 120),Z2368,Z2368⟩,⟨(R u127 Z3263 127),(R Z6583 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4440,(R Z7576 u54 54),Z719⟩,⟨(R Z1627 u24 24),(R Z5256 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z5858,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z6751 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z6930 u54 54),(R u65 Z115 65)⟩,⟨Z986,Z4713,(R (R Z7789 u54 54) u108 108),Z986⟩,⟨(R Z1920 u102 102),(R Z5523 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z6159,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3984 u84 84),(R (R Z7126 u54 54) u94 94),(R u79 Z328 79)⟩,⟨Z1293,(R Z4901 u120 120),Z1293,Z1293⟩,⟨Z2215,Z5643,Z2215,Z2215⟩,⟨Z3115,(R Z6444 u54 54),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z578 12),(R Z4239 u84 84),(R (R Z7284 u82 82) u108 108),(R u12 Z578 12)⟩,⟨Z1433,Z5179,Z1433,Z1433⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5776 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z6623 u54 54),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4500,Z7629,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5274 u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2659,Z5950,Z2659,Z2659⟩,⟨Z3543,(R Z6777 u54 54),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3767,(R (R Z6990 u54 54) u94 94),(R u12 Z161 12)⟩,⟨Z1075,(R Z4770 u84 84),(R (R Z7846 u54 54) u108 108),Z1075⟩,⟨(R u104 Z2007 104),Z5547,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2989 u42 42),(R Z6203 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z4032,(R (R Z7186 u54 54) u82 82),(R u88 Z382 88)⟩,⟨Z1314,(R (R Z5072 u84 84) u126 126),Z1314,Z1314⟩,⟨(R u12 Z2260 12),(R Z5684 u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3164 127),(R Z6488 u54 54),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4332,(R Z7332 u94 94),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5218 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z5793 u102 102) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z6680 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),Z4548,(R Z7658 u54 54),(R u15 Z762 15)⟩,⟨Z1788,(R Z5301 u84 84),Z1788,Z1788⟩,⟨(R (R Z2699 u84 84) u120 120),Z6000,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3596,(R Z6829 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z6876 u54 54) u108 108),(R u65 Z29 65)⟩,⟨(R u22 Z875 22),(R Z4608 u102 102),(R Z7702 u94 94),(R u22 Z875 22)⟩,⟨Z1828,Z5450,Z1828,Z1828⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),Z6072,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R (R Z7042 u82 82) u94 94),(R u65 Z233 65)⟩,⟨Z1171,(R Z4823 u120 120),Z1171,Z1171⟩,⟨(R Z2107 u42 42),Z5575,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3056 127),Z6256,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R Z7235 u82 82),(R u65 Z449 65)⟩,⟨Z1376,Z5134,Z1376,Z1376⟩,⟨Z2345,Z5726,Z2345,Z2345⟩,⟨(R u63 Z3247 63),Z6548,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4400,(R Z7432 u54 54),Z694⟩,⟨(R u22 Z1518 22),(R Z5241 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2544 49),Z5826,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,Z6721,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R Z6908 u82 82),(R u65 Z62 65)⟩,⟨(R Z965 u84 84),Z4678,(R Z7746 u54 54),(R Z965 u84 84)⟩,⟨Z1873,(R Z5505 u126 126),Z1873,Z1873⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z6128 u94 94),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3878,(R Z7107 u94 94),(R (R Z296 u86 86) u102 102)⟩,⟨Z1260,(R Z4872 u102 102),Z1260,Z1260⟩,⟨(R u106 Z2182 106),Z5604,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3092,Z6348,Z3092,Z3092⟩⟩,⟨⟨Z512,(R Z4212 u84 84),(R (R Z7255 u54 54) u82 82),Z512⟩,⟨(R u12 Z1404 12),Z5155,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u106 Z2375 106),(R Z5755 u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3267 63),Z6591,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4458 u120 120),(R (R Z7583 u94 94) u108 108),(R Z723 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5260 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),(R Z5862 u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z6755 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,Z6943,(R u65 Z126 65)⟩,⟨(R Z996 u24 24),(R Z4724 u120 120),Z7795,(R Z996 u24 24)⟩,⟨Z1931,Z5532,Z1931,Z1931⟩,⟨(R u113 Z2946 113),Z6168,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4000,(R Z7163 u108 108),(R u79 Z340 79)⟩,⟨Z1297,(R Z5059 u84 84),Z1297,Z1297⟩,⟨(R Z2236 u108 108),(R Z5649 u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),(R Z6452 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u12 Z583 12),(R Z4245 u84 84),(R (R Z7288 u54 54) u82 82),(R u12 Z583 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5186 u126 126),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2476 u40 40),(R Z5780 u120 120),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3325,(R Z6656 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4510 u126 126),(R Z7637 u94 94),(R u79 Z747 79)⟩,⟨Z1735,(R (R Z5279 u84 84) u102 102),Z1735,Z1735⟩,⟨Z2666,(R Z5963 u82 82),Z2666,Z2666⟩,⟨Z3561,Z6806,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3794,Z6995,(R Z189 u76 76)⟩,⟨(R u22 Z1093 22),(R (R Z4775 u84 84) u102 102),(R Z7852 u54 54),(R u22 Z1093 22)⟩,⟨(R u104 Z2061 104),(R Z5551 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2995,(R (R Z6214 u82 82) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u104 Z392 104),Z4044,(R Z7199 u82 82),(R u104 Z392 104)⟩,⟨Z1330,Z5103,Z1330,Z1330⟩,⟨Z2295,(R Z5702 u120 120),Z2295,Z2295⟩,⟨Z3184,(R Z6500 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R Z7343 u94 94),(R u79 Z645 79)⟩,⟨(R u22 Z1502 22),(R Z5222 u84 84),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2526 113),(R Z5803 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3410,(R (R Z6684 u54 54) u108 108),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z766 15),Z4560,(R Z7673 u108 108),(R u15 Z766 15)⟩,⟨Z1797,(R Z5305 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2719 49),(R Z6012 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R Z6835 u94 94),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32943 ok32943)
