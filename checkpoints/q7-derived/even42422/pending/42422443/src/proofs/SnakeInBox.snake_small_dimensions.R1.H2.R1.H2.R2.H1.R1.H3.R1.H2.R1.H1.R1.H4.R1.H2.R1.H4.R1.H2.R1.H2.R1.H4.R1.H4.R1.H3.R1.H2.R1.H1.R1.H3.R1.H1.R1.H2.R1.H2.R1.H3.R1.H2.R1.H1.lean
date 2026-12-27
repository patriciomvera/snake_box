import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s30796 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359023) (lf 108864000065606) (lf 155653)) (node (lf 1319055) (lf 9150359772062875484200) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 105014769352746) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 8117459182130410602508) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 3211625) (lf 8117513262709334491216) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 8264961094718503436332) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 114362027966544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7047094321) (lf 7453376399873705295892) (lf 7047094321) (lf 7047094321))) (node (node (lf 7600842263877932630150) (lf 8264898028930557345808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 90673421238059478307651596) (lf 123159932829786) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443482325) (lf 8117306057544056471560) (lf 16443482325) (lf 16443482325)) (node (lf 206716307144808) (lf 7748542328248197529636) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14429642887) (lf 12482723864) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 909832137485139980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218709) (lf 1044909887589253128) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105567) (lf 990889780730806320) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1098999267706437724) (lf 872488965)) (node (lf 6509830173) (lf 136350717116456) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 120959097602096) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 945832894810177548) (lf 8121032745) (lf 8121032745))) (node (node (lf 5033517067) (lf 3424633) (lf 1098999263142969436) (lf 5033517067)) (node (lf 128105521160357) (lf 8043735273822407524396) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223433) (lf 122610311331932) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 945837292856688660) (lf 16443662547) (lf 16443662547))) (node (node (lf 114909770817677) (lf 9664266256) (lf 114909770817677) (lf 114909770817677)) (node (lf 96218744414351) (lf 1008922871206674504) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711868629) (lf 101164196954120) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 9003056033251550101540) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550643867) (lf 6420223628153316507676) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 891794096455729172) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 6272631652368769122316) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 1044938474622779440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3539277) (lf 8560280145480326545468) (lf 1105927)) (node (lf 1368227) (lf 8265096200508301541416) (lf 1368227) (lf 1368227)) (node (lf 119860593516682) (lf 127556168122472) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255266859) (lf 9002749779680795328532) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720907) (lf 3441023) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218878664843) (lf 123156980039726) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222141603906) (lf 630578717843881992) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 7305676355290286866468) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 756690501989793816) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 860264503768612872) (lf 3288702993) (lf 3288702993)) (node (lf 138003542139083) (lf 1044936277747367944) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 8560226090190170095654) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 8264916049926136627228) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 860280998322323492) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 6936741460621285212172) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 1044949469739221040) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 9003056051943247773766) (lf 13355901063)) (node (lf 1368103) (lf 9150368781461153497132) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 945866978798223434) (lf 1695823) (lf 1695823)) (node (lf 909391) (lf 7305712375291212873748) (lf 909391) (lf 909391))) (node (node (lf 3154255887) (lf 774698303697911824) (lf 3154255887) (lf 3154255887)) (node (lf 33538124898341) (lf 13825065032) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995624981) (lf 7305577260705321746440) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 8117369123332002562084) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046450943836164) (lf 783720896249823256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1089971177395601554) (lf 990866691188293640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321749) (lf 8117477194329896861704) (lf 6510321749) (lf 6510321749)) (node (lf 141304224522429) (lf 1044936280029069354) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117288054694580748428) (lf 7822347314543632957468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 90167202013220) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 7674647252368028483596) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8117477217419641045042) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 1044946176573243466) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 783718698971414568) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 1004423674591936554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 7674755338759085572108) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3375473) (lf 8560280156475442823248) (lf 79174032212100)) (node (lf 57727112241161) (lf 927836086473392172) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 1098992666073096272) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385142991847472) (lf 9002902902068126203924) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 26939175837705) (lf 6715389541134645952528) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915460059277) (lf 138553498501216) (lf 103915460059277) (lf 103915460059277)) (node (lf 65426781003847) (lf 747672308155727880) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130793) (lf 9002920925262728740900) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143619751945) (lf 15033171992) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475176) (lf 1004423672578670604) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520916) (lf 666609713886167052) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056415) (lf 103366441533488) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 7674737350748855124028) (lf 2483134469)) (node (lf 270353) (lf 8043618178033072422952) (lf 270353) (lf 270353)) (node (lf 1477237857751474184) (lf 12818677808) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 136904835915945) (lf 1044912086612508684) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468516) (lf 8043744281021662281772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 123709085573265) (lf 127550597431391) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315731) (lf 1044916484659019796) (lf 16846315731) (lf 16846315731))) (node (node (lf 936828446616682632) (lf 119856431841296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 1135026961187029064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034138836) (lf 990866690986606600) (lf 15034138836) (lf 15034138836)) (node (lf 8389615675) (lf 936839987327270950) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 7600815248872875294748) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 936853735786283028) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 7305649320498383061004) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 990900775847247920) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 1098981670956924988) (lf 4764803079)) (node (lf 10773096719422698307588) (lf 8265105207707556298792) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241787979) (lf 909835989198389318) (lf 6241787979) (lf 6241787979)) (node (lf 16846250187) (lf 765693307761541140) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743109) (lf 1008898686447255592) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649227) (lf 954858784151896110) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 7453115184498247565320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 801730896981262372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161207443) (lf 954848888546885656) (lf 14161207443) (lf 14161207443)) (node (lf 401449) (lf 860277697908342792) (lf 401449) (lf 401449)) (node (lf 8191345281055680184474) (lf 7453331357280361742344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 9003001991155533185062) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230797) (lf 783712101901647900) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570745373) (lf 891802892548751396) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 9002776796880513089548) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 115455969345584) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 8560226109981379395658) (lf 13745036271623)) (node (lf 100617059377319) (lf 11543314476) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 1044946171204460618) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 8560090972305744085012) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239495) (lf 927820693310210064) (lf 3154239495) (lf 3154239495)) (node (lf 59927477723179) (lf 15033172040) (lf 59927477723179) (lf 59927477723179)) (node (lf 1745107) (lf 8559955857719852957704) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 990893084097871908) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 94562832187416) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396146124410372118) (lf 74774039224328) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 68725987057693) (lf 7748569334452799012872) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 9002920928561263624234) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414157133615890572) (lf 8043744272225569259548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175925887369248) (lf 860285396503117862) (lf 175925887369248) (lf 175925887369248)) (node (lf 1908965) (lf 936849886958714892) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 936846586276347954) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1044949475108126800) (lf 1335429)) (node (lf 1564823) (lf 100066832859176) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 105015306240048) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 9002920912068589207564) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368641532036) (lf 3506545) (lf 9003056057440805912656) (lf 92368641532036)) (node (lf 57727649128457) (lf 1116987273641525292) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 1044950569250971730) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255348851) (lf 8560199058696801173524) (lf 8255348851) (lf 8255348851))) (node (node (lf 82209907429036952849072140) (lf 9150359758868735950864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 95119165653132) (lf 8265123229802647207990) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134471) (lf 8117315064743311228936) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 936838889694953508) (lf 17249018101) (lf 17249018101))) (node (node (lf 1261025489527685128) (lf 116553870278680) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16644513960) (lf 76973062479884) (lf 16644513960) (lf 16644513960)) (node (lf 1135030266232471708) (lf 7305577262904345001996) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1958111) (lf 115461069619248) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 909830486070214716) (lf 11074084997)) (node (lf 15100813469) (lf 981877083783888936) (lf 15100813469) (lf 15100813469)) (node (lf 7181393995) (lf 891817741525762098) (lf 7181393995) (lf 7181393995)) (node (lf 128108541542568) (lf 6567779561946705330196) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962452104) (lf 8265123224305089069100) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123159329751184) (lf 1099005867393450088) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007157) (lf 828753601907441700) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 954842291477479440) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 8265105231896812109908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644833492) (lf 7748434226463977652232) (lf 16644833492) (lf 16644833492)) (node (lf 8255135803) (lf 1044936279760633894) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 8264898035527627112476) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 1004423673115541524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305041) (lf 8560027917512914272268) (lf 15101305041) (lf 15101305041)) (node (lf 3457287) (lf 936859778536783920) (lf 3457287) (lf 3457287)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 7748569368537659473990) (lf 79187223900077411688054791)) (node (lf 10773348923200854310916) (lf 9150593959243499175976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241738765) (lf 990900776048754758) (lf 6241738765) (lf 6241738765)) (node (lf 7315742765) (lf 891794094777827348) (lf 7315742765) (lf 7315742765))) (node (node (lf 702640716170477700) (lf 16643981347) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633859947400709554314) (lf 12214403126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361361107) (lf 8559919828922833928200) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 909817289648767012) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7748434236364146507923) (lf 783718697226534936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225878437907) (lf 105012487651336) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 846751503984590856) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 846770192460939306) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 119857237147676) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 936838888822538276) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 891789696731316236) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 1098999263142838320) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 945866979670638666) (lf 13745036271621)) (node (lf 100617059360903) (lf 119858310889516) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 122609103372362) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 891813891221798932) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 85771570872336) (lf 9731956871) (lf 9731956871)) (node (lf 59926672416805) (lf 123159127523406) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416787) (lf 6272631650169745866760) (lf 16443416787) (lf 16443416787)) (node (lf 16577781975) (lf 7674692301558441803812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 981879282806915096) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 666609717040283660) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 9002947931467330224136) (lf 8389369885) (lf 8389369885)) (node (lf 1007735) (lf 8560280135584721895466) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 9298167905236374257692) (lf 778273) (lf 778273)) (node (lf 680003) (lf 936853736994242598) (lf 680003) (lf 680003)) (node (lf 1876133) (lf 101164465881100) (lf 1876133) (lf 1876133)) (node (lf 3309861) (lf 8560280139982768406578) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 115461069832274) (lf 1204363)) (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (node (lf 126458200121478) (lf 111063492804656) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274569) (lf 936825695555420172) (lf 7047274569) (lf 7047274569))) (node (node (lf 5033271307) (lf 3309941) (lf 1044950569519480914) (lf 5033271307)) (node (lf 128104447402149) (lf 8265069181109560524844) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416017) (lf 1044956072647655516) (lf 5436416017) (lf 5436416017)) (node (lf 8255332435) (lf 8117504222524730900500) (lf 8255332435) (lf 8255332435))) (node (node (lf 114908697059469) (lf 7822203192758487072784) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189349415) (lf 963883575726948424) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211661586583) (lf 8117333079141820743688) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 8560280132286187012132) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 1008922871206674456) (lf 6107127819) (lf 6107127819)) (node (lf 11585104750433446281242) (lf 860280997248581652) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778327) (lf 8559955859918876213260) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 134152767569968) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1155205) (lf 3539273) (lf 8560226102284798001212) (lf 1155205)) (node (lf 319523) (lf 8043708250025619996712) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 1044940128856637490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7674584206371291693076) (lf 1925227) (lf 1925227))) (node (node (lf 1946296333) (lf 3539325) (lf 1946296333) (lf 1946296333)) (node (lf 58827026554891) (lf 9298167914032467279916) (lf 58827026554891) (lf 58827026554891)) (node (lf 63227757764691) (lf 5460866824533992112136) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250681428) (lf 8117315080136474017828) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5570207763) (lf 9150512881256066826256) (lf 5570207763) (lf 5570207763)) (node (lf 3288719377) (lf 9298140915524447191126) (lf 3288719377) (lf 3288719377)) (node (lf 50033349713947) (lf 909828288926007304) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 8117477210822571278374) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 94568469331996) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 81371108990996) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 7674593209172499939340) (lf 17248821457) (lf 17248821457)) (node (lf 3326217) (lf 111057922768944) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 8560235114981610897478) (lf 13355786375)) (node (lf 1026915284316102818) (lf 6862972516317008347180) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315529741) (lf 108858899685446) (lf 7315529741) (lf 7315529741)) (node (lf 8389500973) (lf 990873288056373268) (lf 8389500973) (lf 8389500973))) (node (node (lf 774704907479523460) (lf 123156241842248) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 12482838586) (lf 26941055131685) (lf 26941055131685)) (node (lf 1089990970819895442) (lf 6272559592575707807752) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8121147507) (lf 90167201628196) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190542357) (lf 981877083783626776) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213631667) (lf 909832137216704520) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241869909) (lf 8117459179931387346952) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 990885382684278826) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572181645) (lf 927827290380369948) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 1004423674189283364) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876069) (lf 990868890009862156) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7453376416366379712562) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 9003002010946742485066) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 819749695013699628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 990906280049344592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976937) (lf 7453331363877431509012) (lf 7449976937) (lf 7449976937))) (node (node (lf 13892706443) (lf 92368640737296) (lf 13892706443) (lf 13892706443)) (node (lf 33538124849165) (lf 136353669906516) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 6936714436824497684488) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 7674737337554715590692) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 11677319192) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418983) (lf 105012756086796) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 9002956938666584981512) (lf 123709890977949) (lf 123709890977949)) (node (lf 1720442135784570974) (lf 101167015542832) (lf 1720442135784570974) (lf 1720442135784570974))) (node (node (lf 778263) (lf 7600833269868454576168) (lf 778263) (lf 778263)) (node (lf 1867908) (lf 1004423674323501094) (lf 1867908) (lf 1867908)) (node (lf 7047274567) (lf 846753703007846412) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1098976173398786098) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 1098987173078532166) (lf 90119)) (node (lf 1564833) (lf 9297933724652820332584) (lf 1564833) (lf 1564833)) (node (lf 47833655336967) (lf 891817740988891178) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577798375) (lf 8560181039900245147660) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454791) (lf 3309929) (lf 8560235120479169036368) (lf 92918464454791)) (node (lf 57727112241189) (lf 9150404810258172526636) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 114356457824336) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 7674737328758622568468) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1187857) (lf 9150341744470226436112) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 136354072559706) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832803989) (lf 8560027915313891016712) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554793) (lf 8117477209723059650596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 589848) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 936825694683004940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890928797) (lf 9003056017858387312648) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105535) (lf 1044932977064558640) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 127555697737832) (lf 1409359877)) (node (lf 2214797329) (lf 138549740404776) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874249) (lf 122610311200816) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 8560280119092047478796) (lf 7047028777) (lf 7047028777))) (node (node (lf 9597722763) (lf 3449251) (lf 1099005860212736104) (lf 9597722763)) (node (lf 128104447385737) (lf 8265096202707324796972) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750363153) (lf 1098999263142862940) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 8560280123490093989908) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817673) (lf 113259361976336) (lf 114909770817673) (lf 114909770817673)) (node (lf 131403384971431) (lf 1117009263874179144) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950551) (lf 846751500763267080) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 1098968476817391652) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 92369446043676) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 909832138022010900) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 738667307924226060) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 103361341259824) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 990895279363031100) (lf 1006706695)) (node (lf 1400995) (lf 9150539916047970631720) (lf 1400995) (lf 1400995)) (node (lf 128656686538890) (lf 12348915807) (lf 128656686538890) (lf 128656686538890)) (node (lf 7181262891) (lf 747678909252026388) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 129204361732267) (lf 136351119769646) (lf 129204361732267) (lf 129204361732267)) (node (lf 102157552558725185994768402) (lf 828739306377019400) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 7674611236765148987428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013707411) (lf 774704900767711256) (lf 12013707411) (lf 12013707411)) (node (lf 401453) (lf 630578720997998600) (lf 401453) (lf 401453)) (node (lf 121510733373595) (lf 101164197445640) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 945847188461338662) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 9150359765465805717532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 105014366699556) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 7305676342096147333132) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 114356457701424) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 1098987168515063878) (lf 13356032135)) (node (lf 56628003266567) (lf 9297942734051098345516) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523139655) (lf 990902975072010314) (lf 44535523139655) (lf 44535523139655)) (node (lf 909359) (lf 7453286327881157722132) (lf 909359) (lf 909359))) (node (node (lf 5301739535) (lf 783705503086870544) (lf 5301739535) (lf 5301739535)) (node (lf 24741897609229) (lf 14227767368) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 7453151213295266594824) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 846777896021753892) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187332) (lf 11543085080) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1089973376418857106) (lf 1004423672310235144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555767837) (lf 8560199052099731406856) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 101166479147050) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 8043735265026314502172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175925887369248) (lf 1098983323445657636) (lf 175925887369248) (lf 175925887369248)) (node (lf 7315693605) (lf 9002812825677532119052) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 8560199075189475590194) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 111063023321162) (lf 1106053)) (node (lf 1564827) (lf 7822203205952626606120) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 1044940128319766570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7748542315054057996300) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 3441009) (lf 990906274479308880) (lf 756683911430455428)) (node (lf 26940786647049) (lf 954857684640268332) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465225) (lf 990907373118521426) (lf 5436465225) (lf 5436465225)) (node (lf 1657384043480219696) (lf 7674755343157132083220) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 44531361882121) (lf 774698305577123856) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915460010125) (lf 138555109113976) (lf 103915460010125) (lf 103915460010125)) (node (lf 12617996332616565440534) (lf 828753600028393480) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775456441) (lf 7748569349845961801764) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330320810210796666888) (lf 16643981336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16644513974) (lf 1044940126306500620) (lf 16644513974) (lf 16644513974)) (node (lf 1008927827197329564) (lf 6567707499954620760076) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056383) (lf 108863999754288) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8117459208518689669180) (lf 2483200005)) (node (lf 6509830161) (lf 927833887450136616) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 7248535600) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 9003056020057410568204) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1044928033423917192) (lf 8265105209906579554348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15034097870) (lf 127558314983528) (lf 15034097870) (lf 15034097870)) (node (lf 16846315699) (lf 9003056024455457079316) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 123154966773776) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1071961176664260774) (lf 1117015860944044104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 1044909887320358920) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255332411) (lf 990883183661023270) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111115) (lf 7822176177757792567324) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 936830092729516052) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585320401457348640) (lf 7453223273088327909388) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293443) (lf 1044943972181000240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 7674755370644922777670) (lf 4764852231)) (node (lf 10773348923201055662114) (lf 9298122875837170237480) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7315529803) (lf 909835982755938374) (lf 7315529803) (lf 7315529803)) (node (lf 16846250155) (lf 801722100888240148) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293082253) (lf 1116985074618228776) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022219) (lf 1008901980485648430) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 7674476113383164837896) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 101166076002340) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013756563) (lf 1008892084880637976) (lf 12013756563) (lf 12013756563)) (node (lf 401425) (lf 738665112055087112) (lf 401425) (lf 401425)) (node (lf 9224371956933029675162) (lf 7674692286165279014920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 1044926380263669798) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 102265050841116) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 909832139095752740) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 801717702841729036) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 1098993765584617520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133315338247) (lf 3440993) (lf 9002947967751213940810) (lf 40133315338247)) (node (lf 96218610196615) (lf 113261241024556) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 1044957722653294666) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 801722104780570644) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 954842291477086224) (lf 5301723143) (lf 5301723143)) (node (lf 59926403964941) (lf 16643981384) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416787) (lf 666607518889443336) (lf 16443416787) (lf 16443416787)) (node (lf 16712130775) (lf 1044936279626416164) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702747794) (lf 927836086473162776) (lf 116558702747794) (lf 116558702747794)) (node (lf 1396180759362289686) (lf 1098983321566609416) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8389369941) (lf 8117504215927661133832) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606779068) (lf 8117504234619358806058) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270363) (lf 9298122869240100470812) (lf 270363) (lf 270363)) (node (lf 21475229728) (lf 105015709843494) (lf 21475229728) (lf 21475229728)) (node (lf 15638241445) (lf 945857086213472268) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 9002947954557074407474) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 114361558204496) (lf 1138823)) (node (lf 1564815) (lf 102265856147496) (lf 1564815) (lf 1564815)) (node (lf 126458200178887) (lf 12819300400) (lf 126458200178887) (lf 126458200178887)) (node (lf 9076870068535266164902) (lf 7748569336651822268428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3539313) (lf 1098992666073202768) (lf 1138699)) (node (lf 10920940892388331929608) (lf 1135001672419442732) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465169) (lf 115455969452114) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 909808495837659156) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072136) (lf 9297933711458680799248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103365704237196) (lf 8265069188806141919290) (lf 103365704237196) (lf 103365704237196)) (node (lf 14430134423) (lf 8560036922513145774088) (lf 14430134423) (lf 14430134423)) (node (lf 141303956283577) (lf 9002947946860493013028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 123151745351704) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1098955282677751820) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 120958627840048) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122437) (lf 3424585) (lf 9002920938456868274236) (lf 1122437)) (node (lf 15100813457) (lf 1008898681950765096) (lf 15100813457) (lf 15100813457)) (node (lf 6107521035) (lf 909832140035276850) (lf 6107521035) (lf 6107521035)) (node (lf 1117020816129425576) (lf 828752501322055700) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 134153237332076) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727597867093) (lf 6936723459416915230756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 963849490866438160) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 8265123246295321624660) (lf 3288719405) (lf 3288719405)) (node (lf 1794139) (lf 8117369107938839773192) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 8560136018197622521894) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 9150341751067296202780) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1044940126843371540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821469) (lf 738667311950757900) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 945866977925742640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 8117504250012521594950) (lf 9597689991)) (node (lf 95119098552453) (lf 9298167911833444024360) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315480589) (lf 1004423676470984774) (lf 7315480589) (lf 7315480589)) (node (lf 8389501035) (lf 909808493555744788) (lf 8389501035) (lf 8389501035))) (node (node (lf 774698310208405636) (lf 16644333688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913990596238000266) (lf 116560447045686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092909203) (lf 630578721870413832) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 936838887815643172) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1220629) (lf 11274616856) (lf 1220629) (lf 1220629)) (node (lf 11289920813158002606098) (lf 860285394489851912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321755) (lf 9002857859474782650376) (lf 6510321755) (lf 6510321755)) (node (lf 14020088513050675216444) (lf 891806189405732906) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916332482716) (lf 945846088077295652) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990891) (lf 909804095509233676) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 127550597431344) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 9002956974950468698186) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 123156845821996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 1098989367538212938) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 990893083024130068) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 702640711539064848) (lf 11745239183) (lf 11745239183)) (node (lf 33538393350157) (lf 136353267253326) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916693) (lf 738665108900970504) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 8117414159328276348964) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1008900880973791256) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 860277698176778252) (lf 101717107859607) (lf 101717107859607)) (node (lf 105181121531399715726983196) (lf 8117513223126915891208) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007727) (lf 990885383758381098) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 6420241649148895789096) (lf 221207) (lf 221207)) (node (lf 15369674885) (lf 945860936248999974) (lf 15369674885) (lf 15369674885)) (node (lf 1892455) (lf 1098979473544347660) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 9003001997752602951730) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1098993770148298834) (lf 1335443)) (node (lf 2214830105) (lf 117659019165736) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442438) (lf 114362027737136) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500754985) (lf 9002947933666353479692) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033287691) (lf 3342709) (lf 1098993765584830546) (lf 5033287691)) (node (lf 101716168335497) (lf 9150512896649229615148) (lf 101716168335497) (lf 101716168335497)) (node (lf 794705) (lf 1044956066809110620) (lf 794705) (lf 794705)) (node (lf 7718199347) (lf 8560226080294565445652) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059465) (lf 8264925050528321617936) (lf 114908697059465) (lf 114908697059465)) (node (lf 25841409253391) (lf 1008919572671742024) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 8560054936911655288840) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018089) (lf 990882085223497764) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 1135023662652096536) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446215706) (lf 105013292957716) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778319) (lf 666609717912698892) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 909830483788398640) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 936852083834486844) (lf 11074183301)) (node (lf 352291) (lf 8265069178910537269288) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 1098983324385181746) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 8117306064141126238228) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020038157) (lf 3359103) (lf 3020038157) (lf 3020038157)) (node (lf 90068884478223274941366282) (lf 9298276000423524368428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026200147) (lf 6051162634893771505672) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087124272316500) (lf 8560036937906308562980) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570256915) (lf 8043744265628499492880) (lf 5570256915) (lf 5570256915)) (node (lf 401455) (lf 9298167937122211463254) (lf 401455) (lf 401455)) (node (lf 104576584825608357357895706) (lf 936849886690279432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 8560199068592405823526) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 774704902646890524) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094124077) (lf 122605479493652) (lf 4094124077) (lf 4094124077)) (node (lf 15101206689) (lf 8117315066942334484492) (lf 15101206689) (lf 15101206689)) (node (lf 3293453) (lf 1098989367538040880) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8560280150977884684358) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 783720897994670124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315628045) (lf 1098987168514957382) (lf 7315628045) (lf 7315628045)) (node (lf 892973) (lf 1044916484390125588) (lf 892973) (lf 892973))) (node (node (lf 1171471) (lf 1008922871206674467) (lf 1171471) (lf 1171471)) (node (lf 33538393350187) (lf 116560715481146) (lf 33538393350187) (lf 33538393350187)) (node (lf 1089990970954113170) (lf 666607514862911496) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147495) (lf 1098968476816900132) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 1008898681950502936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 133603213598867) (lf 909801897895477256) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 891787500258377736) (lf 8389369947) (lf 8389369947)) (node (lf 139105067049149) (lf 1044928579018031146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 981870486714122268) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150084252) (lf 1044940127917113380) (lf 138551150084252) (lf 138551150084252)) (node (lf 7315726437) (lf 1044912086343614476) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 7748524321546269409330) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 1044946171472969802) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 7600878308063751618604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191291231262545068174) (lf 990906273606893648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726417) (lf 8117414150532183326740) (lf 7315726417) (lf 7315726417))) (node (node (lf 11745222791) (lf 756683907067609104) (lf 11745222791) (lf 11745222791)) (node (lf 59927477723173) (lf 138552693194836) (lf 59927477723173) (lf 59927477723173)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253)) (node (lf 66528440393833) (lf 8560181053094384680996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 95662343831576) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 860285394758287372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766869) (lf 8560280116893024223240) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 846774590507466800) (lf 2105595) (lf 2105595))) (node (node (lf 10551960966120767406094) (lf 7822194198753371848744) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 15302557828) (lf 1044940128051331110) (lf 15302557828) (lf 15302557828)) (node (lf 7047274535) (lf 9002857861673805905932) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 990895284463304764) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 936859785516154954) (lf 155655)) (node (lf 1826977) (lf 95668786282536) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 909832139498405930) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 891789699281633292) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3342697) (lf 945870278205522000) (lf 92918464454789)) (node (lf 26940786663433) (lf 9297978762848117375020) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223439) (lf 122609506025552) (lf 6510223439) (lf 6510223439)) (node (lf 1657385143260479536) (lf 8117459186528457113620) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 26939175854089) (lf 6420241635954756255760) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915460059301) (lf 138553095848026) (lf 103915460059301) (lf 103915460059301)) (node (lf 16443416725) (lf 738665112927502344) (lf 16443416725) (lf 16443416725)) (node (lf 16712130805) (lf 8560199067492894195748) (lf 16712130805) (lf 16712130805))) (node (node (lf 963870385950048390) (lf 14227767320) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297257) (lf 945832893937762316) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218653) (lf 1098953083654602760) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 97863783039024) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1099005864776204392) (lf 2483101701)) (node (lf 270361) (lf 7896026211044618059816) (lf 270361) (lf 270361)) (node (lf 1477237857751474246) (lf 127556167467056) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 66527500509225) (lf 990868891083964428) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160329) (lf 9150539918246993887276) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436416017) (lf 1099000919389798492) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 990873289130475540) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 116557896908816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403384971407) (lf 1135023662652096584) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950549) (lf 909801896485978120) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 765703199339659302) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 6715371533333206204444) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 909808494965243924) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 828752500785184780) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1098981670956531760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 9003002003250161090620) (lf 1543577607)) (node (lf 1466531) (lf 9298113868637915480104) (lf 1466531) (lf 1466531)) (node (lf 128657491845258) (lf 134153237889140) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040943819) (lf 9002758786880050085908) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (node (lf 102815948431499) (lf 138550143057966) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 6936606350433440595976) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 8560054952304818077732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161191059) (lf 10469212184) (lf 14161191059) (lf 14161191059)) (node (lf 3288702993) (lf 860268901815189512) (lf 3288702993) (lf 3288702993)) (node (lf 138003407790235) (lf 1098979473275912200) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 8560280133385698639910) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 9297933718055750565916) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 105015709827108) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 8560054939110678544396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 1098992666072973360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7748569370736682729546) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465414) (lf 1004423676739420234) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 7674647256766074994708) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154239499) (lf 9663873040) (lf 3154239499) (lf 3154239499)) (node (lf 59926403964965) (lf 14362001480) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 7674512142180183867400) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 909828290805055524) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 819749693805658136) (lf 117108525670547) (lf 117108525670547)) (node (lf 8929061901273685835922) (lf 1044940126038065160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389402717) (lf 909801898767892488) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 891806191956049962) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117414157133615939724) (lf 8265096193911231774748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 21475328048) (lf 1098968476817285156) (lf 21475328048) (lf 21475328048)) (node (lf 7852564517) (lf 846777894411141132) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 7748569357542543196210) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1098989372101787722) (lf 1138821)) (node (lf 1826971) (lf 8264925063722461151272) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 105014769844266) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 8117477196528920117260) (lf 16577781959) (lf 16577781959))) (node (node (lf 92368171745412) (lf 3457393) (lf 9003002014245277368400) (lf 92368171745412)) (node (lf 57727649128485) (lf 981879282807144492) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523123217) (lf 1004423677276291154) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 7748542319452104507412) (lf 1990771) (lf 1990771))) (node (node (lf 82208726765350394861289480) (lf 7600833256674315042832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 846771849111306380) (lf 1008906378532159542) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672278) (lf 6936723444023752441864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 8117504231320823922724) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330320810210796666888) (lf 16912449560) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 1044912086343999500) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 828743704692031500) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 111063023042608) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 8560181066288524214332) (lf 9463472261)) (node (lf 794657) (lf 954855485617012776) (lf 794657) (lf 794657)) (node (lf 6107553867) (lf 134153237332016) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093924) (lf 1098955282677858316) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 9150548925446248644652) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 123159329751184) (lf 1099005865245966440) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 1098959680724369428) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 136349106503696) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1071961176664260750) (lf 8043744299713359953998) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644751572) (lf 74774038839304) (lf 16644751572) (lf 16644751572)) (node (lf 8255266907) (lf 1044926379994775590) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698373275) (lf 7895963154052764991516) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 945837291984273428) (lf 138001260044443) (lf 138001260044443)) (node (lf 12986944728738600452128) (lf 7674584201973245181964) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 108858899480624) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 8560199086184591867974) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 8265123222106065813544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436432397) (lf 945864779774967878) (lf 5436432397) (lf 5436432397)) (node (lf 15772246187) (lf 101165002260500) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 1116987276527599660) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 1135002771931070510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092925651) (lf 7748263089678137262088) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 846766893926055972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161240211) (lf 1134992876326060056) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 860278797419986952) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 8117414143935113560072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 1098969576329019430) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 10469572636) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021037) (lf 909817291058266148) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876131) (lf 101164465389580) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 1044956066809086000) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666164743) (lf 3473761) (lf 8117513259410799607882) (lf 22541666164743)) (node (lf 127005338443943) (lf 116559775957036) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967755) (lf 111063493083210) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 9002812830075578630164) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 1008885487810838544) (lf 5301985295) (lf 5301985295)) (node (lf 33538393350181) (lf 16912449608) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 9002677715489687502856) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 101166076493860) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558232961156) (lf 954857684640038936) (lf 116558232961156) (lf 116558232961156)) (node (lf 1396180759362191382) (lf 1098953083654496264) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6241820701) (lf 8560226073697495678984) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 8560226092389193351210) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270359) (lf 8265123215508996046876) (lf 270359) (lf 270359)) (node (lf 581699) (lf 860290894061338662) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 990893082487259148) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 8117513246216660074546) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1098992670636671056) (lf 1204359)) (node (lf 1826959) (lf 11274879016) (lf 1826959) (lf 1826959)) (node (lf 117661570228358) (lf 105015977410608) (lf 117661570228358) (lf 117661570228358)) (node (lf 1908841) (lf 8117504218126684389388) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3178869) (lf 8560280157574954451026) (lf 1812045835)) (node (lf 101716168335525) (lf 7822347323339725979692) (lf 101716168335525) (lf 101716168335525)) (node (lf 6510223433) (lf 1098993770618060882) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 9002920916466635718676) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849055752) (lf 95667175669776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103365704188044) (lf 8265096210403906191418) (lf 103365704188044) (lf 103365704188044)) (node (lf 16577650887) (lf 747672312182259720) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 8117513238520078680100) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107144219) (lf 954876376337989656) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 860277698713649172) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 7674512144379207122956) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 127555697705008) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 7748569363040101335100) (lf 10000375941)) (node (lf 123156108116112) (lf 1134999473396187176) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829979639883) (lf 945860937054306354) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093864) (lf 7305649324896429572116) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 9298140892434703007788) (lf 32438747504683) (lf 32438747504683)) (node (lf 15034097808) (lf 134148204101727) (lf 15034097808) (lf 15034097808)) (node (lf 112434676557187077582389332) (lf 7453232293481722200100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812111379) (lf 1116971880478736400) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 9298167936022699835476) (lf 3288719401) (lf 3288719401)) (node (lf 51133398278219) (lf 9002812823478508863496) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 7674755353052736733222) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 9297915703657241051164) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 1044916484390510612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304993) (lf 9002749775282748817420) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 990902974870536240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 936857581392625734) (lf 10134560903)) (node (lf 125905692598437) (lf 9298275998224501112872) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315628113) (lf 1044943978019749958) (lf 7315628113) (lf 7315628113)) (node (lf 68726792478765) (lf 936830091722620948) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774704907479523466) (lf 16643981379) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8633913991695749628042) (lf 123157516910646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380739747986) (lf 9002641686692668473352) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1135043461982748884) (lf 990882084149395492) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46730922074131) (lf 92363808899096) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289920815357025861650) (lf 105015709597704) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 7453376393276635529224) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050138345532) (lf 909820588183650346) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 121508719763613) (lf 136349911810076) (lf 121508719763613) (lf 121508719763613)) (node (lf 138551150198956) (lf 990896932388569124) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990819) (lf 936825693676109836) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 134148204101680) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 8560280153176907939914) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 136350985551916) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 945870283775557712) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1044936278552674324) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 6346436645261274316816) (lf 13892722831) (lf 13892722831)) (node (lf 59927477755949) (lf 119860995244116) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810645) (lf 6567779555349635563528) (lf 1810645) (lf 1810645)) (node (lf 16577650871) (lf 8560136017098110894116) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1116987273641295896) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669479) (lf 738667311078342668) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890978005) (lf 8560235080896750436360) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 1044928579286925354) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 94569274638376) (lf 221199) (lf 221199)) (node (lf 1867988) (lf 945847187588923430) (lf 1867988) (lf 1867988)) (node (lf 7449944167) (lf 8117414146134136815628) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1044932977333436466) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 729663413244969092) (lf 3440961) (lf 1044956072177893468) (lf 729663413244969092)) (node (lf 2214830097) (lf 119858042454056) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 122609505796144) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 8117513225325939146764) (lf 7047258185) (lf 7047258185))) (node (node (lf 2885902347) (lf 3252619) (lf 1044956067077619804) (lf 2885902347)) (node (lf 128105521160359) (lf 9298086849239174463532) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223377) (lf 1044957723861254236) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 936830093601931284) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 100065222246416) (lf 88520417976457) (lf 88520417976457)) (node (lf 11142328842871013457934) (lf 1117005965339246664) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9076798001593970114710) (lf 765686710691774472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 9003001990056021557284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 1008926169741606936) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 105015709696020) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 9002677717688710758412) (lf 1843423) (lf 1843423)) (node (lf 141304157634784) (lf 936852081955274800) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1220741) (lf 3391821) (lf 9002947960054632546364) (lf 1220741)) (node (lf 417827) (lf 7896161319033439420456) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 114362028589136) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 8560027921910960783380) (lf 7315742763) (lf 7315742763))) (node (node (lf 3020136461) (lf 3383707) (lf 3020136461) (lf 3020136461)) (node (lf 90068884532266470469812234) (lf 11677532206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033483997203) (lf 6124949611188743929864) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936101522781798484) (lf 747687705345048612) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570453523) (lf 9298122862643030704144) (lf 5570453523) (lf 5570453523)) (node (lf 3288719377) (lf 9150593986731289870426) (lf 3288719377) (lf 3288719377)) (node (lf 121510733439179) (lf 945857085945036808) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 9002920926362240368678) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 7895981168451274506268) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 1098983322371915796) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005126304) (lf 8560036924712169029644) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375377) (lf 945870276460675120) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 990900776921169990) (lf 13355835527)) (node (lf 1026913085091496068) (lf 7822203208151649861676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1495254456089575498) (lf 936859779543466058) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 8389500973) (lf 81371108605972) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973579) (lf 1008922871206674499) (lf 1140973579) (lf 1140973579)) (node (lf 26941055131661) (lf 136351925076026) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 6567707497755597504520) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 7453286336677250744356) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187346) (lf 1116985074618007576) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 837769598262853778) (lf 945830694914506760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 9002902895471056437256) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 93465736511530) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730829) (lf 1116978477548503068) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 1044925280483532836) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 76973062094860) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 8117459203021131530290) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 9003056054142271029322) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 7822239236948668891180) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 1004423677142073424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726385) (lf 8560136008302017871892) (lf 7315726385) (lf 7315726385))) (node (node (lf 13892706439) (lf 7822176171160722800656) (lf 13892706439) (lf 13892706439)) (node (lf 59926403915789) (lf 123159664394326) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745045) (lf 7453223270889304653832) (lf 1745045) (lf 1745045)) (node (lf 206716307161204) (lf 891802893421166628) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14429642899) (lf 954858784151683096) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 891817738975625228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733455517) (lf 990866692060708872) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105591) (lf 936846584397054000) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 7895981175048344272936) (lf 1319067) (lf 1319067)) (node (lf 15302557828) (lf 105014501408806) (lf 15302557828) (lf 15302557828)) (node (lf 7449927719) (lf 7453376395475658784780) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 1044938479991849020) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155659) (lf 3506479) (lf 990902981044699210) (lf 155659)) (node (lf 1269911) (lf 6862972514117985091624) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 990896932791222314) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257831) (lf 9002902897670079692812) (lf 15638257831) (lf 15638257831))) (node (node (lf 756683911430455428) (lf 3285391) (lf 9002956978249003581520) (lf 756683911430455428)) (node (lf 57727649128487) (lf 9297996777246626889772) (lf 57727649128487) (lf 57727649128487)) (node (lf 663631) (lf 1098992671106433104) (lf 663631) (lf 663631)) (node (lf 1657385143260282928) (lf 891794097328144404) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 44531361898505) (lf 94567664025616) (lf 44531361898505) (lf 44531361898505)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 9002749773083725561864) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 909817291930681380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13745439023113) (lf 14630469656) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630952) (lf 990868890211549196) (lf 12416630952) (lf 12416630952)) (node (lf 139103053717661) (lf 6051198665889813790732) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056431) (lf 1098976173398310960) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 134152767570028) (lf 1409392645)) (node (lf 6509830169) (lf 8264961092519480180776) (lf 6509830169) (lf 6509830169)) (node (lf 12101532530700077023240) (lf 127550328922160) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751456828358694338600) (lf 9003001976861882023948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 828755251310133384) (lf 9298113870836938735660) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223377) (lf 127556167499880) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 9003001981259928535060) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674566190327676371080) (lf 117657408552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 131403384938639) (lf 1008926169741606984) (lf 131403384938639) (lf 131403384938639)) (node (lf 136354475983060) (lf 936823494652854280) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615707) (lf 101166210220070) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 756690504137375772) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 1004413777510744084) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457348688) (lf 6936714439023520940044) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260675) (lf 936857579513495600) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 1044938474891575356) (lf 2617319431)) (node (lf 1351717) (lf 8043744278822639026216) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 1004423675799896124) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943787) (lf 765693303735009300) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167038635) (lf 8264961095818015064110) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 7305541231908302716936) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 765702103854563364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 85766739034136) (lf 12013723795) (lf 12013723795)) (node (lf 3288670225) (lf 666607518017028104) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029675210) (lf 7305757404690416893960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 990883184735125542) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 95667980976156) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 891817740586237988) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 765688909715030028) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 990907372917112880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3375457) (lf 8117504252211544850506) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 102266124582956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 1044946177043005514) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960495) (lf 8117369114535909539860) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723147) (lf 79169669234704) (lf 5301723147) (lf 5301723147)) (node (lf 33538124898317) (lf 14630469704) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832804051) (lf 8117233999950018412552) (lf 14832804051) (lf 14832804051)) (node (lf 16712130803) (lf 936849888569327652) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670533) (lf 837764092583575576) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 105012488142856) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 9002920909869565952008) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 8560199070791429079082) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8117414155484147122316) (lf 9298113862040845713436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 21475328032) (lf 105014500917286) (lf 21475328032) (lf 21475328032)) (node (lf 16443580645) (lf 909828289194442764) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 8117504239017405317170) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 990906279579582544) (lf 1204357)) (node (lf 1237135) (lf 9297942731852075089960) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 1098983323848310826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 8560199054298754662412) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368641532038) (lf 3482023) (lf 1044949470007853136) (lf 92368641532038)) (node (lf 57727112224777) (lf 1008900880974020652) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223439) (lf 1044950575089516626) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 8117477200926966628372) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907429028706310520840) (lf 8264916043329066860560) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103365704237220) (lf 8265096208204882935862) (lf 103365704237220) (lf 103365704237220)) (node (lf 12618104422856248573974) (lf 7674593206973476683784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283625) (lf 8560226089090658467876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1261025489527685140) (lf 113254932742168) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136351858475176) (lf 1044957718492545036) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 6936642381429482881036) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023615) (lf 114361557975088) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8117477222917199183932) (lf 10000343173)) (node (lf 10805813393) (lf 963862685005971496) (lf 10805813393) (lf 10805813393)) (node (lf 7181295691) (lf 134148203995184) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425576) (lf 738671705970737172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 1044936279962468488) (lf 9298122878036193493036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027440272) (lf 1099005860212703327) (lf 14027440272) (lf 14027440272)) (node (lf 9224480056519836713138) (lf 747687701318516772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155217544) (lf 138548129792016) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1071961176664227982) (lf 9298122896727891165262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644833494) (lf 7453286321284087955464) (lf 16644833494) (lf 16644833494)) (node (lf 8255266875) (lf 91266713255974) (lf 8255266875) (lf 8255266875))) (node (node (lf 8043618171440365453450) (lf 8043537106642709839900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 990873288258060308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457250336) (lf 8117306059743079727116) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408135) (lf 1098987168514752560) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 909835983628353606) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 9298140890235679752232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315628107) (lf 990900782491205702) (lf 7315628107) (lf 7315628107)) (node (lf 893035) (lf 846758097833033748) (lf 893035) (lf 893035))) (node (node (lf 6346382602072256233604) (lf 14227767331) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810658) (lf 7822347324439237607470) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211795902611) (lf 8117197971152999383048) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863588) (lf 891802890870849572) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 774711497837576216) (lf 14161436819) (lf 14161436819)) (node (lf 32439284424723) (lf 860280996443275272) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 8560136001704948105224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 101166478655530) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638229) (lf 116558702215196) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021021) (lf 936853736860024868) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 846753699786522636) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 120953527566384) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 8560235117180634153034) (lf 40133852209159)) (node (lf 100616656707719) (lf 117659287601196) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300559) (lf 111057922941002) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 846777894948012052) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 6198808649475800924176) (lf 9731956875) (lf 9731956875)) (node (lf 26941055082509) (lf 116562057658446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 6125057697579801018376) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 1098979475154960420) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558702747780) (lf 963864884028997656) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957927) (lf 860268902083624972) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 936823496532164616) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204125884) (lf 936842188229836842) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270351) (lf 9298140883638609985564) (lf 270351) (lf 270351)) (node (lf 614467) (lf 891817740720455718) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1044936278015803404) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8560235103986494619698) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 990907379091210322) (lf 1335431)) (node (lf 8191210140627507527822) (lf 113260972589096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126457663250566) (lf 108864469516336) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121032807) (lf 8560226075896518934540) (lf 8121032807) (lf 8121032807))) (node (node (lf 2885787659) (lf 3277173) (lf 990907373990936658) (lf 2885787659)) (node (lf 92919941079177) (lf 7896134299634698403884) (lf 92919941079177) (lf 92919941079177)) (node (lf 663625) (lf 1098993765584724050) (lf 663625) (lf 663625)) (node (lf 7986896979) (lf 7748569341049868779540) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724190736521) (lf 6715398548333900709904) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433647) (lf 954876376337989704) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 765686706665242632) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 945846088949710884) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644179) (lf 981901273039798296) (lf 3959644179) (lf 3959644179)) (node (lf 67624059232299) (lf 860278798225293332) (lf 67624059232299) (lf 67624059232299)) (node (lf 778331) (lf 8117234002149041668108) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 12348915760) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 8117504244514963456060) (lf 11074117765)) (node (lf 303139) (lf 7822347321140702724136) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 1004423675128807474) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355080077480) (lf 7453223277486374420500) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 1946263563) (lf 3506557) (lf 1946263563) (lf 1946263563)) (node (lf 32438747488267) (lf 9150593961442522431532) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 134155384815724) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 7674593222366639472676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 7896134284241535614992) (lf 3422724115) (lf 3422724115)) (node (lf 3288719401) (lf 8265123247394833252438) (lf 3288719401) (lf 3288719401)) (node (lf 67626072694859) (lf 846777894142705672) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 7748542329347709157414) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 6420241642551826022428) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 1044957719029415956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474257) (lf 747674507178983436) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 1044946171204288560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9002947965552190685254) (lf 11208302727)) (node (lf 774711505958748292) (lf 95669054717996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6241787917) (lf 108864469827654) (lf 6241787917) (lf 6241787917)) (node (lf 1024109) (lf 945837291111579668) (lf 1024109) (lf 1024109))) (node (node (lf 774704907278172292) (lf 116553870278691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 1089988771796639890) (lf 6051198663690790535176) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023543) (lf 1044925280483147812) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 954855485616750616) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816619585683) (lf 891817738707189768) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 7748524298456525225992) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 936842186350526506) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386137229) (lf 138548935098396) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 990882084351082532) (lf 138551150198940) (lf 138551150198940)) (node (lf 1089999768121016482) (lf 945832893065068556) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3391773) (lf 8117414167024857743410) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 990902975944425546) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 945870277333106768) (lf 113813078204559) (lf 113813078204559)) (node (lf 1076488969238724782) (lf 101165002752020) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745222795) (lf 6420223621556246741008) (lf 11745222795) (lf 11745222795)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 828752500516749320) (lf 16443482325) (lf 16443482325)) (node (lf 9150697582724241866934) (lf 846766897147379748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 1135001672419213336) (lf 5838659591) (lf 5838659591)) (node (lf 100617327796375) (lf 860280996711710732) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 945830695786921992) (lf 139103322218715) (lf 139103322218715)) (node (lf 974943) (lf 1098971775352274986) (lf 974943) (lf 974943))) (node (node (lf 188431) (lf 774711499716657192) (lf 188431) (lf 188431)) (node (lf 1736836) (lf 990896932522786854) (lf 1736836) (lf 1736836)) (node (lf 7986815079) (lf 8560136003903971360780) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 9003056040948131495986) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 120958627971164) (lf 1089541)) (node (lf 270365) (lf 123156577386536) (lf 270365) (lf 270365)) (node (lf 44535120453641) (lf 115461539381296) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 8560235083095773691916) (lf 8121032777) (lf 8121032777))) (node (node (lf 5033385995) (lf 3375481) (lf 9003056064037875679324) (lf 5033385995)) (node (lf 101716168319113) (lf 7896161321232462676012) (lf 101716168319113) (lf 101716168319113)) (node (lf 663569) (lf 120953527591004) (lf 663569) (lf 663569)) (node (lf 16846332147) (lf 9002947938064399990804) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697043081) (lf 102264245534736) (lf 114908697043081) (lf 114908697043081)) (node (lf 11142328842871013425166) (lf 1135020364117164104) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 15101255893) (lf 801715503818473480) (lf 15101255893) (lf 15101255893)) (node (lf 17249018041) (lf 1044925280752042020) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361547) (lf 1117015860944044056) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 891817739512496148) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 6125057699778824273932) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 990895278289027120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3457357) (lf 945859283089244220) (lf 1351813)) (node (lf 1351843) (lf 8043735271623384268840) (lf 1351843) (lf 1351843)) (node (lf 128657491869899) (lf 115461540216914) (lf 128657491869899) (lf 128657491869899)) (node (lf 8255266891) (lf 738671709997269012) (lf 8255266891) (lf 8255266891))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 116559910174766) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618214931) (lf 6272523563778688778248) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 765702099828031524) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10134659219) (lf 9150593946049359642640) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 12818571312) (lf 3288703017) (lf 3288703017)) (node (lf 121510733439131) (lf 990893082218823688) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 8117504232420335550502) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 8043555121041219354652) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 860278799299035172) (lf 8389107771) (lf 8389107771)) (node (lf 942181) (lf 765688905688498188) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 990906273405468720) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 1044943972449714246) (lf 11208417415)) (node (lf 1026915284114751620) (lf 8264925065921484406828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495245659191197708) (lf 1004417079669555274) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1957999) (lf 1098959680723877908) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 702640708586242064) (lf 1140973575) (lf 1140973575)) (node (lf 59926672416811) (lf 138550948364346) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045651) (lf 6936642379230459625480) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 7748434241857140441124) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 1134999473395925016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1089973376620322978) (lf 990896930509520904) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 7748542312855034740744) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 8117369126630537445418) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6936696433977169445004) (lf 1134992876326420508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 105014367191076) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1098955282677366796) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7748542335944778924082) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 1098989367538319434) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 7896026213243641315372) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 1044957723055947856) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315529777) (lf 846758101054357524) (lf 7315529777) (lf 7315529777))) (node (node (lf 13892968591) (lf 8043537100045640073232) (lf 13892968591) (lf 13892968591)) (node (lf 59927477723149) (lf 136353804124246) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416725) (lf 7674584199774221926408) (lf 16443416725) (lf 16443416725)) (node (lf 206716307161192) (lf 9002902910864219226148) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282159239) (lf 1008901980485435416) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 891789698409218060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 9003001974662858768392) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 945853783786012720) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 8264916056523206393896) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1098983323579875366) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 7674737324360576057356) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 990900782021443654) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p30796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45963219164a28f1ab48a351058bc644128d5c059221105ae11f816aa22b0fb488a51278b3e449a8d4c03907f1436e2f490daa15f17c485750d18afe4342870c03d21c10cae1f0832a86630f84198425d847e097212bc23f04ad12062d18480859b090c16642d184860b42167c243059d151e2cf8546a19b0914866447b8b4611ea23cc5a308f111fe2d1847e86fb0f7c1be438187be0e021c1c3df07050ede1ee83b687630f741d843af87ba0eba13cc24104f109d6120827484f7090413d42d384860b4a1aec24506b90d86122836084e70904139451d8b4214721bdc3df06f50dfe1ef837e86cb09141b2435f848a0d7a1b1c24506c50b5612182d48a9f167c2a7454b8b3e152a2a4c59f0a9115362cf854c8b7b16742de516d848645b28b0c23f22c144661229118a1fb0f7c87e51a780724372282c03d0a09453e09b8353229e05828d2c12d00b609da8d1c18f234321ac3e7c8a30f9d467e19480fb01e6021a3f0c7e103f51fee45187faa33b0ad456e485b90e2216a406c8a31019466e02d8216a3330afc1d751978342077a8cac4f90121464e3e48898a323018c308841aa31f03ec07b801c8b5716542d5518d9cb23e7c0dc8dd8a28b08fc3039145001609e28c5c0ef042d1f7641287dca2f708b48bd51898e720ec22d7c5950b5d461e01983faa30b21ac450c8a3114133166629185037a06fc65c518599ce06e466751838c0e18ba662ccdf198a06ec6a651818efa1e143b2517d8d5a45f28bfc19f018a077a8bec14f09ad45ee2ca85ab22460fa21d9c3dd076545e63bf876aa2ef183c305879486a708f41a9517585ea0bfc6d151738e720eca441c5f90092189c03f88830f6f21943db483b8c0a105a400c83b10010ed61ee83b4a2e30f7439c83b4a2df06840f2516d8c9a02c4169516b8b0a12d26e0c22f019604aa197c3e1065d097e11f85ef04bd36fe6df8dc71b820b7c6fc4dc7a1520b6c6e34dbf9b7e373c1748ddca2d30cac8b3c6730cde175a15ec23b012e0af28b2c23b01420af28b1c23f061645628b0c5f1007e09728afc1390056138c87b915d8f8e057a3e4c8650f91456e01b8256a2b300dc12f4d798e320e423b1c76309ee1b423e5c8170f95036601f80d89ae735cc27284e11af135ce6b984e31afd1d162e485cb0e89433e30890cea2af198c19e80e106394556079812a8b5b165425385aca22317840129110a2a7178c31e823b012e441415d91518ffa1faa8a7c8090f8944c689987970f291c7611991308e171c2c38e8794a29b028415d514b85820b0c222480991562022097c65b0cae2ae2094c12f040204a28a4c0f5024d451e0a784daa28b17ac06c514386de433a8a0c0a9088144fe0d1819f088144f62d08181003a067410b513b903244e645e8800a26f080c1098126a26b21a43ebc8b30fad44ce39a87330bad44c6079812c84b73b4c79482811a4d036611f825a81ab035400680d884ef090413b512f8152110a867c241219d44b60fa8110a2571cdc2bf876a866f198c19b868888fb168c07f847ca25302a422251278e7613442a551258b2a08b489085ad22472084437c87110dd448611683eaa23f1cc40cd8398a23b167c1ee87430f29446e01e83f8a2331ab40a7836083d31a742eb86e90da5079e0f381fd03d1445e2ef824ea22b17fc027840ca2270934456c07d0fda1ed645687b4a22308dc17d8250a21f06c42c7510d8b921112885c28f049944262e38416a20f1d2c27286bca20b08dc01482fd04a1440e1d18216a203074408e80cea1ff1d3435e47a98f52225c35e50fd8dea060c1bf50fb801a0fe287cc4e30272058287bc5e504a143d60b087c78fde1c3e44387c68e071c0c3878794a1e705d436e90f183221bfc453c7d110e2229a877c20103fe0cbc3c68380a1db05cc36f836d0dfe096640588bd113d05be39b854a82d717ac12c409182de003c0b5408f8122002c04750eb8e121c6c3ca50e7828205a2871c64d0162110a0a0c141027e085a857c5e91e3d041608280250046439c8718e2e88fb19d423e432d87c20cb23b7c5a30cea12020e6c1c5039a031410b813f215d1db63b6877b0edd42be12080d1003a07140e690aea183091486050e98b4611f2873c5f1003e0fe2872c7f9105b219441650e3803e438241dc8bd1111209e455883a8f431e84413483f911e20fa3fec8ab0ff9213e3d4884e910317e420547a58f4a2202414c7a51051438627e83f6a1bf17c41fc47f7915a1fda282c5ed0a0943762f483f88a0b14141fd432987c20ca286dc4fd07f543662f885e91b611fd645587f4a1af08fc12f50d590da1efe44787be830305f40c0801ca1a705fc0bd801ca1a31cdc0d1854aa19f018c13c50cd82860d8236ac083010a0072368c6d50b961b42865d0c91b7e0bf47ae50c985e20bbc16c8dc69d7f368c76c82eb1d7d431e7918edb05ee36d2862c2fd05e2377a861c6810cfe408a860c1430d460d8285fc19f0346111285ec2010412079285dc36f0715093611b824ca17309042e8835904f542de0a1801ca16b42d433f867b1f4142d67d18681208d2c6e24b849b090e2c6a859c7830f0242c602d90af80be085a856c29506290ff601c83fca15742ac8568021004a361a856d0ab19ae00a465c50ab8046009c0158cbaa1530bfc17a82e91b7d429e17482f505f63afa852c22d07cd) (ReplayFast.packedGroup 6 0x1f5c40d83e6a47708cc4c580f3043e0ee40e081c302b202d457c81250a3e019c57f817524730f9c8e48190a46b434c1c0520189522bcc3308add0326087c1dc91ed243a208442387db0382070c229846508022bfc4c58159240148b690b89d50ace087c91a418d93aa45a41e68add0326087c1dc892d069647b441087db245a06342528aea831b27541a591ed10421f0440e87cf043e46d40c6522d8aa248b20c6c9d51f7e262c9118115022606ec0c651b5869647b441087c1043e46d45758075131548de3a1854ea2d345a45839217161645a458389d5044215a491ac3b9242548ce06480c3003948c62a7854d09961642917c4010dca05e4287522d8172070a915c33901c248a61f491e502210d6e39e835aa44f03c4096435b834a0d6c1db522380ea2baa8b4d1f3161627541dc865722d21dfc1ed83d724462b0c15f9221065a24b407f834b15e64896330921ca447198c19d921ca44303cc90fc2bf065945a68b483daa377275453a80bd125a03541a28ddca2d32c2c32b91f313aa45a41eb91bb125a0d2c7e151bb8cae08cc2de921f15e603d409583091f860cec8dd521f84660f7432b859d23be0ee4469866123ea4874581833b035a15d4561871d01e6021409582170a5a030c0c051699616195c4ea857123e60ee41eb921f125a0d2c8f6921d10361dcc8b4521f8cae477c1dc84a915e619848fa8b030e8606b490e833b158603cc15f8329076e16c413491190a9548768f6921ba39a1a1a8fac6570ae20654393842d0eaa47d429d5219835a153245cc7550fbb1f7445c5217892a2baa90acb07045a2c2c1dc8565242716a4908c873241f208c1f3520d85aa0c42905c33f066a0d1c53a8ac3125a48260798dc0a40f015c13b51afa35e16a2896d12d038548163038276a40705d40c852018a3e2be28ffc2310b0a16f28fec60508f147ee3088418a3ef082409351e78e4e14ea8efd1df0efe1dec51083b923ee2c1c24d879d06921d848f389d5045a47641e783d107d2154c53a881f1606196c44681a30d0e1534330866323f345b45798ac301fe0cb28fbca2123be1e641a48b0b0cae0ee48f98aeb0c46477434551f5906e22da8f9c49715d547be3308af2a3bf28841dc8aeb092e188c8f7834923e627541e88a7523c6196c583868b0b0a08c444985bd1046477c1f48229125947ce510834915d6188c24b83b923da206440f8813111a1a2c19b86890cb62b0c3b9865f0cc229d457983cd01fe2b740c9839b23e30acc19651ef95d6288424b862316160d2432b868b111620cc4c58079085147b610f83e8a3d70fa48f4c82110de16ba8f3c3b90442159c8ec51e58f8220828f1c22d07d2208443784950b5d4786079832ca3bf2bac8e091dd9126208c1f491db844a262a8ecc3e9224616a28ebc5e9230547562f38632a3a7223434451d18152035a8e7c7370a9947364118892806300c412e418d83ee06328e5d1bf0b5d47263e88820884f100421351c7a29a022a8e2c873104642928e1c033011946d624191b4a383120c2548af30c46198434451bf90de224287bd0f7022546f642187bca3772b0c8dcc675065946de28f8418a36b02e408a51b38616456a8d8c5e907e946be3aa9199912e21a28bac2891dad45a644b8754a2bf208443791ac84bb17ac12e515383462c0a8a6c05300aa085a88bc7ab0fc9441e0fd887aa203044434390f78f86224a043c013010d43be44385c4a16f00c412b4dc78ad216aa463ccd709c6341a462c14f0d5a0d8a461c3e122d1220e210888291830bcc6e348bf8bc2441a45ec5e521fd22ce12290b691630f748cc48ab85f645d2451c23722bd227617e9152911f190c8a64881840643ba438c3ed1101219601590f690c308dc88b4825805a4402124c23704910aee11d82ba88730fbc21c440d87da1032133c23904cd099611c8264849f08dc127424b846e092a128c23704a10d5611e8354898b0fc4262440987da1022205c3ed0815103e1f6840e89830fc426044c987e21322261c3f1098514ee2cb853a88cf166c23347df904a1f7a411c8251045204641288108fa720943e947c3904a1f0a0fdc87103f51f6e43887da908f21c4423483790e221823e0c8710f81205e43888368fa321c43e84009902e00223f9c8170fe51ee640b87b88f5721943d547bb90ca1eea428c86510a11eb644787ac911b223c4464845911e211241ac88f10692016447880490af228c42b4833914620ca44bc8b3116120f6459883c902b22cc40a47ff91661ffa43bc8bd10ed1ebe45e87ae90bf22f442f4855917a2152421c8bd1085204e45e8812901722f44054887910e225a431c89d10c51fa645587e88f3f22ac3cf4849915621223bcc8c30ef122ee463877890fb22fc3bc487b918a1de243cc8c10ef121de45d87788b8b21e42e2487590ee17123f4c8750b891f9e43e85c48fcb21ec2e241fb8fce07ea3f1c7e503f51f7e3f481fa8f631f8c0fd47af8fbe07ea028c7af00a11eb63d8805080131eb400447ab8f5600223d3c7a700111e8e3d180088f3f1e7c004450d8b321432285c5990a15143e2cc850e88cb166c23244698b3611a2263c3f1098d169e2ca85a68b5316542d451ad845a16aa8a2c299228946261ee918882df167c0b751798f0e45e28b9c3dd22e5450e3089142a2b308fc8ac515b847e456a2d6c22b0b59)) (q (ReplayFast.packedGroup 6 0xa7c56e83bd1f110ba60e68ad709522bcc57580df05d2478c1f542e981da198406f8a750cb622c43438b0b11222224423913905d1491e0ce819f0da9478e07686611042207c8f18847111a047c23484670d0e1a24210844f0b6234a28f1c0ed103244e4923925495af073458391e3045a0d241a1833b144229d456180f324ba275411780cb024a454c03385a9131612ac43586750f9e0644197817304d22b5a92ed1e306762b0c1a18a75160e08b40e685670b5221cc411925ca47f03cc06f88d3016a48fc931cadd24420afc3c38329076a09ac930c1a52465497658390a509560ef433a922115b9496e063913ca3bb064c8ee51e3960e08b40e68b0723e2275411780df11a6496c53a865b11622c2c92e86870d16197c330866315e62b0c2d180f507c20cb41978aeb0c46478c51083bb04d62b740d087390592085c1d98147003a1b540638124a4bb073411780df11a62244449886f104616a41f4855322a60eec58180c1018e046456e859f0346434439b83dd042e0ecc8699118a4b7073458391f113aa08bc06591532249493e0ce819f0039454e06f9152a3e3159c89251538aa2154c8a951dd878247728dac1730321187630c861d222d0dde1bb83608fc71efc3f1519d91121a1a8b4c1a122e1430686990c0a20306740b281e28f7b1df43c2876a8cd74854100925c839b07341a5892c85d319ac92a9169233907360e68a7501be12d48da8231125a08a4174924f0f7a44ac32d910111622c2c3cc91f107762b740d091730e72078c0a18769006a13fc0b651f184520fa4914881b01c61ffc57983010cea47c28f7c79924b544ae53a80df0b0a2c2c32d88b1878a3e8a3dec0df0462373c1dd83c515ba2c2c2c2916e89db0684458921503c6050c8c74389828a13b40b641cd896a46d4118859d125a08a4174926323de2c2c3cc858524c224b48f78b0b0452037c3b5912b0f0e1cd45819129039a036c07f811115e61ef4330842d1086119a0e6c0c5019a0f8406f88d3065e07340f1819d003a09ac138806307121204579842d1f19498625a91b5125a037c11482e924c649848f7c22901be195c880921515ba0efc7d1510181b603fc8f79100a4c724b411482e901be12d48da823111a602d492e925f95ba497c930cb0b0b0a43840f3525f81be195c39483bf060615442ad9152a4bb068445882bf242a077c0a1830d0076463a92dc7390ed549662a89124a4af1bbc3ca46a78d4e1e5292ac66b0639494e31392518f4a1fb2924c6950fd148560d09214a4570afc56e42e9925a2b0c070924914ea493c088924324561ef4174913922ad493e05d892ca4932b0c49680e1249249369168110a49701640445249a36a2b0c25a823101be02d49248b0b0f3216140f2916f033e0c4c3b5864b05a9492606f8663125a195c343924911110bfe33180b5249629d417f86871112224c89c882322ae0b9c1f442ff85fe0bac1f4913b22ad492e06f924b0b5d454e8a981e4a497219c924d13922ae491e1598312a48b1e7c3f58250a48703843319100a36b12d44ea91b512594906134832aa47f064c1de81c2a4770f1c1f451b5a36a02e49118ac301be0d2c10e83c3077a0f1c53a8add16160afc8b88209243e197c33a8af301c645a48ded1bd0221488e1a5821d244648b63df881f07d5488e07083390221485e3b587371605485615f921f24031e1c1da51df83264776394839aa377160c1fb4897a38a16ba1a7c5ed07f50d1611685ae86070fa40c6c755020b225c40d40dfa3e606348dd82310b3a0ee406f892d020a0d0c19d8a7515860f441e580cb07c203cc5858add024a195c394898b00ce08941f3881d10361f3c44b87550aa2156c58181a3042e07840b89200820b037c496818d23760ee408283d10f3229d48ff865b09522bcc3308302820b0ee45858657020a0c0e8ee8686820b2c2c32b80df125a46ec3308af309523f0a06fc34b031a477c13e83b911aa234490a83cf07a22b7453a82290cb602ec1f483452452208440c881b103e2b0c06d81f501be037407187c110261ffc4468af3022a0c0418186870d1619d408282b310c21dcc19887eb073209a43cf834f15ad48564c59223031a46ec11483b907d2207441087c11616195c40f888d0d0e1984579881b112e1dcc3aa85510ab62c0c0d1859d0cc62b0c1f080ff0462085c4c581710f9e045405a81e12403054c0c551f980ea044a8ddc18d07722c1c90b9215079e0f4453a822d06860fa48ec881f0aa2223432d85530d0e2c0c32f86610cc61cdc0d191f90a9946862d791a1032145a639c9200831b47cc0c68a7513aa45a48dd922d160e02f43cc82330cb648ec2de85811c3248f601c83f6a47746ec9168b07031a29d432d89d5077212a45798661068648723eac1930aa215dc0e18b030faa217c232521986520cbc33782d2a403119c215842d160615dc90c51bb831a29d432d91ba95ff070c3eb88690b510d161a280e1056a04448ab91390f791196398842d0a7506365758497031a48b458391690f3208cc8ef84650b7a16041fb850b810a03240944465877206344ea922d160e45a4575821f09522bcc33092010aa215b42ae8af91606147c39b8aff131610040ba83e7103a208442b88470a16119425b842b0a8d48069168b07031a0ee44ea916915d60f3456e8193043e480419d8ac32476) (ReplayFast.packedGroup 6 0x3e5291fc291051e3b2a915cd211a820a3467b52238dfe1dd434148118b5e48544088872a43b029c06b52179026477a90ac1730dbe0db2908d21105fa0bdc76b52119bb60bc46d84ab5956a37341788da4956b0bf417b8eca938b37c41778eec937f3c7c7e982ef1c51155e4df8ab50aae27124dfc5550ad226fa52ac61f14a9482e0c1851ca3ff1c9c8d7414d82e646820a4c14d0292085a8f9c65b0cae2aea4f7c5650ace154c4f751f18cae25da8f1c2f71e35476e24084aa93cf15942b3856113cd476600680130119468611391a0a383002c00980d6a37b0f740d08216a17306841da4939927212942498b1c927324e4245893486ef42e41bb51bb8cea03fc23f4aeb82f22baa15ac1cf0281066e15a83bb0e62066c8dcc3e90736205440d51998906119424d8497165545a61e79168a32b08b41f45155834245ca8a9c6a30da544b61149157227220641f5463790ee467231ac6350b8e18da10ec21d0f821f6c89650d5a1aa04428a5c675125a03fc197914b04d609b420c84808fc71f8c0885135808e099a895c7870a952bce33a8af2a22f01d40c850c18c960b4a7fec4af0b793ede0c887d1101d30760bd837a961706740b281e0960f050c1ae4b03902222ea57cd18f065d2bce07f832e95d71b941b54add88fa45b44964ad7834e085a45cc1930e5222e40e14ac3808e17ec88b4a7585820cb2510c2090a99262e134832b06521e344c549d584d20cbc4c5c20f0701065e0cb8398925b03fc8dc48d580ce098430a82ae91a702c416848b1828205b23eac02f229a0072335d1990b550ba6104812c839b00cc1fb40e78f9e20741f540dfa3e6073433582e901be032c3ea40df81ce0ba4335920b1442073411780df11a604a409580850106082485e80ef003a077c0b291bb0a611cbe11691d885d30734335822f01ce037c4698c1d18363e743978a75078a0eec5858add03421ce41d991711162030406382e905a203cc0968217229a051c00e48b18e7206841d9822f025245bc0ef8587005e1f5e0a1816c8e5f0734335822f01ce037c46980cb1b8204a410480ef01e2077c017801d02ca0fda335c66b0e5e1f561a18a748e5f073439780c90faa039c496866b039a0cec561834914421cbc4ea821f0ace16a489a923e8e5f073433589d5043e039c094833b158645541198b070ace16a406f834906761cbc5108ac3077a03cc9158fb68cd71f5c33587d5039a039c45880c911aa24b658382330f3216f42c083f691ab47c44ea48b193aa039c6ea81bf037222c472a48d18b020242458c0e7232a3efa3ebc7d714e9217e2e485d30da51f7612b80d9001a172416847d793aa039c06f83c31f391f564ea8b0b078e2c2c07380df0cae40ea397c21f242119ae07380df1f3918768de846689e71cd416944ed87d2070c3ed8820839b039c0e68a75125a0d0417fc65b1f850ba62e4915904e33f0c17d8ed2839b24b40e6834b01ce037c4698f9d05d2033417f8b070462119458583bf15ba13cc56184ed242a15e407f8b0315e6450413844f381ce119458580b50452195c92142ff81ce037c92c8fbf0aca15842a98b0b15f22c0c0d1816f09e21db2174c0e705d22c1c17f84658f3247fa17fc23101ce037c7ce8b0b077e2b748b785830da23f143a68fc285d3039c06f8f9d11a60ba4561866b15ba0efc58582ff0aa215842a9915303ce2be458181fd09e605ba17fc0e71f7e16b42bf88671606217c398819b08ca14ec579842b08f90ba60738dd504520bfa0e6c92d0696275407380df1f3a0f1c1de8b0b15ba073456182bf22e208240d681a9065a2c0c3378675088e2bcc138c42d1f61073649689d5039a02d491141cd81ce275405c8dd48317095412983f881d709c41ab801c81cf2b5c0e680df11a60ba41a483430676288453a8ac301d6275410f80e681d703cc1f082330b3a032c0928fb705821b540ce814103bd039e0e682e906762b0c079834314ea2b5c1a48a2109522bcc57582330b3a037c46989d501ce498c05a89d506762b0c079834314ea0ef4075818b16161e643ea80df242e410a0c5c3bd0e5215c43aa87dd247d03ae06f867d0cae2c2c3cc87d5242e1dac3b690410f0e179c197826d0c59039e19d8ac301e60f841a18a750cc2037c46988d511a204944c580670fae3edc15982bf05822b7436a8193077a22c409883e703ee039c075881d1032207c3e78813111a062c1cd868302ae1cac397861c9f6f0ca414b830c9163166c4698193077a0f9c410884703f6119c0b8842d042e2c0c0d581a70da91f5e19d8ac3068629d406f867d06260c5415f829f05462b741de8ffc85d3476c0e68ad709522bcc33082330b3a037c46982e915860f8407987d714ea196c45886871616224c3cc882307d20f0c1dd89d515ba44ac0d0916f0e72085c1d981e30182031c86087688faf07341748ac301e62b5c11980df0fae2754065921524bd1f5e1748ac3039a2b5c2548af315d6037c3eb8a210c464704449882307d248ec1de8b0b15ba488415f867322e218d40d681a9160611042168fb68faf0ba456181cd15ae12a457986610466037c8f187d70d0e487444883bd078e1f6c56e8b0b247e0afc2ae9171035a2c0a3ebc0df0cae2c2c3cc9217247e1f5c40d83e9077a2b7439c85b10ed5485e06f85510aba485a8f1c0f301be04941898315057e))) (q (q (ReplayFast.packedGroup 6 0x3a6a95bc693220a1fac3f78849110e130435e85330e8e1d2c22c8ea31d3616c42c4515da2ba441295ac0af01620ed2905c6f524154ace2e485c708d6105c0098442a54304f41aa92a104a14ac600c80d6a55b4a8412752a7913e1bfa951c5e50d2a093c1a992a190121faa3b1c7190ec513b610f84eca4df04f434d84c6a4a7299c1de89b8a1ff1c643694ca78e321b4264cc6fd07d6325641188a8950f0f1c5434c8f8a6a131a636c1b121f1315e3fa826498ab004c0694c4f805a4a82624c00f0032034261dc5b1025530e615283df0e420e3a5f8c3dd07be2fc261ac4e30d2643fa619c02d023e492a618c2fd0499303e21185f9009201f4249840a981701246054c0d88422e52605c4630815066e199819a980f179c27d83fa980b04e487c86bd0abe131a601c7150c591f9641687e497ff02dc3cf4339920e0ce452b4be387ba0f7c1f082cf25460b325efc7b717292f6e19c89f2908b211442c4bd5827a1e7a5e5c8a7031d2f1e283852c97830f7c1c34b9987be0e2a5cac04900fd1b3e2e986ce96af2d5c2214b738ca61fa2327c64f0fd12dae1af835d0ba2005413d4b67814e0b525abc46108152d4e2d884b48c3b108402487eb0fe21e843db887100fe01f411180e30cfa19e430e4b4f8c9a02c416a4b4190a21312583c02510c10d9658392a7168217642f885e90bda0f841ef85c704ea09f413d805707ba172400982d50b9600541b28b4f0082002c1fb8b5716a6315c27a92a9189e11142278c4896af2f6c6568ca7181630e427484fd05ca323c5ff8bb296a70f741f082d516ae2f046078c0d09fa13d40128b531732301c4308b65a50222fa5abc5f907da08ec5b28be317be2d4c27e863d0fd22e545ab8b7296cb08ec21085f907da00945b28c3b196613a431e82e5192a093434d924296cb08ec2fc83ed16a621843f587a10fd221c4321863d08c2110c6364b57912a22fa5a9c6950d2613a461a4b4f96d62d9c5ab8b6516922d3c5a9863d07da17e411b82e50d2a1fa45d1c7eb04952e2e31e87e896ef173c2214b41960e2ddc1fa8b4107f12df609c869309892dee2628b5f909e20aa5acc5df24a621825a2c39922c92d0626e92a707ba0f7c1f0800b001a003c00f803d006600fc01c827304f609f42e785d10be6181c16a836516822d1462a8c03173e2f1c61885df05c604dc12687f10f9205840dd84f5189d2d161ee83e105aa2d645d98ba9168a2e545cc85df08420124171824d0fd61fc43d087b7081601f42308103095d2d661ee83df06ca0f8416a84dd16b22d245a78b5305c604dc12487f10f9205840dd84f516bd2d661ee83df06ca0f8416a92a9088a2d64228809916e62dec21084f519312dee11b804907da0f741ef836516f61e843cf840d027204dc28384db18692dce27a8bd496df1fac3f8879f0f9202dc0b04b4187ba0f8416a8b8b16fa2d045b98b6f08420124221886108c21fac3d088709703131c428c8510fe12dee3d987eb00fa02ec9374b77a55a0fd25accba3189230145ac8bcb18660fb411d82e3012e012409b92af24dd2dbe5c58b6f16fa2dec5c08b4116e62ddc1f6823d026e01240508861255f1eac3f852ad8906084c3c992a708fe1e0c1018b1b255713d42de52a98f16082c27484f50a954a9e1ef83e1254b1844031827aa547173c009827aa543022494fc01301a14a7601e850307ed4a6e2888418a5330c3c06b5297821601f294ac5112527016420c52798bda0fd293bc5b10a51436e2f690da8a0314041fa50db8a020ff25ffc695005609443f58809026e0d4c3f7888709c6228c87686ba97fb0f741ef814f0d5a0d925fdc5e924fd2fde2f483fc97e716c42984beb807a436a5f3c3dd07c22d325dfc03f0be20fea583cbeb17ce2ff45838bbf24ee0a8433e8bfa97e31a8c1af4bef877a2b7a5f6c33b15892c1e5f58b0707be1c841c54be98bce1b4a5cbc9cb077e275a583d277048e2c1c1554b4d814e0b32583cb4d09ba00cc1fc927717d62f9c5fd85df160e2fa413e83df0bda2ffc5fe869505e2092c3f788870d761be41c54b4d972e07345a64b9797d60f7c1c58bfb0bbe2c1c5f4927704fa009443087eb0fde1e8444383f50df22e5c5f98bfb0bda2ffc5fe8bf10d2a1adc5f7874b0a5216c45fb4b9787ba1a6c1fa85ed17fe2ff435d86b70e9a138c26f874717da2e5c93c8bf697df141c2888bef252310842fc928f809210325f8cbfd17f619ec5f8528d8bda461a945c02b02be1f1c12752898a224a1e3028418a50b1a6c09e84c4957b0cec55e4145828a05b293dc5ed09f6461a583d27704fa0f741ef835f22322c1c3518bf3172e2ffc271802b0bca093c3f7888724f61be41c58beaa507094435d9281910e1fba93fc03307f149f634a86baa4f70f741ef835f0d1a1a8c35d8bfea4f3076c1eb527787be0e1c5f5522984520d2c91444d38ba2105c26952758486090419544d389a61472353c6ab0d4d49ce3948754a4e316c42564a75803a463c53a526f80560922936c5ed235149ae36286cd22cd49a6196832f058609b42eb52678dba05d42875265835a1d0c2a5526381de03c400e525f83261ca41cc46f38de60e0a859c77f21660cba92ec6e502f20db292cc569038549560ba86dd0a1922e610d85711171490e3f987e6a47f3f4c6c0828b1e3d22e61e088b8a45748ac91f8eeb0516) (ReplayFast.packedGroup 6 0x16c42c581b10b8a39ac6368e7f05f202fc11491068b8b0d4c581836c80df17642e383f11b36361c6ce8237051e1a4c21784df0fd61fc43f78d970f421edc443806f1b2217e460787e90c761872037c4170832141c0378d9308d619ec6ca40bb8df214c2037c4611092209c349823707e218ec3f4844b1b2a01bc2998439000e1322037c5b10b121d1c30b86b680db172c2e485d90b8e007c007800d00160fc4036806f0b8a02ec6cd8d871b3a08dc349842f0fd61fbc3d08849110e22f46c7861b1b2618ec3f485f91b22106428388d70982362c29985351b2e31b422585b11b29186e22284430a6611842608e010a0e10646c8442f851e2c1a05dc5cb0b9217642e383f10c363ab471f8693046e0a3c4148e870842012421787b30fd601f405d824c885f17e43d087e91c0210bc23084431d2520a614786930832141c46b8e6b1052233c3f58e931092214422248d7851e1a4c09e8b41160d233e14782370d260fc441487eb1092130421887e90bf621d6721836106de39da414c24d05f20b8c73f8e490d6b0e741b1461b8b9617242ec85c708b2186c4678e411c721ad471a92b308a638da35ac69307e217e421088d708a6116c71b8e3b088a110c29984611c0220ac4148887109e21d426086530a0e1ad459286f90aee149a467c459051e0bf412687eb0f42233c74f84531d2a110c23584611c023a22467c28f05fa09343f5823707e21a4c46784530c9e1a4c14782fd049a1fbc44388bd0fd6212422c8e791d023a2c20c8507098214cc22d8e8f0b6231b62c4858b079e0d8a467c693051e0bf412687eb10921e8422c8445088614cc23084c7098200142838419256e3a0c29485b108b63a12425c1091ca1186e2e485d90c361fac425828f1861212e22c8e391c62114c71b8445088611ac29984611c6a49bc2fc84210092212c414840a8c3717242e383f11092186c7208e310d2608f409e926f098a14cc2838445083238dc71a809900921e7a30dc8490b92186c736926f08a614cc2228e948c3717642e4861a8c9f17e4327461b8d260bf4147824d0fde221c42484590d7a1aec3a3874b0df2186c7328e670b62149c2c4850710a314cc260461b909204f493784c508a614cc28384451d1e3a2c2d885268b8b172c2e48ceb19ae33b465c8693220a1fac3f787fd1092221c45e8cdf0b8a33749378533088a114c67145c586c60e4c1ce88cf19b101be2e485d90b8e007c006800b02722144349806f0b8a341465d861b10a621243e588951a0a1a4c87c86bd117e06c43a38d010b2216c422c8cfe8c37131c299844508a633f22e2c69302720fc411b8c6d19a6186c26284c70a0e14cc20c8445198e33242fc863b0a6a171466788870e1e1af487c86558e8e443a30dc23710a6213c42487f3112a218443286bd0d76186c32a85c498db08dc95f92bd046e1a4c09c83f1098a131c2838533083211146ad8d650bf214d46be844d086235bc2e285b10e1e31b42c5406f8b9217642e3806f1aa538062fc84210092102a61ac80b10320f9a605c5f90842302a5e3c6bb0df22f1a44ccc35037222643e490f8919f18f417582bc80df04e41f888cf1132226c3e4806e919f1764349813907e21aec37c8bc710a61f2c037d0f902be2b8c03788cf016e00225e3c69302722f1c2624dfd8bf644d26a9cd5305220a3c6d14d538d2604e457184210846354c26284c70a0e14cc20c8529088a37fc2d88dfd0a6a38026a9c85310921fcc44a88610d7a1aec6d98dad0e961be45f98dae90a304e42e585d90b8e007c007800b10a236d466a828f1aa6378c34d824f0fd61fb442487a5098a141c20c852d1c0e1be4963c5f90842189a6a9c1391b6a0a3c6f9824f0fe21f240af8ae306c22864210842300ea0e147038e1b124a14c469ac4a9082d214609c85d9003e0fc469a8f231b0a0a3c42847f78fee1e8a428cf23046e3614428824e9a6b172c2e4801f001e00349638d07220a1fac4248d531a6a49bc299844508a6359a6a9c1391a0e44143f887c902c206ec6bf81b91aa60bf40d88a6d06c6114c22c80b9079a359c6b889250b2212a422152c788b204e42e485d9001a4b1c789845308b63c2478e844508864acc2d8853308c23bfc2fc84210092102c415884f09864b262838528a58f04e400f83f1046e0bf4147885104994b0e1b78360a56f108443848518fe21f240af8ae300de2dba036c5c90bb24adc03690a31e4238ac88288510272007c00691050fe21f240b081bb213e4b0c28384c30a661114962c45320f94b0e29485b125771164848406d8b9217642e3801f001a002c0368f1f1b0238a411b92bb257f214c3e587f321f202f443252bb8d2604e400f800d0016131426385070a661064222905f20f6012404c92ba80db1a4c09c85c90bb2171c95f90d919a201b495d92c1098e14cc22284331c1d4b0611b885310921fcc44a88650cba1af2036c1390092380c20c8507098a214c3e587f302be01b412752bb846e1a4c09c83f10f3e002444a885325754afe95e869302724afc262885310921f2c44a90f90d7a22fc0d887471e3216442d884591e1d4afe95e850708b23c3c22d92771e314af63498139046e0bf443287eb0fde212444392bb898a1aec28392b98df214b295bcea91d5638f46cc8693220a1fbc44386bd0d764adc3a586f90a0e3a8c29385b108b2)) (q (ReplayFast.packedGroup 6 0xbac07480510fd103a6175823b0fd621940744051812e08ec3fe82bd00a20aea09dc033007e04ec68280e9807e00cc30b405187e221243cf84c7098a05dc0748263080e447c40a8050827704f41a6801f007a00cc26e864d0c721a4c1f882370bca193c30e813902761fac3f78b4719d633643fe87e9110e0bf445e889d057a1af435d86690e521b6c43e8815073104f6019803d0c32193c09e813919b9193e26e85e50016007c01986930c9a18743f788870d7a08dc31c83f10fd61fa442485cf098e13142cb85070e4e1064327845b0d321ade27a8d188d331b8411b8097113a1e7c334817701d2098c20387ad0ef1193e68e8d5b012e101c3cf461da20a094430dc2e31a39186601f80331a0a185e22d85c589ea34022dac033003e00f46768139007e341c21884dd1b0a14e40dd84f51afd02fe17c80be8a7343d4882453789c61a4c09c81bb0a6a43e4263852790921f12264c41919c112ee5af84c089730e741694431808a0fd21f9c7370a8d02fe0dc90f504a102ee16885cf04ed01ee11b84e30d2604e40dd90f90f8a1c3c42487ef098e2194299853505c6359468e806f8c9a1112022c039006600fc01e801f001e003400584b70b9217b41f985e900da011427084e300de01ac6c28d73118e2db466a82fd220a1fac3f887a10f7601ec2e0869709721a6422c8d710b62114c6b3844308d611846ae840f000601340258617036e06cc218407b80f619ec6b8407ba20a1fac42481390b62114c6b384450a664b24264406b80160034007801f008a1384271806f027217242ec85c700d638b46da8e27051e02ec12687eb0fe21e8442487b7017e381c20b841908c2141c293807b099214cc2228e110896386c2d885890b160f4418a407b89c617642708e27051e09343f587a10fe21edc05f8e07104e2e4c2e1869709761a6433d8e1b256616c470884390006026c04f807b030e0624218c1fb086101ee2e2807a8a4f12dc27185d909c2389c6da828f0b9202ec12687eb0f421fc43db80bf1c0e171c20b88270a4e170c25d869b1bc619ec70d84610b924acc70884390142372416983a9074e153c53845279c4e0a3c05d824d0fd61e843f887b7017e381c20c8507109208dc09c83f1099214cc2228e110c76112c3f48e1b0b6219f430c9125151d02fe60785391c3502ee09c82d705ca0bec6e48dfb05a60e4c1ce80bf1bc501ae005800d001e007c02284e109c601bc0358f231e3a17242298f090886118405d82911db502ee05d92b30b623bfc21080491c0220bc3dc85c500f902ee22c8f12810316c4255406b80160034007801f008a1384271806f0b9217642e3828f017601ac83f844308c214dc12687eb0fe21e843db87bb1c02418c23590930846042c040807d0006149a29bc139003e003416b82f905c641247bb82d307260e747fc80bf8d364ab41aa406b89c601ac1778fd480d7026427184e121420a3c11b8139003e002c1f8824d0fd61fc441388490f3e1edc3dd804920c6105c20c85070a2a149c035808102123f52035c4610092418c04c8cb3196e108c0359093017e16c423881b10b16164429985b50b8610e2293c15900d301a405f40bb80160034007801f008a1384271806f051e176417e824d0fd61e8405d44318cf221ea05dc4e30b9202ec22184611c021164218867d1f8910c6959867d1f5d02ee229867d1f7501be84f90a31c5601bc96285b1195a32c42e4800d088a110c2a0846d0a62150c812871f0f2901be71592bb214501162e480451d523aac71e8d9909be0bf48828ea30fd61fc43dd84531d22111422185410a66366426f8ea308a63a44424869308b23a6c5d98bb70b6212d423681030a52150c2838536808b0fc40228ceb19ae33b465c82370d2644143f5845319c6176433d8ce52566193c67040458b9617242ec85c700de011421880bb1c823a5414782fd0886093423087eb0f423804744846b08b23a7a05dc5c90bb2171c2938e370886187426f8e3b0c3602ea30ec2911c5d186e230887f0f42380471a846b08b238e205dc5d908b238e495985b11c6a02ec96345278a4e19f472945b58a661cdc29bc4c90f2a001c29b453988420124700807d08c2040c9384527851e0bf412687f10f761fac42487a109be1a4c22284430a66167c2308e010a72000c002804708b213241b2850708323a14741854108da16c429385b50b2206c430bc0bf0b8b040c25a45b58f2e1e543868e708a730a3c17e824d0fd61e842308e010a661fc43db884909be1a4c29c84c90a0e106474292771d06108c94b4539851e0bf412687eb0f421184700859f0fe21eec26f800708b214e47428b9f1d06150423685b1109614dc3ca85438a621bac2944539851e0bf412687f10f7611642cf841908d611dc23a8ba91d32150c2a085170a2a085c3ca85b50a6e042472a4537817e06c42c887970a6110c67568e3f1d261a4c147842f088a110c3f587f10a6611843d088490f6e3804743841908d6141c74e84c90846042c002807c808b0fc404c84531d5a38fc3498237085e1fac42480450a6e39ac09e879f00923a1c20c85070862132229bce3f085e1fac3fa828f10ea37f425ec36706c1011621787f10f761fac413880909be3a9411b8693177202641f887e90bee17d42fc85fb1d0e105c23084390a6612f429c8537089a1e7c74e80450086) (ReplayFast.packedGroup 6 0x88492c4c6b845631aa618c02918612ec62708bb0827b08dc09e4dfb869644b26abc0fb216532e61758d5682ff05fc65c489d804a22726e4c2891bf936d61e0925e9b23087c91d488f8476223a432c23710c9362e2cf90d09b0f07f4104812a9aeb0f541ed81a1076d35ce01c91d09ab317c48b147a789c61e9a6abc0970c7a0aea6aac53d088901a61f7809900d21e7a6a9d21905993466017816c9a0f1804301879499eb1b7c1b54ce1854e17ac1574cdf814e028c1964cdd8346152a66cc0330111335e66b8423083a355a66bd059083e35d266ac20703fe0782269c01502fa134a663c609082d331602e8216997309bc1c04cb782da0782659cf0f083e3bea658c137173d0a8e2fd826480630a8c0184cad86ca0a0413f8b5099571a9c1b14c9d8b4603d410b4c8f844a063a46fc21f0452089446f4c7f8c9a02c42bf844498db19b42eb4c6b867a03842d6c4a721aa16b25fcc0a705a52eee3bf87870ec92b5e2cf8ad6976f0d0c1a5890e976746b41a48873104644823d3c02b0f4d0d4e34a8352976304e46474ba7909213125cfc02b21ea093a5c7c855113d2e2e11b886522a2223a5b7c48714752d7e2f790fe968b20b43f846e189f61b82592c4e30d7521460198850960f06f43a787a691af0a548b048cfa502093a463c0a705a122de3dc882e916b0dbc1af47cd8476176c5c546338f9a22d427a8632916b22dc45a845b176122d645a87cc916f1f345dd88b589fa18ca457c14302d121f601485df05de0a3412647cd8f9a21f427c86e088c7118c3d648a38bf6011c1448264913b177c8854899845a457c1f5487d974e114c5dd487589ea162a3e6c7cd09fa1b8225fc4bf080a1e7a428c29b1097015c046482997f2464462947cd976211445d347cb8b3e168c8a045898dc213ec2c447ad809e17fc20547a78d2616d487c45898b121e9c63f45898b122e3c22c8caa8b13167c2d1914118d6112464e84f50b111e9e2ce85a309551e2621f87818b9249fa3bcc84f0f4d1d562ce85a109ea14a2398c4dd0dc316742d085288db71c8c29746b7a30a1bfa185c30b0c3116263c487810b3a167c2c4858b03ba1d9a09dc5a10b4604ea26ac00f09a91ad627a83f48d4713a48c346998d460d8a334c4fb0c65193e01f90de8c67167c2d18441087e00342e483fa8c3b228437f46198bde456230bc5a10b3e451a2fec3830715171601e84fd02d916d68c986bc8a7700ec12f4537a3520492264c39907d512e68df86888733474c40f431b882a104c0dbc00b0b8e0fe20bbc6f90a5d04ee02c841481d3143c21086fe816f090411f82a880f7018c8fd405183fa47da00fc4310b6a014403d803f006600f466b81390d26137400f800d01d233f42228533098e214c3e580b681d300fc0198176816f43e40dd85c480f701442da86930862137400f82370bca03a405b80bf02760d340db807b05c621943f587f10fde1ff442487c9110e131c87c86bd036606ec3938755116e22bc41b8813168a14ea0dbc69309ba00cc00f800d220a14e43f581bb1092131c299844509ea114c6b0407b803e03a42da85e50862137405b80bf046e1a4c1f8807b10ca228c3f587f10fde21243e48887098e131487c86bd0d76165c0ba81b7036606ec39386dd0eaa22d445b8857106e143c29d80990f56012c0fd407b8276007c07485b50bca10c426e80b7017e014401c8033007a003416b807b06361f2487c86b705a60e7427a8cc4863717943f8861d0972354209dc01f01d216d421880b70066003409d82fd063601ee17e807a863713d46be413b803e179426e80bf046e1a4c019886511461fac3f887ef0fea202442487c9110e131c26290f90d7a1aec2cb8175036e06cc0dd87270dba04ec1aa835321e606443e6880b102621543d7887724ba477c287831b0bfa0a0c131c04f04c904ee27a8d32816f03a42da85e500a21a4c21884dd006600f400f800d016e0bbc66d40b784a21fac42484c70a6611146718535016d03a601e8033027210c46758033007a13d422d8ce680a316d42188033007a04ec028813919c6114405bc4f519cd014621885b502761a4c26e8033007e00f400f800b00a2335c67182370bca026407487eb016d03a62e7863907e221243f4879f098a141c20384c8816f44146754051886216d409d8033007e02dc2da843100a208f431c869309ba007c1f885e5017e03a4882853922ba1fac3f781b7101221243f4888706aa0d4c26384c50d7a1cc40bc859703221a6490b87cc81d316d42f2843100a208f431c869309ba007c1f8853710ca228c3f587f10fde21243f487c9110e131487c86bb01d206dc2fc90f280a3185c1cc85e5007e00cc02882630b9e18e434984dd008a007c1f8885311361f9c26286bb0df203a42fc840716de093c13e86331b0103a600585cf0a0e106409d80331aaa11440744617873200fc019805104c61fcc432853785de00cc6964399807e00cc09d80b684c708dc6824051827600cc01f8051046e02de0bb8cfc80a3178431c869307e2014405b87e880a3014400f85e11132174c019803f001e1fac09e8cf119ea1ad467c417788a2171209ec2fd10c902de00f813b0b9e1a4c26e8033007e002c1f88849098a141c20c80b70f3e101c6aa853701d313d46ac40b7813233f405b853880a3007c2f088990c721a4c26e83f10476)))) (q (q (q (ReplayFast.packedGroup 6 0x223c82749b7820617242e38787114a35bc33b88c714be03d409681fd045e225e4db822d112e0ee41de83b514b135be12382ab04fa17242ec867504d60c8c6638f6d211e35bc82a92ed804a2274210804911594bae0c18380a5d332fc6e184211b894b9e27483f698af315c3f552e5802a022240bc81711214b8e6b7908f08424152970cd1d0646345296fc969242a29e296ec7870efe4b6e1e7876a9edb19f46b68f6d004a09343f587fd111e44bc83452d986860bd2131c5ff04c54b5e2f482aaa5ab09a41c5439f82960e7a969c21f078e0f9a8cfc125233e04a2968c525039927ce1a189f2a59f3d942108f74a59b00ac12641c183e60702965c80d19e9441e1a19106a593105c07d8328a58b497c0318675198d4afe283852ea57b14c429784e70a3940460d286d49b43430c809867d20210b766d082dca473089491c52bb89ea0fda067c0a5019d0bde78882f71b5942de14f90b6a56f1b7c35b52a1835a0eda937c03911a1497e031827699df33bc1438d029063017c41842dd9d8e0b746d94da185ee0b7c6d04c35844a30d2761cf1105be3b0a92cc2250c39464e3c3877f232548ee104926f065147fe030851708310e7e1cf8362a3ef12a445242db86860b6a8d6c22f095604b28cfc233095520e63bf878d0c5620e289ac5e905613bee29283f690ff015c02a838285b717c416d85e924b120e62f68722819f071c06742a5854a3eba418c37304f120b632b8a928ff31fe433f92a08ff33c7c3408f1085b717a416d440d8b621d9216dc2db0be20bd41dc85c90b8e1034033887f053620b478f8ebb0cfe3c3c08f8db10ff210a4418867708da44d2418c65f0cea20c441c884310460f9c0f7822512d6114c23347f98cfe3c3c73c8efb0bfe013c13e806712d20cec11287f904c920b616d85f1081a0bd443f829b077219f43408ebd1e2239e477e882d0c3e47da8c3c51f039920b6027827d00ce25a419d822505461fe61f387f9103a20b43e79203222921fe4f9867510fe19fc33e8f0f1cf2048c77d91ad10a2434442887930f221e341c391c30306482c8a683830746231243fc5c90f261e4478f86811e22048c0198851233d10362e485c7081a19fc33e8f0f10fe0aac8c3867708da3c1422784531e3243648efc4f52479461e134867f0772477c1c54e3d88e2018c20b487f90fe0e42468c0a5038e035a43fc40d0cfa340c2f683b923fe1dfc33e887f13e619d433f8787044a01e492f8897140638f44ff87650b0a234243fc34913ed103678f8d050d020a447889187081a19d4238923b2321103615582611a0a3c7c1dc85c90bb2171c33b826904d6331c77e923b009229e41c585f90df2189c4b4887f044a1e841f3840d103a203492e51879e3e341414885c713e627dc33a923b0c3e104c20b91870a424ad600583f6a4773c7c91d8d04a55b0d2c48552a18cfa3c3a85cc00d2171258619d8960986b30d490a529789d2482a940c33b14c14966776867d1dd546b61a489f924b227da452c2330b92171c38e91ac83db227c454880b10460db40f683e6906b1bfc41a88a4a4df0e8c0569218a33f02348cf8013229a49a61d182d2a4bf06241a483e7112e27dc4fc881d13fe20cc291842524b310044fe523b88423bf230ec3e70c3a207290bc225112d47fe1a4894ea3f7051c10b51f781be477e1c2833b14ca258c52b8173044a19d41f3889714d6207453988570a4629a453786e523a7100428749f386760d244f951d1869227d28e2c22d112d451e8a391bf841e04928d6c12d01ea19da8d5d1c52359464e2c08764a3230cec52d5187869228028afc675096145761a58910a15f037c30f8a6885eb0d2c48342db85b60bd485746b78d6e16ba8a8c65714ed0bd62f682f4a28f17242e387932166049464e80f30ced44b627b85309e431c6429842f58be244b4790874d05e9450636f86fe85eb1e1c3bf876705e944d62298f0485eb0bd453b4f218bd23c82896c5f10bd23bd2887c0591075442e33a8080a20f0d2c1a488f4a1ff06841d94a038cae280a857c2db215d43d636f90df8d061bfc86ac8a1111543460798328a19b21b4831c88d0d053ebe390863485b719f416d85f11dd939ae191867685b719f416d4e5381e608bc09642db9ca63bfc30a85c90f0e1e442f88ef705e60b6c01c8ec717f2029c73580d301ae0aac08b86d5023a06848de81470765394e2f68e529d0b029c0694e539dfe17c430a85c90f0e1dfc3b38e53055600cc7d786811e2207348318e851b663c1c22884f51e3542e600980889ca717c43c3877f0ece3bdc2e585c9053634147d78e531cd60dbc8668db306c238fc08481b9034a241c74189b89f5f299c77b4e6b8f0e00e47358faea16707f41048124a0c7172c2e487870f223ebc05382d101ae034c19281a102420ecc8de8371028e0d827d7c3b5217206a406b4a6794ee0efc5334eff86920d0c4fa4e8b805a034a742c78708da4ad42214e83845e077a740c46d225d369e02c841686ab1a5409b835485e7369c17a82f31b65369e6d382f71ded39e623891aa807700ec12b4e71845e0492736c13706a539ae19188c69ca71e1c1d883b3064602b41684e3b86460b3a71bc69b254114e6014853894eb49d453a4e35a2ce49a2075c24501d52c1e2708b06817f00a405f4e078aaa47fa1bbc05f06ed26fe90889be9bfb) (ReplayFast.packedGroup 6 0x19cc31690d514d226f428f858314b619d430f82330efe16f424b865f0d5e220433a826921a2438c86a878d114a459c83d909d2346114408f8e28937b19d432f851f14b6125c30f8881137a2294557908f0ae216c484e4a5f8aea449c82181ad07b1229e4538c8e94b749ac8c946af892e187c35788818dba109c86f865715391abe53f88a51cf1109e8798ba286b329cc4b1842705ea4354079831714be474433786730cea0af411385af10d61f3c1ac81730bae46846478067235a22047b38a6f0d861aba440c67501e646b42908f6686b343548b38a6501e619bc3c68269070a43441c0888106fa05c41ac8bf914b60492213c31714d2297c11685af10d6228433a8a63084e037c30f914094c70af433a86730cde0bd486a85d70c5a47443c691910a5d109e11685af10d622843c3877f0cbe2a0c531861f084e0ee438086b10e9a2a128c8c2692346060c6d383832322482a8d2c269070a4baa8d1c0f304d20aac8ac90d7024a00340ff921906b20e0a542c7671509464612286ad0bad461e134888091ab20440a688d52281233646685d6a28f072406b5135805a023287ac5250dcb0af41fa46af8dca05e43c3878d10ae203435750f38dba215495344cd899a14c286ac24304824342575cf6712c51abe2868aeb096e0d3435746a18d421b4a761c6dd0dfd0b6616c8ec2a19b100482f490d8202085a244c90d0912242a864c3cf0ecd430e05582d085b30bc416c50af82b2271a7b7c22702e60cd216ccf6f05b23c42563c173158d413e1e283e68cd719ac9394f418a5e3d042984d13851a09fc6894a5b80ce4682242ca5b0909400609c8b9e9ee313a428e4485951e12145444f0f8f1a38f413d805f0a392f6e5ed8f0e9e83132c9054f0f9e1e09fc7a04ebba40e46925edc28d050e3ada482c291050a0a2c75d42dda1920b721a3c3b923890d064868485121d0cd68d185a886670d04199833f066a2412199c34111ea0ccc47b4341868e0d045ed4f6d83060e0a7b3c9b902b229b27b1c067055528960ba8a249ec3012494888b7916e01f273cc61f21e91a0e34190d50e0135be02c847a94ff29f428f8a7e96071b94581925c9adb06948fd83b29acb08bc64e4d1b8ad20f1c8d54cb78032067c65b4a5f8936297c547867509162a625d1c1751745310e6218291051a33fa65cc17319e91e8e3da87a298873c3c1458d6c884f187c11684269747100436e850e9023089c4084aab855609a41c582b094f707dc2344a63950229ec24791c4912f187c876433986860ce2447d23b042d20e62fc8b58857b0d0c15e483582820612213d0cd0b5d0b6e0a58216857b29a44478eff057a4b6404282db092e3bec96c8eff111e0af414d85c714c625844ba88970cea43446d3861f00ce1e341c5883912de1b7441a842694c74b6477f888f057a298c1c585c70cea369c14d90d100ce1e3441c90af044a037c8798a6e94c74b6477f888f057a0b6c11980850b92171c3bf86770952190695d85bc85b7019c320838512c629cc16d8a6182e62992320c5c70f1a0e5c33a8da70c82296e24584a11531190614d839721a219044ba89730c3e08b435b86df0dba259441c896e8c83019c1128641156e187c8798aab10722a04469c6df02e643c241cc29b0b9a482c0c18383029e231416486d48c8308942d7886b106642bc21443978676295a16dc4a123410af677f88390b9a4b6477f888f04fa0b6c123865f0bd20aa41308a6112d22a446d082250676047c52d88d3064609a433e8a7925be310c6f88f630dbe202c406887d103221e43f583e70c820e5c3fe82bc94c3173477f82db048e17a415492d9111e09f42e485c71b42047c73c8a61095219dc18b88d30cfa187c8008a9b0802461c5564a61a186091c154806704fa0cec469861f14c225d455b8269234205cc54148d38b9217648118def18621fac3fe8cb908a63d84804832311a5229632b8aae912f258433a896a911f173496c88a50906223c68d914704020cec5d18a5a911f229424185cd25b2223c33a80f31a36467a447c5cd05b63bfc12392d70b9a4b642e485c70cee47dc16d8eff1aca22942418787053a223c8a390b3045e298c1c2827b00260b4444b4a63914a173496c85c90b8e19dc16d8eff0906223c8a381ff08da11c48fb878d2502187c2f68a631c5241ec22892bd2139298e96c85c90b8e19dc8fb8a629acb173477f82db048e44d25d1c675233d298e19d8a62914b173496c8eff05b604a44528ba31aca122c2508a990cea0cec52f4d65951e123c54486752321298e3c3877f14be195c8e28a6307721d9a68ec5ff081d346e16d8eff25b22e8e2f4888e912f0cec44b8a5e911f0cec4474a5989ea43842748ea3027242524dbc4f520b5223e12382ab020609f42e485d90b8e26dc71e8e8114b2231c52d888f0bb235bc68e8d650bda43846c28b8b19d529662e48e810b8e38f413085d906462964447c67d1746009412687eb0fe21ff43e4888f1ece00e41fb84f5089e3dc2447c0250c7a223c15d80930bda00e41fb90e120fa035c2748e91036243e48374ba39a36358c44787fd0fd6093401590e119d129662e48e810bb23db452c8ba29edb172474085d91ade2e8e9708d65111e1ff45d14d6f804a09343f587fd1ade223c9674d6fa0f610848274a59804a09343f587f10ffa1edc03e80491eca)) (q (ReplayFast.packedGroup 6 0x19b489491bea54f16042de4cbf997e0b9465d4f7585c63dd230dccd30c36341294fc04711592abe1918aae915b0094456824ea3db178c12742f785ee0bc470c82ef05ed42a676982fd1ba9429e85391ec9eb73b5c7ad82e51fa50af616e82bc9ea73b3c1728f52a14f429c7ae82e11db13d467a882eb1f450b9e17390a91eb947b67a88fa305ca3b321ccc39923d913b60c984ec9ee314c47b8852ea503408c17e8eea992b32541f544b98b5e187c25c52738c3e1a228f4c137254544868f491208fb3215c3ec51eb845a47aa3b8c771073548ee16080c30621252e1168225043e252a267c531099e14ba90cc787034a062c1db50638e96418a903c64508da10fa3c8c7930f22191c16a8acd0156085a8fdc57b0ec9325664a870084cf013c13351f788664aba48bc34b122d474615883730555466e1ff920aa19b0aac866918aa323029c1874031869600c44bd518b8f261e448c2919b04f51b9662486e4a1ab15dc3b250158dbe187268ec04f1a39404601680889adb07f42de4ac58b1e16f248bc33b122d25ee19d891492370d2c48d48e386960cec471491b8676246a439c68121d919ae005929e89f3079427c81de8bfb021495d42db8ad219aa0c5c7930f22051c16d40318bfa062c018897f0c8249fa018cac5031629bc2fe8873045e35b44bd84ab006135b62fe8ac50956158a562d19114de062c2fe8873158a05c407a8dc10906019c8d08c6c958b08bc86a8793248e32724bdc08506220c544bd8ac4958f0b140594ac58f261e448a38acd231521ce43985fd12fe190493f818a939306a4808497ba1aa1e341888647058a0e744bd8d6c92ff08cc07a84a9025525ee14d838b114b434c1c1487381be27244bf897b045a187c25085af10e6208c5628ac707722292562c22d158a0f9a4e4c0df13922b1c1dc901518d944b61bf829b0705405690b868111492b360569146958f1e1c3bf8767225a1daa4e4c18b14de17f45638c6d00620c541dc89c8806300c414f8da09393485c19d91ab09422b342b489c8958f062c2fe806714de1e34241811b0246405414f82970a5e4bac5629239242e0cec56350158f261e44188831507720f5c1d1821702e248e26b6d0150cee182c15445fd831629bc2fe825524fd17f60c58a6f0186020c8e88d6d040e09142fe878d06fe2a6c15445fd831629bc0618d6d048a081c3c6829b0bf90916122814b0da935b6537818b0186047408b811f1ada0c248e880cb010a1e4c3c387910efe085c8fd91f70b7a0e2c0c183710a5a0edc2c083d6a3ef062c0428a6f018647443c981170f22047410b91f723f702dc15490d3230947de3c9818b022e1e4408e821723eb14bc0c1838a9adb0c3c6b682430da947465fd818a9adb1e4c3c38791061e35b48a346838c3e1a0a1b4c17306d140ee81d867d2071381e32b8e06a35f195c8d751bf81ea11ea562c33b1589468e01292a2a30b017c54d51478c8e0b52879d0bb055542962f384d09e1f17a42684eb7845e032c09244138c12104a565c1ff237d19062e38eb6899b47145654065802e004c005826f21a601920c5ca6f0efe1334119818b0a1619020c5c4cd095229bc0c590a50b92191c8d4831092f70cec4bd418b831629ba266ca6f0f1a14bc29884cd0186451c33680f5230a3c3c466847b0a3a132c2224f0fa30a451c33890f30a6214bc274920b07163c3c1535185a28e19c48798a6f099a030c06485310a5e11c48ff84110a220ba48d39184a3230cec4bc518585560ac41208a9b003a0dbc27e8150a28f43cc26690a5220717248d450f394de43cc266c5310a5e29bc3c68129099a0c4432390a501ea11c409281ff1ee143d616283d6899b29bc86a81290a5e095425581290f1a03d4238812503fe133417a497f867625fa466c1ff119943ce12a91a8a1bf0c4418a83cb05a94356121823f0621429633b90152149433630090a58c160aaa80ac7930f0e1e443bf8d0709a23ade2e486769cf3471463648a5a35642942a8881d177622844524e3d8d9a2eea562c9c7078e2b1254dc7930f0e1e443bf8a9a9a3719142214d0f81ea12aa565c33b159531b619d8ac0979702940518216911f1e4c3c88323064a223a5d1c7930f222a14861910280bb017420b4a7b8dba100453d850e956702948a34aaf8c8e0b42556c12501e627ca54ec0ad042d2a6e8bb827a85d307f417448a58d621c022b1c1ff11490cd62b18334950b191c1674a838dba05d45e586fe899b133428e4a7f82ea48e2537c3430579271655a89c494c705d48d04a5f9a1e0a2c75b44a38c1238f2244c4a30911096612c914094bb090411f82a694b717442e9867681d305d436e8225078e0f9c91c881d10ae2284074418f8436063a4e1ca6b085a29c24dec159044a0f1c2b7818f87ce207441087cf0fb6063a4b5cd1b156d235696587b0919b083c09648a5841e04aa440c2270b5e461446a46e5806a05a21bec241048a0df20e0c7870efe1d9a0c7c1c1031d1abe80a85b120410af615e839689a3180431643598676297217ac67118d90af61ac90f50ce60af48e8835905ea18b486a86750dca134435789690c3e25ac52d89770a3e195c20990cd12dd134633786730cea1e1c5488a9b119a296c55d91f31102147c2c18413155a100482e855b1566134466e48819576270c1e391f50ae2297c55946af89ba) (ReplayFast.packedGroup 6 0x16262c4828d18454e1634a8693270730dc30b8c8ca70304e42718693098d49462ef828f113a49449634c5798ae09328b7d25f01fe4d12891d32d2246472a3ebc1a3046215e40f146cba2aa06848b781e3006a1f5a361c6cb0d86175a9bcc3e10ce61e529b5c22f019607920d5c1ab26d54d7e016935e970f2e1c9bc47538bce18b2082c753020a0f9a9bfc0110b9a0fe23bbc73b0bae10ec2a646258c4a1dda5c3c4fb170d4df61eb859124c94dee0d6874307654de693c8b86a6eb172c1fa536b834e00720c6c18d07cd4d76104854e944311e423d8787144148de0d69236984f1fcc8f6473b8e761cfc2eb4b87970e4d74613937526d64d745c3845719352e1e5c3845508ae469c5c853778bca137c3a78d0c970f4dac8d38b8708b2327a9bad1a917191dde03c8776a6e703d423f5371807a0fea878c0af08891dde3bb81f103f243c29b7c0f51b814d769b5935ca49700cc925535da6ba309c22a845907f200e45c3536d807202a40685369885e2f5a9aecc2726ba4dac64f936926de4db442987f307f200fc2178be0a6df137427283fb007a2ee29b6cc2726ba4d9464984e907f600e422b8b90a6d7309c35a536987f246a493f83f51686007c9b3c4e916b930ae27e8bae984f309c33d8681185511de23b805c984f17a4654867f184d4d962cb85990d2613029b1c52721f14d8608e8c9ca6bf02a400e535d996a116422a8b9323be328a9adc0a3015243a29acc52123614d5e26e83f6a6ab165c2cc813909854d4e00a826f06b9444e01280d701a20b5c0819112a42720bc3f9865b1139435e01f85f121ad2bc6253849315e123561169212826704d4099813711a94d465428b4f21d14d3e36086c705e94d361ef86ed0f2901be058806ea68b018c9a250b1a16209ea9a5d0e103c14d2647c807512a54d1e4c1807312414d163088416a68701e403b88e4a6830e94860469f8d3e0caa99fc6a706bd4a0e2f292828d671acc06f46a99f9e3ed42298dd88d4b1aa43528794a67b03dc196469f81ee0b4a34ec69f0d3a1e5299dc29d23054ce639c83b6a66f49cc3ba86fe8dd31ba437385d6a66b0fac0fb881d0f9e445a999c4b515b948b633084930d0d044e114922d0225472e1a583ea866f472c19b51178446445a998c737265f1e5c3b246898eea1a22996c22b094e16ba995c51900c21062521ca43145918363068794a653341c3165327a64618d2798c29f22c125ee1a5897a91ef0d2c19d88f6882701ec1978675082529ee93a801d231e015c197489184fe3cc2198c2410661222e44589210916248a445c4a509262b82400c663063e200493947c78cc2187c344888b1122215c53d415b8056093c3e3815aa64b187c80a4a7b908e29ea991c2a70c0e18b2956c34325594c8653683bb15b54c7e30f86fea63b29a41e28aeca627174402e408b8116014c02c847ea453124c914521b9f2a4c4c7654a438c3e290a8dcc03d07ed44e6324843ea2430d24330848b0d11200e2c3876c8973128425c43e996ce0c3a1cdd0b51f3907d6116912083d7198c0f5831d03de07d48dc41eb900644e440a8819073607ac1f44163a4360f920aec1630002057298dc6050c614abe9578248a6330a2c618531783ea119a4d0c33b13414b3e3008c02a54f06ec0df8e4e9d9f3b5c769841d1d9d3afe1a492ce8f4f17943d34377828e0dda0cdc22d03350b7616e8ebe9cd7191c73551a58f324a9a71dc6ed23491bbe3238e3a89a71bbc2694c318bc630c2975c6f525d5497e308925e9d0319147405155879e4552035c4dd00d501a60108068897f0fb425f52c58c164b1298ac471198d4c4e1418f26a19708cc2de4f4b801e00540464ebf9d7e3d2c86582e31bb94c4630085e90c614c3e01992ba8ff7047c18a429385261fec40e530d8c8a10fa7bacf1f1eea38a2985c49b14654bd65ed92f4802f004400b808ca613016466353078c0219da342c2250d0928261a48a08987708cc61d51c99f9a10747d44191832247241f153058aba159c59949d9892e27625b7c49b16dd4bd67698fc105063ca266bccd7210641442108d6893b3121c4ec5149846612a48a44f4581e60492677d2f519de0a3c1408f449a13182c13a46858d0a0faa482c9051a11254619d8950a607486c1f5530189d20fea735c60b1cd54bbe2ef8421009222b27a5cebf05ca432a19ac22102b20cd2678cd2d051e3b6265fccbf05d60bf46784d159a2a3d2c78f82811b0134569778d0505063452977c28f25dd4bfe30484710ced1a168e68684a5fb27dc1e189a6a5f7486c1f452f980f2064297bc61f084d4bd66888d01050635ea689cdb1050236f265eccbd05063342144cdb10512367a677cf1905123ae2482c9051a2633ba505c33b14154bce27a8768a5e33c141448eb4a5df3af41448f1ea5c317947ea52df8bbe428a94fd2df19ee4a7c6a052dfa5be3ac41448eeaa5bf0a3c1408f30a563182c13b529f8506342a8bac5fb1e670a0c5ac4ef585024a7a695c6950d79342677a8d2b1a1233ca77acef522ea3aba77ac28f05023cb2759c00f2561342614782831a11343634986bc99f33acc6a78cf905063432759cf331dea0a247594f3385020a3c7994d179a5a33cc1728d16a5af3f0c1728f5695ff159c1108afea59f0cec50652cb8a3a14a2504c33b141113b61de84ec91b3125c24d88d8a57b))) (q (q (ReplayFast.packedGroup 6 0x346a770c51100f50ece1d983af171f192c46347119d862e3c93347058e0a1c443ca4edfa12e3874229906c9dbb421c34d8fea809f013c8c648f7869223da75acafb078e273a734c34b069223f2474c49f090e23a2733c22501ce323a732c65b25f5398e32d81629cc308ac8914e31845e13e2703c309268132fe2cf8f268c3732fc30d43818dda0e026e3c6210c391e8e3d1807e9b7b08bc0658f449b6b3d3c76582e51f2d211e07987ca906f211c41b8487085a4c5c8f34d9f895612d4699c0f5090134c691b858c841b08343ca4d2f846e00a404c924497df08dc2f1863b2486094231ec63d17dd344e14c827884cf17fc13348919122486a144c289051e344a68cc20703fe078a3b7c0ff0edd329691e91b903c11a0e30f82250e021a0c4548751241d32868678af2991b45bc1964bef97de2e5a63ec4972615319635284d898a70f2c8cb4ac783522b1a247c48f1455278e2a985670ac2278a623c3cd07960e8c918858c986f20541c34c238c960e9416a4c09a3b2110a460cc0904fe2302604cdbd051a367a5efc5650ac229125ecc5e926352e2602c91c28d331a641c14b8186762812486cbcb12192dde537846696c70d241a588f88d9f17243674b498d821b1c2eb4a9d846604aa485c34322b923d657990e28c7b0f1c5cb42dfa16a40ea15dc2d1059a0a8e32583b280070b7c18c863d0546000c15d48ed91da0a3413f8f3a91db3c141438eb491830a1c6d848ab81ea03bc221489191223ac41438eea91230a34448484599be035a249d19106290d4e404835288cf03cc197443188620fda19bc62309420cda179c6dd02ea124c33080e308ce211428642e7877236fc46082e685db0ee445582ed05e522ae4558ed905f2377241ac83511da23d403c88e091db01dc03a894e906b27dc485807312d1205637a8f6c8fc30b1c3a083b6897712ec94847cd9c02439445145418c921504222453980de24b422045038ba2172c316404588b614e402285032371011622d80450a7239a45898e668a07446c28185e91fe114e6022845308b614e43f090e109ea399a29cc45b008a193c29c845921c239947338e3105fa1b8490981031c0211849384539808a1164229845b0a721f340368fe7253a39923e6ce61253a3f7229ccfe1253a398a036d2b308d60fe4005800d16ee105a022c45b08a61164022806d001a14e41fc84f5102a3f9a29cc04509ea011422d853909f63fca29cc45b00da114c7f080b11ebe0fb40228539153a17c42f48ee11fe204f42fc87eb0f9a1a4c476453988b6011426e80490c9e3b8429c88ec80db01142748b6300da011422d883480db2d2403680490c9e011426e845b09f613d47f985391dc101b6022845b00da13d47ee406d80da17241fc800b08b6114c02285cf082e11ac27a8fe096c7011422c845b09ea3f9a5a4c06d0b92011422d84f5153b49fc699406d808a13d422d806d008a23b62748fec80db011426e84b7027223b427d864f00d923b627a8044906b13d47f648159fc24acc7ee453982720fc40138237027a14e45ff87ea80db114c22d8fe11dc23fcc7f684450d2604f42998b80808b0114035c00f07ed01169ba881500ce2efc0a9845908a6116c05a806b106a2c4c47683f524f20fdc0368fe5008a3f7a41ac06b26ea20540a9845308b602d40338bbf153a23b430a83f524f20fdc0368fec80d74dd440a8067177e054c229845b016a23b441a8fed153a18540354835902a054c22c8453016a2c4c5a483f50bda01147f584e31fc901162e48bbf25660fdc006804508863fbc23088349693019c5df8fdf00d70fd493c806b07ed23b65df84d70a2223b454e87f71fc62c4e2f486b4953b46c47f848ed89ae141c47687f7153a3b82476cedd11da3f6254ecfdd11db484c94848a797be1fc241acedf1fb6484c70048298f42380240ac45308b61f823fbc53d09b11f861fa81cd07ee17246998d2f001a01146aa8d308f9709a4197410fa3ca043a3d5c6dd263d1e2619d93028dff0b3407c93508dc30a3c976469d83c6436c0ef45a18dc21a720f7c5a124ad045611781e2821f043c0f781148d13207440f88a1111a1a2437f473182e61f7a334c49b1c0d18ce1b28b49050a2f0a317c0e32451185e16680ab1539167e1408d208b2718a431585d68b1320d410b44ad8b9e172431744058b8e10621bfc5cf0b9218b2198c24306610996376837e840b05d44538ec282831fdc132413b8e2a475205fc1411a31025e112822911d9013e9538d89037a373a026c23b012e1e7a025c04b0c9e2f62025c04b0f9631942ce85a31942112c2558c7c809708145b1804b17f61622025c20516c6167c2d1804b0f123192025c20516c6012c2f2927b1949012e5c4820516c604ec62986330e6249ec6529385270e00a412687ef110e1fc43e487eb10921ff404c83ed046e16742c985a327061eac05f928b02c21af4941804f009a012c623821b03661ebc3f081fb10ce20544078dc7242a4a8c61b8db50c2e45946468c09098a0e742028b12840b081463282158b3e168c21f84410b9243ea102c205194a17945c482150516308a10ac09907de20a40149387046e09343f5879f270618ca102c067171208542ce82050b4604943348c65089a12b463e48298b42168c02380491051233e2f288cf1a194e1e65082f118454e0e09c81372705) (ReplayFast.packedGroup 6 0xfe29c3c79521614e162748bbea6f313d42c751778eb645da5f1cbe304024de29c1c121023207129bcd0c30b9e42c20adc5df02b51bc600986f0a46f16442c684e7246d4dd62e391a8a6bb029c95353518b720852898c79722614b5e12b80d900164b5a9a6c79504f149c61ba82148de3002c93841ef83de1bc42eb4ad38ba60b4a408c0df15a6204457b533f874a353a99ec7410bad379e6f88de7089e37b298bd31722c54ca60a484d6a2ef1d8410a454d83561532383c79726fe1c1c8bb8b48a63f192410a4f6f8ac23dba98dc4cf02a14c5e2e48bf8a61b2d245dd84f507f91c4e383871304294c1600c8184a05b126c49543a387460712439c8731021353e386871f042902ce36a9263016516d62da81609a8f40b46a78d471a9540b6982902d083e40e2982d3051a8f10742118d46a60b108481446138c2644ca977d0b31d054bb605383b305994b5e2e38278a59f09841b281c521a642c295ec7970ecd4ace2dd90e6a55f09e492790d303894a9e01c80d6a4e3005453d52578412491610081e289231e143bd872283a70f141e189de8393074c0e481c481d703cc1f080c70342455488480eb227e06042485243830a0712374c3e10646181c31686e90ea948c601c80d2a45300e4742521ba1ce0222909c27b216206848e0520f80462c1a900c5c704f547ee1b792a4a3cf1e5413d47518e961d447d24d6f80a635ba8f2c92511ca056447851e3a3c636cc2ed8db0a3c7177c2f18e28a18b08bc0d081e09db7422c33e8fbe85970d5c165801c89133b6c8628fd4868312241a050a99da23b542288da29eb33f3c7dc84511bb90bde17b90a91f852e9e6d791e31da92a660d5854a85f33b4c6ea82f91f391f165d387c48923051c0c2448d8ea21d3c84944898912124454444898912123454c4f539ea63eb255aced51eb20b947e749c5938a2ad2248c491151d3f6680b81bb1bd53d962f2802b049d2ad655a8f968b87170c31c84c70a66111a702d265169d370e988832e85b30b647ec4da98d4e0d82171cda91b8638141718f649b870b9417e8dc29dfb1cec2a64ec18ff60c441eb83a5042a1d941ee83d69c67369477481bb1c6536a66d48efd05d63b028eacbfb025105ee0bd8150a3a7198c19e9272a39712841a24901845e442247dc1cd1af5022e9b9808a891f240447d8a3326e6123a480c4a1091624049b98a3a887710ec39f935d0901471e16481a924020cb289fc05f00b60712356c209227e42fc336847e829f053c35692c2a37b009c0dd90f8991b4b14646925ea32f00bc10b5191a4be4a941c290fca31f27bc44c518d815a0712416c65b1059459622184410c92152a0d9c11d022e06cc0e2404b8096459229cc04b0a7143ee02590fa8e0b012c382518b80964cfa486c04b121931960258c648b13012c2c448b1809622c2875c04b21d5185e0258616a2ef012c9bc40bf809602fa655c04b1955453602593289797012c5e546a580961a92858c04b216144c6025934c9a0f012c68346a780961a9a15ac04b0569442602591bc8293012c0a447d580961f52873c04b22991e5602591768e17012c3854755809644c2381c04b0e05085e02590e6842b012c3ca41c58096085a0d9c04b038a439a030c04b00c2105a09ac13503660582025c2150eaa012a799c5ff0fd13c968d58a7296b300945ac47ad8ba21b4a25fc3850a5d10de3d082390f5a10dc25f4d2b89ea10c2689c6071a253216303863098bf00a4941455594e229cc2aa8a769367179469545a38c3e188c4d9459d80563cca10ac2150b3a168c2558c5e98e33c945844c558016315262fcc7108aa113c62f4c7198e21124642501587ee0fd400591089ec7089461a901502e6098430a8f63247145be0068086a2cb00b48e348d3844a234a8aec4e9236144ee2b2855b16013c964e9855f16013abe7928eaf05ca3cba896cda31daa116c76c4cc58cae4c0a030c0611989087605c821ca2470d0c97d50fb8faa078287bd24f03c14396058864d05a1431e0d083cf0229399633083431cc91f9607e801c88171f9420550b58272131a81dc7370ecd07b68a086df03d93ff68979236906f156c33088369fe71e343bf87229fdf08dc9574fed844601d487b92728c1b0f440f34609807a0e2229cc6090c190bbe17790c685e3438c29c930d26790af6191831105790bbe17782f11c593fae0158695250532ce6598d0285b705bc1eb4191844a0642106c20b0419088611082da9977115465d433f878a0cfa2cfc27f0b3d0cde1138336995b1cdc8fd4ba38bce4b3a447c88f174518ce65686329fcf13ec93c4097845a025a703c22923952eae0538e06970f2e1c5d54c7b970e31ea5e8cb8717a12e0e5c38b8299072e1c6414c5d970e317263bcb8718ed32265c38c889fc34dfc8c74fdfa57a4dca5d1c64717452c0e2cc8b029ec310847b04fdd8ada4c127edc28f25dd182e305918a847f08fc1218fd9a5ae3b4a7b6c0f521d1132630a84c8863f465489d831e8b5b20841f1422b81c208ac2d643959efa0e547ab4f5fa1163c341728f6a997b4ce41e94cbb889e116c7044289851232f465d4f278a4a0e42198c0ff0cea0cc242ac77f1ff9210e2e683fa8ed31cdc3b4424581ea0f7c0c186f5225a327412280a5025511a6118858303c10cfe19f83e488031004421885508d21dd48e94eeb8cea)) (q (ReplayFast.packedGroup 6 0xe368ec838d1e9617121c6c08d09060e348b08bfb0066212c1d5889125a22ba60fa8a1e8ecf07d457443ab871a073427a85250e1a1c7c1c3808d238601541c6927f0bda172c7a580170066212c8b0808f0246046c1ef887f1ade439c1b1839f118244241d581ad0ece013c8c789c08fef35542e987f69adf048c08d83df0dda500c9f4839f06c60e9c189438d839a18d46b7838d18a63e526b7c08d238601545c4808f09ea4f7493f84a90b92110c7ac4c5381be187c3108a14981330dc22248c185ba0e7497047238f2e1c8a046c8c1171200cc93f83f7257613a4046808f23b217240298c092256111261bc645263d129e47c84a7143d2f6e16b925295e30fdc95d844509d2152a50bc487142d088651182211345286e578902c91832fec503806711824584019808d1096023c7a583f900a61bc45ed85cb153a504c8028c3714352306503916100660234425808f00a635bc54e88c116dd1bc653786f113e5298e1178c529437286c50f8a6312a5505e4d98f7891db0afc1eb48c197b623b422688c0a82b11ec23c91bb0402083c3c85413a46a0d8aa08c64b0c8e1c4aa07c45908963832895cd8722553d663548f59281b116c2278dd2a25744ac23f4a07a81a503c5038ddca81f11642258dd2a81b37547d884531f85281e2268fb88ee70cec50343038ee60c0a7a0cf41071d328665091ba93430d244d0540b8a82085237fc6ff05b940166f4901308a64012a04c92d22da1dba318c5cf0b9218c2a03d1bb21c5282e1a48a0aa7cf47647a58a7b14114f860d093f0a62f39542728fc4883b3f4c20e8faca4eb12ac240806f26f62d3a929d0e505b9459e3ce911c944f471451393e112b5283e19d8a0e944b46840a68a2489b7174426d4f8da2ce0cba244cdcd1f1a11447c942cb84860b2a177c2ef09112ad61a18ab49ea70d0c7a94b59851e2d62732c4871cc91e2611287889eb70d0c7ad51518cb645424e5c9cb24a5474e184931697c70c845f14af9894a474a09ac027026908fe1a1823e8f8f49d457c448b89161f1a853c343214d38d69bf8e3491874dfc461430186860c02355c6ab27cd10ee336843aa38f03dc8e351218a7a13bc2e484450032172c26c479584c21e520a0c239028134be1f78d2e8f13198c3c446cb879e1b2a59ac623224116762fd859c93e32cd42b589f0a80b279c59a89e4820304040e24e2f868638bc72e82fd1b11500e43f93c8a8032c241e389d29dcf0e9c1874d3b9a760a2c773523586220e7418a44cf899e48ca685d0bb1a15133e29784cf24150df61be9234a7ff153c2778efc9f13469c9f54ee3879a0b5269bcee31f120a2c69b414b829607129fec1a52705401e2299006966b15b42b88b34a7f70efc0c653f98a420fda9fbca5312b629044de89b0a7eb27249f853f38eda40ec2c553eda7da35329f8c0ad05a934466888d291e560a0476a53ef939a0f1c57653eda0823bcc928902aa44f0a2c78c510f98460c4241dc83b221e489a9f5c64f05614fa6091811b038907be0f78214a7bf09841b2805705d244fa758d3df14ed342e32782aa84430f04110418b83160d7267bc1bd173d167e2cf8ecb19ee0a147584cbf83ea2a3a2cfccbf0b3e0a2c68553e787420d7a220c0af08812ace005913f156623443b64eb98182031c00e4d119d72344413f8d00a7cb031c927490187b624041ea4b418d2604e45a053e3878e47129f0c17324712fa62d08be8950f0ef454353df878e26e255bc1f5156d2d065a088649abb10746ae494392ee0f1c4a149bb95260f1c4dd4cbd997a0f6a9eec52f0dea3dc29edcdf308b640823cac3650f294f660fa8a7297df0fbc5f750c5a18a0f529ebc28f05023cea9eac42119fd049e119812682ef141c0bb53d3835615229e8cef31a9a0a3c82053cf878a275a9e6c5530ace26ba9dec5652779272e1dd83c313954f2e1da81a51b520ec29e4c3df21a600740e2814b07054f1e98281c4a1e306ac87853c59a7e40741478ee8a7774eec7e653c3a1ce490a9e0c5670ac226aa9dfca4d0aba26c29dec57113614eee69484211f514ee62258e0e9b8b0b9417e8dc4a76f49ec39152f181da0c7a971c4fb0da1417e869838e99fb4bc467e4cfb884633ea681c41d083e340a6add2e3276e417c2118d5aa76f107420f8d80a76b0bec7e142cf8c960b3a9d9c64b04294ec60fa8a32a75f3e2476582fb1f2d4a861ee83a725414eb62f683f89d8b36c41758ec4a757004c13953a9a3d6294a90bc34316f230a417e8bc29ea340ec2c84dbf819e44e213aca1f242e254a0dbc275036e09ca173c2e706863d446df4b9787862e5a68bc3431a2d4e9e1c78db49eaf0e444e242e186863b4c1708f5685f30d0c17c52e186860bb47668dcf05fa3e8a6dac3431b693d3e7a78f9705d63732934c5e5173d3dfe2f192e0810f233c4d98f7e809700b4043804a904b02b4934404b904a012a9d2c607274717a431653a18dea0e2a9ced39d054d3ae614582851d7142be8578978a73f179c3ac914ca67b0edc39e933ca73b181c858539b86460a9a3a0c73d0e82164a9cccbbb0ea90e8e1d18616a72f00b485c80d2a4b7030492d5395a1ae27129c8c64b27214a860e281471b51033e3a192a0809700b4067804aa7272f2c06b530580264c129c8c3a5059d4e3e101821302494e3689f8272a71708bc0f053898b92) (q (ReplayFast.packedGroup 6 0x90437440eb818203aa909c3dd242502ce04280b288170fb42054c47874a311a967c73b27fd3fee3af939e9fdb09049674ab9894a3fb24e0cab91562157c4e04e6f9bca06fc0de8d8c8ad33f6c6a6416794ee26e42b48a7282cb059c0b2801c9bcb39bc7fd81bb1bc94f5e09f851ca6f715744e04f6f98e24deca044f6783ea25ca6f4c1f515011da64b18a6d14e629947b38f6e8aef1e642bb8768864b0c948614af59bd22bd457b490f8936127c4874395872a3e723bec4f503c507be3be81eea30735bca024f37a456460c2cf4cfd806633f479b93d7003d11ee88d83f50b06079a142c47908f61dfc14249d18aa6159c4e85403a1d211ec3388418a7fb376476a8c5f1fa14f9e3d38fbc9a6334c41eb5317870a0aac1918a9a84e7433c3b782729cb74c5c7df4e5191e2159c4954937893e121c49b4cdb99b6396c2108e50a3d3008c8f44f6b9ed6009c0158dac9ed738e40148d949717419c7868f6b211a2e2c74c53cb9f8e39642718fd0a7674ecc7e6435b86b60f5a828cd691e1641449289082a77f09ac53a53b39a523b549288fa8a75f149425a5371842a16e43ce535f8f221202972c00f25c94c7e1ee835c96470b0498141df8c422c8a05fc0bf03bd4c269bf8c4926bd2e265c4930915e600c2989c3dd27f94b261558390a3871e6486549e5925a467a209c413254910564f28276882724b48e140fb882603ec07f84149187230c1ad9302a387470c9a285c725910a1610085bc84ff0a1413f8cfea48b2d3ca0a51db8232476a47ac47f0d5a4912193c8f5169d062e5b5918b064e062a985d0b105554c0e7f083289a030a441468d00a5eb08cc7a245b38b66502a968caf308ce12ba638c92d00de1dba4f7c9ef18e14a0615583852549494e1b9827aa40b03148e6c0cd003927b61a5892093c70dbc5b5430193c627b418051c986ea0e2a080d13f06e604028e1c92d268a230c9898328a31f09a4155518d8b0e183289ac27b070a09da895c2090402077a816c26106c9404e15583852161403e6218ed31f820a3c6934d099daa3f341478d2884e7497c1398d0900b612027eed3bd27511f967ee821481f303e43f240218042233a802d3cd277d3b9e0fa8ee71581058e33181629fbb1e5433b4f379abe0a0479b4c578bf6315a7accac10f1226227a5c68910fd35b63bd8d6c9adf15b42b589b495eb154c57a49319ade0faa180c9e3060101ce4c88a2d00e624c2792c4970d153b9e331930293db15642b689ec9d9f44ec5844e47834615226f7c49b03e937a62b08559160135be8e6868a912322441af8a5b231522461da93cb0412296c44841ef8f0a1e343c781ee9a0f02c41d482d48c9319248974cf3811616421c6c0a309010186239806082770e3409d49bb815646321d1d0c3074525361e1894c83a7074c4dd4c3d8eb21c125e0cbc113e925361e2894c922307d44ff49099f4a3e8c3a58f9e91c330dc89442eb86860baa2aaca670aaa3c92175ce5d1c8e0bac6c4488191c224444878881121130765f393b317f12f061e28a2296ef1ce41e94b1583ce14ec3b64a51a3d627fa2ebc6c50d9a175a513cbcb01a1097601b825c944b033c2c64a1780161062508c5e926e12826809900f08b637a24f2c015035d234e9408dee912302341b0431f81c2198c18f46bf91820f4a29cc2150a721bda0d7c013035e44fa35ccd2d19e60bf466045bf8d7e16fc35c487f844a0faa425d13f240914062f685008ff703cc8614363811a0d8a378c343275d184e24f902c891f13dc2c8444193ca0ef458a441d8c3e29421c0cbbb0c250c067ee89e4836706ac22040bd8cb602f20a6c5e5214502f605e8300811707540e581c4802f005c047811f01160f840d98a09029a125c61e41b38116304c0a6cbc10117005c89a8055011e00b40d9864f002e023c08f811d0116234c89a8bfb00aa00b44258067083a123c1c0889124da3fcc0a693e6891f107400b808f023a022c89a90e7002e44d47a586f12352172c38683870ff621fa20ec017011e047c08e808b11a644d402c8bfb020600b4425841d112249ec7f9848e883b005c047811f023a022c20e88d38f36477c2de441d802e44d402c8bfb011e047c016884b11a63b3c8ef927b247a1374274841d1caa3f147e192f51f7e3ef44a8c02b0e96233a20ec017226a016420e84552391234e00b913517f6022c047811d21ce1c348d485cb11a6005c047802d109644d47a58387023e4bd402c887f16360d8c0d68fde829b125c0a648d3a6164ec2045c08b0722005c0478635023e3682045c08f002e18d489a805500b2047408f8103005a212c8ef864f0722224446985bd0efe022c50b8f8e91a73dc43c6848f891e3e3a3fdc363073e3b9a2a7c1ab0a9d0e363ac8d0686f72ddc4f9414b83a2071c0e2414787be3074046c1470295005e019884b071a2fec8b0808d24fe172c00b889100ce470c37881cd0a4a3d2c02a941306f6037c6298a1111a6254a046c1cd24f602348b0808f23860e3437887fb07720154019884b17122fec24180671ade2244513852107023fcc2338ebf144a2542513d3dd144d35be00b85cb24fd005e04691c3071a1bc402a8f4b23b2005c047803310960e446b78386829b284450f814d12a523b60d188ec8443284c1108a1e9aab0d245c046c3a8221b0a476c57d27150eae18888ed0629) (ReplayFast.packedGroup 6 0x3dd20d7c2bd061212ac49680cb05ae193c1558103099e1be40d783d706ee48f427492650d4f27bc76293b2835f1c7c1c28309095624b406180c9019604841e68647002a06bc65683f68c8f09ec54d91e70b9e50948ed44cf84820e2c13784ce8b6f0f4c8e083db0e72479a1bbc0cb07ae0c242c68a25035a0ddc9c144cd94f22a44547887312d10af632782bd25c20aac85690b30906133411981251e8a44fc06d85b7070a14948bd45b784c20e5c40080de899b193c15e92e1055642b48598e8309060e941c286f909061c7c266807b0a421da2266c4cd0eda3ac43b68b0127d9133627a91aa874b0e2c8c7839727b10af61dc8acb0c9e0aac1308483074a0d3485d836f0d5613342db80f31e8a39c4480821904660f4c99788c1073a15448f0920d057a37a41b4880b10320f8a2dbc3a50c9e0aac1b786ab217642cc2db82330f364e1a2dbc64f05560e9485d836f029e1aac2669281159642cc2db871f270e080448084f5265d16de38692ca899b0aac85d83110b6e48d41eb9353116a1e5c98b86a6874b42cc32782ab099a191c57e80f31ce20f4c65e83a50646353a57ec647070a1334859864f05564a0457e8233024a2f8c65e85b127152bf61cb8acb09064f6416e8bdb27222f8c480879723ce004c5578c6c95ab295c539918914d5191e266864f15960aac13084830716463c1ba86470466049406d839701be200416e9391111e4d42400ca57100229a2323c483072e037c9ec89bf0c3e1d9a266c647099a149432384cd0c9e16dc8b392811ebe473a4e9cd4f1dce274c39291eb0cf22b545818afca39f1be416b90b309ea13a49d982db13a1459e18880f3057e0f5c3cb8cad0a424f3c8cf4f5f862242cc94084ab020613d427482db00de34cc5dd89d11d8b2fb432b8f5e899b193c18882ab0716463c1ba8ec50c9e0aac1c58375231e191c2db83b9090613347bac0df0ece187c4e944cda31e0c4485980310906459c1dc84f509d20b6c26680df13a2187c7ba5167969e01bc1e691669d8b08cc25481251cd6443c9a846478c9e16dc18882ab0c8e473c76292f5057e0f5c95a879700da10c407d86eb042a45dc770873706023b7a95ac4ab18e21cdc6a751cfa56a4c5a762c64f0c8e4a041c290b305563b14119913f22f53b16188933f169e31b669984aa8c8f193c1888acb05560e2c8c7837518da39ac32392ff09523dc2636c64f05560e2c1ba918f0b6e31b41889329062242cc1eb8b4f22ee473c76283010d5131b61888c6d26530f341d2937098db0c441dc90b307ae2d3c8bb91cf18da3b161198799024a443c10a4c6d860231b22dbc311159642cc155822f1ce24e2c1e88dbd14c603bc88787911d8a173c858901306ea16dc10a4ab18ace2ac2985c51326511d463a787511fa94bf67e7874d1fa125861a18960a41b23544b943818eca46041c04359868629bc2338358a35716c47a8cf510b1531b68d58c6ca187195c57d4ec594c64832576c2e92615297e32b8aec883b3b1420e93b084ff09fc52f439786860e5a151d0c30546185a1cdc2df0735443e077910e841b2c6c5f340af88da02bca15820ca5e31c7c38684811a9e02bca13441d9d8a10724eec5a3134e18844ee5201a38a2c828bdd1b107ea48041554a438c3e1c020efca430c46077a815d39d05610d5e9bf90a724c64bb41ab8b4c9457269c51592fd283e27da5f3d0891ad6414c7ed8f0c875b2f9c386871f1a9e0eb460e4ef3a2f63ac22b4d02b208215a477951898cc64bc28bdd189139540e68bd8a1ea05333ac1478e3e9ebf35f478d905d1fb642725c5cf5f1715352e77890391a963f6c8144b778eca2ddc3b6542b8a8a1112a14c65b15151eb62e387aca84f151460454258e6e1112569d1eb1545059e7588a7302ce45ea1d3c0ad074e2b4c1b141ef83de1472a11c06f06214f3e07d8c70a4a339ac10a42219446195c1104b01a4a22c022dbc5b70f393ac69e78eb087331cbc1cc542193de3efa687cd0f02514f1e2f8927ea6f729cc2508a6885b7499416d51eda03a34fc2108ffe9fd734049e34fd79342159c75f45db8bbe17742ed8f2296133dfc76c85db1dad2c064eb856716112ac69bd8ab093a327445804f759eea388a39fd26522da0b4c39f85469eeb42742299074873326c41cc8a0c93a707d4560839913a53b160fa8ec48d13187c3444d0f9a1e0492762c621284110760fa841c9b8b3dd47628dc51ee9053612791ed029927068228ef31cf63fac7eb45578aae27021ccc663073150863118b2a9603274c2ae8b00a83f087c732541d8cae294aa0dc2c7061d50663978a1e8dcb075c372410d83ee04323e5ca6f0f960ce2a0ac26915e54f3e1e193cea63f08640f0894a9b534c7c6d4540fa2ca152244cc89914e5502e44c892aa7ff47145394ecfa38a2a8a512ca2507ad2c165828ece9a7734ec7c753d7894e47aa9e3d2271af544ee27d8bbe960b44ec2a98b0482db4ef40b689b493e30b549f880ab278d279ea0289e713e149462b2857113a505b62b38a52828b05b40a293d68ac3158457b856b161115862b0856515f501fe09c84e1173d00163db800500fd0a1e8298d6b1e1a49448444003850e000a984c66b26114e7e22a940e9f1b4dfc7c64d078c9a341a531c0cb14c52f8e1048be2864b191c1924ec1823e3b02986c5d126194abe12092ae8dd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c56582a106220b841178e711b7a298c077910f05aa1e44385837e85c3005416f82a115960a741eb923505c20e2c37993a285c31c8400a42dfa34e005215ec23301ea12a409641a18eea1ada067c49b132500560d08129034200540678465018e032c117864f04fa0aac17488cd1ca604b41208c9d24c604c415e81150aa20b7c9ba901285bf0e5c17482ab071642ec58d861125da0b8444c42bd88ca06c40ee839716363f1472d8e5524d23b4a0d6c40507f1033e00a822f0342193c72980cf26ea2bb2067c0cf03420054117812d1ca62334174864f0556032c063836f06ae184415183af14cd033e0d08015045e394c32782ab0196033c1c282bd2351033e00a81dd018e193c1558241034208bc096926305d2394c46680cb07723274130838b07aa42ec1ba817b05be1e7427680cf160a2ad40d642df8b7a4c043bd85c9074635d20c5cb8f257900560d0864f002a0d841c282df03163acc8e088cd05d20aac081803901ae4e4c053823322e20d7477983a9254a2a6c9b983a4875300e40e0884486c30b7c0c580150342193c1b043a59636352a1b0c2ab05d242ec1c591731396184216fc2df06c2193c00a818b07a61ce46a782ab0f2e09041c28eb30b6e4b0c33785cb26190d8616f801503160f4c39c81a105d24ce4053864f05562abc6a742df8c9e0aac0d082e903160e2c1b7935d1979062e0c5864f002a068416f879706c21db427a8f5086c31e5c1c282e9055608cc38e8555270e173c39c83e885bf0aac12088cd05d2142c1c590bb04de09a48b9923302f64c6c1d291c28317193c1558241002a0c241e6818b217622d44f185d30b964c348f0418b802a0c2432782ab0342142c0c583850e1a0b7c1dc894b04c246a48ef841307ee38f429091e126e62c6c73c89d285bf0ba411991c30e3a182c8bb418b8c9e0aac12081a1119a0ba400a850b071609bc1ba923302f64c6c1558269119a0ba411991c3193a45dc3209300802b062c00a82df0342193c8e08eb307520e1438f836106ba36a439e82e9262e0ed21d4cd0b05bd062e32782df0342005415590bb0e3e15a48fd836f16d6062c386814f061e506c1d487e51fbe499427a85908ad30c3c155826b06de4c5c15f918a83170ba411985250e3a16f40c5858f0e864e1a00ac3db05be193c155836f0d56053c0d082e921761c7c6a787950aaa00541eb80c306120c5c496866f1dd63ff469889ef16362e2a00ad1fb153600549618a5b1fbe0b6c27a937c876f121c53543a5874a17241f442df8342193c1db82df0ad23ac4308c36704fa463c1cb8f7b1a46393c7d291e91d9915a69bf82ab05d209bc919817b09d248f216fc5690c9e0edc0d0803926fe3acc06b9263014e3ac409690a704660b7c0b345698c9e0edc0d082ab0a160b5c1c5871f23be432c58086f907ee137429089c100f650049f78495050d0ede0d0864f020615a41ed83d705d20c243f082ab019e0edc894824104de1dec3c38f6d246605ec77084e90b1e432c4f7820c8ad30f6c0d0864f05ae0ba418480c305560e2c37c83d70e3e1c3406783b718121e1c4398f6d254a15a41198525158915a651289ef16360a1a2aac2330e3a2bb2276d391111e0852267c4cf08463572267d061083e360a266cd712122108482b44a3884237fa1d6cfc11da6349c7ed8fa6874f0d0c26643a589de0fea1bbc6630c3e49cc40b842486b7405428f831a86a720540c183a703890b8e1718dc51ec2186a15ec5c724de42c20d3ca9114f230d44b441a1857a06840d382498a4a48f20d9d37504f5069e0d382bd0242193c155824107164744137938317964f9495341a783420af40d380c91df506be184835a834f0af406480cb05ae193c15581a1095202d4120838b23a209bc9c192330366069c09881a505560e2c8c78367217609f42d880df035e187c57389cd157a2b642ae84ec835f06bc1bb83a5049200ac0128ce88493092422787eb1fc60d4c83e43a5889e3c121bbcff51e3e36048d190a2835f427c7f88d7b1d463c6401192a2835b0e5c56a41a1835a0af432782ab03420e140d7861123fe104c25183ad270506be0d0871f0e1a0e140d681af057a048408c864f05560ddc25584cf125a502433a83a4899f03040638121099e15a485391a92576171c08a9213034615522b4caaf0c8d133e09084ce86ef068438f8385035a06bc15e81210232193c15584ab06ee24b4a048323074b4a847b74377a3822a6c6b991da834306b40d782bd0242193c241838b074a47448c78343214e4e0c30b81a11296196c77341ad857a03240d7864f05560ddc1c2870d0e3e06b49fc807a835b0c3c06180cb0556040c25581ad0ede31c419182bf2076085431e8541160215a20d6c6f9061e032c16b812102061da43238e810c162b3491b81ad0d4d191e08c864704291da608c81c1257a191e93a8d0723b50dde32781af061e0af41558241071647448c7826f270648cc989910327e106be15e81210232193c1558241035e0ddc031807b24b6145c01c939286ef06bc15e81190c9e0aac1bb83850e1a1c7c32388731a9e1da433a91ad07b521ce3c38801975647823b4cd4f22164cba323c1210232191c1ea8901242646142e791db223a44a2323c1210b6e0304267cab30c8d0dde1c591d127b906be1dc82bd0c9e120c0658309095624b40d792811cf2) (ReplayFast.packedGroup 6 0x3cda09dc75f02752bf6117925a81d70904075447ba35211ea4a6c24327e9250e4a6894295db2d249974adf8d924cba56ac73721a92b3692390b2899f14948d8428b99a213b41458db0899b133c2664ac599662b146818cfa958b4f5477c4ab98716463c1c84aaf86c20e1a12cc2591971288e20e8f94902f2bcc25547b5902e288a3bbd323056117ce7378de51bda06e473945eb848649945a793d283eb184c0fa454581e638d2237c0250056339214cc3151dc60c42085c5eb053100562a2846f02162ae45fd91a70c9e17a41fa84f51d4e2ef472f8015092e3a7a00ac4b5095642cc5658d6515e63f5c00a82a68a8b11bc0858ab90bd20fe4008800d0016469c6ce83f517f633b45de86070c5a13d438d85210e123a9c9438e89083e3a7c25a84ab216615146048aae8a8b449c3bb410b95722fec676864f1c8215142f483f507f2002c08580491d12181420c85210c59151655c8bfb19da17a413e8281190a3912085cab917f633b48d38d9d0216193c72090ab00fa1ed43f68c311d59042e081810b096a3a7a237cab90bd20fe4006800b0c9e39048d38d9d07ea2fec676846f1d5a151413e8c310fd61e8428f8525250e18b41bf84531d1217cc74a804916ad151655c85e907ea149431a446f9d5a2ae42f483f900160fd42378e890c0a46da237c64f1c822ae42f483f9001e003400591a71b3a0fd45fd8ced177a107c74f851f0b7216ec292914d0c6a18b41bf827d0c0e30c42298e450fd63a543fa84450a8a110c133846f06ce490a55cce5f1d5619f47564ab588d612aa559c27d002d2ac614b8016955f114474a44a39996128c70b4a9b88a641a253ccab1137100867e38dd91fa234a40108ed494d7079c4dc4a6789fe3c84048819f194d242611e8bd48ea324243a892fc83b307643b6414382861712395cbfb0e564fa2531c343174e376417e8fce8e5740b43f2435189fa07320cbc72b06a2065a191c2c106461e349cd825306f928968088a1780ae1f92501c4e717e5278e07986168777278c53b83bb15bd278e3a383c514cd1e76055879c8aa7154c2ad8a5293bf02ac19283a50e15276e07d91ba93a70d841c849cb86c20ac24e0c8f9143e31ac5024993899615d493249018d262c92149c079044a188c149833c85330a6464248f58bce300a470c039180d1c4634981390e1e221c0af87110d7522ae011888f851e233a179d2c71c024a441798b94908b21147fb8f870cfa3fe2422d1a7108921ce1509160908b3fe40228de2906b0a7c1b0406183a201840a548259c021184257437b86f60cca40bc3c713451f86604801918c907a610a870510be07a2087c34b021e381a306cb1b26de184a2c2c7e10b0a17b427d860c8b0b205c1e8918d0b09205e28287e187a2200c5df831507a2200c91e473391ea44ba306c0cd07f516165df831488cb46c42c383d10eda179c88d926d0c190e3641a8d2086ef1ce496d419fa1c2119424185bb0f32161439984a9071a079c0f0860d0412082c0cf81a30c9e3f9c5dd91810eca30249a0848107fe1f84496833905ba037c534837714ad1f8629285230e870fd41fb85c7142d0e36399846509521e642c288171fce48f401c83d1177646043b2851f195a034c62a878b035a23841c6473388ca16ec3cc8585102e0f441e790d71fce2eec3b2878b0e6a1f84412923d2352469c01c81c7095e14942e693830e660464060832d21a61d0c81587911b6a27d2412c58508ca43842dd81e1095e42cc93f85cd0e79205e870858503ce49b43b647e1a1c211942dd858507a22fe440b4065871601941c847338b7600b408f921a8b271d943f087350e66164a40bc82503c1205698581c48fcb0aa400b47e189221d923ced341064a08523c8c27d002e48aa3b4c71922a5038606f896314d2295c07089068e87047c1b0905f27051cf692380168de71db49a0932e84ff19d423e806f0659096e13f825a82270d2c25281128d570d2c3448e068b6b1a5409b85b4867b0d241f540e181c2198c19e8ab88d4f05d497c464b8cc2121c6624113844601d499a81128c8f0a6c1a183568c8344dc1b0461b802e04a230bc01702590d5e9bd8356866f258c4fa8a6914ae0cdc53941af835e0f6a308c31121ea124a0b3ca6f07b64b840b345b7805209322b4c35d13bd1556292838e8a173e0c68f828f1d91140e63893ab088913b66d18cc1051e376a209cacb024a03cc30b440d8cb6280a202c37524a10fa6579867524e105160a2852887a73b9c116822513110ebe11991a487530b44166864b21fd0e9632582d0874716043b64361a1c200521aec5710ab6276a193c61f15490b7e3a688ce802b005439082de85c318147b842df802a0b7c094848305c20a8414e92e1062a0c9c1abd3d914de119c1cb4327802a0a8417082df062a04a456590b325de08cc0e28f4506fe22ac19383570b621db21abceb11b9e3e8c2298f9a864f0c541cb42e1864e0b8400a82df06ae1c841c58acb0bd218b430293dc86af42cc09482330f320d5c1e9873908190d5e2c281e0864f0b841e6801505be04a456582a1053a0c44193835709561c8457983110a060dfc1c582d500260064a09881507064a1c3c68d3286af0c441e68acb04664bd43cc81250f2203bc88782d50e1617248a642e185be04a456590b305c224041ed820103c216c468742e1802a)) (q (ReplayFast.packedGroup 6 0xd94130825901ca0a9c0cccbfb05510396072826303320f7c9d7838a81cb084c10582630406047c0cc84f509fa4e2c27d87830f161d94108864f0e56096407287930f1e149476086468427080c13182110c9e082c5cc872a84070964327836504c2084c10182ab0bd214da131c2130406066414182630256438412c827d0f264aa41708b1b21d24d6c88691a885c3066427484fb09ea13743278bcf190231e46438ba912a231d2141c78304064aaa131c0e507c21e4c12c88e307be245c0b9864f06ca0984109891b04c60aac033924b08fe2c6c8d0426384b2193c1b2826104221e3c2f48bfb054e1c84170862c84b3096407283e111ed096632780170c660f841b2826101ca0dec55e819909ba0f74109820307be185c75b938f0a6e1dcc24189a1016a438401c80c3234e17242f6819305aa4a641dc84f509d22bfc75f84a90aaa0d6c8f68c3f18822f145aa8b9d188a15c4455419981ca0f840cc88f7002e48f49c74199a362193c1b28261039a0aaa072c0e5177e03942f8819922c630a45bc84f508b630820ccc1990f160f743c18c1504b24bcc31e42598406082c27e877c833344ec072c365178603941418b7b184903960728c2d24f6066412c86f918260d9413092c884b318540728c2d11c21c04454882304b20ee41f24259a42e2de40728c2d21c2080c105869d062a1f820cccc1301ca30b40cc871701bd06661b28c25178643845cd8c1301ca30b45f88c11005621843f587f5026e17b41308213040649ec936871916a20aac29b8b79008e228c4658903009a37ea072cbc321c22e6c01583650bca039461285fb050621843f788870332307c5fe8c110d2a096435d84e51842477c614921717de170460c4259a1c22e6c12c84e518421be40cc8c1f01ca30945018c290cf6306a12cc6f921c22e6c1b28bc301ca3094141802b10c21fac4048199183e2ff46088e6d06aa04dc3f788870bca304c1ef89b3173e4a2c1e08f63071d06661b28bc301ca309414190e1173600ac43087f10f921fac424869309c6233c85a90f90e8e14cc2af81b126f23082072cbc321c22e6c2f2802b06ca18545bd8f650fd61fbc3fa8849110e03946088bfd183e1a4c09c84e312021314945871104b2099a072cbc321c22e6c5bd8f650fde221c3f887c90fd6212440487f506ca304c61c8b51008e18542f2802b167e04dc34a8e6d07f6307c2718909216a4a1487c890125160664388821b0e62039413143fb86ca304c61c8b51008e2f0c8708b9b16f63d943f585e90bca00ac1ee83e109d22fdc1fd8b79242e002c69792891832305c5a783ed009a30025bdcbfb0c651f864dc87e117352d7e0df89b895372dec947476997f603bc00b80b70da91a8635087690d8a2efa350c4fb16bd13c627886a0837f2a6c73f8d9b037e3a923b4c71925c513de27b876881430fbc0508ac2974f00dc183921c972b0af40684a9b953606f40dc8e24953737e40dd904294ab295451a4a598d2a453a398c731115245024dfd06b2126114c70d47e1837230523a7c74f1d4914f629e92070fc126de1f68f328fef11bc71c802319fd1dae019811f26da42fc04492b30969195635185c7252917fe899876a8b170a2c22c845b080e17fc2c5865500da4224841912107e9195682d85c120b117fe22c845b080e10c42c5c58b00da26da2c5c4f521110a2e145864f1b610a2e203828b1c2e1154711858b1c3e170689084ef07f6003400787f68b17162c7f38e2a8b1717046cc802b0516385c22a8e230bc6091c2038b8f09c614cc0378dc510ca1fc43f7858b0f92221c87c86551a1917061458e1708aa4a7471144098bc6214c42487f3112a2964128428b85162e52000c00104a10a2e203806d1c06091c20481cd19a201247f3843107ee0fd47158e1f001a003c2e485cb2242110c26b8e2308c2141c2e0828b1ec917063f587ef0f42221c20785c1117d102620484fb1c5621942c584e91c3d162e3f788870d2622fc27a8e228813091c90844078bfe091c21989bf0b16114c2198a9b080e17fc31d8409172b43846cc4409848e13d42d886b5039a140495d8431010217242e58cd11c5600340078e1f08c2136426b88650a66141c28887eb1c061dbc3d08827009210e420480a125d20b541688c47062900160158f65251600143f8449381a2124c06a4a598cba3432219d1df080f17fc2f182370b16114c227863b07de388c01c8b95247a438426e84e909f629647519095213e00ac4328b8f0d261fac21987e910921e7c26280410a0e101c0d6905a972b0d0c7e645ff8b16113c2ff864f1e3117fe2c5845323be436435a458ba01243843278e91174e383c22d9075172a41a46338f0505fa34ac83784ef039a358c2d886b50a02020495d85290b8e41f4230800b0a0e1444432904d0ede1fac02487a1096a103c1b085ff04ee3cea247c48f0b22162c29885430f2e45dc81d448f89ee123c3ae87570a8608525d3cba721c23a425dec58521ad2e9e5d3864f1e092e9e91e803924da41f495d84e920ea41bc3a58b8f0aba1e9a5cac483153648f422a84f520e92e3e2f0869309c64b049c04b8b8cb647c254dca9b08b24ee254dca9b1c2d03ae11780ea96d7278c75d490987e224223cec2130f390cf6112833c95ab1e6456a4b57870a005a592d013056100fe01f8cfc82030f7c0804b0384fa) (ReplayFast.packedGroup 6 0x9a423382cb0f1a19cc0648253231e1d4c1b04253810602149e440c984aa094c3ea9153114901ae5df838b00d648f4188406b846601ac0644903a4ce008c45b48e38772496245cc65b1e49190e4e78afb15b6430c45c40358d821c02017c643005e00d409248e197f60d8431a48b79c02012445b48cba03e37c4228900a90974f2c4258e5709be00520a6c86102990e069bf82ab24960e02461c05719b1191e27486468c5f24843178ae0916334847658f99004a1794467824f1f221fbc88c8887282d229e6908f9508423e2a448c6470a390c9e2178025114d07b653e832703da2a92442c7e12681142e2da850a90974f2c27084e51f9514f65558b6281cb039429e476b81ca1daa41dc0e5155d123e072848e906b03946b2481581ca272a3fdc0e513a5018607280608fc303944dd41e981ca07a23eac0e51069012e072804a86c303941b0435381ca0d4a1f4c0e507d1104e07284128547039415147d181ca4bc23e3c0e527311ee6072902a8d870394361479381ca27c23c7c0e5144d02fe07280be882b039420a45b381ca16ca3c5c0e519e51e0e0728c3c8efb03945f4413b81ca04ea0e4c0e5039114e6072853886c703941b1477381ca3022046c0e50119022e072808a8ee3039457e475581ca50420a5c0e502951cc60728c368e2f03949f4471381ca4f0a388c0e522ed1c2e0728ffa8e0b03949c9470381ca4e0a380c0e526991b3e07287128d8f03949c646c181ca44fa352c0e5255d1a7e07291968d3b039487d467781ca1c12324c0e51219191e0728c648b1303942c4464381ca22c2319c0e526c1189e0728caa8b4303948a6455581ca2f2a2a2c0e50b4114de07290b08973039464e448b81ca2b5a15ac0e505690526072814888c703943ea441f81ca439a20dc0e50e15101607287548803039489e43fb81ca1c0a10bc0e5042d08560728214838b03940e243e181ca20521efc9fd13f2122c50043dd89ae039452d86a48783187c4ba4327864e2a2a16ac0e513760b521dac661080246721d8c22323f10e9634f8f8c86cb2e5c1b2439d8842480a1bdc22523690d9654389b8864b0d24507432381ca43aa0d0c4b90c3e12840d042cb801a0b2a186c5df18ad09761e582bf04ba0c3a0ccc6751cd606649cd42e5903a206440688130ee20db212ec29504aa094c12e42e181ca353a160c6c70d8215120d2c0f326fe0692064c2c126fe1b547a2939b01920b1a0a3c0f326fe262c13481470582119c36a8322859b08c42c1917f220247340f342cb80322c8a163d3bf0f8d0aee3c3866f15d9013e970804f14d5035e15582af0e32035a153cb4f26bd0a8613e801704fa458448242839c9e39fc33e8e7d234e2c4c6c7845b1cf50a0653792ad23c22af2132ca69078627320d2c2bf065a0ca41358787034a49841da425d857e230a086c0750fa21f04086911684271a4c2718bc681cf088c07391168353039401c8a26834b4dfc15f91c7076a0c340d28253050200720bfc17f0c7a0ee47588265062505fe31e8eb107720974132817f006e0c3a0bfc0e50f0e09941da81a9034a07f41d8877f0f1a4dfc00e82811122084c0bf428184d64c0a12ec63d07723ac4132825d061d099615f82c7260d098e38b90a484271804150830f28360afc33b42119f8217e47d3405d85ae435c02e40d781ca20d4157405d81ca0b5c08b80f301de084419287fb074a017406b8213054e277c1bf421381e60b5c10883250ff603bc1d2805d01ae083c5f1829d042609941bf421381e60b5c10887fb01de2f8c16680f100720b2a06bc0e50425017616b821101e643941a1811900ba0a0c769405d85ae08443fd85c90b9e03cc07782cd0486045c07a8119041e082406b83fd00ba00e46ad926309fa13a417d8151073a351a06bc34304b203cc08b82d70422439408c80d71a5a349c2258d2484b3178c2ef8fd281af039416b82110ff6173c1a1811701e6046407782010412096414080d7008e3cbc5b5826305622c9485d82ba81af04641a1821104b20a047e1802501de03cc08b80f105ae02ec081807d01ae1eca140c2d70686045c08c810305f619ec7ce82631dea3ca2131c0e50ff6173c07980ef074a03d4100820916d62f8c15889cb164a098a12cc0e501de03cc08b80f105ae084405d87fb0b9e0e94166834301ea04641008fd305f63e841ce82590092011c7d58f2d08362dac5f190fd2322272c131c4050ebe1b3a05dc27d0176241212cc1031159035e3d082d704221fec2e780f321ca0d0c07a803901ae3ee4605805d1f59035e16b80f321ca0d0c07782fb08aa112c06b8fb503ba3e6a108c343022e03d407981190402040c16c8d17042209647ad842304c62dac92f85cf1ea601241408025051e01f433d87b30f42302c8978fb885030844131811904022dac2e782d9068603d40778ed90896110c7684263822e345c08c82d904b23d6c21182110686241413182810cf63b62140c0470bf6040c01285df00fa1ecc3dc87f5110a372431383670df24e9a12cc0e50422045c68b811905b20d0c07a80f301de080410481031096098c023883b1ea6107c12c8283004a0a0403e87b30f42118c7aa82e51f710a0e76c844b1da1098e1a18eae84b3039432484431a36084e87584ac8423469c072811724da272a105c07511f9028632180a08407179400240e58c9e))) (q (q (ReplayFast.packedGroup 6 0x16642fc9291081e2d74020803310a206ac66c81810e5510ee28f843a898716648d881cd086232442618b5c88772b5432783e5016a166c2cc843b21c62cbc32e8311152d10ee03680b50b3210ec254853f0c4a195c49e46258b3202e432b89ea8a7f15e485f8231269507c62cd85970b3216540f88b37165a12a449d865b0cae02e45548b390b0a27a20f8c06d03e2189422d853e8c4b147c218453f8b62322a0fcc64f105e20ac3f9884f26ca116c1da8c8b027a4a745d641f1a416193c2cb859516662c9c588845b0a422cf44ce862503f207c4417882b0fe6213c618936517a507e627a8c5083e307c40fc8599094243b490a92911f6d135632b8b3a89a7114c1f244a18b36166468e44398b362f5c2509104867f13745df8441000e0f942cd90e1067e10e45eb8baf027a128622987eb18c61e8403691b1039a314464d8e0116c110e625b8bbf21c21ad48d885c125764c3c2e5800f09ae144426984a10871134e22983b48943166c09e84530fd631a4625882916b50cfe1f28007088213745df90e10b3212842718c8b17a646c409e92bb261e324422987eb067e3184264c7a100da130e9488c4c894310c45d6444188b60f9221cc45317490f9600383e509ba10e464f84e521c22ee221ccbbf17c2166c35a91b125764c3c21885cb1952003c5b48c9309ae10bc28887eb105231621f2c5990b2a0f9462c806d18de114464f85b109ea2cc4218851119250f961f28ca9000e166c21c8c9f21c2193c5dc8be1004e06ec1f08c9309d207345b48e01168a10ba21cc5950b6213d49878b2108422da21f2cbeb0bd22ee435a8027193e06ec5f58bb9000e457464983e1a6c64d921e1cc4b0b8231421dacbcd17ae17045e9436985fa22721acc53f07c10cfe00f8b5c867b13a45c2430189d231da003ccb5000e193c5f24007860200942f1833f1726469c657828f000e1fac19e824c800f32248d38caf0b36165c2cc87a1104e21247008c5b00da31cc91e863b0872137422780071946130c2778c96867f0cfc65791b117d6137400a83590fd621249aa84e9192d0d661809319185d0cfe17e83011912166c44e87eb0f4238042298c5b00da31ca180cb6d06022e4c22d930f19450cf61a18c2e8603469c657867d185d0b2e8f5812e83df005c11781ee8587357c6bb845319990b06203908e8577193c18842af89aa0fda153c43119ad0a5e114924c85271dbc1534269941639a418b806a84c705d41da425583ee0ec206bc0d712322b24089897c81af2afc035c0eb01ae01ac00b825526fe098c33a82bd15e624b41308269130a0a5c590834905250a5e07980171d6e26141618261052e15441808737055e20443cb879515d90abe8988530852f0d24892426981e619d490f892d002e0af475b84830c3611f46508309060e01bc39b9131072234dc24d844084c701ac00b80f3247a467a075c0d701e601ac00b8eb704aa098c38e82bd09063ad41a482691336195c07542698692089457d864b15dd098e06b80f300d6005c75b8af7280a2ecc12ac06b1431035e03580d7143107be094805d0259035e0f780d7045a08944cc40d780d607bc12a8b2101ae37ba12ac06b01ae0fac410886f03de472c57b41ef83de01ac06b825512fa2b24112801707d60af440f8acf111a2cd212ac25504c6089410f82691292224c0cf8823067e266a131c0d707d6207c446826307d6207c4468623117109a64c88b351329098e58b86612852121c3434255895208cc4f141ef80d6035c4fd896d067a089440e88210f9e21bc54586230d4e472c54f8aa30a462a9424b8f4a81af0d0c1a489fa80d72afc06b806a83db1dc473840d7a51a035c0f6826d11ea2efc15841ed88ce2e8c15740d79e4208cc05ed23d1e8901ae0358abf26fe035c05e81ed247a07bc12a8af316363e3c56987d505ed09568ea812910a2094e7c78f950cf63e5a0f7c34315462a2c25091c483db02f4079923d153903ae4a49225132902f60f780d701d602f40e68360817b12a424181ed0b623e4c12983e510361ffc731865f0cc247844f082b30179094e4dc855d0ae22a8456a8aa683db0d0c1ac89b9043e2a2c54a826104d20f9c0f68a7d103a215c9178523153d07be06b80eb03de0d84428881683df252c24192011d9e47141a188dd11b626647cc83e3103a1a242988529101a38ec58781ef0cbe13247f941ef82e60d0c23382611f2e0da41b685e10ca249f434a86e321dd06be0cf8528833308bc923811f017d03ae07980eb1ce20d847c440eb810a0fda06bc3b901d6035c0d740eba64206641dc91c701d606be53683c515f50696046801c81d708bc07980eb22aa39c404686d48333273c1e18a6c81af0704233406b957e03cc9bf80d700d608bc6de80cb159a37040178085052e4e2c0e2923b0103060493b406b839a2afc06b826b04d209b403580f326fe0664689862b1c6a174c04092f5159642cc18a81a507ae487c15f933d0cea331c88c81ef0a51069607986e913c90206079862b1c6a1b9c2e9826b04da48cc0d286e9080a0aec49684d301021c7429441a5816a06bc0d28643130906660358abf177e20541608ca70561035e0358abf039a03cc194846715e6035c1298199070a098c41d4253860e467a064c329060a0662035d37f157e14c4064806a833303cc23381990651032611980f3028e) (ReplayFast.packedGroup 6 0x1554918404b9756456c1a1804b1a2e4d0c3b3419b8036067c3094197828a0d0c0cf801b005a0ee49eb8a1e831721147258ec91f0217942728f65173e1fbc0cb87a882cb0f3c50983b9069a231488f8d8b143900d60b28787028a00b41dc819f177615440ea81cb006a0a8463e82a1068650620b2c145005a0f3c2c2819f02ca1cdc39a818b054206741958a1f142628740cd8a04833b1e149c8879d065d062e0a2858525ae062c1c389c48317161401683cf028a4b5c00d819f03a2071c5fc86c7125a286c25882d882cb067c016814506861d9410a855103aa072c0b2860f0d8209e20b2c3b9054240e20a2c585028a006c8834145805a0ee42c2801b033e241c5399195104221bc0cf932d14e5031e0cf8a730aa21274397402d8b0a00b406380f1a1ae4b82063c76d0aa2161400d819f0177441c44c402d805a07042c2801b19be48c2016c76d0aa2161400d819f018e02d48ad8c5501e2429c74280a7118e062c01684ad01762702078c333120e29cc1158a56818f067c2c2876d0aa2006c19980c705ce2262063c7dd25c22262040c19f096901767698e5527ce3f1200dc0f1028a13fc07881450d8a1b24040805d0036046406080c7045e431c1b1816507160e440d781c5029606749bf87bd1d7209bc45241af81e20514364816507220e2c00d80cb0c32020402e811f1a321c2c8e8416580ba006c078814501021b3436480cb0c32047c241819f160605940d78d1903b30ee413a41af81e2051436486cd00ba006c08f80cb0c322c0c08c814b0de227d20b2c0cb0c32047c3bb41458102017400d81190182031c08f80cb045e1db45dd83cf038e052c0b2814523a645648d991e10b8e3fb46704165823e20ec86985cd2351051600d805d023202043b6814b038e0f3c5dd91810182031c08f80cb090608bc0cf81450ba2174c2e585d517f21f1c86991e116061ee44f98ae8828b02043b683cf003604b407884dd00ba04640658483045e067c3a381b106c605147cc8f791d9639342f2802b0b6903c6078805d00360304063811901021db40a58843030206ba0a2c3430eda0ee49ff40f18036031c1a7408180ba006c2c380c726fe030408c80810391006e117819f0036161c0e68d0e803707641e783b90b0a0174117819f056a39c4859841301e603c407781e10036059428290d705ba284401e90d70906460440a8aad14a20a8492f814480370ad411790b303c2006c2e242b5a6fe017408d8017010602140ec822f21ee0ad42e241d9845e4dfc0ec8587039a438497741d9a17a079439e8e7082570cc40c093ce80bb08bc02e812b01de186c09480851b0e107c0ec938b23724dfc0b241d98b0e0fda096c1d703b1017606390dd00b9045631587090809017608a811701e6032c0cf926d0c9e017440a8336822b4dfc06080c7045e067c30b812d010643849238401022a0f0c1a383b50196067c6ac82d914e50f0e060822f0c2e04b4065937f0daa02348aa878117f10d1e1178617025a020c06080c726fe100492390e1033e0d1c08ac1150b0e14a21a3c347076b08bc0cf833f076a03d430b812d11b20f840e381dd010603d406080c7045e1b542008149280605bc1e143e1810603d406080c7045e4dfc870924708020454a01857f078744a47ef85cf25250ed60cf8b1a867f04ac07a8b1a86030d0c4838301067b29bc77f8847072d0cd61a18a6f12c20d24423894e86030d0c180833d14c20cd219ec34314e50c061a1896284831a4c20484c483f341e48368b7d1d1d01860e3806083e3047c51240079fce166c2cb800703e207e48708b7104822efc8d881cd16ea2e345a1842f0fd61e844248e0116fe0fdc1fa800b0b8e10649c08511170909060f881f9067a07c40fc90e116e2001c5c885970c9e2e3c5ba41f9848207e48d3859923be48f432784e906020ed419f8c911926322c5e9844f085e318426487ea867f001c9b288530fe60f0c19f936919350f0e5f0842f19510cfe003869303f2165c2cc833f089e2f745e684bb00da2f221dac30103f248f427491df21c2469c00385970b322ee45da8bad175e1a4c22784bb174a01b45d0430183f248f427491df21c2001c2cb859506022d1c5dc8bad175e047c9b2874b089e21341e18ba4860307e491e864f0602047c1da923d09d2193c8ef80070b2e16545e98be117ae4d943a5844f109a2f341e1c86326da06c42b943b583f2047c91e84e923be001c1e18c93076a322a1e1c02b07c206c462743b583f248f427491a90b92001c227833f0ed6318219fc597171d0c06003859726ce2da45c78b4a8483137491e41f99906001c0f88b83007207e45c383f70b2e46a42f88bd1171e0c020fcc4fd0862182463b41f183e2320c0fc845b18f507e60f88c8303f231dc22985c118b907e622d8d2b18f507c600383e509a6193c0f881f9088213a421c41f98c9e12dc2cd8551253a170427783b5174a46c41fa81cd07ee04f463485cb16b6003c3f584d70f42380428883c283e3134c19f83e5000e07c4630936510a61fcc22d8c63253a193c5d2813d179907c6269833f07ca001c2cb806d0c9e07e40f884c3087612ac21e824108b6103c6458bd7171e30aa207c5990b2a15ec26a42418986193c120936510a61fcc22d84f509fa2f5c09e8bae8483148462684a117ea09049d28c90848312845fa82410b36)) (q (ReplayFast.packedGroup 6 0xee003887a806b001c43b402d805a00ec00d819f03e900b601d8021005a1b2402d80350036067c04b85850d620fac41087c100ba14ec30c81e7010e1b5c64c8b2b233224fc4cf825501cd0176010802d0d92067c01d801b012e0fac410805d006a1ac406380b50176022c58d84b31932020436b80871f39031e97089c50a5e4e8404340bb804200b4364819f0076006c04b83eb1042017401a85850d6202d40458c951932185436b8087214e1bc405384eb0a5e0e2c905941508220ea480890f281172cac49f810d133d021e3af87590429017601d8021005a1b2400d819f012e16141f5882110de243c1a28ab70d122a3a01dc58500364ab40cf8343121e008401686c912161ac45db834510d62284521402d805a161400d819f120e3984539402d80b600d42c2802126fe00b430c85ef162a1d7c3ac81e8805b00b4006834f004100b601a85850042006c02e82dd214e1d7c3ac802d042a3a2c01d405d80ba00d42c2802105a61cd433b885e80bb016c01a8585004245548b483cf06ee1b2c46080a70f2e217c168805d0de102061a1827080b700d401087570cee00d4010875d0b0e15142f686d280770ac415586cf239100d600d819f007612c402d80350b0a008430091b114de4dfc2eb8645140d016e01a80210bce1e1c3bf805b0d92168202dc021006a179c1fe403b80424dfc01a85e7269e134201ac02100364dfc01a86710cda175c2c2819f21ae3c8401d4035806a006c5de803b8552230c15840358f1a1614010803b00b64b7404086c9071600d429d829504be33540078698806b016c96e85850042006c9bf808124d62a1401d8a6f033e0b741a084af0069020693c802080b71404010403b8042436c3c38021003645e418581c703a200ec337870700b62aaa01dd17903a2071c010830b00360204155803b0c15020600d9179038e074402dc41f202100ee15591d10aaa0402016c3fb0ef900862c2801b005a0ce4010819f0c2612d47c740359f863efc22d8dd4805b00d45dd803b006a0084016918113a900ee0108585005a006c0cf803b079e016c99984b316363e3c1a1834b1101016e0108035005a4dfc3cb859280771db401ac03b00b611f42c280350b0e15fc00d819f16362efc96c8fb11f3a3b4c9da89c280b715fc63f892d05e100ee00d916a806b006c0cf803522be1c443ad87610afe067c255892d15e631c49e7851b011500d61e783d10b0e2b745df801b033e2c6c0ee83d107720bdc96c80808043016c01083cf07a200d456e801b033e2c6c96c803a80bb080496a832e807700841e783d1077200ec32790e1005a09f400d874703620bdc02e88c500be0206063890680b7006c01083d106720f3c01d864f033e00d402d82f727b1016e48786ff163500d600d80808043006c01d90e1033e193c18a92e122560084016803503ce154444c403b80b6028c01d83d1003648c202fced31efa395472d8f7f1961016e01d8021033e47d40a5403b80424dfc3b6803b014e016c0e4838b06e2434c1b99155019a354a02dc0db0eda00ec2a880b50c9e008400d819f24521194066805b12f63f84972853c80b7184c14b940a80771db42a881c10c9e0084016801b033e0c3c853838b1132490419c40358f960e2a010c721005a006c386858521ae016c01080350076017c5378710807700b400d870d0b0a435c02d8021017600d63cb937f01b20e02010c585004229bc05d8bba804300b41c28797006a172c1af805f0b92016c2c290d70e1a438413e801b05c21cdc388803b05364b6401080f7065900863cb874717f245b437990ab0032191c4258021215205343f78887010e377c2288fba81ef0824100820f035e078202fc58500361db496c80ba80b7161401690d70f2e00d41c2801b033e0ce40a282e1025a1cdc16785c700b6200c07b405ba1ae016c1558cd900aa014c309814b05ba4f6202dc3b904c209ec02f805b02960b7452b8a73063e241a0a2c02d03822eec0ea81cb261e4332096c01b0b0a0ce486b8797006a067c17082cf0c264f648d482dc81ef161486b819f214e2bd444c40d984da1f1a05dc01b033e154444c84b50c260bfa01dcbbb06560cbc07b86f2806b1ce4864402d8b0a00d401d812d017600b40e781db1776051416e8387072244c43cb888506e6067205dc035025a161401d801b033e0364970876d0aa202ea06cc035025a161400d81db220e012e7cb8f9308b6373201ac585028a00d4025816b234e2712025cfaf006b00b40a280350f2e16141e7804b01b2314c7ad40d9805a03640e381d10b0a0f3c01a801b033e2d345fc8d570b9e029c0e883b902ca00e40c54165854205920c5c3210d490596253827481b300b401a81450b0a0f3c3cb8f5700970d0c8d9825701b200342e482d307223d3a01ac58521ae062c02580172156065c01a8367028a0bbc0b28e2e8317065c0a2802d0772067c2a88343207105960a28343005a0f3c1dc819f0e8e06c450f8a13232a20644098165031629642729038832f012c0a2802d079e161415081970dde0b720cbc0350542065c1ba879081170c840458764832f161401683cf028a00d402582a1032e0d0c00d874703621c4410a82dd1612298c1778e2f0e6a0b4c272916f2156142a0cbc3790c4e085416e801909e5012e0cf801b028a00b40ee8585032e066c0258764835f) (ReplayFast.packedGroup 6 0x6b60d6844f08b6382c0368e12835b3874840845300da41b20cecfe70c9e0ffc167858b0bb613f485584f509ba049c1f881ad033a147c03d8cef056a114c120823718621fac3f887f30f920b4c2fd82f500da35ac8468e9921f2011c09c8bfe85eb08dc1f88e8f1ac241e445586930ca61f9a169cf3f00da3ce215ac3f1215638546678d971c4e36bc6dd806d085e04e411b8b8f008e47dc70641ad87fe162c227845b056a0b4c0d68dab00da36b20d6c1ad02c90b4e70d806d1c210ad66ca806d1b2506b6144828f268a332c2358cc8833b3f9c32783ff059e162c27e84f509ba049c0d68453033a090415a8d6b00da358215ac69309ba0bf462f86f908a613d427e84e906d21fac42492bf03f10906786806d1e0507e60fc84c500da04e474c41ada156333c6cb8e271b5e04e445586930cba10240bbc1772505049e0938613035a0b4c15a84f509fa13743278fe705ea141c22c84551b5e365c713813900560902185c22f21ed0bd60d68483060a04a2093c1ad056a120c28f835b05ea03d40938305a4fe171c94942f5856a147c03d82cf0c9e492c15582b509ea147c1ad81ad0906276c47b845508b237620d6c2d3056a0b3c27a84fd0906193c7f380392352171c8ff845505ea147c1ad807b252606b44ed82ab057a03f433588f70362052c76a8fd11cb21d443d342f5856a0b3c22a91a90b8e17342e4803909ea13f4274864f1fce0c1422582f4860b184c241864f002e31f41748d111a124f14031925f219e4b1477f914302f629d217ac613163647fc40a805925260b8431990f10a4219d40188fb485df1dfc87442e1a3fe120c02c92931b4e147c309863321e23db2169c2b509ea13a433f84551f8d09fe8d485c723fe17342e4803909ea13a47f38059002e4a4c6d3851f0a42492c08b8633023a09143b881ab21e209fc7b692a517762e244f78fc6859f17a430290dd0c5a002c2909286856b48f41fa83f7086246c42e3800b0832144433d84591c3d0a5e26e84e909fa09d4211909d2132428c0b28ea884f33f9c849908b04f2137427484fd210a059474e427987ea0fdc21885c700164a6c84242759aee33ac6c281651af909ce01c849284e346ec922418b831634b2137c5e10b7e1aec3a586932101097e77b8165207d0956141874d0e9d094e2f48f0f23fa18b20f8c74106450226044927b03e1022698786b10111092e7768ee508a63692044c253039a13a412a927f0bb213743278bfb03e208ac3c880890496095e80f81651dd9092e3c88257203a3ba46f68f93005604e443e84090fde221c125425782ca116c6d242559bd6406422d901684972e7c7ec8693120205de0bb84c4811300cc5fd864f0fca015c04481230f22005c0e684e924fe17342e485d90b8e137412981f1045634d4254824b0262006422188cb04aa2e7c6f381bb200d092e3f2805721ee02243c889c50daa024c125831101621224465867d080d092e11589b91c6608dc015824b0fd61fbc42488871fb20fc40b281390d26343480f8fff0f3e13143a38403105909567748da508a23b92129d1a704a507c612b8d45204e09549e38bfb03e24f6a12bc2570c9e3bba12bc25504ae409481091a71be6116c813425784aa408412f900304ae227437087eb02061e84412425f80da4034227902684af0d0c7cc425584aa4c3c6a24255a04e2c4c812864f1dde477c27a92bb0d6a37cc218800f0b960da480d84d70fd6141c28887a12522400a115c255162608aa12ac2551b1a39cc22d8e7684ab469c115ce75045639da129c11f278e2892115c67d1c9905fe219923e82b305fc0ac894683f7140c13941f585ba052c85341e98c6a3f4a0acc159130505fe0ac89cc82cf177414780048003179434993770a6a225444d88490fe60004263402f812208bc017410b974607a40f085e917f61ad45dd91a717d642cc9c581fb021607a42418bed0676271c9f18ac0821707ec53785e917f64c441b086b5177618048d390b314ba3bf40fa820117d64e2c0f4867502ce042c194817f060a27bc107d0431bea114c81741fb8bd22fec98883610d6a18048d390b314ba3bf40f481fb0955059e5dd90b327160d849cd831102cd07ee2f48f0f17f64c441b086b51776469c5f590b32716297437c81e905ea193c8d889ef0d1a298c26e93fc83eb469c5fd8d0f03d3133c78741e188da12aa0eec65b12c5076e2b28a4c80b7208c02d41d58ac24eca09dc66b00aa04ea0e7d37f240a061411a878e839718441ed804e8393085439d8772835f0d0c18a81e716bd067683c8ab52119066e81b903d206a3bc40b2c02b02c9062e72e8fc90046062a0cbcdb31b3638b485581651c41062e2a8884b1cba3f540b28ed882d73c1c74981659eca1fc43e487eb1092233c9c0855f21f1051695f84c48277014c0a54133a4160e2a096c3430d7104062d28100821b287c080c49b17022ba207bc97b057e4b62073c5bb046900b60dd8e548043003465b401b805a1614010801b26fe067c6bc80e7220e03dc08084830966288c9a78782820335e4883825281ef0084016813b01cf00b42c2801b220e00840168d79002e2ef42c2801b0de20e3206dc6eb080903667e48fc7089e3eca003c0070c6d03360038132818f001c3f140bb800e21e204bc0070f61022e00381fa810f001c3d7405d800e1f7a02dc0071175)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c0cb41319fce193c000804d0862137427e82cf0a0e009c09390ab02620514228815da0f641fc147816a828b3f9c000804d0862137427e8507004e193c1678127026201b422b908f051e09e2098cceb1b0a04e434987c52379049e6d9845100533c1c03684571e21009e218851f0a0e0b3c27e84dd009a00043278fe724fe00cc02c80172496173413e830b024e00a46d98e3f004e115c2288f1100da05aa093ce2d08ae1144849806d20fd00a613e81650d263aa46cd8029024e1fac42484c5098204c42998535003a05ac05882eb062229e2093c87d1cb9013607380010c9e3f9c7128f1b2142425c218869309ba13f41678ea5213a04e40268507098a214c3f9842f1eca2acc6be404d82720fc43278f1b005208dc03d83051e8e33bc6be80471eca1fac424804d0f3e4e047b980990a6601bc83b40e78a2213a43a1400380023f9c850864f1e3607341a88655060a137475290970a0e2d02000cfe707fe049c000927f039a4c3c02c8bfb060a492c2e385c90b9a105c28b851f0a420364001867d0b15000e00081cd2496000c0368fe7024e4c3c182927f0b9217342e38059082e145c28f852101b25034354400380020d4498781cd2496016493f85cd1fce049c32a83050b92171c20b85170a3e148406c80030a0e005c13e84dd0c9e3dac0738f0d211a38542298693081207e2073c45b1b5a386c0b28d9481b303d400b8059006630cc319877121e206ac23e8f6d177600c4a1040038002073432a930f024e06b4619827e8003049c7f38001247a0fd41fb84312362171c00584190a22000c06c8e1f0cfa375a06cc64f247a10c422980d900da420c33e8fbc81b30c549708fb30586042402dceff102a241a001c127000248f4218901507ea171c1fb800b0832144428a91ff001a016c709845320ca11dc23a81ad0b66000a02dc127000248f4218901507ea171c1fb800b0832144428a91ff08e611c40d680438b62000e388878a8003049c3278fe709ea00040018f131e3a01b42278f088007193c27a800100060b3c78c867d1da9000e27484f5033a000400191a90b8e47fc2e485d9059e13f4093864f1fce1d2c02d806d08ee44a489787f71c72010c0a58b0726da3b4c17482bd102a310c0b791c514a5016e00082cf0c9e113c782867d1da1010e3fb8e39160e3bc2001c1270c9e3c54785806d089e3c02000c19d2352171c8ff82cf09ea13f427484dd024e3f9c02d806d0002000c84a867d1f8d000e22784330cfa3eca000c001033a00e416791a90b8e3f9c09384dd09d213f427a91ff00b60904239809b11a20c2403081fd0352193c40a8c8d05420b5c03685d90086036400a92cd0fd61ff43fa844f20fa3eec7b480031e7903660218001033a00e416791a90b8e3f9c09384dd09d213f427a91ff00b60904239809b11a20c2403081fd0352193c40a8c8d054201b43a58097089e338c01288ce80873f9c09384dd09d213f427a82cf033a46a42e391ff00b600041208473013601842e585d90086025c751867d1cb1026e8ff80610069025e01581390d2600e40fe88d103520b5c254886525061fac37c88490289010e03680151afe41e484f863b027208dc21787eb032a1a6c422839f006b1c0c07381c480033f9c09384dd09d213f427a82cf033a46a42e391ff00b601b411b85d90c9e0ffc01a80d90002010c0ae80151afe41e484f8845027210bc31d869b032a1faa01ac4f51fce049c26e84e909fa0b3c0ce91a90b8e47fc02d806d0bb2025c01a9016812f01b48d485d90c9e0ffc021815d2041010e03691a90bb2025c349874b0d7a226c22784330fe610bc6718d4900562c1a000cfe7024e137427484fd09ea0b3c0ce91a90b8e47fc02d824108e201b42ec80390c9e0364021809701360a0c17d93770002226c67187f32221026e0158b0702ca09f48a18cf8812f01b48d485d9002a04e4227907d1ace40cc1478cf680870fc41a6823709ba0ffc0ae80151afe41e484f9045027200ac31d828f05f64a2c5cf82510312061c0d881b50fd61fd40ca86970086021c04b8867101a16a41b58dc91e92018c03d914306de47ec28f83611502312453a40438086026c7f7419590920fc43f484c50bf6141c03d8f4882bb0fc411b869302ba0a0c6a6902f27a2410409c842f0c7622ac3f587ef0fd21d2442488870bea17dc26280bb10ae4a2c933890082bb0bec45e889b0fe644444328ce681b3137401a90950cfa036201ac035089e41ca01ac035089e357a01ac035089e41ba01ac28f004a1d2c12787ef110e1af42df86d90d220a3c22786790cfa187c7468035040620640c483ea80b7193c0ca8e97210e35a484090830e9610bc14787f10fde1f2444388bf04de26cc36c86911fca0b4c0cd81bd02ba19e433e805b10fd0b4e84091a90b960e7c16d844f20c9065623791a90b92176405a83ff032a0b4c00a90911ae204e4147824f173e1fac0de8849207a0bd476e8bb1216a41ac299912885eb46a42e5839f05b6113c83542dba35217242e382da85a70ffc32780b5235217640ca846f0e960b4c672888f1d350b6e23b912902960b6a169d00f02c9065623790891ad6423474c828f049e22ac3498139173e1fac3f7874d2516086c424888727021314480819524ce1f640e1403b90b600ea15ac239158509061ad84aa833b13d42748127033a) (ReplayFast.packedGroup 6 0x45848d390e1235248f438185c709ba13a441882a1081a062c050403580724eb400c8361006a09241c8404d8182434c0a5403580724eb400c836122c2040c8d38001006a46a48ef85c92252476c5dd8b05009a3b547d48fcd1fb634a2026c1030686018433e8f1b20ba1b846be40419a1234040bf403580724eb400c836122c2469c0008035003621d44e8804c806b000400c8fdf00724eb41b0804116de00d40658eff081a3f0a01ac001003200e49d683612352469c2e3803522c21634026404180724eb400c836122c2469c58d900e806b018c4f782a1045e2daa00cc64f247a13f427484dd0072006406982d701a2006c04b91a700820aac8ef803526fe00048d485c70bb217242e5805b038e074418483cb0d8222d400e817b0a5e14dc37c892d096a184ca078b05050d016e00d827d036212d4309805b160a016200cc097234e010415591df006a00040098019014e028c03281ff0136031406a801b019a029429581f50df20752066c01314de337c0d940c58072073a052d1df01520294274854909fa13748d38041006a09f401c93ad01aa06c400d8b05014339647e88fcd1daa3f1c2ee90008137469c0208097014a028c03281ff01520aac8ef8035070a463c1b782350a56006c062814b09d20ecc2a483bb06722c147cf4097800248f42748521026500d601c8249257600d2032c55523a24c1201ac64f008200e49d691a7016a0004032809726da3124068866b014a028c372923d09ba13a428f809b006a47440c2409b877209f41428ab912f618bc66b8ac5099a336c0b293ba812f019491e91a70082193c15581d1038e1b040eb937f007213a48d485c7012e47448c7836f0296054407c8648812f07440e382ab155614da032c64f04e608c49bf80390002438492b81e300ca493a020d23d1e4e469c0209161096a184c80781d880c7154c0ed8a4e808346a42e485d9247a13a426e91df21c2458401c93ad234e000413981b10eda12d4309805b0fee403c0204061880e4272020c041033601642a9848d149d016e66e8e470f0e1cca02ccf0d1d324004840404d82063f7c10640419d3a005471c828305be3a5a015cbdf14a615ac52040299cee095c8134003800615742b4400386ba2ca2000c05b009a46a42e391ff0b9a172491e91df00723f9c0008059060a492c08e8da7022e1dc429084b90e0a03640d582d705c2000c5dd89ee800300a409380010c9e00ac020923f051a33c2020cfe70c9e0004093804d00b600a401591df04f2184c40a8c7c80571fe476c402980b6010402691a90b8e47fc2e685d9247a13748ef8039024e438407380010c9e3f9c0368c33048211cc030802b013607f446881a905ae0c2440a8c8d00c61a4c0148f1f1c7e34147838ec71d7a04e4011823b014100a67f3864f0002049c02690e101ce30cc01c91a90b8e47fc8ef923d09ba17642e6804100b601b4030802b048211cc04d88d105ae0c240fe81a9102a32340318d1504ea025c0128ea91cba39240148e4280c734546c28f2321463f547bb8f4d004a00a2015c02b2142005482481bd01f500ae066802b01fa018c71f81bd1e3503f667581bd1af9018e066802b0d261db40128063029a233c3f582550792212409c817680c734541478063213a4f4c4f740618362018407d802b019b3bdc8238d51051e0332015c02b1d5238fc6758255004a223a015c02b1e36483c682402b827200ac5cf8b07213a0a3c6be40fb9b0a3c8c8518015051e400202dc04d2352171c8ff85c9247a193c28f835b083203f402d84a90b7619ac62a910900c20c3c07d8b66819b410c12f828280b70d6c02691a90b8e48f428f841901fa004c18291ff0b92477c01c90e1172a052c11887d70b7a44a41774041809a46a42ec85c7247a13748ef8039024e438407380010c9e3f9c84d8f171d424264015805b0a3e01ec18284191e8634546bb804100263d943f587f51b9203fc8428297040622b48ba91130312041c0d880cd173d03fe02680e7000248f402d851f00f63d0c0939099060a35dc3278f171fce426c8708ea11a2a3d943f587f51b920d9c1ad91a90b8e106407e852523fe172c8ef806d08e216e425485bb0a7219ac03088031c8e44243a2405b81ce3f9c000804d2136193c78b81272132477c84b923d09ba016c07f806d186635dc7e48815085e0a3c77f87ef0196221c9de90050b7e0fcc37c8a5481ff0004073804d00b63f9c3278f17024e426491e908504fe35dc1478c7d06c24062026c0e70002009c95d84f5001600341fa8431202a171c20c8515009a38842d89085089a41c423a85b280b7184c25a9084809b3f9c327800101ce049c01384f5261e4aec005800d002210c480a83f50b92171c20c90991f92013402d80ff0cea1a0484284b503da123a02dc2d10532437c2c8404d9c4235dc7e4810906860c4402d4029808e0c64186402781ce000402680270051049e16791b08053388422b908500da11448384027809a039c000864f1fce10c426e84fd059e009c03d83051a2a42ac0cb81271c7e34147918ebd0d2608e4023802902720fc404c87791761049e21884fd0c9e13740008fe7009a009c18280e7059e01ec68a8197215609d421882cf09fa1374000864f1fce115c228827900da0572013c431059e13f426e804d01ce00043278fe7004e049c0988e2919a6)) (q (ReplayFast.packedGroup 6 0x6c3cc8fe716ee16040e640979fce2b52047c60711e900b60168dd480b7461c0a34055844e16bc435885724ce1f3c36e920308421ada008c5e907ea015429280550bd20fe400691a70c2a12d4255810b01ea00445ec8631190a34cc222805b1b863f9c88d83f5096a23b404d8483011e1ed41cc81011d7d023e241808f012d026e3cb8cac812f1ed47ee408fa5a23f5a02dc5e900b60044642864f24fe167a008c0550c5212d408584ab0bd20fe4008800d0016023c20c8d330e361c240e4408fa6b20152032d0c503cd015602a805b8bd20fe4006864f234e1c84316933b0c024b447f388e1096a016c0328311184616e42d04065a34e17a41fc87210c5a18042e7933b25a23f9c470800d05a2193c032405b8e4217a48d3805b0c5a180499d92d11fce238425a864f062a11ec758833922a23e8a046c3151dfe013a02fd3432691016e2f483f90022002c02d8605262a4a1c06d862c80b73f9c2f483f9001a0fd432791a700be016c316933b0b9e023c2e8808c811f4b4414c408d80be17a41fa83f9001a016c316860311c24cec25a8799042a1ce41d185cf0c9e469c9a083a500cb0b74070405b8f2e106c02d8cad0e6a111202fc5e907ea042c8c984b480b714946cf40558c9e17a493f932680a72fb44c386691311014600b8dd117f6376c7988da31bba09f414d8db724f6377c9878dd900a2372c34a805306a23622029cb651ec901466ee874b1b460d340a18d891eca1fbc443805109ca187c2df40519eca1fac3fa82670fde221c3d0859d0cf21be437d91150a0e05e467a852d101a13d405d8dd90d2222fa01cc4590515004e6f68deb1be605946d24003800600e4309400380722c6c00093730f1a0064029801909d213d40008039163646fc9b9878d0efe1e1c02a86710cda46ec327800309fa13ec7f9805b00a219042a58c7d088a004c13b8d1508aa33ba02dc64f003200cc93f80170eca17346c380830616072c578405597f64374028800d0a961dca029c5631ee100e600184f50002147c292803900a6432c1d7877f26e627640818497090e2c7c58c898f163a15c46c883c702ea1b7410d881d247249640c78dc710ae240a029c0390a4a147c00188df1116118424b849f11e624d4473893302ea0fac733881d02ae1f3c42b88a12406499c7618621116d00e627e8019000211a43568a07000713d427e80190002000c01c84690d5a361c142888a8073000c1a1860d26f5000e00190dd001a00648ea864f0c2a13d427e84e90002184c28f852506fe00e42228253273e24e44748937035e1b744714039a4ca014a001c4f509d20064000800324ca00e4327805380a601548dd897f04e20c4419c4055892e438c188828080a715246b68546807313a427a926506860064000864f26f62c6c13883108007000c1a180190002193c9bd8b1b0c26508c8df400389ea13ec0008003075e46941008bbb08fe222a001c4970032000455e800318e20bc49cf8039089a1a0483a40398032389201acfbd1f8a3b4c0b28e548033006498791a90b9a073427480390002172401a805300aa005c04193d3023e46fc8d3805b0582017c30f80df0a4a274476d405f95ce2b844e6842d0aba419a02dc001007200640e684e92352173401a8055023e4c3c2e48053237e016624b848715c1015601a8c4f0031014e9849129002e047c04b8083035500d60d88019235217342e481cd09d213749e3930f06a200e49d691a7000200d400b811f023a045c060827d248e1b5404b808d2252015402f80530141015600c93c706a200d48d485cd002e000408f930f039a13a492380971fbe09f4065801b0362176426e8343076e016453b855b14e1014e22a84491f7100d600c91a90b9217640e684e909ba4f1c98783510072000485c9397006a3364972805300aa04ec187805b04621f5c20f910922524f84149885514f500d604780198032469c32782b1245600d40008a1516c6229a01ac01900724eb48d38001006a193c87091df247a3e2491584dd09d200a403280cb013640147c9867d2039026e00091a7003200d47c4864f245600e49d690e123be48f426e84e9005201940658c7d24ca026ca0e863d2389026e8c0816f0e46081c7b8406598fa3bfc45393b0806b00d400c91a70c9e48ac01c93ad102a092415e90e1235248f48ef85c909ba13a489780290cae295421940298052406201ac039275a1e6401a91a9247a477c71e83a310021d9201ac039275a2b543cc801b0032469c327922b102a08cc12482bd235248f48ef85c709ba147c1d1876517561ce420a801b1b6a00d477f83df145500d68c0874701860df46aa88b08033006401a824900724eb43fd4035a3be00d2020ceff122100d601a801900724eb40208737265e1fea020c03500724eb400c836122c2469c0008065013646a491e81190956171c274926501462c04110804103c21f447a040a389560d84381883105422bcc086409b80ca00d401c93ad00320d848b091a7016a000446682e9012e13a404d89e71a12340491388fa8137040c8c1809b16de2f9a04dd183144212e4215821927ee16ac434883d0936117a04bc54b0a921e1c054937322c9019601a8039275a00641b09161234e032c06081a31dfe019446681ef106a1214a07900f1f7e13a40154065803200e49d680cb06c23bfc01a81a30362) (ReplayFast.packedGroup 6 0xbc18b806b011e3bfc537846704d603cc9bf809b03da14a204dc34326f6040c18089b8811f08cc0e680bc80bb3bfc537884706862992027c61f00c1012628f8a4a807727fc4fb894f1402089c0d040358906000a016c019005a4c3c32790e1062a013c33e81ae805b4c3c5fd90470032410422d8df6804b026c72a802d013217040128fc521b6281a012c08f1da600d46938023009209f401684b71eca1fac3d0805d1f820aac7708fa7004a108401d8326813300b49c28049006a02647e280a105621c542f39326814302647e28719005a027e2f684f08133012413e809b1caa3b4c7b287eb0f423efc27280351a4e008c01684b700023e9c02e8fc1004a0294210803b90724a4470086910d1e4954330803a80bb45740164049805a4574000809b00ba023c72a8fc11da6177c11b8035201e349c7d3842100920fb4011802d096e10bc1d683270fd61fc43f6822302aa061c3d087b70f4a1e7c17980dd013e02640634025806a349c7e08ed3085e1fb43d287f10f6e1fac3d085df004a08dc807802d096e3e9c10883ad07da10849638e010fd20bcc37d86650c7618fc003405d80ba395404dc03d071200b202ed161006a349c0508f8f00ba1c8401684e917ee475c094825b041601ca02ec0351a4e02840c48187005a12dc7e091611da6026c051870f1f4e0844210842f075a2d643f587a12522380492a80e310b221743df805d026a0442051c0a31efa00b42888fc11f1e3b4c04d85df110e13a429686f90e3249f47e240a3814e00b2050c02d006a349c01180a10e1e023c0af81371efa028c274802c814f1444274917c814b10840b340a39432446412d836f1a750286047809b8fde00d46938ed301363f142178fc10e2a18d204dced30fde00d47b28069a01e096c0348d3a811f4e14016c02d011e13ec7e2408f805a00d404d864f1da63e3c27e8e55011e3d9204dc64f1da6179401a8d27004a1fbc44387f10f921fac4248fbd0d2600b426e84fd09ea39546028fbe805b3ef401a8d27005a3f143498bbf1da600942f290e11caa04e4271809b0fd61fc43f788490f92221c85a81611a1a14cc0d8855f0e8e163c7df409ba1c239545df8ed3005a3f1401a8f651f1e023e13e900f04b601a639091d6805b3e3c0478fbd006a349c5338e55004604e42708fbf0bda46c43b183fd09ee3f046ea913b005a0be47be8ed3201e227411e815b0bbe1fac3f88e370f760e4c1ca80691f62438c5a780012375023e01a809b2276096c047900e8137026c2828e5481373e3c7de809b23623f0204dcbbf1da617b42ef900107fa00b201ac03326ae00cc9738f8f15660d4472a8017053e3b4c93d8fc51eca1fbc44387eb10920a947e085df1f7a00d410984f51f7d00b66ea8153005a06e47df87631f390206402831c80cb0244115815915c500be00b8085005e013624180a0805f00bc1a1804d1f1e047c9ca402f802e2fec02680b7005e019c9bd808112c60d1443587cf06f6299419e91eb0772019400d915101363f0a032c02f009a0194040937b12c6019c1a2886b0f9e0dec532833d23d61bb45fd8eb10f2e4eda040c02f14e501960178a73005e4dec03282270b5e21ac4198a6901be019c30f842880cb25d44b48065045a187c95b896480cb0cd47b3404d805e01344288356809b01941c590b7002e021402680810146028600183f68103019442890b7005e047c08d8123010101360328851216e00bc117804d023e046c040c0a105b901361a18017010a029458d82f7010208fc08b804d1f3902961178017048a14ba050c3530a5d019603280a106860bfc05280a1068601945ab90b7005e019c58d80cf014e05cc0c8801707724c7413283e105d9029e24d8b0c814b02841a18065216e00bc05280a7003608bc0978fc300320cfa053c017010a125c05140a58142019485b802f014a0d0c00d849501020b2c7e140a5802e021424a80a385ee487416c406580ca214401784ab15e6047c24190b701420d0c17682cb07a50286428802f06ad026e923811b023e38c40cc4065802e021400d87970e324aec5bb402f839a00bc00b808500ca1e642c093ad16ed0196017823300ca046c34f811f013642dc1ed92e1137202848a881be814300bc032811f013642dc1ed92e1137208cc08d869f1d620a0c2548017010a029c0544065805e2fec1d78eb107b60e6a017c0190036028454e80a3005e16c403240a38036160c87080648143006c11980170106021410480ef023607342c184f901461a7412180a48137006400b8bfb016e026c923808507ee4384234409b8142005c042921d01360f6c7588017010a08cc05080bf050602cc05d40bf915e085c0b4813f041203cc15140bb81e226e2059c0a112fe438c04d83db1d6202a60a9897f22a206fc8188fa306862bac2ba89c2814f15d405f40a18136029c1ed8bfb016602a408d80a08167029c00c809b07b60b9c4dc8eb104662fec1cd811b0d3e17ca054c0191875029e00c801717f602dc0418085014e046c054802f0b620c2a054c09b0466006400b8bfb016e491c053811b01520f544bf8083010a160c23480a3016602ec1d080c10c122a62060c017010a02fe9c4843e81770f546df8d74815302fc2c181e4814f00641198a9d0ed2028c0e640a5846616f49c5877b116635d2051c58316150286758839a8137))) (q (q (ReplayFast.packedGroup 6 0x1f5418a8ac707ad00c600b8083095600046cf876f015a090c04280770f0e153c013811f0a6200c406989ef0d51034e12180170106021408f812309fa43da056c5fd002d0226255866d24f6005c0918bfb0a5e3fcc01784bf07961e4a03bc24324f6005c04180850236048c5fd81490daa02b43f080d30a261c4c29784bf1fe612446cf854d01c1009e03b8089169e048c00b811f056649ec0428067261e0fe40138bbb0eda17246cf83b905aa1e640b887650e4a038c91c897881c7019c19d923903d62602044c11b0246006c34f927b261e2eec9688851011101de0178243002e020c042811b0246272403b82c503490386995851909b5034e27380d281b749ec08d8bfb0f0a1e1c19788510db5036630889c921a61c5a016c3d70059035e01b8396819f0ac401540cb9bfe4154229904a818b501c06740c1843a16b200fc01f1a7900b631e802c816b033470940b39fd63422055c52f00024a5a01fccef0512114401f40a98902039428e4099812247941154077879a45ca039c073013201e403b88ea813323f403a8956808b02ac0588480806737840228fe8802b2fec00c80991c5a00cc00b827d257642848708015039a06ec26e84e92002426a04cc5e325bd0186327801900020b5c04c91b107ea0fdc0e685c9001a45240948791088616c403040998a4a18d43278791002e00ac00c92f50a4a18d427a800100c50186015810300c23ffc12586e11a7d018e8f68abd1f25015685780d68057012400d802b12a623e40898a14805701242a8805500c6068c0158a530936026405993a880570154031802b009215442b280c101523bfc00b80b48183068c04c40a998fa507446481a3045e03144ff80cb11da2c2c05480c11b7a2832062cc7d1466256ca0e81a3018a037c1129123209e39943ba881d103e28ec3e78857111a20d434581710a4229241ce850e818b28cca0e86f90c3e07a205acdbd1d7d015602a80b5018a29542b581de818b01542a88049045e03145228559149e068c65240c5809208bc2a8879b0b7a12a4241852300aa15ac062895704d228b451e8a370cae036a05ac055016a15ac062895704d2198c32b8684816b01542a88049148a156452781a3045e329202ac0490a4a037c02a895f146a295424b8f4b01673bfc05a832480ab012429280df0aa206c42ad80550166036428f81a30132030c40e87cf10ae228430f8a2f02ea1b7453f92550dfa323c01190f90a4e4e0206cc61f1461015650e852501be147c0d1809912a6030c02a881d103e28bc450888d092e195c911409987724dac5e040558dba0894102861d02a60ee43eb4049809215c44d1404980aa05b404c89b512be086c024852501be1b7452a861d037a2a0a04cc0551ade26ac2b88a4480ab015450f80990aba15b42a880d914321e6486584a9142a149406f851f0c3e025c4ac8a39084e291a06dc0ed04c5036604c85510ada157404b8a3f146223fc4ac80750a3e291c53f83b9077a47bc514409980aa26c404c89ab0ab2025c4d7409980aa26c44a080d901be269c04c83af0a3e277425489ad084e26a204cc0df134e026447740d980aa14944d840558aa2159c9e693c10e6e25041138adf01be126c2d7886b106622844d385a300aa45044d689a5084a132c8cd40d5895620d42c840d38e2e144c93b40d199e20a441468d04819f381403740cd89be0592063c239136d031607580d6818708941f340c18676058a057c731015d02fe1b0838e817b0a2c71440bb86064bea05bc565235d02d600b8dbc8167257430f895480bf017c9a38a14815347642314099894a1aaa001c01123622c4c0018098814f384c785905105fa4212052c5e50bc6424a051c4b5004902861f4914681373f9c1b0406b942e336202eceb107b600b201bc0371dfe29bc233826d23c24dfc017805d053a0a541b08aab0eaa2d2202ec0371dfe29bc233826d26fe017408a8eff14de211c233802f00ba45142f4932680bb00bc0544037806e3bfc5378847071600bc01b806b14de3bfc02e846704d60984079937f013602841198f891e8902861a1852f03da26e444b896b1575026e5378eff108e119c1308037074e00bc035803700ba3bfc537846704c2211c1a182bd15222a4c0d390e1151248541dc81d3101e1f5c41b8a8c80d700dc5378467068601ac5fd885112d20f045c5902280d700dc1a1897700d602d402e89750dbe29bc8f082b31dfe119c135826101e64dfc04d877112de4974405889f0f5625a204dc9771372250c10f92d3103a208440c880d0fb6204c92e836d23ba25bc0f98967038637f42b7855f12e625b44c9897080d703cc1a181251ce204a411989b909064f8c4b9403780d614940358eff14de119c13691e126fe026c01b86c306c100de04d806b1dfe29bc233826b23c24dfc0518f4519be02941588037014203cc9bf801d0292493c0e291ad025615f439f40a181464dfc537809b1dfe3d148f080a50141028e051801126fe3bfc537846704da01ac8f080a7045e0b241b283d90162028c09081fd01360d0c15885f1259e13d42ab820e814f026c53791e126fe029c054d3eb1dfd029e77f8a6f03e2430419140a3813608bc77f8a6f23c24dfc09480a3014b1c6c0f887091839028e77f80a1974e0ac204dc09b14de119c4288bfb1b41026e537846710a2023e870808880d7) (ReplayFast.packedGroup 6 0x33e1a5804080870d2c11280cf090601d405383b907c620843e080430761033e1a584990049029e7f3876d261e3f9c3b6801b0f2e029c27a93f2814f3f9c1d185231fce15dc37c8bbf07ea17a41fb923d000210c415792bd0eda070400685b10a82029c23c805880df0d2c03740c9a19e07ea05bc49b016d01ae21088b6802b0054035405f802a017a04cc0150131031600a80f6817f4dfc1664073802a01ca05ac01511bd02ce9bf85fe8163005466c40ad802a492a055c0151ca102a600a92e4814700548f240a1802a2d8a04fc01512f5026e00a90b8811b00544924089802a247a042c015125d020e00a892080f3005448e4077802a249a037c015125501a600a88e480cf005447c4063802a244a030c015120d017600a891480b700544914053802a23c2027c015095d013600a8928807319ec01c4049802a313a009c01316a5010e0fb81908083005430980a2807f39741aa8f8480533f9c014864f1b5900a670d80270bca00a4709804117d636547b2803f0fd61fbc4248887042500a670d915d0051010670d80299c2e00a401390e11b2a3d943f58849007e17943f788870426384c02080490a22010a024cf650fde221c2f2917d1bc24ae493e40438c2a43846ca803f0085010630a802721c236547b287eb109200fc2f287ef110e084c709823709ca38542e08e091c320fbc31d80410087073425140419dc214446dc917d0bf649246f0403f804e13d427480b51c2900de38c809e805300a4012402f8172273200ac0130032186c017801502520214026402f8032004c017812880530d244f6801300522af401b80f3003204a418a8a9d15622bcc020402993da004c55e8037007e00a442881290e3a0c24021403f81e6004c579832900820c2454e402993da4dfc55e8037005203cc1dc803f142a2b6410f805b03262b441f3804904c20322024c81d101a260c0b98c3524ba0b9406f8ae50566148c021c92d00832c6c00a4029802a03cc9108029057e434458d801304662a7490c93df246500fe0099209139900c65df81cd0561005600c8031039a13a4009927f0bda17640e684dd17f6193c01390e1261e000401d803f002a3a7484280cd211500fe009802721c2193c7b582d7007609343f58237007e4204844908d20a60fc446786930bf22dca01fc01319760314188403b9b5a3c4422d8f0c806300640098128805319d4910401da0523aa2009c013005200747f380310a6202ac05f40318076004c386871f003a3f9c1b090e10002006401484ab01ea193c2418387007e4aec35a84f50062002c00685c90a5207f40ff822f015203549f9867525620a641c186bf008100fe00e83610052120c0ec808c80634aec35a84f5001e172c2948031241500ee009801d1fce0d841c38019005212ac07a864f002239c4565802d00760c54188803f01662c0499889d0807f1c3438f92bb09ea16443ad8043001a0f34050403b805200742418eff27b207743b38079025900c61ac84d8805b034491f40138c9e00443c8802900223f9c0098ff3003a193c01682b1006213d42478dbd021900c600e864f00220ac401580290956000400c90e12156118408180488027193c00c801d21c242ac01484ab1fce00040088461020614c426e84e909ea00c400980488063193c3c8402d8c9e004400e82b1005200b429480110c9e006400e90e1215612ac230879109ea0004081802b009100b67f38001005212ac3278011003a120c016876f08560ac401885310a861c8c3c8802b081a1174420883f104621b42d3895b14a627fc112904e80630074008864f005a0ac401b80190052120c290841d11a6350401d8f6700f232fa016c64f00220074016803109ea00fc15881b6809340747ff91ed116e34fa01fc001003200a425580f50c9e004400e82ad253e39c40248062806300b4283864f0032007487090ab00020044014848302060fdc1fa800b001a171c2e482d104f6241415682e3008100b600080290c9e004400e92eb03064f7429083f707ea002c2e382b104ed00a600e84a9007e00b4008804f0a46193c01485b10a3e0fdc1fa800d0b92110c1588030809f12a418d85b1005a007401f80110c9e00a406791ec8053004401f8790802708ac009845b005100b6008864f007e013c03087910059013e327801d00220ac401fc01d01360e443cd804f003212a400e85b10a46149438c87210c9e0fd421883f70b8e1724005800d001e44d422183dd007e00ac76f404f803208cc00e8f44806300ac02780de805b3bfc4fb865b1f2d009e327827d156601a2010c0d725b10076017801d023e0aea00ed0e1002e02141fb801d0b62005c04282430106047c1858525278e00840138243002e021408f802f071603640164021802e02141fc85c90b8e009c08f811b02462fec02e82a9075618444a68fec803b090c00b8083010a0084058806f0c9a43c495d811b0486005c0428083003a048c245817d029217ac2a5877b01b500862558243002e046c0918021040e27240008292804301dc2558027048649ec00b8083010a047c08d812309062fec033871702e200043b78d9f0f0e153c05680210a5e3fcc01787d5097e0c542c483b901124c7c4f786a917da014c32b91a11eb1008605680011b3e1c5c013824324f6005c042811f0236048c5fd8181006214847f98021005e)) (q (ReplayFast.packedGroup 6 0x26f40298011011a003c0348225001a0004042856b0cae1e2402e801300420974044872927f5004e0078001000e0212008c00f000202140348083044a003403380a10c46195c498400b80d2037c041861f001e0004005800d010a3d2c010809f002200161dc83bf000a0afc04440118c3e49640618775103e418c341400b801a003c0008085002201840108659078a02ec112800a8023004402980df00d2003c0008085137a023404180e90a3e01da008c0df0026028404f8015002e01e40078069044a004404183b92649005e0078069282a016c28f808325ee01da00ac00f00d208940068001010a023436886b30d5e09740448729077e0412009c06901be003443f86890105003e02080cf001a003c04f8013010a4f8c00a80528027033c011800d001e006c009805301120ef405588d4802b033c00a80170111005600a8022802f033c0078023045a161404283bf0e5202da00ac3cb057e0012009c3cd018a0012007c06f0081003624f84970105002e11480688003003c2d88000800b006418940018002029c00b87990eda1eb42f680b28003003400a8017000a14b400b800f0f320fd41fb8001012e004c02785c7001631c49294005801a00547f3852300f64cbc39a8ad51776003c46b8019009e00149e7801d072d0056007804f15e6027c002400d801a005c007819f077202641a580b507c6207c44680910456013c0328af30086015457c80de801b009400680150eb2005c3cc870100160d3a00ac7990eca1cd456a800d01920052006c01f1fce1e6400b8ad5001e00941fa804f07ee171c005800d04ee1dcc000876e804b005c8d88030803f1bb437a852d002f3f9c00b8581001e1e6400a85250a3e00941c8805f003d009600080190c9e1d9439a8bbb195a452c00ec311008a0a6200ac04f001f003c8d282010b02149426e8799033e1d1c327803509f60064000802700762b548c9876516ee00a4052847f05ae44e42db8a09137e032c3f587ef07161fd4443836704ce26cc019836f1e6a114479f400f802a067c0078bbf003200048d880912156121c24f8039014633ac7438ea9003a01aa007c00f033e00640178028801f00541fa83f7236200042e5800f054e025c26c4015a61e026c0cf93c700921e642de8201002a21447f38b770eda1d945dd8311065e308a00ac7990b7a080404d819f00923f9c56a918117761dcc87480591411004e93c83f7000246045dd800f1121002600480048023160c118910100220b1c005803d017d00463bf86750021002600d80088023160c118804f0b79001e32b8002800b000c00280070032004c01c8024800f2c4c002c0050022009422c845500323762002c0191fce00546ec8455004a113c6e9806d1ba2193c8f180bd1b4600dc0038051198213b421090e11b12013c272800508c201c47ed40158c9e116c76a8fcd1fce00dc003801521c2396200ac45b08b2009409e87eb0fea1e84354806d1f52010402785b90b7611847008d2910a22acc05881cd24fe00b4133841f0a3e14942e385cb06ce1bdc0574007807e091c00a803f048e48ac15880470006001c00c8dda800f001c009802b1f99011e02b80250032004c025403f808e009401f80578cf6000a023c64f0032004c896403f8c9e3b5a01bcddf08b63f42016cdb708b63caa00bc0170686196c00140178042005c0018023005a14948f9402d802e000c32b8063093e20b40608976802f005c011c0210081005e00d87990b022dda004c34b0109001e22c8024800743840018007270a3f22003c0171a5a3e5c00188731fa600047d6842107da235c79785fb008e08e43508fd50bba458413e8e5d004604e434984e31536142401682b50f3e00240a086670f6620bc4298c0f27021cb4003402d9f2e000c3508fd50d26005c6968e5d005a06240c388731fa600047d6842111ae3cbc02385dd22c209f486b8023012600dc3d9807d007e025404e8ddd060e3d7201fc0dd084217ec0238239010e022c4448807245a1f3420582b922ad00de34985dd0f4221240638871270218e421a84610a66111c7dc402d802e34b47cb800310e63f4c0008fad08420fb446b8f2f008e08e43508fd50bba458413e8e5d004630343d987a10fea212443892911b9211841b3802d0f46024c01b8fc90d26138c9c080c7086e170c7dc4037802e34b40008fad07da3e5c00188731fa610848b0827d11ae3cbc11c80471cba008c60687b30fea37241b3802d0f461e849488179114621c407686a11faa1774330880911061bec25b91190a1a00fc42c82b7010100b609c813700ad000e00b8ed9000600b47e98e5d1a5a008c43080370fd61fc401287a10f6e303c0008fac806f397400b80131f9e00646ee81bb1db2000c01682591f2e01fc7e484e900e6139401b8fd480e7005c0168ed904b23e5c6968e5d196201cc7c2814f0555015e7c291191f91005e5fd93c71db20964054801704fa397405680b124f64c3c00c8fad00ae3f547e78ddd1e5e3d9427280cd03761fac7e48cb10fea1a8c7c282670b9612f200fc08f1a86006466180d108a634e422d8d3f0a02170400f40d199864aec22d8d3e805f00bc041407180e23804613882e8183187c060889311524cda060c7c30fa60ec40fb91168087010c00d80a71fce033c56a8525077202d41a58499128a03042b6855d132d) (q (ReplayFast.packedGroup 2 0x275c05c810e800f00141a580068007003c0008a5f000a0d2c0014005801e002c0028525002500160078001010a195c001800f000202140058525011a15ac32b80110042027c00b804d000a005200bc579203d00560078001010a195c03482250e4e0632009c0990023003c0058525001e01a40008085011a) (ReplayFast.packedGroup 0 0x70012001c0078001000a000c4c68075001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30796 : (runProg 6 (evenMask 217) (s30796,get4 s30796 0) p30796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h38 h56 h76 h88 h90 h96 h98 h100 h102 h108 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30796 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R (R Z7658 u28 28) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z5206,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R Z6294 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z7005,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z167,Z3794,Z7819,Z167⟩,⟨Z973,Z5348,Z973,Z973⟩,⟨Z2029,(R Z6646 u118 118),Z2029,Z2029⟩,⟨(R u56 Z2878 56),Z7137,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z349,Z4780,Z349,Z349⟩,⟨Z1100,(R (R Z5577 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u98 Z2179 98),Z6760,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7266,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,Z6070,Z1392,Z1392⟩,⟨Z2386,(R Z6881 u118 118),Z2386,Z2386⟩,⟨(R u127 Z3251 127),(R Z7497 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7684 u28 28),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R (R Z5233 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,(R Z6386 u88 88),Z1828,Z1828⟩,⟨(R u56 Z2665 56),(R Z7025 u118 118),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R Z7851 u118 118),(R u1 Z213 1)⟩,⟨Z1011,Z5398,Z1011,Z1011⟩,⟨(R u56 Z2047 56),(R Z6696 u118 118),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2946 113),(R Z7161 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z394,(R (R (R Z4816 u26 26) u90 90) u100 100),Z394,Z394⟩,⟨Z1167,(R Z5770 u100 100),Z1167,Z1167⟩,⟨(R u108 Z2271 108),(R (R Z6794 u28 28) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3117 108),Z7291,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z647 79),Z5058,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,Z6135,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6902,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7519 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z7727,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z5294,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6482 u28 28),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2718 49),Z7052,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z275,Z3883,Z275,Z275⟩,⟨Z1052,(R (R Z5427 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2104,(R Z6717 u88 88),Z2104,Z2104⟩,⟨Z2992,Z7193,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),(R Z4904 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1196 32),Z5954,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2329,(R Z6826 u28 28),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z7380,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z5084,Z694,Z694⟩,⟨Z1510,Z6174,Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6935,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R Z7549 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7795,(R u65 Z129 65)⟩,⟨Z917,Z5325,Z917,Z917⟩,⟨Z1977,Z6607,Z1977,Z1977⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7098,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4735 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1081,(R (R (R Z5543 u26 26) u90 90) u100 100),Z1081,Z1081⟩,⟨Z2143,Z6739,Z2143,Z2143⟩,⟨(R u63 Z3035 63),Z7223,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4937 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1285 u90 90),Z6015,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2359 38),Z6859,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3219,(R Z7431 u28 28),Z3219,Z3219⟩⟩,⟨⟨Z719,Z5165,Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6227 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6964,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z7608,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R Z7664 u28 28),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z5212 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z6336,Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z7009,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3826,Z7827,(R (R Z189 u76 76) u100 100)⟩,⟨Z980,(R Z5374 u100 100),Z980,Z980⟩,⟨Z2035,Z6651,Z2035,Z2035⟩,⟨(R (R u56 Z2884 56) u64 64),Z7144,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z365,Z4786,Z365,Z365⟩,⟨Z1110,(R (R Z5583 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2203,(R Z6765 u88 88),Z2203,Z2203⟩,⟨(R u108 Z3105 108),Z7271,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z576,(R (R (R Z4975 u26 26) u76 76) u90 90),Z576,Z576⟩,⟨(R (R Z1442 u90 90) u96 96),Z6088,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2395 u102 102),(R Z6887 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3255 127),(R (R Z7501 u28 28) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7698,(R u1 Z41 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z5253,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z6394 u88 88) u118 118),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z2682,(R Z7034 u118 118),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1018 u88 88),Z5403,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2065,(R Z6703 u118 118),Z2065,Z2065⟩,⟨(R u113 Z2955 113),(R Z7170 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4821 u26 26) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1176 u88 88),(R Z5782 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6802 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3128 63),(R Z7313 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5065,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,Z6142,Z1491,Z1491⟩,⟨(R Z2476 u44 44),Z6908,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,(R Z7535 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7732 u118 118),(R u1 Z92 1)⟩,⟨(R Z885 u26 26),Z5299,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1926 38),Z6570,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2743 113),(R Z7080 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z285,Z4238,Z285,Z285⟩,⟨Z1063,(R Z5466 u100 100),Z1063,Z1063⟩,⟨Z2109,Z6723,Z2109,Z2109⟩,⟨Z3003,(R Z7202 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z447 65),(R Z4914 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5962,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2343,Z6831,Z2343,Z2343⟩,⟨Z3182,Z7394,Z3182,Z3182⟩⟩,⟨⟨Z706,(R Z5092 u100 100),Z706,Z706⟩,⟨Z1520,Z6199,Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6945,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z7555 u88 88) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3759,Z7800,Z146⟩,⟨Z948,(R (R (R Z5330 u26 26) u90 90) u100 100),Z948,Z948⟩,⟨Z2002,Z6619,Z2002,Z2002⟩,⟨(R u63 Z2824 63),Z7104,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4743 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1085,(R (R (R Z5547 u26 26) u90 90) u100 100),Z1085,Z1085⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6745,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u127 Z3049 127),(R Z7234 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4942 u76 76) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6023 u118 118),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2364,Z6863,Z2364,Z2364⟩,⟨Z3226,Z7467,Z3226,Z3226⟩⟩,⟨⟨Z723,Z5178,Z723,Z723⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6242,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6975 u28 28),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3467,(R Z7616 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7670 u28 28),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R (R Z5222 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z6350 u88 88),Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z7015,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3831,Z7831,(R (R Z193 u76 76) u100 100)⟩,⟨Z989,(R Z5380 u100 100),Z989,Z989⟩,⟨Z2039,Z6663,Z2039,Z2039⟩,⟨(R u49 Z2917 49),Z7149,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z377,Z4797,Z377,Z377⟩,⟨(R (R Z1125 u88 88) u118 118),Z5643,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2217 108),Z6775,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),(R Z7276 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5014 u76 76) u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6095 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z6892,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3260 127),(R (R Z7506 u28 28) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R Z7710 u118 118),(R u65 Z64 65)⟩,⟨(R u79 Z788 79),(R Z5272 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1879 38),Z6414,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7040,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1022 u88 88),Z5408,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6708,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2965,(R Z7176 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4861 u100 100),Z406,Z406⟩,⟨Z1181,Z5839,Z1181,Z1181⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6812,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7340 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z5069,Z671,Z671⟩,⟨Z1495,Z6156,Z1495,Z1495⟩,⟨(R u108 Z2491 108),Z6914,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3345,(R Z7539 u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z113,Z3704,Z7776,Z113⟩,⟨(R Z889 u26 26),Z5308,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1933 38),Z6587,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u56 Z2757 56),(R Z7086 u88 88),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4413 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1072,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1072,Z1072⟩,⟨Z2115,Z6728,Z2115,Z2115⟩,⟨(R Z3014 u90 90),(R Z7207 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z455,(R Z4922 u76 76),Z455,Z455⟩,⟨Z1254,(R Z5974 u88 88),Z1254,Z1254⟩,⟨Z2348,(R Z6837 u118 118),Z2348,Z2348⟩,⟨Z3197,(R Z7400 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z711,(R (R Z5110 u26 26) u90 90),Z711,Z711⟩,⟨Z1546,Z6207,Z1546,Z1546⟩,⟨(R u113 Z2531 113),(R Z6950 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R Z7563 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R Z7806 u118 118),Z152⟩,⟨Z960,(R (R Z5335 u26 26) u90 90),Z960,Z960⟩,⟨Z2009,(R Z6624 u118 118),Z2009,Z2009⟩,⟨(R u127 Z2849 127),(R Z7109 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4754 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1089,(R (R Z5562 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u98 Z2170 98),Z6749,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u127 Z3061 127),Z7241,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,(R Z4947 u76 76),Z512,Z512⟩,⟨Z1370,Z6031,Z1370,Z1370⟩,⟨(R u38 Z2368 38),Z6868,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3237 63),Z7483,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z5189,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6266,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2577 98) 113),(R (R Z6980 u28 28) u118 118),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3495,Z7627,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7676 u28 28) u118 118),(R u65 Z28 65)⟩,⟨Z758,(R (R Z5228 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6370 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u56 Z2653 56),(R Z7020 u118 118),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R Z7840 u118 118),(R u1 Z201 1)⟩,⟨Z1000,Z5393,Z1000,Z1000⟩,⟨(R u38 Z2043 38),Z6690,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2929 49),Z7154,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z383,Z4806,Z383,Z383⟩,⟨Z1130,(R Z5762 u100 100),Z1130,Z1130⟩,⟨Z2230,Z6789,Z2230,Z2230⟩,⟨(R u108 Z3113 108),Z7287,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z5038 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1470 u31 31),Z6110,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6898,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z7511 u28 28) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3660,Z7715,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5287,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z6438,Z1897,Z1897⟩,⟨Z2700,Z7046,Z2700,Z2700⟩⟩,⟨⟨(R u38 Z262 38),Z3879,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1039,Z5414,Z1039,Z1039⟩,⟨Z2086,Z6713,Z2086,Z2086⟩,⟨(R Z2988 u26 26),Z7184,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4881,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1190 32),Z5856,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2313,(R Z6821 u28 28),Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z7373,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R (R Z5074 u26 26) u90 90),Z688,Z688⟩,⟨Z1500,(R Z6163 u118 118),Z1500,Z1500⟩,⟨(R u108 Z2497 108),Z6925,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3359,(R (R Z7544 u88 88) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,Z7784,(R u65 Z118 65)⟩,⟨(R Z912 u90 90),Z5315,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1940 38),(R Z6595 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u56 Z2768 56),(R Z7091 u88 88),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4574 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1077,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1077,Z1077⟩,⟨(R Z2134 u97 97),Z6733,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3019 63),(R (R Z7213 u88 88) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z472,(R Z4932 u76 76),Z472,Z472⟩,⟨Z1274,Z5998,Z1274,Z1274⟩,⟨(R u38 Z2353 38),Z6852,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3210,(R Z7407 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z715,(R Z5149 u100 100),Z715,Z715⟩,⟨(R Z1550 u96 96),Z6220,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2541,(R Z6955 u88 88),Z2541,Z2541⟩,⟨Z3454,Z7597,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3771,Z7814,Z161⟩,⟨Z967,(R Z5342 u100 100),Z967,Z967⟩,⟨Z2024,Z6638,Z2024,Z2024⟩,⟨(R u56 Z2860 56),Z7120,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4770 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1093,(R (R Z5570 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u108 Z2175 108),Z6753,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3071,Z7258,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1382,(R Z6046 u88 88),Z1382,Z1382⟩,⟨Z2378,Z6873,Z2378,Z2378⟩,⟨(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R Z7489 u28 28) u88 88),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R (R u63 (R Z3247 u31 31) 63) u64 64)⟩⟩,⟨⟨(R u15 Z737 15),Z5200,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6280,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z6990 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z7632 u118 118),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R Z7659 u28 28),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z5207,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1774,Z6314,Z1774,Z1774⟩,⟨(R u113 Z2622 113),Z7006,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z173,Z3799,Z7820,Z173⟩,⟨Z974,Z5350,Z974,Z974⟩,⟨Z2030,(R Z6647 u118 118),Z2030,Z2030⟩,⟨(R (R u56 Z2880 56) u64 64),Z7138,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z353,Z4782,Z353,Z353⟩,⟨Z1102,(R (R Z5579 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u98 Z2180 98),Z6761,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3099,Z7268,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z6075,Z1393,Z1393⟩,⟨Z2387,Z6882,Z2387,Z2387⟩,⟨(R u127 Z3252 127),(R Z7498 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7685 u28 28) u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R (R Z5234 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1837,(R Z6388 u88 88),Z1837,Z1837⟩,⟨(R u56 Z2666 56),Z7031,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7852 u118 118),(R u65 Z221 65)⟩,⟨Z1012,Z5399,Z1012,Z1012⟩,⟨Z2048,Z6699,Z2048,Z2048⟩,⟨(R u113 Z2947 113),Z7167,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z397,(R (R Z4818 u26 26) u90 90),Z397,Z397⟩,⟨Z1168,(R Z5772 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2274 108),(R Z6795 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,(R Z7292 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5059 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,Z6138,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6903 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R (R Z7520 u88 88) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R Z7728 u118 118),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5296,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z6487 u28 28) u118 118),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),(R Z7066 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨Z1053,(R (R Z5429 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2105,(R Z6719 u28 28),Z2105,Z2105⟩,⟨Z2994,Z7195,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),(R Z4905 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z5955,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2330,(R (R Z6827 u28 28) u118 118),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z7386 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z5086,Z695,Z695⟩,⟨(R u32 Z1514 32),(R Z6178 u88 88),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2518 49),Z6937,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R (R Z7550 u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R Z7796 u118 118),(R u65 Z130 65)⟩,⟨Z936,Z5326,Z936,Z936⟩,⟨Z1978,Z6615,Z1978,Z1978⟩,⟨(R u63 (R u56 Z2815 56) 63),Z7099,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4736 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1082,(R (R (R Z5544 u26 26) u90 90) u100 100),Z1082,Z1082⟩,⟨Z2146,Z6740,Z2146,Z2146⟩,⟨(R u63 Z3036 63),(R Z7227 u28 28),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4938 u26 26) u76 76) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1286 u90 90),Z6016,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2361,Z6860,Z2361,Z2361⟩,⟨Z3222,(R (R Z7432 u28 28) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z720,Z5173,Z720,Z720⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),Z6230,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u49 Z2548 49),Z6970,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,Z7609,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7665 u28 28) u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z5215,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z6338,Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z7010,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3828,(R Z7828 u118 118),(R Z190 u100 100)⟩,⟨Z982,(R Z5375 u100 100),Z982,Z982⟩,⟨(R u56 Z2036 56),Z6659,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u56 Z2885 56) u64 64),Z7145,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z366,(R Z4789 u100 100),Z366,Z366⟩,⟨Z1119,(R (R Z5586 u26 26) u90 90),Z1119,Z1119⟩,⟨(R Z2211 u44 44),(R Z6767 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3106,Z7272,Z3106,Z3106⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6090,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z6888,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3256 127),(R (R Z7503 u28 28) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7701,(R u1 Z43 1)⟩,⟨(R u15 Z767 15),(R Z5269 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R (R Z6395 u88 88) u118 118),Z1871,Z1871⟩,⟨Z2688,Z7035,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1019 u88 88),Z5404,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z6704 u118 118),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z7171,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4822 u26 26) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1177 u88 88),(R Z5784 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6803 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u63 Z3137 63),(R Z7316 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5066,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z6143,Z1492,Z1492⟩,⟨(R (R Z2477 u44 44) u64 64),Z6909,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3325,(R Z7536 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7769,(R u1 Z101 1)⟩,⟨(R Z886 u26 26),Z5302,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u38 Z1927 38),Z6571,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2744 113),(R Z7082 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z287,Z4247,Z287,Z287⟩,⟨Z1069,(R Z5469 u100 100),Z1069,Z1069⟩,⟨Z2110,Z6724,Z2110,Z2110⟩,⟨Z3005,(R (R Z7203 u28 28) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z449 65),(R Z4917 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z5963,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z2344,Z6832,Z2344,Z2344⟩,⟨Z3194,(R Z7395 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z707,(R (R Z5103 u26 26) u90 90),Z707,Z707⟩,⟨Z1534,Z6202,Z1534,Z1534⟩,⟨(R u113 Z2527 113),(R Z6946 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7556 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z148,Z3760,Z7802,Z148⟩,⟨Z949,(R (R Z5332 u26 26) u90 90),Z949,Z949⟩,⟨Z2004,Z6620,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R Z7105 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4744 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1086,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1086,Z1086⟩,⟨(R u108 Z2165 108),(R Z6746 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3050 127),(R Z7235 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4944 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6026,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u38 Z2365 38),Z6865,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3227 u118 118),Z7470,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z5182,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z6246 u28 28),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u113 Z2571 113),(R Z6976 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3488,Z7617,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7671 u28 28) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R (R Z5223 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6354 u28 28) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2645,Z7016,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3832,(R Z7832 u118 118),Z194⟩,⟨(R Z995 u28 28),(R Z5381 u100 100),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u56 Z2040 56),(R Z6667 u118 118),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u49 Z2920 49),(R Z7150 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z378,Z4798,Z378,Z378⟩,⟨(R (R Z1126 u88 88) u118 118),Z5683,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2219 108),Z6776,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3110,Z7277,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5017 u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,Z6099,Z1447,Z1447⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z7508 u28 28) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3654,Z7711,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z793 79),(R Z5273 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1880 38),Z6418,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2697 u100 100),(R Z7041 u28 28),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6710 u118 118),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2977,Z7177,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),(R Z4862 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1184 32),Z5843,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2295,Z6814,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z7350,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z5071,Z676,Z676⟩,⟨Z1496,Z6158,Z1496,Z1496⟩,⟨(R u108 Z2492 108),(R Z6915 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3351,(R Z7540 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7778,(R u65 Z115 65)⟩,⟨Z902,Z5309,Z902,Z902⟩,⟨(R u38 Z1934 38),Z6588,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2761 38),(R Z7087 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4414 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1074,(R (R Z5514 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2125,(R Z6729 u118 118),Z2125,Z2125⟩,⟨(R Z3015 u90 90),(R Z7208 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z459,(R (R (R Z4923 u26 26) u76 76) u90 90),Z459,Z459⟩,⟨(R Z1259 u26 26),Z5978,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2350 38),Z6838,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3200 u64 64),(R Z7402 u88 88),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z712,(R (R Z5111 u26 26) u90 90),Z712,Z712⟩,⟨(R (R Z1547 u90 90) u96 96),Z6211,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z6951 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,(R (R Z7564 u88 88) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z7807,Z158⟩,⟨Z964,(R (R Z5336 u26 26) u90 90),Z964,Z964⟩,⟨Z2010,Z6627,Z2010,Z2010⟩,⟨(R u127 Z2850 127),(R Z7114 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4758 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1090,(R (R Z5564 u26 26) u90 90),Z1090,Z1090⟩,⟨(R u98 Z2171 98),(R Z6750 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u127 Z3062 127),Z7244,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4948 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1375,Z6034,Z1375,Z1375⟩,⟨Z2371,Z6870,Z2371,Z2371⟩,⟨(R u63 Z3238 63),(R Z7484 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z5193,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u98 Z1758 98),Z6270,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2594,(R Z6981 u28 28),Z2594,Z2594⟩,⟨Z3496,Z7629,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7677 u28 28),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R (R Z5229 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1817 u97 97),(R Z6374 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2656,Z7021,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z207 1),Z3849,(R Z7842 u118 118),(R u1 Z207 1)⟩,⟨Z1004,Z5395,Z1004,Z1004⟩,⟨(R u56 (R u38 Z2044 38) 56),Z6691,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u49 Z2932 49),Z7155,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z386,Z4809,Z386,Z386⟩,⟨Z1141,(R Z5764 u100 100),Z1141,Z1141⟩,⟨Z2235,Z6790,Z2235,Z2235⟩,⟨(R u108 Z3114 108),(R Z7288 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5041 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1471 u31 31),(R Z6114 u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6899 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7514 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R Z7716 u118 118),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5288,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z6446,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z7049,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3880,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1046,Z5417,Z1046,Z1046⟩,⟨Z2089,Z6714,Z2089,Z2089⟩,⟨(R Z2989 u26 26),Z7185,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4889,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z5859,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2319,(R Z6822 u28 28),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7374,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R Z5078 u100 100),Z689,Z689⟩,⟨(R u32 Z1502 32),(R Z6164 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u108 Z2498 108),Z6928,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3378,(R Z7545 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7791,(R u65 Z126 65)⟩,⟨Z913,(R Z5317 u100 100),Z913,Z913⟩,⟨(R u38 Z1944 38),Z6599,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u56 (R u38 Z2769 38) 56),(R Z7092 u88 88),(R u56 (R u38 Z2769 38) 56),(R u56 (R u38 Z2769 38) 56)⟩⟩,⟨⟨Z300,Z4657,Z300,Z300⟩,⟨Z1078,(R (R Z5525 u26 26) u90 90),Z1078,Z1078⟩,⟨(R Z2135 u97 97),(R Z6734 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3023 63),(R Z7214 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4933 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1280,Z5999,Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R Z6854 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3213,(R Z7408 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z716,(R Z5152 u100 100),Z716,Z716⟩,⟨(R (R Z1552 u90 90) u96 96),Z6222,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6956 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,Z7599,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3773,(R Z7815 u118 118),Z162⟩,⟨Z969,Z5344,Z969,Z969⟩,⟨Z2025,Z6639,Z2025,Z2025⟩,⟨(R u56 Z2871 56),Z7124,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4774 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1094,(R (R Z5571 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6755,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨Z3073,Z7262,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4956 u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z6050,Z1388,Z1388⟩,⟨Z2380,Z6878,Z2380,Z2380⟩,⟨(R u127 Z3248 127),(R Z7490 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5201,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6282,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u49 Z2598 49),Z6991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,(R Z7639 u28 28),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R Z7660 u28 28),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R (R Z5208 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,Z6318,Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R Z7007 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z179,Z3800,(R Z7821 u118 118),Z179⟩,⟨Z976,Z5351,Z976,Z976⟩,⟨(R u38 Z2032 38),(R Z6648 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R u56 Z2881 56) u64 64),Z7141,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z359,Z4784,Z359,Z359⟩,⟨Z1107,(R (R Z5580 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u98 Z2182 98),(R Z6762 u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u108 Z3100 108),Z7269,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4972 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1429,Z6079,Z1429,Z1429⟩,⟨Z2390,(R Z6883 u118 118),Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7686 u28 28),(R u1 Z38 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z5241,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z6390 u88 88),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2667,(R Z7032 u118 118),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1016,Z5401,Z1016,Z1016⟩,⟨(R u56 Z2049 56),Z6700,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2952 113),(R Z7168 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4819 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1171,(R Z5773 u100 100),Z1171,Z1171⟩,⟨(R u108 Z2280 108),(R Z6798 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3124,(R Z7293 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z5060,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,Z6139,Z1482,Z1482⟩,⟨Z2454,(R Z6905 u28 28),Z2454,Z2454⟩,⟨Z3320,(R Z7521 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,Z7729,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5297,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6490 u28 28),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),Z7067,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1057,(R (R Z5430 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2107,Z6720,Z2107,Z2107⟩,⟨Z2997,Z7199,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 Z1198 56),Z5958,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2341,(R Z6828 u28 28),Z2341,Z2341⟩,⟨Z3175,Z7392,Z3175,Z3175⟩⟩,⟨⟨Z702,Z5087,Z702,Z702⟩,⟨(R u32 Z1515 32),(R Z6186 u28 28),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2524 49),Z6943,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7551 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z7797,Z139⟩,⟨Z940,(R (R Z5327 u26 26) u90 90),Z940,Z940⟩,⟨Z1998,Z6616,Z1998,Z1998⟩,⟨(R u63 Z2820 63),Z7100,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1083,(R (R (R Z5545 u26 26) u90 90) u100 100),Z1083,Z1083⟩,⟨Z2155,Z6741,Z2155,Z2155⟩,⟨(R u63 Z3037 63),(R Z7230 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,(R Z4939 u76 76),Z492,Z492⟩,⟨Z1287,Z6018,Z1287,Z1287⟩,⟨(R u38 Z2362 38),(R Z6861 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3224 u118 118),(R Z7459 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z721,Z5174,Z721,Z721⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z6231,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u49 Z2550 49),(R Z6971 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z7612,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7666 u28 28),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z5218,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z6342 u118 118),Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z7012,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3829,Z7829,(R (R Z191 u76 76) u100 100)⟩,⟨Z983,(R Z5377 u100 100),Z983,Z983⟩,⟨Z2037,Z6660,Z2037,Z2037⟩,⟨Z2912,Z7146,Z2912,Z2912⟩⟩,⟨⟨Z374,Z4791,Z374,Z374⟩,⟨(R Z1123 u88 88),(R Z5613 u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2212 u44 44),Z6768,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),Z7274,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4978 u26 26) u76 76) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6091,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2398 u102 102),(R Z6889 u28 28),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3257 127),(R (R Z7504 u28 28) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7702,(R u65 Z62 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z5270 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1873 38),(R Z6398 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7036 u118 118),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1020,Z5406,Z1020,Z1020⟩,⟨(R (R Z2078 u100 100) u102 102),Z6706,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R Z7172 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4824 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1179 u88 88),Z5823,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6804 u88 88) u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3138 63),(R Z7317 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5067,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,Z6147,Z1493,Z1493⟩,⟨(R Z2478 u64 64),Z6910,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3327,(R (R Z7537 u88 88) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,Z7773,(R u1 Z103 1)⟩,⟨Z887,Z5303,Z887,Z887⟩,⟨(R u38 Z1928 38),Z6579,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2745 113),(R (R Z7083 u28 28) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z290,Z4306,Z290,Z290⟩,⟨Z1070,(R Z5472 u100 100),Z1070,Z1070⟩,⟨Z2112,Z6725,Z2112,Z2112⟩,⟨Z3008,(R Z7204 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z450 65),(R Z4920 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1235,Z5966,Z1235,Z1235⟩,⟨Z2345,Z6835,Z2345,Z2345⟩,⟨Z3195,(R Z7397 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z708,(R (R (R Z5105 u26 26) u90 90) u100 100),Z708,Z708⟩,⟨Z1535,Z6203,Z1535,Z1535⟩,⟨(R u113 Z2529 113),(R (R Z6947 u28 28) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z7561 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z149,Z3761,Z7804,Z149⟩,⟨Z950,(R (R Z5333 u26 26) u90 90),Z950,Z950⟩,⟨Z2006,(R Z6622 u118 118),Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z7106,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4747 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1087,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1087,Z1087⟩,⟨(R u108 Z2166 108),Z6747,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3051 127),(R (R Z7236 u28 28) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4945 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6027,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u38 Z2366 38),Z6866,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3228 u118 118),Z7471,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z5183,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6250,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6978 u28 28),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3489,Z7619,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7672 u28 28),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6358 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2647,Z7018,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z199 1),Z3842,Z7837,(R u1 Z199 1)⟩,⟨Z998,Z5390,Z998,Z998⟩,⟨(R u38 Z2041 38),Z6670,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2921 49),Z7151,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z379,(R (R Z4799 u26 26) u90 90),Z379,Z379⟩,⟨(R (R Z1128 u88 88) u118 118),Z5689,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2223 108),(R Z6777 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3111 108),Z7279,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5029 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,Z6102,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6894,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7509 u28 28) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,Z7712,(R u65 Z66 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5276 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1885,Z6426,Z1885,Z1885⟩,⟨(R (R Z2698 u100 100) u120 120),Z7044,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨Z1025,Z5411,Z1025,Z1025⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6711 u118 118),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2986,Z7180,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z411 1),(R Z4866 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1187 32),Z5849,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z7370,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,Z5072,Z677,Z677⟩,⟨Z1497,Z6159,Z1497,Z1497⟩,⟨(R u108 Z2493 108),Z6916,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3352,(R Z7542 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R Z7780 u118 118),(R u65 Z116 65)⟩,⟨Z903,Z5312,Z903,Z903⟩,⟨(R u38 Z1938 38),Z6590,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2762,(R Z7088 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4415 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1075,(R (R Z5517 u26 26) u90 90),Z1075,Z1075⟩,⟨(R Z2131 u97 97),Z6730,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3017 u90 90),(R Z7211 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z463,(R (R Z4927 u76 76) u100 100),Z463,Z463⟩,⟨(R Z1260 u26 26),(R Z5982 u28 28),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,Z6848,Z2351,Z2351⟩,⟨(R Z3201 u64 64),(R Z7403 u88 88),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z713,(R (R Z5113 u26 26) u90 90),Z713,Z713⟩,⟨(R (R Z1548 u90 90) u96 96),Z6218,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6952 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R (R Z7566 u88 88) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z7812,Z159⟩,⟨Z965,(R (R Z5338 u26 26) u90 90),Z965,Z965⟩,⟨Z2015,Z6630,Z2015,Z2015⟩,⟨(R u127 Z2852 127),(R Z7115 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4768,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1091,(R (R Z5567 u26 26) u90 90),Z1091,Z1091⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6751,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u127 Z3063 127),Z7245,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4950 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1376,Z6035,Z1376,Z1376⟩,⟨Z2375,Z6871,Z2375,Z2375⟩,⟨(R u63 Z3241 63),(R Z7486 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5194 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6271,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2595 49),Z6988,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z7630 u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3616,(R Z7682 u28 28),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z760 15),(R (R Z5230 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1824,(R Z6376 u88 88),Z1824,Z1824⟩,⟨(R u56 Z2659 56),Z7023,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u1 Z211 1),Z3854,(R Z7849 u118 118),(R u1 Z211 1)⟩,⟨Z1005,Z5396,Z1005,Z1005⟩,⟨(R u38 Z2045 38),Z6692,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2940 113),(R Z7156 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,(R (R Z4813 u26 26) u90 90),Z390,Z390⟩,⟨(R Z1153 u31 31),(R Z5766 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2241,(R Z6791 u118 118),Z2241,Z2241⟩,⟨Z3115,Z7289,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),(R Z5047 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z6122 u28 28),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6900,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7515 u88 88),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3672,Z7717,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5292,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z6466 u28 28),Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z7050,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3881,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1048,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1048,Z1048⟩,⟨Z2090,Z6715,Z2090,Z2090⟩,⟨(R Z2990 u26 26),(R Z7186 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4893,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u56 Z1192 56),Z5864,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2326,(R Z6823 u28 28),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7376,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z5082,Z690,Z690⟩,⟨(R u32 Z1503 32),Z6166,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2504,Z6929,Z2504,Z2504⟩,⟨Z3392,(R Z7546 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7792 u118 118),(R u65 Z127 65)⟩,⟨(R Z914 u90 90),Z5320,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 (R Z1945 u34 34) 38),Z6603,(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u38 Z2773 38),(R (R Z7093 u88 88) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z302 15),Z4659,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1079,(R (R Z5530 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7219,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4935 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1282 u90 90),Z6007,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2357 38),Z6855,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,(R (R Z7409 u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z717,(R Z5155 u100 100),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6223,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z7816,Z164⟩,⟨Z970,Z5345,Z970,Z970⟩,⟨Z2027,Z6640,Z2027,Z2027⟩,⟨(R u56 Z2872 56),Z7125,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u79 Z344 79),Z4777,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1095,(R (R Z5573 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6756,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7263 u118 118),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4959 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z6066,Z1389,Z1389⟩,⟨Z2381,(R Z6879 u118 118),Z2381,Z2381⟩,⟨(R u127 Z3249 127),(R Z7494 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5202,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6286 u118 118),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u49 Z2607 49),Z7001,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R Z7640 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7663 u28 28),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z5210,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,Z6334,Z1785,Z1785⟩,⟨(R u113 Z2624 113),Z7008,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3823,Z7822,(R Z188 u76 76)⟩,⟨Z977,Z5362,Z977,Z977⟩,⟨(R u56 (R u38 Z2033 38) 56),Z6650,(R u56 (R u38 Z2033 38) 56),(R u56 (R u38 Z2033 38) 56)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7143 u118 118),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z360,(R (R Z4785 u26 26) u90 90),Z360,Z360⟩,⟨Z1108,(R (R Z5582 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2189,Z6763,Z2189,Z2189⟩,⟨Z3101,(R Z7270 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z567,(R (R (R Z4974 u26 26) u76 76) u90 90),Z567,Z567⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6087,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2393,Z6884,Z2393,Z2393⟩,⟨(R u127 Z3254 127),(R Z7500 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7687 u28 28) u118 118),(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z5243,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1843 u44 44),(R Z6391 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2671,Z7033,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1017 u88 88),Z5402,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u56 Z2050 56),(R Z6702 u118 118),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2953 113),Z7169,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z401,(R (R Z4820 u26 26) u90 90),Z401,Z401⟩,⟨Z1174,(R Z5779 u100 100),Z1174,Z1174⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6799 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7308 u28 28) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5063 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,Z6140,Z1490,Z1490⟩,⟨(R (R Z2475 u44 44) u64 64),Z6906,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3323,(R Z7532 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R Z7730 u118 118),(R u1 Z91 1)⟩,⟨Z864,Z5298,Z864,Z864⟩,⟨(R Z1923 u97 97),Z6520,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2739 113),(R Z7068 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,⟨Z1058,Z5439,Z1058,Z1058⟩,⟨Z2108,Z6722,Z2108,Z2108⟩,⟨Z3002,(R Z7200 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4911 u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1199 32),Z5959,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2342,Z6830,Z2342,Z2342⟩,⟨Z3177,(R Z7393 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z705,(R (R Z5088 u26 26) u90 90),Z705,Z705⟩,⟨(R u32 Z1516 32),Z6198,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2525 113),(R Z6944 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7553 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7799,Z141⟩,⟨Z941,(R (R Z5328 u26 26) u90 90),Z941,Z941⟩,⟨Z2001,Z6618,Z2001,Z2001⟩,⟨(R u63 Z2821 63),Z7103,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4741 u76 76) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1084,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1084,Z1084⟩,⟨(R u108 Z2163 108),Z6744,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3045 127),(R Z7231 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z503,(R Z4940 u76 76),Z503,Z503⟩,⟨Z1341,(R Z6022 u118 118),Z1341,Z1341⟩,⟨(R u38 Z2363 38),Z6862,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3225 u118 118),Z7465,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z722,Z5177,Z722,Z722⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z6238 u88 88),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u113 Z2569 113),(R Z6974 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7614,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7669 u28 28),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z5221,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z6346,Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z7013,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3830,(R Z7830 u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z986,(R Z5378 u100 100),Z986,Z986⟩,⟨(R u56 Z2038 56),Z6662,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2914 49),Z7148,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z376,Z4795,Z376,Z376⟩,⟨(R (R Z1124 u88 88) u118 118),Z5634,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2214 u44 44),Z6772,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3108,Z7275,Z3108,Z3108⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5013 u76 76) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6092,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2399 u102 102),Z6890,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3259 127),(R (R Z7505 u28 28) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7708,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R Z5271 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1874 38),(R Z6399 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2695 u120 120),(R Z7039 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1021 u88 88),Z5407,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6707,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2961,(R Z7174 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4825 u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1180 u88 88),Z5827,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6810,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3139 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z669,Z5068,Z669,Z669⟩,⟨Z1494,Z6155,Z1494,Z1494⟩,⟨(R (R Z2479 u44 44) u64 64),Z6913,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3342,(R Z7538 u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7774 u118 118),(R u1 Z104 1)⟩,⟨(R Z888 u26 26),Z5306,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1932 38),Z6586,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u56 (R u38 Z2756 38) 56),(R Z7084 u88 88),(R u56 (R u38 Z2756 38) 56),(R u56 (R u38 Z2756 38) 56)⟩⟩,⟨⟨Z294,(R (R Z4393 u26 26) u90 90),Z294,Z294⟩,⟨Z1071,Z5481,Z1071,Z1071⟩,⟨Z2113,Z6727,Z2113,Z2113⟩,⟨(R Z3013 u90 90),(R Z7206 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4921 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1247,Z5970,Z1247,Z1247⟩,⟨Z2347,Z6836,Z2347,Z2347⟩,⟨Z3196,(R (R Z7399 u28 28) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z709,(R (R Z5108 u26 26) u90 90),Z709,Z709⟩,⟨Z1536,Z6206,Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z6948 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R (R Z7562 u88 88) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3762,Z7805,Z150⟩,⟨Z951,(R (R Z5334 u26 26) u90 90),Z951,Z951⟩,⟨Z2007,(R Z6623 u118 118),Z2007,Z2007⟩,⟨(R u127 Z2847 127),(R Z7107 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4751,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1088,(R (R Z5559 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u98 Z2167 98),Z6748,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u127 Z3056 127),(R Z7237 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4946 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,⟨Z2367,(R Z6867 u118 118),Z2367,Z2367⟩,⟨(R Z3229 u118 118),(R Z7472 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),Z5186,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6258,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6979 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3493,Z7620,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7674 u28 28),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R (R Z5227 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6366 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u56 Z2652 56),Z7019,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7838 u118 118),(R u1 Z200 1)⟩,⟨Z999,Z5391,Z999,Z999⟩,⟨(R u56 (R u38 Z2042 38) 56),Z6671,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u49 Z2926 49),Z7152,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z380,Z4800,Z380,Z380⟩,⟨Z1129,(R Z5761 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z6779 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3112,(R Z7281 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z630 15),(R Z5037 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1456,Z6106,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6897,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R (R (R Z7510 u28 28) u88 88) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,Z7714,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5285,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z6436,Z1886,Z1886⟩,⟨(R (R Z2699 u100 100) u120 120),Z7045,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u38 Z256 38),Z3878,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1037,Z5413,Z1037,Z1037⟩,⟨Z2083,(R Z6712 u118 118),Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z7181,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1189 56),Z5853,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2312,(R Z6818 u28 28),Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z7371,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,Z5073,Z682,Z682⟩,⟨Z1499,Z6160,Z1499,Z1499⟩,⟨Z2494,(R Z6918 u88 88),Z2494,Z2494⟩,⟨Z3357,(R Z7543 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7781,(R u65 Z117 65)⟩,⟨(R Z911 u90 90),(R (R Z5313 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1939 38),(R Z6594 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u56 (R u38 Z2767 38) 56),(R Z7089 u88 88),(R u56 (R u38 Z2767 38) 56),(R u56 (R u38 Z2767 38) 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4561 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1076,(R (R Z5519 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2133 u97 97),Z6731,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3018,(R Z7212 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z470,(R Z4930 u76 76),Z470,Z470⟩,⟨Z1273,Z5994,Z1273,Z1273⟩,⟨Z2352,Z6850,Z2352,Z2352⟩,⟨Z3209,(R Z7404 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z714,(R (R Z5114 u26 26) u90 90),Z714,Z714⟩,⟨(R (R Z1549 u90 90) u96 96),Z6219,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6953 u88 88),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3452,Z7584,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3767,(R Z7813 u118 118),Z160⟩,⟨Z966,(R (R Z5339 u26 26) u90 90),Z966,Z966⟩,⟨Z2016,Z6631,Z2016,Z2016⟩,⟨(R Z2855 u120 120),(R (R Z7116 u28 28) u118 118),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4769,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1092,(R (R Z5568 u26 26) u90 90),Z1092,Z1092⟩,⟨(R u108 Z2174 108),(R Z6752 u28 28),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3068,(R Z7246 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),(R Z4951 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1381,Z6042,Z1381,Z1381⟩,⟨Z2377,(R Z6872 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3242 63),(R Z7488 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5198 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6278,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2596 49),Z6989,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,Z7631,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,(R (R Z7683 u28 28) u118 118),Z35⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z5231 u26 26) u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1825,(R Z6378 u88 88),Z1825,Z1825⟩,⟨(R u56 Z2664 56),Z7024,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u1 Z212 1),Z3858,Z7850,(R u1 Z212 1)⟩,⟨Z1010,Z5397,Z1010,Z1010⟩,⟨(R u56 (R u38 Z2046 38) 56),(R Z6695 u118 118),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u113 Z2943 113),Z7157,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z392,(R (R Z4814 u26 26) u90 90),Z392,Z392⟩,⟨(R Z1154 u31 31),(R Z5767 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2269 108),(R Z6793 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3116 108),(R Z7290 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5052 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,Z6134,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6901,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7518 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3675,(R Z7721 u118 118),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5293,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6470 u28 28),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2717 49),(R Z7051 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨Z1051,(R (R Z5424 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2096,Z6716,Z2096,Z2096⟩,⟨(R Z2991 u26 26),(R Z7188 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4899,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1193 32),(R Z5899 u88 88),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2328,(R Z6825 u28 28),Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z7379,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,Z5083,Z691,Z691⟩,⟨(R u32 Z1504 32),Z6170,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2511 49),(R Z6932 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z7548 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7794 u118 118),(R u65 Z128 65)⟩,⟨(R Z915 u90 90),Z5323,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 (R Z1946 u34 34) 38),Z6604,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨Z2806,(R Z7094 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),(R Z4733 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1080,(R (R Z5531 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2142,Z6737,Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7221,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4936 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1283 u90 90),Z6014,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,Z6857,Z2358,Z2358⟩,⟨Z3216,Z7419,Z3216,Z3216⟩⟩,⟨⟨Z718,(R Z5156 u100 100),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6226 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6958 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7606,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z165,Z3793,(R Z7817 u118 118),Z165⟩,⟨Z971,Z5346,Z971,Z971⟩,⟨Z2028,Z6644,Z2028,Z2028⟩,⟨(R u56 Z2875 56),(R Z7126 u118 118),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u79 Z346 79),Z4779,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1096,(R (R Z5575 u26 26) u90 90),Z1096,Z1096⟩,⟨(R u108 Z2178 108),Z6757,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R (R Z3096 u28 28) u44 44) u64 64),Z7264,(R (R (R Z3096 u28 28) u44 44) u64 64),(R (R (R Z3096 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4962 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,Z6067,Z1390,Z1390⟩,⟨Z2384,Z6880,Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z7495 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5204,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6290,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z7002,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,(R Z7656 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30796 ok30796)
