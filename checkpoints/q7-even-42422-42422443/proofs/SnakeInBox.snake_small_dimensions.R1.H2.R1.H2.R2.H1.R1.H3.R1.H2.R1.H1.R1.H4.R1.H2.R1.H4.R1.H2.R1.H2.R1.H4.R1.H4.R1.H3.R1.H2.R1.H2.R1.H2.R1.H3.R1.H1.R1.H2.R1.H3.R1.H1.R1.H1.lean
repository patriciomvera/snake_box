import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s24197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895937198424092) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 9298023806540972556346) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832836819) (lf 945864779774967878) (lf 14832836819) (lf 14832836819)) (node (lf 16712114405) (lf 91264834273318) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033271307) (lf 1116978477548142608) (lf 5033271307) (lf 5033271307)) (node (lf 134153036513428) (lf 1004400582565707784) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956382669815962) (lf 7453151213295266594824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 127556637229126) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 1135002771930857496) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730652) (lf 1004418175557320724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 990866690986868744) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 9002983994349209714758) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 9150593952646429409308) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 1826896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 9932767252) (lf 16980517101) (lf 16980517101)) (lf 3228003))) (node (node (node (lf 7158066364012550996100) (lf 1080959579020197934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 9298167925027583557696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16443482309) (lf 990902975072010314) (lf 16443482309) (lf 16443482309)) (node (lf 16577781975) (lf 846770192461004842) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 927847081589604368) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1004421473286946824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 129756465823826) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 1116998268757737496) (lf 3959660571) (lf 3959660571)) (node (lf 12953567392) (lf 122608700391460) (lf 12953567392) (lf 12953567392)) (node (lf 7047274567) (lf 747674507715854348) (lf 7047274567) (lf 7047274567)) (lf 3309875)) (node (node (lf 2214830105) (lf 7600923341861002149928) (lf 2214830105) (lf 2214830105)) (node (lf 14832722061) (lf 1004418177570586674) (lf 14832722061) (lf 14832722061)) (node (lf 8855513644349823500462) (lf 1062940778772611108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173))) (node (node (node (lf 13221601413) (lf 1008911880586788928) (lf 13221601413) (lf 13221601413)) (node (lf 7315169293) (lf 9298239990318203011150) (lf 7315169293) (lf 7315169293)) (node (lf 135804116164807) (lf 1062964968028889170) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933528) (lf 12616958008) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10035389081661512728584) (lf 1135024762163740688) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 67623924949035) (lf 12818939916) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 9127264264) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 107757508788280) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237069845) (lf 1117015860944044056) (lf 51129237069845) (lf 51129237069845)) (node (lf 127008023109831) (lf 134155384815652) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 118756651761676) (lf 132506789404841) (lf 132506789404841)) (lf 3522881)) (node (node (lf 319523) (lf 9298167911833444024360) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 120952655151160) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986913395) (lf 15570108452) (lf 7986913395) (lf 7986913395)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1135030262339436640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225878470707) (lf 9298276029010826690656) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288921) (lf 1099005867393450088) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 118759872987196) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 1008892084880637976) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 1062926485121916940) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1062924286098341896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7305793462074738245692) (lf 3293461) (lf 3293461))) (node (node (lf 103914654638221) (lf 8264979100320919928860) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047159879) (lf 1044928579018416170) (lf 7047159879) (lf 7047159879)) (node (lf 16846266603) (lf 972854491232206860) (lf 16846266603) (lf 16846266603)) (lf 3277139)) (node (node (lf 127005338443943) (lf 7600923349557583544374) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 107764957970500) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 1098987168514752548) (lf 68727597867109) (lf 68727597867109)) (lf 92369915805720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837761900606865448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 7896134310629814681664) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832787653) (lf 1004421477447696454) (lf 14832787653) (lf 14832787653)) (node (lf 2072821) (lf 846767994779959334) (lf 2072821) (lf 2072821))) (node (node (lf 11476770955) (lf 927833887449874448) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 882780300131205128) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 765686706262540296) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548160517701820) (lf 118760812511306) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12282159239) (lf 1008906378532012056) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1062930883168428052) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 8707836055084459556872) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 990907372917112912) (lf 3162407) (lf 3162407))) (node (node (lf 1826977) (lf 8264925063722461151272) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 14967046232) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 127553281785876) (lf 7584211023) (lf 7584211023)) (lf 3178861))) (node (node (node (lf 2483101701) (lf 927841589735833654) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 8043744299713359953998) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990910679371776148) (lf 1099000918181838922) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 66528440393785) (lf 8707709972986590625834) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222795) (lf 1116998268757737488) (lf 11745222795) (lf 11745222795)) (node (lf 31339772715033) (lf 1044909887320743944) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980386013) (lf 8560036922513145774088) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 129756868477016) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1080977167783411736) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 122609103093796) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 6936741460621285212172) (lf 16577798375) (lf 16577798375)) (lf 3211577)) (node (node (lf 2214797329) (lf 9298023796645367906344) (lf 2214797329) (lf 2214797329)) (node (lf 15906414733) (lf 1062972119552196658) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242088) (lf 972870983906312228) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375481))) (node (node (node (lf 2617319431) (lf 1008919577168183374) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 9150566962934502342742) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 990910671653404760) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905574121688) (lf 655416) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1812111379) (lf 1135026961187029008) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648923) (lf 1004410478438940684) (lf 103916399648923) (lf 103916399648923)) (node (lf 106389051217826615441096736) (lf 115457848393736) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 1062958370958917688) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 1135043453861691416) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 122606687027238) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 134149814779916) (lf 136904835899561) (lf 136904835899561)) (lf 3293509)) (node (node (lf 1400995) (lf 7084369475098456277038) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 134153237332024) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 108856349229092) (lf 7718199347) (lf 7718199347)) (lf 95668450910254))) (node (node (node (lf 22541666230281) (lf 100059182202896) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388627) (lf 1004379691844468744) (lf 12282388627) (lf 12282388627)) (node (lf 16711885015) (lf 76974940848136) (lf 16711885015) (lf 16711885015)) (node (lf 70926889558109) (lf 134153036005436) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1243008891927830546) (lf 819747494782369816) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 68723570860061) (lf 1004396185324437524) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 846751502105542664) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 1044938474622943292) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 8265006121918684200988) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047094341) (lf 516152) (lf 7047094341) (lf 7047094341)) (node (lf 16846250187) (lf 9932406804) (lf 16846250187) (lf 16846250187)) (lf 3424599)) (node (node (lf 127005875364007) (lf 9298023804341949300790) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404365078690807826) (lf 972885278027612228) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675405039932162148) (lf 1062968266563715108) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 119859854393368)))) (node (node (node (node (lf 1335429) (lf 1008898686447255592) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 9150512907644345892928) (lf 127554691580040) (lf 127554691580040)) (node (lf 14161584277) (lf 1044957722384859206) (lf 14161584277) (lf 14161584277)) (node (lf 8121147447) (lf 108863060230186) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 1134999473395925008) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 1004413776705437704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067548) (lf 882780298319003656) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056879) (lf 14093533264) (lf 1056879) (lf 1056879))) (node (node (lf 31337759301653) (lf 864793387331960856) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 122606686879780) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 747674506507878412) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 1044956066809086032) (lf 3375405) (lf 3375405))) (node (node (lf 1826971) (lf 8264961092519480180776) (lf 1826971) (lf 1826971)) (node (lf 14698504331) (lf 15839256684) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 1062930883168108564) (lf 16175194343) (lf 16175194343)) (lf 3342701))) (node (node (node (lf 4630618117) (lf 864793393975787578) (lf 4630618117) (lf 4630618117)) (node (lf 4093992997) (lf 9298122896727891165262) (lf 4093992997) (lf 4093992997)) (node (lf 1098999269854576788) (lf 127558314950736) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66527500640313) (lf 1044928579018293290) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 1008919572671741968) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023593) (lf 1098983321566609416) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810589) (lf 6936741458422261956616) (lf 1810589) (lf 1810589)) (node (lf 1126035162746568894) (lf 129757942218856) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 14698127515) (lf 1008923970718318616) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 122609640030244) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 97865930522636) (lf 16040911015) (lf 16040911015)) (lf 3473723)) (node (node (lf 6509830161) (lf 8265105207707556298792) (lf 6509830161) (lf 6509830161)) (node (lf 129755929673868) (lf 108864469516344) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380161132188991568) (lf 12616957988) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1008923975214694486) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 9298167937122211463254) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 1062968266563772504) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 15570108472) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1117024657037197328) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 76972189941772) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709958095064) (lf 129751499767816) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375377) (lf 115454224498744) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663780156267462668) (lf 8855193845887406506012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489704943750) (lf 1004418176765280294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 891789696731381772) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162443)) (node (node (lf 10773348921001831055364) (lf 8265006131814288850990) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465169) (lf 1004418178241675324) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 118753161838628) (lf 16443662515) (lf 16443662515)) (lf 95668450738192))) (node (node (node (lf 79790579942186610048679940) (lf 136347495104528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 133602945163411) (lf 105012487553032) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 7748263089678137262088) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 118760409858116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312403) (lf 981877083783626776) (lf 10537312403) (lf 10537312403)) (node (lf 8389107741) (lf 122605479067668) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1062957271447371844) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615890572) (lf 8043708243428550230044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7046995977) (lf 13154902084) (lf 7046995977) (lf 7046995977)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613)) (lf 3293533)) (node (node (lf 8486322021408760414342) (lf 8855446061760190873654) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16309215443) (lf 1044957722250641476) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 6936741474914936373286) (lf 16712114419) (lf 16712114419)) (lf 136350381572120)))) (node (node (node (node (lf 1335431) (lf 864786796906020910) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 8855419045659984740416) (lf 3959808043) (lf 3959808043)) (node (lf 14832836757) (lf 122609103142986) (lf 14832836757) (lf 14832836757)) (node (lf 16712130775) (lf 127554758180906) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 1116992771199516688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855784546461073558) (lf 945830694914506760) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709890977949) (lf 972852292208590856) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 15838576720) (lf 974959) (lf 974959))) (node (node (lf 48929945329673) (lf 927847081589604376) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 122607492284452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 76971182948364) (lf 16443613413) (lf 16443613413)) (lf 3457327)) (node (node (lf 1564815) (lf 7084387486198430908456) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 1004406082942500914) (lf 14832722117) (lf 14832722117)) (node (lf 16040943791) (lf 11140382756) (lf 16040943791) (lf 16040943791)) (lf 3506545))) (node (node (node (lf 9463472261) (lf 1008908582051905594) (lf 9463472261) (lf 9463472261)) (node (lf 7315365931) (lf 8855446074954330406990) (lf 7315365931) (lf 7315365931)) (node (lf 103367511432038939215052822) (lf 1004421478253002834) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 103366038880306) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44531361882121) (lf 981902372551442448) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308769138242289688) (lf 122604942032908) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778327) (lf 7748398197666958622728) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 972875381953134642) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 1008926169741606936) (lf 14698111115) (lf 14698111115)) (node (lf 1613957) (lf 122610311200804) (lf 1613957) (lf 1613957)) (node (lf 9076870068535266164902) (lf 108861046964236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 15101075617) (lf 8855419032465845207080) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 14965932088) (lf 1695823) (lf 1695823)) (node (lf 16175186156) (lf 655396) (lf 16175186156) (lf 16175186156)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1008926176385433690) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 9298167939321234718810) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901719) (lf 1044957723861254236) (lf 8120901719) (lf 8120901719)) (node (lf 16980598971) (lf 108864268189756) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 837755296490422296) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 972854491702034444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 891787497708126216) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 1062964968028782648) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186381) (lf 8264961085922410414108) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294601) (lf 1099000915765919782) (lf 4765294601) (lf 4765294601)) (node (lf 1925227) (lf 990868890009927692) (lf 1925227) (lf 1925227)) (lf 3359055)) (node (node (lf 56628540203047) (lf 8265105211006091182126) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096337) (lf 891820484734795844) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 103359462211620) (lf 16846315699) (lf 16846315699)) (lf 119857706909712))) (node (node (node (lf 92368171745412) (lf 927827290380009488) (lf 92368171745412) (lf 92368171745412)) (node (lf 16443138197) (lf 1004396184519131144) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675210) (lf 666607514057605128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 134153572876356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537312389) (lf 1134999473395925016) (lf 10537312389) (lf 10537312389)) (node (lf 16980091067) (lf 909808494965243924) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 7748542312855034740744) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 1044943972181082182) (lf 3473695) (lf 3473695))) (node (node (lf 778267) (lf 8265123215508996046876) (lf 778267) (lf 778267)) (node (lf 7047159817) (lf 14966898758) (lf 7047159817) (lf 7047159817)) (node (lf 16175177963) (lf 9932570644) (lf 16175177963) (lf 16175177963)) (lf 3490145)) (node (node (lf 22542605918217) (lf 7600923351756606799930) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309182611) (lf 909835982755938374) (lf 16309182611) (lf 16309182611)) (node (lf 2007283) (lf 11140726822) (lf 2007283) (lf 2007283)) (lf 837759151358033948))))) (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 8265105217603160948794) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564352197) (lf 1004418178912763974) (lf 14564352197) (lf 14564352197)) (node (lf 2040053) (lf 990883183661088806) (lf 2040053) (lf 2040053))) (node (node (lf 5033517067) (lf 1134992876326060048) (lf 5033517067) (lf 5033517067)) (node (lf 16376021140) (lf 105012487716872) (lf 16376021140) (lf 16376021140)) (node (lf 1810525) (lf 666607517010395144) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 129755660517446) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5838921751) (lf 864791188308672536) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 972858889748545556) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1044909887320621064) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 945866977925791818) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 9298167905236374257692) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 14094426194) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 115458653700116) (lf 16980484325) (lf 16980484325)) (lf 3260771))) (node (node (node (lf 1089541) (lf 1116988376039227438) (lf 1089541) (lf 1089541)) (node (lf 102816082649227) (lf 9150666030031676768320) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832672917) (lf 1044957722653294666) (lf 14832672917) (lf 14832672917)) (node (lf 16577781943) (lf 972870983906426922) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 981890277923356688) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 990896930509520904) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843421) (lf 91268592222216) (lf 1843421) (lf 1843421)) (node (lf 2056415) (lf 134154512400466) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 1135012667535654936) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 108864469516324) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 6936723446222775697420) (lf 7047274535) (lf 7047274535)) (lf 3326259)) (node (node (lf 2214830097) (lf 8265006128515753967656) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 972882534818578482) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 11408850980) (lf 1974385) (lf 1974385)) (lf 3309941))) (node (node (node (lf 13221666949) (lf 1080969474624847936) (lf 13221666949) (lf 13221666949)) (node (lf 7315365901) (lf 9298276019115222040654) (lf 7315365901) (lf 7315365901)) (node (lf 118211661586583) (lf 1062972121699680338) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437736) (lf 13153894456) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10035389081661512712200) (lf 1008926169741606928) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 94905178124558541550665754) (lf 1004400582834143244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 107761266884616) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 1044942872669356088) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 1135030259721961496) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 12819152934) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915945) (lf 120955675049996) (lf 136904835915945) (lf 136904835915945)) (lf 3547567)) (node (node (lf 352291) (lf 9150666016837537234984) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 127558314950712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 15838576676) (lf 8255348851) (lf 8255348851)) (lf 3473791))) (node (node (node (lf 1122313) (lf 1135043456478969976) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 9298276037806919712880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769369) (lf 5460866824533992112136) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 1080949679992307736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 105013292859412) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1098953083654176776) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 882808886426894396) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682637) (lf 8855274910680699322396) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973270537) (lf 1044957720505810986) (lf 5973270537) (lf 5973270537)) (node (lf 15906726091) (lf 1044912086343876620) (lf 15906726091) (lf 15906726091)) (lf 3293523)) (node (node (lf 100616656707719) (lf 8265006136212335362102) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026216531) (lf 122608700489796) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 115454224498724) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 95668450738200)))) (node (node (node (node (lf 1106053) (lf 864783498371137576) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 8043708263219759530048) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443482323) (lf 990900776048754758) (lf 16443482323) (lf 16443482323)) (node (lf 2007269) (lf 11408965674) (lf 2007269) (lf 2007269))) (node (node (lf 13624254603) (lf 1008898681950502928) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 1004410478170505224) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 9127100424) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139544861982818492) (lf 120959835799626) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14429642887) (lf 1080963973643681816) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 1062972117538930708) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 8560280116893024223240) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 1062964968028782672) (lf 3211559) (lf 3211559))) (node (node (lf 1269911) (lf 9297942731852075089960) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 14967079004) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 129752305074196) (lf 7584210991) (lf 7584210991)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 1008906383028650038) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 8265105228598277226574) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269854691476) (lf 122609640030288) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 66528306077785) (lf 882798990822244394) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706443) (lf 1135012667535654928) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 1044957718224109576) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304989) (lf 8707610875103090622472) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 134154915053656) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 1117005965339246616) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 12818448420) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 765688907835981836) (lf 15638257863) (lf 15638257863)) (lf 3277113)) (node (node (lf 4362346521) (lf 8265069178910537269288) (lf 4362346521) (lf 4362346521)) (node (lf 15906611341) (lf 1099000916571226162) (lf 15906611341) (lf 15906611341)) (node (lf 13577312605488510992464) (lf 990885382684229668) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424633))) (node (node (node (lf 4764803079) (lf 1008919579315667022) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 9298140915524447191126) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 1004423677678944344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 14093533240) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1080987063388209168) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 891789698409218060) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 118756383326216) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 1098987168514752568) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 6420223628153316507676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 963883583311200390) (lf 1004410480183771174) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 6936777489418304241676) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)) (node (node (lf 1466531) (lf 9150404811357684154414) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 134155384815672) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 111055640920100) (lf 16577896691) (lf 16577896691)) (lf 10938941456))) (node (node (node (lf 1677860873) (lf 105557411430416) (lf 1677860873) (lf 1677860873)) (node (lf 16308953267) (lf 860268901815189512) (lf 16308953267) (lf 16308953267)) (node (lf 136904298930391) (lf 630578718380752904) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329366109) (lf 108864805060676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1243006692703223812) (lf 864783491727163416) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362575901) (lf 12819005460) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 8560136001704948105224) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 891820483728162884) (lf 3391773) (lf 3391773))) (node (node (lf 8117288054694580748428) (lf 8855301932278463594524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436383241) (lf 1564728) (lf 5436383241) (lf 5436383241)) (node (lf 16846250155) (lf 81367618846740) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 6715398561535624495238) (lf 8265069186607118663734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512451469747699730) (lf 1004421477313478724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407238955417700) (lf 1044956066809085988) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 123156241842200)))) (node (node (node (node (lf 1597573) (lf 1134999476013858856) (lf 1597573) (lf 1597573)) (node (lf 127554691580040) (lf 9298086860234290741312) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443400341) (lf 1062958370959122502) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 11409162282) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 1008901980485435408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730988573316399126) (lf 105012487913480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 909801896485879816) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 14496235600) (lf 1056863) (lf 1056863))) (node (node (lf 48929945346069) (lf 1008908577555300376) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 122606955348004) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9395535884) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 1098999263142838352) (lf 3391789) (lf 3391789))) (node (node (lf 1237135) (lf 8855256902879259574312) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 15839518828) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 990873288056635412) (lf 16175194319) (lf 16175194319)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 927843788759089210) (lf 2483200005) (lf 2483200005)) (node (lf 2885984269) (lf 8265123242996786741326) (lf 2885984269) (lf 2885984269)) (node (lf 1761367) (lf 129757338239056) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 1062942977796210730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927837190347636870) (lf 1080977167783411728) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023577) (lf 1099000913752653832) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 7231889363602151653384) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 134155988795496) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 1080981565829988376) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 118760074313764) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 9395699724) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 6510092321) (lf 8855401018067335692328) (lf 6510092321) (lf 6510092321)) (node (lf 129757137682572) (lf 122608834625592) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507192107241) (lf 13153894436) (lf 132507192107241) (lf 132507192107241)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1008923977362178134) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 9298239994716249522262) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510288983) (lf 1062972122102333528) (lf 6510288983) (lf 6510288983)) (node (lf 16980599027) (lf 15838576696) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1135039055815114768) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 122604942393356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764448) (lf 134149546344456) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408145) (lf 120952453726264) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 9150341751067296202780) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5436399685) (lf 1004421475300212774) (lf 5436399685) (lf 5436399685)) (node (lf 1117020816129425576) (lf 76971183112204) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363)) (node (node (lf 1368103) (lf 8855301942174068244526) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 972880879981101116) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 120952453529636) (lf 16577880275) (lf 16577880275)) (lf 102265520603152))) (node (node (node (lf 92368171745412) (lf 138546786795536) (lf 92368171745412) (lf 92368171745412)) (node (lf 8929061901273685835922) (lf 74773166325768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 8117197971152999383048) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 120959433146436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312403) (lf 1008898681950502936) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 1004410478975811604) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 8707836088069808390212) (lf 3359007) (lf 3359007))) (node (node (lf 270363) (lf 8265069172313467502620) (lf 270363) (lf 270363)) (node (lf 7047159889) (lf 13154115652) (lf 7047159889) (lf 7047159889)) (node (lf 8389533805) (lf 93468420816916) (lf 8389533805) (lf 8389533805)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 1062957271447494724) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 11140530214) (lf 16712114419) (lf 16712114419)) (lf 138549404860440)))) (node (node (node (node (lf 1597575) (lf 927837191689322542) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 9150566950839874437184) (lf 7181033515) (lf 7181033515)) (node (lf 16443449541) (lf 945866978798223434) (lf 16443449541) (lf 16443449541)) (node (lf 16712130743) (lf 129753781469226) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246859) (lf 864793387331960848) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974220161190) (lf 1004418174752014344) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810651) (lf 990866690986508296) (lf 1810651) (lf 1810651)) (node (lf 974943) (lf 16375513168) (lf 974943) (lf 974943))) (node (node (lf 48932092846101) (lf 981890277923356696) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 14965735460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 972854491231846412) (lf 15906676933) (lf 15906676933)) (lf 3506479)) (node (node (lf 1826959) (lf 8264979106917989695528) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 1004410480989077554) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 91263223513124) (lf 16040911055) (lf 16040911055)) (lf 3539313))) (node (node (node (lf 10000343173) (lf 1080966176089964602) (lf 10000343173) (lf 10000343173)) (node (lf 7315218445) (lf 9150593980134220103758) (lf 7315218445) (lf 7315218445)) (node (lf 119311441748167) (lf 990907373118521426) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 11946033202) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44532435656717) (lf 1008923970718318608) (lf 44532435656717) (lf 44532435656717)) (node (lf 1531963) (lf 1004393985764278284) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 8117333079141820743688) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7969939293626715226162) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 1117012562409111576) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 127556167467044) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 111060070252556) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 123158188531868) (lf 9150566937645734903848) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535523139655) (lf 122609640030264) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175186152) (lf 14093533220) (lf 16175186152) (lf 16175186152)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 1080983768276009050) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 9298239996915272777818) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 1062970465587028060) (lf 5973401625) (lf 5973401625)) (node (lf 16846315739) (lf 111063291478076) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 864776894657298456) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1004421473555382284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 74772159856648) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 1062968266563715128) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730843) (lf 9150404801462079504412) (lf 121508719730843) (lf 121508719730843)) (node (lf 5973352519) (lf 12819185706) (lf 5973352519) (lf 5973352519)) (node (lf 7315742795) (lf 1062926485121597452) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 88859811120682653817520134) (lf 8265123225404600696878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223377) (lf 1004411581708681284) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 990895278289027108) (lf 16309182643) (lf 16309182643)) (lf 123156241842192))) (node (node (node (lf 11275411590) (lf 981870486713761808) (lf 11275411590) (lf 11275411590)) (node (lf 16443220117) (lf 12818907144) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 6272559592575707807752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 13288210502) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286293) (lf 819750793317302296) (lf 1286293) (lf 1286293)) (node (lf 12953559197) (lf 1004413777510744084) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 8117477194329896861704) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 7969939304621831503942) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 8855419025868775440412) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 655423) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 103364025614356) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 57727112241189) (lf 8265006138411358617658) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 1004413780866187334) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 127554489745446) (lf 139104933028069) (lf 139104933028069)) (lf 864780749122306076))))) (node (node (node (node (node (lf 155655) (lf 783718705078321192) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 8855446063959214129210) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443449555) (lf 972886383981690950) (lf 16443449555) (lf 16443449555)) (node (lf 16980549861) (lf 1044926379994841126) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 819747494782369808) (lf 9597722763) (lf 9597722763)) (node (lf 134153036513428) (lf 122604673761288) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057755) (lf 8707529810309797806088) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703804) (lf 134153707094086) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12282159251) (lf 927841584031383576) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 1004421474092253204) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1062924286098538504) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 972888576092667978) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 9298239962830412316700) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 14497079384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 118757188632596) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309923))) (node (node (node (lf 872488965) (lf 1135002774548742190) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 9298239982621621616704) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443285653) (lf 1062960569982378058) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 1062942977796014122) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 1008911876090232848) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558553) (lf 990866691188293640) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 747672308692598792) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 120960775323736) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 963883575726948376) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 108858027065380) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 8707610877302113878028) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 4362346525) (lf 8855301938875533361192) (lf 4362346525) (lf 4362346525)) (node (lf 15906611397) (lf 1004421476105519154) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695761) (lf 846770192460890148) (lf 62129722695761) (lf 62129722695761)) (lf 3342709))) (node (node (node (lf 882786900221427845) (lf 1135012670153392192) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1351139265865924620) (lf 8265123247394833252438) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 135804116066455) (lf 1098993770618060882) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708437720) (lf 13288128568) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1204243) (lf 1080983764853276688) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 122604942196748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 108857020432440) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 1117024657037197336) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173319) (lf 14966636582) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803301) (lf 127552744914956) (lf 136905372803301) (lf 136905372803301)) (lf 3178821)) (node (node (lf 417827) (lf 9298239969427482083368) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 129749620613176) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 16375513124) (lf 7852679251) (lf 7852679251)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 85763786211344) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 118760074371160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 630578717038575624) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 127555966140476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 1116978477548142616) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 122605478903828) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 7231970428395444469768) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 8560172059089269456956) (lf 3375385) (lf 3375385))) (node (node (lf 121508719763613) (lf 9297996768450533867548) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047012361) (lf 1062972119015325738) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 1062926485121794060) (lf 15906726059) (lf 15906726059)) (lf 3342675)) (node (node (lf 127005875314855) (lf 8855301946572114755638) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618214931) (lf 945863680263340100) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 127550328799268) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 102265520603160)))) (node (node (node (node (lf 1138821) (lf 963862690173468712) (lf 1138821) (lf 1138821)) (node (lf 11342758024) (lf 8265069192104676802624) (lf 11342758024) (lf 11342758024)) (node (lf 14832787605) (lf 1004423676470984774) (lf 14832787605) (lf 14832787605)) (node (lf 2023543) (lf 103365502009386) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1080956277062172688) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 891817738707189768) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846489067610) (lf 74770549080072) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056891) (lf 129755928952906) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 1116992771199516696) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1098983322371915796) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 8707854069482969071624) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 990910671452045392) (lf 3260711) (lf 3260711))) (node (node (lf 1269903) (lf 7084369471799921393704) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 15570821224) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119)) (lf 3260781))) (node (node (node (lf 1409392645) (lf 1080963977066709046) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 8855401038958056620110) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1098997070428668052) (lf 118760074313808) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66528306077753) (lf 8560172049193664806954) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 963883575726948368) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 1062924286098661384) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 93467615510536) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 129757136912476) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 1135020364117164056) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 14965932068) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 7969759128750899150860) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 6509830169) (lf 9150512894450206359592) (lf 6509830169) (lf 6509830169)) (node (lf 129757137682628) (lf 107764957872184) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577380161132323242064) (lf 11945787428) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 1080977171206242382) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 8855446079352376918102) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 1044953867785855064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 14496235576) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 1117015860944044048) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 1004411577950584844) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 120955406614536) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 111056043720760) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 6862945485923151052828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035941177349128326) (lf 1004411579695415334) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 8707664920497642422284) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260743)) (node (node (lf 2751766533) (lf 8855274920576303972398) (lf 2751766533) (lf 2751766533)) (node (lf 6510223439) (lf 1004410481660166204) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 5369167908) (lf 16846332147) (lf 16846332147)) (lf 89620666875920))) (node (node (node (lf 2751602697) (lf 123151744958480) (lf 2751602697) (lf 2751602697)) (node (lf 16308986035) (lf 666607518017028104) (lf 16308986035) (lf 16308986035)) (node (lf 16711950553) (lf 6936606350433440595976) (lf 16711950553) (lf 16711950553)) (node (lf 68727329366077) (lf 13153992772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891726479364) (lf 927833887449874456) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8389140541) (lf 14966489108) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 8560181070686570725444) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939732) (lf 9150449837458353291292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047159877) (lf 1826872) (lf 7047159877) (lf 7047159877)) (node (lf 15772246187) (lf 81369229459476) (lf 15772246187) (lf 15772246187)) (lf 3244381)) (node (node (lf 8486322024707362447522) (lf 9150512902146787754038) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668770955282) (lf 990899676537126980) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407239156768868) (lf 1099008059235991588) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 123158389325848)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 8043744292016778559552) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832836805) (lf 1062972120894373958) (lf 14832836805) (lf 14832836805)) (node (lf 16712130803) (lf 118758665027626) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 1080959575597105168) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 122604673957896) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 74772159692808) (lf 15101305051) (lf 15101305051)) (node (lf 1056831) (lf 14764703824) (lf 1056831) (lf 1056831))) (node (node (lf 31338296188949) (lf 1116994970222805016) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806208975238779568160) (lf 1564708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 76969572335628) (lf 16443580645) (lf 16443580645)) (node (lf 3457325) (lf 9003074072938827055186) (lf 3457325) (lf 3457325))) (node (node (lf 1564823) (lf 9150404808059149271080) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 16376127604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 1062930883168305172) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 963872585778118714) (lf 4630683653) (lf 4630683653)) (node (lf 7315218469) (lf 9150566958536455831630) (lf 7315218469) (lf 7315218469)) (node (lf 48934106587207) (lf 134155384815696) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 8707836073776157229098) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9346855575561) (lf 1117005965339246608) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279021593) (lf 666609717040283660) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 7453250292487068925960) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 134156257230956) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 1117010363385823256) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 118753631862820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 103363488743436) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 12953329821) (lf 9150548923247225389096) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 122609103093816) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507124990184) (lf 13288128548) (lf 132507124990184) (lf 132507124990184)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1080981569252753494) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 8855446081551400173658) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769431) (lf 1099000919121363032) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 16375513144) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1135043453861691408) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 945832893937762316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958095008) (lf 846751500763332616) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457297) (lf 127550328799288) (lf 3457297) (lf 3457297))) (node (node (lf 86322065875085) (lf 9297915703657241051164) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973270597) (lf 1004423674323501094) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465768) (lf 945832893065134092) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260747)) (node (node (lf 30239321546759) (lf 9150449847353957941294) (lf 30239321546759) (lf 30239321546759)) (node (lf 53331750412305) (lf 1004423675799896124) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 127550328602660) (lf 16577880243) (lf 16577880243)) (lf 105564055535632))) (node (node (node (lf 9195012228) (lf 837755296490422288) (lf 9195012228) (lf 9195012228)) (node (lf 12685041813) (lf 122604673597448) (lf 12685041813) (lf 12685041813)) (node (lf 51133398212635) (lf 8707493781512778776584) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 127556503011396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220755) (lf 1080956277062172696) (lf 1220755) (lf 1220755)) (node (lf 106115557187741) (lf 891817739512496148) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 891787498379329544) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 7969903275824812474438) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 8043744272225569259548) (lf 778273) (lf 778273)) (node (lf 5973352457) (lf 14966882372) (lf 5973352457) (lf 5973352457)) (node (lf 13429788193594314408036) (lf 765693304271880212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408225)) (node (node (lf 1384489) (lf 9298167919530025418806) (lf 1384489) (lf 1384489)) (node (lf 16309248211) (lf 1062972120760156228) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 103365233573926) (lf 16980549875) (lf 16980549875)) (lf 756694358065217564)))) (node (node (node (node (lf 1204363) (lf 981880387217866798) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 8855446067257749012544) (lf 3959775243) (lf 3959775243)) (node (lf 14564237461) (lf 972888576562495562) (lf 14564237461) (lf 14564237461)) (node (lf 16577880279) (lf 134151828045866) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246853) (lf 1080966172666970128) (lf 10537246853) (lf 10537246853)) (node (lf 1107989974220161174) (lf 972882532000006152) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 1044909887320260616) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 118761349382226) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846089) (lf 1008911876090232856) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953567420) (lf 107764957872164) (lf 12953567420) (lf 12953567420)) (node (lf 16443547845) (lf 990868890009763852) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 8191210140627507527822) (lf 9150422822457658785832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 1004411580500721714) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 990883183660941348) (lf 16040911023) (lf 16040911023)) (lf 3178869))) (node (node (node (lf 13221568645) (lf 1135009371618508858) (lf 13221568645) (lf 13221568645)) (node (lf 4093943821) (lf 9298167932724164952142) (lf 4093943821) (lf 4093943821)) (node (lf 135804250415303) (lf 1044950569250971730) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 120958225186866) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10035172900632860393480) (lf 1080981565829988368) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 860280996711710732) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 8560054936911655288840) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 882808885621522488) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 1135026961187029016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5839118407) (lf 127550328922148) (lf 5839118407) (lf 5839118407)) (node (lf 8121098345) (lf 9395896332) (lf 8121098345) (lf 8121098345)) (lf 3473729)) (node (node (lf 1335331) (lf 8855446054063609479208) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929465358) (lf 118760074313784) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175169768) (lf 14496235556) (lf 16175169768) (lf 16175169768)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 1080987066810892384) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 9298276025712291807322) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 1062977062656868447) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315707) (lf 12617121852) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 927827290380009496) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1044912086343999500) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 990866690986672136) (lf 942183) (lf 942183)) (node (lf 3227925) (lf 1044956066809086008) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 7084387479601361141788) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047094343) (lf 122606955462698) (lf 7047094343) (lf 7047094343)) (node (lf 7181262891) (lf 8117414146134136815628) (lf 7181262891) (lf 7181262891)) (lf 3162451)) (node (node (lf 100617059377319) (lf 8855446057362144362542) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 909834883244310596) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 107757508788260) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131952334995472))) (node (node (node (lf 11275411588) (lf 1008892084880637968) (lf 11275411588) (lf 11275411588)) (node (lf 12617924756) (lf 9127583752) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029675162) (lf 81372987424776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 118760544075846) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1220741) (lf 864786790262095896) (lf 1220741) (lf 1220741)) (node (lf 16980123837) (lf 122605479264276) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 8707773004689676255240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 9002956972751445442630) (lf 3178789) (lf 3178789))) (node (node (lf 778255) (lf 9150566931048665137180) (lf 778255) (lf 778255)) (node (lf 58829979639883) (lf 1564752) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 108861583835156) (lf 139104396091621) (lf 139104396091621)) (lf 3162467)) (node (node (lf 31338833174537) (lf 8855301948771138011194) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 108864469598278) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582645) (lf 129753513033766) (lf 16980582645) (lf 16980582645)) (lf 927831143905607708))))) (node (node (node (node (node (lf 155659) (lf 819747502097350696) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 9298239979323086733370) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564352149) (lf 972886377539240006) (lf 14564352149) (lf 14564352149)) (node (lf 16980549861) (lf 1062940778772758566) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403029131) (lf 864783491727163408) (lf 10403029131) (lf 10403029131)) (node (lf 16376103060) (lf 882810539452432392) (lf 16376103060) (lf 16376103060)) (node (lf 53332555816989) (lf 747672307484622856) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548161054572732) (lf 13556645962) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642899) (lf 981884780365135896) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 1044957719029415956) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 8707809033486695284744) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 972892974139195472) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 9298275991627431346204) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 14496292952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 120956211920916) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 837769597188259894) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 9298276011418640646208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098999269854691524) (lf 1062972121162809418) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2039929) (lf 8117414162626811232298) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 1080969471201902608) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 1004423672310235144) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 6936723444023752441864) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 127557845188696) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 1008919572671741976) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 122608834625572) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 93467883945996) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 6509830173) (lf 9150449844055423057960) (lf 6509830173) (lf 6509830173)) (node (lf 14832672909) (lf 1044957721042681906) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279995991999184976) (lf 93463857414180) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3252619))) (node (node (node (lf 1105927) (lf 981897979403911246) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8855419057754612645974) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 1099000918718709842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905708339416) (lf 13556596792) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1543675923) (lf 1117012562409111568) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648939) (lf 882782499154460684) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800657) (lf 9127460872) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260675) (lf 1044943972181000248) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 1135039055815114776) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044231) (lf 1004400584578973734) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 129751768203276) (lf 132506789388457) (lf 132506789388457)) (lf 3260741)) (node (node (lf 1368227) (lf 9298275998224501112872) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 129757338239032) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 103358120001572) (lf 7852679219) (lf 7852679219)) (lf 92369916026920))) (node (node (node (lf 13745036271621) (lf 92361661284368) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856883) (lf 127558314950719) (lf 12550856883) (lf 12550856883)) (node (lf 15101272279) (lf 6272523563778688778248) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 129754989428796) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 1134992876326060056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389107771) (lf 1004393986301149204) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 7305757404690416893960) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 891816085681651772) (lf 3424537) (lf 3424537))) (node (node (lf 103914386137229) (lf 7600923335263932383260) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973352517) (lf 12819251250) (lf 5973352517) (lf 5973352517)) (node (lf 16040943787) (lf 8707836057283482812428) (lf 16040943787) (lf 16040943787)) (lf 3359063)) (node (node (lf 100617059360903) (lf 9150449851752004452406) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421186) (lf 1004418178778546244) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407239156768882) (lf 129749620490276) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 119857706909720)))) (node (node (node (node (lf 1204357) (lf 981877088682983464) (lf 1204357) (lf 1204357)) (node (lf 15570641062) (lf 8855365002464456196160) (lf 15570641062) (lf 15570641062)) (node (lf 16443400389) (lf 1044943972181205062) (lf 16443400389) (lf 16443400389)) (node (lf 8121147479) (lf 107763548586026) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 1116985074618007568) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 1004411577682149384) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567305453124927516) (lf 846751500763168776) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056887) (lf 134153975529546) (lf 1056887) (lf 1056887))) (node (node (lf 963870385950048390) (lf 1135007169977434136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 1099000914557960212) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 81373255860236) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1062968266563715152) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 7600878305864728363048) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 15570108511) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 81369229623316) (lf 16175194347) (lf 16175194347)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 1135007172595253302) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 9150548944137946316878) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269451923604) (lf 122610042732624) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528305946681) (lf 891806190077001770) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706439) (lf 981897974504865808) (lf 13892706439) (lf 13892706439)) (node (lf 35737953443865) (lf 1062972116733624328) (lf 35737953443865) (lf 35737953443865)) (node (lf 2072797) (lf 765686707202113544) (lf 2072797) (lf 2072797)) (node (lf 1958079) (lf 134155183489116) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 981902372551442456) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 115455096930340) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8117333081340843999244) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 4362346513) (lf 9298086847040151207976) (lf 4362346513) (lf 4362346513)) (node (lf 120959836651660) (lf 122608700391480) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132323209296) (lf 458788) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 1135020366734786638) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 9150593984532266614870) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 1044957723592818776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 14764703800) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1135030259721961488) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 909804096918732812) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471083827036192) (lf 127552476479496) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293453) (lf 972888576092618808) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 7084306414808068325404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575395639430) (lf 1004413778718703654) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 846753699786588172) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663)) (node (node (lf 6778331173) (lf 7600923345159537033262) (lf 6778331173) (lf 6778331173)) (node (lf 7583965263) (lf 1004413780195098684) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 115454224302116) (lf 16443662547) (lf 16443662547)) (lf 92369915805712))) (node (node (node (lf 2751668233) (lf 131948911722512) (lf 2751668233) (lf 2751668233)) (node (lf 16308920467) (lf 1004384089891045384) (lf 16308920467) (lf 16308920467)) (node (lf 136354476007638) (lf 630578719991365640) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329235005) (lf 115461874925636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243008891927830532) (lf 963862685005709336) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 68723839311901) (lf 1004400583371014164) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 882780299124572168) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 1044942872669454404) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973254153) (lf 12819333180) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234301610) (lf 972858889278357524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277149)) (node (node (lf 8486285992611741450374) (lf 8265123229802647207990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 1044942872669577284) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 93469628776486) (lf 139104933028083) (lf 139104933028083)) (lf 131952334995480)))) (node (node (node (node (lf 1204359) (lf 837765199141748782) (lf 1204359) (lf 1204359)) (node (lf 15570641032) (lf 8265123235300205346880) (lf 15570641032) (lf 15570641032)) (node (lf 16443482329) (lf 1099000917913403462) (lf 16443482329) (lf 16443482329)) (node (lf 16712130791) (lf 120957688315946) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946296333) (lf 864791188308672528) (lf 1946296333) (lf 1946296333)) (node (lf 135801968418983) (lf 945860934235734024) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 945830694041714696) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 15570108496) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 1135009369000722456) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 1826852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 846753699786424332) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 9003074076237361938520) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 9297978760649094119464) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 16375513183) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 765703198936973348) (lf 16040943823) (lf 16040943823)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 981886984287633466) (lf 4630814725) (lf 4630814725)) (node (lf 4093992973) (lf 9298140911126400680014) (lf 4093992973) (lf 4093992973)) (node (lf 103366625961301253300994070) (lf 972892974609006674) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445145505848) (lf 11945836594) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898509) (lf 1135020364117164048) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308765289750265880) (lf 1004384090159480844) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778331) (lf 765686708812726280) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 846774590507515954) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627467) (lf 1135024762163740696) (lf 12550627467) (lf 12550627467)) (node (lf 1876165) (lf 122610042732580) (lf 1876165) (lf 1876165)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 15100813469) (lf 8265123222106065813544) (lf 15100813469) (lf 15100813469)) (node (lf 129757137633420) (lf 12818448440) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507124990184) (lf 13556596772) (lf 132507124990184) (lf 132507124990184)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1008926174237950042) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 9150593986731289870426) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348761) (lf 1044956066809110620) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 107764756545596) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 819740897712504856) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1004418175020449804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958062240) (lf 882780298319167496) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490065) (lf 129749620490296) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186389) (lf 7084369465202851627036) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047012421) (lf 1044957720237375526) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621449384) (lf 972854491232010252) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342667)) (node (node (lf 56628540153895) (lf 8265069182209072152622) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434513) (lf 891820491177246788) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 129749620293668) (lf 16846315731) (lf 16846315731)) (lf 113260637044752))) (node (node (node (lf 92368171745412) (lf 864776894657298448) (lf 92368171745412) (lf 92368171745412)) (node (lf 16443220147) (lf 1004393985495842824) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357895706) (lf 9002641686692668473352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 129755526299716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537312389) (lf 1116985074618007576) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 1004411578487455764) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 8560181037701221892104) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 972886377069412422) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 8265105201110486532124) (lf 221199) (lf 221199)) (node (lf 7047094281) (lf 13289119814) (lf 7047094281) (lf 7047094281)) (node (lf 139104396091627) (lf 97866467393556) (lf 139104396091627) (lf 139104396091627)) (lf 3473761)) (node (node (lf 31338833174565) (lf 9150666024534118629430) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698569875) (lf 1099000917779185732) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 108862791794726) (lf 16980549875) (lf 16980549875)) (lf 783715955829489692)))) (node (node (node (node (lf 1335435) (lf 1008901984982138926) (lf 1335435) (lf 1335435)) (node (lf 7181131819) (lf 9150593972437638709312) (lf 7181131819) (lf 7181131819)) (node (lf 16443449493) (lf 1004421477716131914) (lf 16443449493) (lf 16443449493)) (node (lf 16577880247) (lf 6936777505910978658346) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771370446980) (lf 1135009369000722448) (lf 85771370446980) (lf 85771370446980)) (node (lf 1107989974220062870) (lf 972852292678778888) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353243) (lf 1062924286098178056) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 120960372670546) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210760) (lf 1080969471201902616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115624304800) (lf 107758515421220) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 1318945) (lf 9297996775047603634216) (lf 1318945) (lf 1318945)) (node (lf 15906611403) (lf 945860937054306354) (lf 15906611403) (lf 15906611403)) (node (lf 16040714415) (lf 1044926379994693668) (lf 16040714415) (lf 16040714415)) (lf 3228021))) (node (node (node (lf 10000375941) (lf 981890282822516800) (lf 10000375941) (lf 10000375941)) (node (lf 7315365925) (lf 9150666037728258162766) (lf 7315365925) (lf 7315365925)) (node (lf 119311441649815) (lf 1044957723190165586) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 129754318340146) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10035389081661512728588) (lf 1117010363385823248) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 32439015923739) (lf 765688908842614796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 8707628889501600137224) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 945859281344233528) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 1080987063388209176) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 129749620613156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 115458116829196) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 303139) (lf 9150593959243499175976) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 122610042732600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 14764703780) (lf 1990771) (lf 1990771)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 1117015863829921888) (lf 13356032135) (lf 13356032135)) (node (lf 32439284424723) (lf 9298240000213807661152) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967257) (lf 1062977070374420584) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 115461338054716) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 981870486713761816) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 1044957718492545036) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 1044909887320424456) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 1099008059235991608) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 7600896313666168111132) (lf 103914654638229) (lf 103914654638229)) (node (lf 5436399625) (lf 1004411579963850794) (lf 5436399625) (lf 5436399625)) (node (lf 16040960235) (lf 891789697402585100) (lf 16040960235) (lf 16040960235)) (lf 3227987)) (node (node (lf 96218610196615) (lf 9150422830154240180278) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192721) (lf 1004413780731969604) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 1044942872669356068) (lf 2007157) (lf 2007157)) (lf 138549404860432))) (node (node (node (lf 1138699) (lf 1080949679992307728) (lf 1138699) (lf 1138699)) (node (lf 16376103090) (lf 14966390792) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956933029609626) (lf 666607515399782408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 120959567364166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3691192343) (lf 1116988373152940056) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 945837291984273428) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 972852292208951304) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 8117540278809540624454) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 8855446047466539712540) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 778320) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 111060607123476) (lf 16175177957) (lf 16175177957)) (lf 3195235)) (node (node (lf 57728185999399) (lf 9150449853951027707962) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 122608834707526) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 846767993437749286) (lf 16980582645) (lf 16980582645)) (lf 981874339434151964))))))
set_option maxRecDepth 524288 in
private def p24197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c23d9c0151ec5095e0e382568f5b0c4471147a7838e3eea3d0c5071ed11e5e0d18f268f2b19547b94793847e3e92155c2ab13cd1dee0e38f908ee70c0c7c6433586460cd23b5c1bf1ee10c6e01c8f6084970c0c18d42218612092a0e1c1c304410e1e1938386899b12d426641db8382076a1c1c32707050a4e183829283a306fc0e84265838a09923a1c3031e310c5e1818316862b0c0c18a43eb86520faa19fc325067d0f9e19483e687d30ca41f44477896e11da1dec4bb07791d063a187408db31d0c36c417f8ef605fa377c77b0ddd1d6e3bd875a8e6b1dec3b546d78ef61b5a374c77b0dd11c1e39a87068e471cd439140098ee600223b8c7730ee11b3e3b986ce8ec71dcc3b147878f2e1e5238cc7970e311c563cb87148ed31eb43b447858f761ee2397c7bb0e5d1c4e3dd87128d8f1f0436347678f821d9a3acc7c10eb11cb63e0872c8f071e4c3d0476f8f261dba395c7930e551db63d3876c8ea71e9c3a947298f6a1ca237dc7b30df51d763d9875c8d3b1f0c34e47818f8a1a72270c78309c11dfe3c084e08efb1dfc27046fb8efa138237cc78709c11bde3c284e082ff1bec0bf46f38df205fa365c6f702fd1b1e379817e80131b2c00443058d8e0022161c30505850b1618282c4886f12e421b4439897210e21dfc4bb077d0e061938380870b0c9c1c2437f864e0dfa1f6c32907d9132e25a84ca899312d4264498d861a2632190c1b906413e9e0e38fa69f5b07247d64fa3861a3e8a7c2c5db1f093d6e1918f5a9ef712fc7bd47a986221ea212ac31104a9096e188825a8797130c1e542278392089a115c1c9045508a60e4822888f312fc23c4397865e0e5a1e2c4c307890f0e26183c28793130c1e4429b861e0a6a14fc30f053d0a8618782a085b70c3416d42d5861a0b52169c30d05a507c60e381f083db071c0f641f3838e07ca116c1c904590ffe19883fe83d7071c0f5434f865a0d3a227c4c1089d1136260844c889713042254299861e0a6214ec30f053909ce0e58272845f0724117434d865a0d321a4c32d06910d2e196834a888f130422344498982112218ec30b06393f262c98f2c890312fc240447d897e11f223dc4bf08f511fe25f847e89a712f426944d1897a134226ac4bd09a90d4619683509f3307247cc4f5589823d527afc30f1ebd3f1e2ca85ba8dcf1eb43734fc58432368a12bc1eb03e214c412b4fc384a602b403946f58dea05fa393c7ad0e4d3f062f48fbf8e921e8a7dec6e10f453eee02b8fb703dd0d4602f853706a13ee60e586590ca609ca7dbc0ad015200820a1cd871cc6050c6a14fb5834a0b840a6c12102993ece28985528de31d0c3784faf83663eba4c6c65905a9133e25a84ce920714b42a948e98b22163c27e47ab8f5a1eaa155c2ab120623ac15388e892070acc156898c85570ad415582b112053ec6296854e9f531a7c34149e793ce3ea27d7c4b50d8a132c7bc8f289f5b0cbc2b684fc85af0c3416b4fab80a601ca4f3c9e7055e0a944ca49e7934e0aa44f34fa9921a23dc15189209f4f014c0f845358a6a14c43584263838a098a7d2c2431a253e8e32c82d69f4300ec03c4f9f865a14ac1a64f9d838e14b40f642d9861a0b627cdc30d0cb20b627ccc56d012208b212cc31104b13cae1858f2a9c470954463c59d0b3213f2440c8c71102122446a4d759af2330408c8e4c995f32bc6ba81191c453e5e01883358a120cd23a4c7730e911b863b986e08ec3143c0df87610eba1e4c3d987030f3a074415a85e89f2b1d2c371c7350dc53e4e27684ef0cc93cbe29b8f2e9f23144c2968f809f1f06e418f43198d6e0c0c0d982ed06313e3635c83169f171c7436d4f899f021ac27c3c32d098613041a8471d8f661c7226bc4bd0372135a7c2c0e107fd0a46183829084e30084082827105391c5e3e087169f071dd4375c7bb0dd53e0632a865309f93dfe6dc8df903f2331a0f7c1c703dd3cbe0e38f2e9efb0c2c19043c7898602c41e34f7b8cb60fd423e4f798e7e1de63bd87789eef00fc06880209eeb0c343308f738b1e1ac20b8c5fd0d0d05be0b7818102e13dc628281d08d9b1bfc3da86cc9edf16542dc4f6d8cb21ac27b5c57509be17aa372c7670f821b927b4c66b0bd53d9e19183349ecb027c0aa815d03393d8e028804f00163d84166819c8f171e9c3c54f6182c2027a364c6c90f4217aa7afc625021a0a723a8c7510f661d127aec015001a01d27adc50d006a0cd27acc5b30d613d5e06680ec9eab1894086844a9ea70ca42e280cd07d93d460768f4f8e061b7e3c986de9e9b18ec3584f4b823e3d2631b87af8dd21dec3d74f478b2616e23d4c59504b11c9639287c10f5101f6044809e80f701f4005807a9e8b12f426b40d38c7a1ac2068c0d301a206727a1c71d0f661e721e3c59f078d3d0618882569e7f130c2cf83ca9e7b130c1e34f3b8f661d4279cc3a91bcd1c3e3d9870e9e6f1b243b0471f8d921c7a3c4c7510f661e22385c7b50e15094e18882528e131ecc3844f358eee1b563cb86d49e67041c0858020820b04240828020863f0c2c18f4f3181460302797c05f03e13cb625f8389078d3cae0da831e8f6f1cb43e087b69e530c0c18c4f27812e02f2792cd270482386a791cd131b8608ec6d14f218482352278fc05700b6067278ec2430472349a78dc239047e368a78cc1b3062d) (q (ReplayFast.packedGroup 6 0xc3c5a183111f3a082c8618a93163a438c5434b1da1ca2c74287830f16860c447ce81f50052074458e80291526439428787050e923d9c5f0cb4321862f5e5f08bd695272d0c861841d16662a361878b4306223e7410590c3151a2a741ad8a9296672ccc602837517f92cce1af836318592c765a1830f06223e7410590c3164629c486f8b1d083a0d8c59950e5a1ca10945ca50e596e243a48728b42a1d32d0c86190e786b20dac5fe50e5861e0c447ce820b2186438e546835315252f861af8be0a1c318fc2a650df86b229c286ec46f0b8a189c2f450db861e0c447ce820b1506430c1ac8bb0a17b0c341878311045242f411350d981aa09ca86bc7830bd1435620f8646a1a71a9418686af061e0c4486984ed0ade07cc00a8226a1a70c34188823504522d6a868c74b0e0e1daa867c56d012208ba5d1c0290ed52e7e2e385c51746100c5cf4ae38052009c57150cd88c6291285ac5012169432e22b8a56a193143c0e848cd88ba118c45d48bf917e21c422b88cca18f12ec053817e90d321a4153886a9e9f032c7a750b58b8e42d2862c7630e09430e1878311218314dc02f81f2a17f00cc08b8f4ea17b13b400a81f2a17710ec85cc055069d42de3a48f66a16b18ac2f449c98d020c022f2c7030f06179247ec9c9055a23f2859c3a902d505a60b483a702d942c6186830f215f03842ed8272944727a4156892293cb288c15689e4a14f0c3418890a6a15b0c341889004a15703ac7de85e8a153427c0e850a78112089a7a7c0eb1e9e1daa852c03301d63d3c0e850a38a560d3a850c5c9019e0faa84fc5e9213b1e0c381509b8b8e17a21fec4ef069a0ff284cc1c9038e09521fec3fd089d17562ec85d48ceb193c33a50978b9e0a0a84ac1851e79424e35385b68d9b1b340e850918276198c23e508f8bfa1912253c4a721150b0e090864f058542360dc84d4a11706dc26950898d8a421a80ec1b107aa4072843c1b107b6133a803c2f10432401a842c48b029d420e2ef82848d3b169c3c3869ca103080c6e0507f998239441038dae81b7036c0104269820a0084134829ca0fb10142274f77811207247bb4d9199c204646c8507b87b2296a83ccd450482370283bca4f128211644984a4f88b61194527493588c224d283ac45311dd41ce6de8ea904823502838c10d089d41be24288e6a0db19347b1493588be037e229893481b7037c06d819ca0d700f403c506987de111a833ccd106b23a0a832c2fd063928fe186812f0339234609782d8916b22d41e883dd147d22d646883cf1169418e098838f08fd406e035901aa0c32524242893a886f063419d83c1086e0f8423d50258456165c812505f8b3e02c41e4505d84662c52049c0ab0125416e6d88d3504663832094c2df043204a27e9c72f0e711c5e04487158aca08aa388c1b31fa51a4610c82df048a1c4438a87170e7a08843488f28a0af415c82cc8cd07a228ea82bc3db079a22d22abc0971a2515562aa84e30aad41568048f35017d279e36081b113cd1bce37980bea0a700e404f505187de112a827c04903b540f62cf903ca09b094c0c982a0a09715ac11650498c9a19d2823c03b00e94116086844ca0870ffc2174f638d6e3d8a820cfb704b140ee81d83ef0d3e11f281fc331065e11ea81ec0b104b140ee1f7847b08960e447995039878e3e647c6503788fe40d60c68f3c8de31bc40a75033807e01f2818c03f013d40be0c6847ea05b14dc02f834ea0570fbc1a74f8d81623e32814c1b709a940561869014a04f00ec7938020817b1b5405e50258ada3cf2811c533069d3f360d98fcca0433ca40a7901f8dde1cfa80ec0a5017d279e2c480a513cd0b1674c823f1b7104b609082c4825704ac0968020858b0ba4162501b81fe047a379c6d50de5406610c8e0ca02f187435850158cba0b5c2eac5d50d61404e2c68220a0231cfc3bc84cea01f015403a500d8cae125c344500b85de1ae4794500989161adc266500782420b1632782c4a00b159411450038d72400679486750f0a1ce27ffc21905893ff67e48389015e02ac23d8ffb87ee00827eec1311fb93e967d285ac81f3027407c816a9ff30dec1de4fe98d863fa22ccc25304b216641164ff780d611840618f35099d3fd638b86d09fe70c5c374811e9fe3041414f4fef8cc612027f6c3df1f993fae0518fd59e523f5405f4fe99fb21e6c2d647bf872e0ec2378c6f10f7d34ae1208d2a825304a432882c49a5b34b41208e349ee3053c7b880be88ef04a423b4d0d846a34327b1cf6309993f9e29681ee9fcb3f5479444ad836e12b426a4fe3895213527b0c1b71ec13f8629583c29fbf048c244864d08ed3f761c4847e81270e340494fdb871216c609d866308fd16ae2d886910b553f660d28fd78d863ca27eac6d70e7d3f4e3628f289fa3160c30286829f9f16047a34fcd8d8a3ca47e5cf7909993eee28a85529f631a34794479b8e821e6a7d2c6d9099d1ba6374873e8db31de43cc40c18db203027c8c5951e813e362cf8f409ee7145c29585529ee31b543764f699e6e1d1a7b2c4cb1ec719d43c2877486430c2c1904f61895613520dac1b51ef93c9e027805103391bde00486f69e33144c2a74e2382fe1e024f3c0bf0b5a1b6636c879a8f8b144c7d847c3814a03023e0cdb30a1a37123ddc48b09951ee62ca82548f6b00fc7b24271861e) (ReplayFast.packedGroup 6 0x12f425f8b5717e222fc4988c4f074e31642018c3f18620e741d48c2318be1a0c2da84710cd641ec52c4931917e2d5c5f88c610d4612f4260893107520e9c5b1493188b6011a45fcb5717e2011c45f8971189e116c6308b5717e222fc4b88c4f0d521904498897518461a8c25e84c107320e6c5b1cc591862317c34184c70cd629424bac7ed1822011c4ba8c59081230fc21a8b63077630c25b1c4c10986293c5174975808e11c461f8411160e046c5e149718fda304456f84c10312064425f84c3082a100c20e8c59187e2c1c0b5814516c6308c2388971067a25d25d3c4bf09860eec238897096c719441cd8b630476317a45fcb5717e22e9c3548c4f0c822aac56f8047097a130461880b9117d2e9e5558ba718b22b7c25e81890322130c20e8b0702d6051461880b910f20f3443e43059e6e0c125d3c047082a108c6278119160d2d5e3f48c4f164712f426086a92001299e7e08f669263011c25e84c10d5212fc62786411262432c5244931897a130425f845d2199246e2e385ea921f12f426089078bd2189c23748dd80aa3e1a3f6c4c1098630b2364c6c90e8d1fa63f483551821194625f84c3056302442b68396808f0ac40238c4f083210542008417160e2fc461f8c61019a0f9601a8b231eb50f8e00a809e808f114415889310982130c3f6832b0846108420483a7074a0e645838c610ca230fc56f8c5f18460f8c19483e5086a00b4040855b0a0e30441a8834906962d5c28f804703821bda3f6c93108a61fb21f1c4c1097e0f8c2e38c3f1f0a2e9a3f6c7ed0d5211443208931097a11644a047ed97e20ac4498840b187e10d460887e98982130c1b7834b00aa2aaa22ac4bd0986249c22a892a8ca312f425f893912621aa462786410ca11f9e26084bf15991a7626084bf09860d241a584ed002a0e5a328c455127518a67de85ea8563316435186a9097e2f0c487864320261a0c34382ff05fa1fb4158893b090e2392158cc5917861aa4487864320261a8c341868705fe0bf43f682f918c2299c0cb84bf0d7a18a432887e90fce246c15382b1120e418447846518ae212cc261848711ba236432885810d3a238a3f6c6a3032e12f435487ed0fd6250448e82a70562242447990619fa215ec810c29d053e09ac0f2c1e509f91a762c483d30d39404e62c84bd0d52243c3218c6117861304810906120262502830c4bd097e23340c4819109861214830892d0d7a03ec0b5816d012a0b7417d887312460f540d880a51fa9408625e84bf0d52243c3218c611786130449d90138c5e404a487cc59097a12fc4878609119b23348108939091624f2810c4870912250a487cbc318b206240c8890f01f605b2487c1970d5212fc17f827705f60a74487890712360a9c301893a921f12f425f890f123a242415386031281243e2428923121e0a9c3019060a02711bc62750018c8611ba591cb230e95029e0539012948f2b342174933897a130425f84c3148a291c1e98a2892631ab42dd84c30982249425e893112660f4c6184cbf897a130465f845908be11944984cbf989e2a841bb8c2e949f189c25e84c108c6293a622c0d707fd2b361988f8495772b341a88aba985b01541a546e78c1e040435f82b304961cec37387690f56047c602c43906ca18da5fec66302760b62488c2ef05d224425f0c6b90c9a40025ebc2f91f45233646f906f11c122fe46688be97930aec1164bb1846632fa5d6c4df07d92e7e1638f988e431d8c3904b438cae11e259dc0810ab60e0a599d0d709c12cae3b28b238dc603aa303c69f0c0e1a1258ec62520e12c363828749006e14447b34a9d96e22c5428880371539075e28785c703a2098c38e86fc83ab07040ea81d70ded1ec60d290208f03033c2e483ec8e83431c3c047238e821ec237cc2650e461be2571c0ed0dbe1d1c7b34abd88e20fb2558c52b21752a8e26e8262953b3d9c3a58707006e074454e8332950f00dc5434a9d83ee2daa47dc2a7056623ea543ca8703a12a5e31685e8951b16fc2f44a87a16e1c12535c08108e20e12199cb7d066629ac1b48b7086670ccc5468b43153a2a5c5434a9d968642f4546823316b52a1e5a190bd151a2af411a8a86952f0ea41ce90d3150d2a4e202864694d729ac5c64a8d94d62cec5a190c316460d745954a7180a6411a535cb4321860c3c1888f9d041629ac5918a7106be2caa535ca6b0a22142c543cb43217a2dc45c88b5b075208cc5604a6b861e2d0c1888f9d04162a4c53581f5150e0742535c03315c629aa543ca8d15262d0c18783111f3a082c38286e10e922a8c5358033156229ac5418f67150e106c2078a9d152e2bd608d8af495472d0c86190e716862a4c546870515462b8c8618bd70dc22ccc20d8403161a311408b8af5819a03aa551d0c317622f2486d8bad06c6106c5de4a8d95260c3c5a183111f3a07d45468ae303a22a4c54687050e922a8c5a190c31eb60d6457a4aa38e061e0c5518be115192a8e2ef8b430a5a1abc3558517154610541d286450b721532551c5df15262a8c14190b108552a8e1878b430622065429681f3002e430c18686ab08a2100c2278aa30c4e17a42df8273173d2a8e0c384d508dd2a365498b43061e0c447ce81f5041629ac01981d10dfa1c14381875d0dc21d243c18f5b150e2a342018415152e2a8c2e280cd1eae17ac24483ec9527))) (q (q (ReplayFast.packedGroup 6 0x12848314bfb834a402a5f8c1a720112f562508fdc86470c8c7cb47438d8a1d0a5e7c46d094d2f261c680ab07892f0e3129044975b145431f89029747149c29486b0852318441484ba19dfe3bec2388ef4915f22bc1ed83d1146522be46183cd115d2e6601e807497271a9c35085dd11d128e632d8a3896f301741a54b658316060c0b54a3982620fec250847c87fb005c08383fc916722cc5b283d107ba28e25b2c8b311620f3c4654b638abe144c27e48b387b60f641e688b296bf14bc1a64b5780b206725aac1e3053d2d4e1049080941b0f445064b5187a227aa5a4cb5516922d4c1b28b5096932d545a48cef06ba33c25aacb5716a62d545a84b57969233b25aacb5306ee3baa5a8cb511ddd2d4e1b5837106b23be25a8c37706be3bb25a4cb491a060d5c67a4b4986d20d4c67b4b47a0e20434202844c962706940d781ab10c92b7e3b6875e957b165c27e4abb892a0e24555c4d50302061423f86a11e792a360dc84d294ef02241164a6b8d421a0a51ac6030c9125d615382a51281241e019862886a3171c13140df81be0d841a88b0701bd23760668abc917f059c8194781819a032c5d046fb898212fc2e783fe8a47014c03a44f180663d440e8435186a2106c278452188e22eb453544f181be0d745f1435186ae037e06f84c109861e0206fc35116a213c455585c501be29dc01482070a0a12f4260837915be07443818783120d13c606f8a770a7613c422b841f06f22b7a278c0df14ee081c27890bf16910d4606f8a770052081c26084bf0a760cc47c283510a422aac209840508ae3d3c08c8ade8a43130425f83311f0a0d4406f8a77040e2e8c3818783216a2b7c2e38505121d13c606680cb09e22d442ed835081bf1fb45ff87ed01be28d41b98bdb08362b7a278c4c1097e031406683ff16a109960b3903081bf14842788aab04ca1fb406f4265898212fc2e285c716a23e141a840df964e06fc5a680531556140429084f309e213bc27680df0a76148c45f837d08ae2aec01d8a8d16262d445fd83290df615745af80890042031406a826506a122fe5938aab0a0200cc5a4862d040a42a2291c79d0a022a5c5a4452191ba2de2132c65117f60c9c044871d038a1bec132855917910d4626084c306a1136684e81d088eb00cc07544558f1615d206fc5230a422d1c5a88b490a76037c45f820508ae0df455d8b5515be136426e836d08aa0e7423a842515562d4c3ce87a50eba1c1c0e8800307da11c41d38974968f14ec06f84570a4614845aa8adf08220db422a4351973a0d445a340df96aa14842918adf1692046c354853b0c8e18c425e89410982037a5a8c4c109862d441a88c0296ab12f426086a90a761fa48004b5389b2137454b4a778982130c547835114ed2d2626084c317660d445a44b4f840e2e8a55dc4c109862aea45fc4c1098622fa5a5c08904552cce029906a962712fc261808b072d296e6138471188524c652d89848df3033c2e486f886fb0df44988b130736011c51a8b2096272ccc498837d0ca208ec58945e38cd6178a599c04716660df259cc5c50bd12cce585869d182a0d841ab8c53083a2fd2498c37d0ca224c45994a5b94b6121c52f4b33848208cc5b24931808e28d41be839b16e90df61be8457162e24c41208b929263011c20c83a512622fac1b98be29653033c1324b23946a011a588c56504592bb61458b4a946b0dc41ab836912672ffc3f68a94917f148c290878196220d44593437d86fa115e0238afd06ba2bdc3f6837714dd0df645f893306fa1e04576841d0822011c3548641146a104422b847106f20d8454d87ed180528d625e84bf098630e42388a57146a0f346174aed926622fc1be87810822011c20e8aed0c56011c65f87ed18122c1e1ae8c2e95db12f426084bf18aa311c238845f08b229124bbcaed18aa18c45e54781808e1e0420e8c1e8f030de41b08a910fda2fea23ac4c10986148c2908b4f06a22fea1bec8bf16460df222ac4c10986148c2908b4b06a22f6a182c3270f02033c182437d926622fc02386a90c8211545ef8bf717d618ac23a8b4b06fa2fac22bc4bd098212fc5248a5708ae24ea1bec523038218ac280832708e22f9c546837d0b7e2cca23acbeb0982130c1a8836117b511ce23a84731c45115645f804708aa25dc576c62d0c562efa56fc4c109862d4c1a88c0888ab11540234aab8982130c5ac8351182d25de4bb845586da31521bec4bd0982130c1be8a3b145e115c22a4a8d898212fc62249778062140c7b387470f06109c28184c1097e035c54683fe926725dc4994aa7897a13042374977808e1074625837906c22a9c3f68c0c92eb130426185230a422d541a88c0c92e315942c24933812a0eba45fc8bf15d91e062388780917f104c2128047117e2c8459c8b311652140c0188f6708e21d143ae878104f22c6245fc413084a22fc023493186da2e2245fc02f0a0a08f413d8bcd17aa2f445e784711ece1d143ae878104f22e62023c8bf008e313c3f4c4bd0982180c2374047808e1fa45f84047917e011c3568421081e106c2128c59187e313c583811915561fb4608843512620e741d48c230b6a30c42388932926322fc2078c3f0836313c0238425160e046455587ed182210d42108c59097a13040c4819115be05ac0a2846112ed18a62e286291ead22fe63086ad0d46) (ReplayFast.packedGroup 6 0x3a6411a8e129dab149c760c5130aa138ae7158e2d998e3a5c1b88e6c9c5738ac1b48377198538ae667836b1ce9256e170895a88b343e422c845f1361336e7608cdb06e23b5265eccbd08be118447b4cbd91e611944df4cb39c5632cc65e8369196d38ae71583771c5933ae7728ceb19ca0da46744ee59dca0ddc1b88ee29dcb3b941b58ee8a25f44bc753513f98ce08d46324c75854e24125d8cc751762327a696c2351a5944f67498ccb06ee3a9a89dc24f21f544e67498ccb06d639c26b7cd6f022e374269cc2411a7137de11d8d328093012c0248df6a26f142c0e849e193c225a289ac3591cf544ce7218e4506b23302833d0671ced3a066dc82411a7927ee89989fb1d020d5473a49fb86c20db473549f393e627ea893cccf06de39d2882ce0f046a36ca708cdb5046a384278dce991c2608d46dc4e1b9c36449c73a83531d01386e7368e7b06ae3a5a4f9cf1b1c3608c46e1463593e618d24fdce0d1cce08d46d849e185ca27ea4adc1210f61217e15689e085b30be416c473190be256a38cc7310e32029a31ad10f2209092e35f86350495242e17582df12c5217e159885e8b5f0a9c159890a8a7b14f42d749df92ea277c1598908a2673a9c73e83571ce144c66a08dbd04663852897c3691ce144b62268934a25735143168d48a2531b0c2d6512786ba0da473551259c9a3a9c3168eaa9c5b0dac7164fa58d823e92891c1b322431b142678f790e21258617582df12c1447e2ff86428b531b0c2d490218f363f5a7e8d0c320410796861810d1fba1a3c0f24fa3931a3f447d149f3a21e06ac0d288e092b7256c15288e493bf25d44f94915922a0a944ef511d88a2447245bc8c1067a22da391c875115518d63918634a18f01340ed47bb81f6431a231c6b308c61eea44dc4a3076521d643a887705d2226a3dbc7b7025912962528686a23b18e449a487585c60bbc43a511b8356068443b50978bf209fa454c4970d05184630882a71dfd22668389096912f00e403a4869913221a415982ad112d22664548871054a226288cc18109a901861a18060a20716cc8815117879a22da506ca0d1149445606b8426a227060c14f4b2984d6177246bc5c71651217e46d82a711ad1fc642f84610fe13bfe35f8efe9f0b1a8435383f91f0927de48582a7123d27964fb89e49e9f1afc7a7511187e6112a887c1b3034e06b446d510d96aa09a2885cbc31269442628b9086a20f14bc1a45077944a25ac17489fc926b24d483b507b96aa09c231cd07b0c71441648e81a112d1440e2899086a1eb1abc35086ad21e944060438085033943fe020809e9113222c1e68888a1fb01641a650fb8ace08aa87cc9bf08a626d287bc08f033943d629a81f2a1e70fc423750f1831a0b6a776c49b08f1183e159860e8f6f1edc33a4c538b023bb2265c48b0996314a877c56704514136350868507561a1a678c2f704da33c27c2c5f70bb930160e481c7039641323d5c5270aa11dce0e3820c8c1f0404307846503561afc17787731f0a1cec3b487ab180943b60c184d4a1d7060c22550e9853a0a6c08481ee9fa304dc1154cf78d4233da365cfd10d9533de2c08cf6a1cf0fc422550e582623dea871c181063d437e2c08682a1b70d3458e50d387ea0e2423c50cd8abe1612865c12f05ee099c16b50c7896205ba861c1c703960a6a85fc567169542de2578686a10f149c2a650858c06191255ec59b15792f5e0978bd6a103112c223810b069941ee198832d088d41c60e583310bb613f2837c33120db0fc427e468f84d60a7231ccf33089918d631c868f0c69418e046822a8deb401c090872f0de9418606684f0a0930b1c1144e3184ce3d7a715ce3106e238aa7c1c10d054106e60dc8fe289973e0c26546bd8d7a270a822c0550789406e1338284a0271254268447d830211f2808c6a70c8527de15982a513ed1b96372811e8b4f0f4c0d685a6a017128c268500983ba083a7fbc18b05410a4607f82909f971b147e587428873183c21c4ff38d82133a6f2c49708fd377664a8ddd06e23792366c513042d01c636680709fdb00dc7b340d181a2043a31bc611055a18da2d3c6c10b4e133a7f5c3ef08dd1ebe219846e8c67047c3d786329fbb043414f4fd9806e0742291c20f007a148a7eac01700e938be23090868de3060c7a241739c5638bc1ac8cb682a7048c378904882a305440b981529fa31c9c1484fbd869a02b41294f9785e608b27c3c2c70505264e47a89a5054a264a7c2c1ab1fe53be60438ef89edb01442274f5187e600827a4c05f03dd313e3088f49189d3d3e0d58eff862e1c8c31b4efb80ba10fc1a74eed8d423bb21f1c00b07c53be60ac809e9dd706cc7754ef588ce0d22166c2cd04593bbe19e84389ddb12a43414eeb8d8a40443a14d03803a027a67bc4af0d0533d602a8f9e99e304bc16b45a78eee1e1c2d34cef849e1682676c05506991be6065835086530054115430586521be20e2c1c5060932fe0d48ff689f306bc7ea427189f209c254bc501152d178e28385e28dcf11643734c61890a41b262fc0331e9d316683c8eb093cf0f5c4f34c53834e4212627c1a92035312e0d78fea96c7149c5b14c3f80660742618c30d1ed9309e0188f6681f312c407c4c23895e3f4260ac1b11fd92eb61058bac96ab04245aa4b478c4a2d1a608c2eb1fb10b0e17482c2981b)) (q (ReplayFast.packedGroup 6 0x1d8e544875f8072403a3aac35d17b1020e1b4808316e5123e1bb8a888703015421d90bb185a13bc1c483ff001e01d21bfc03b201d020e5cb84b7096a0dcc1bf83a9074a0e6c0418ad91892307453987551e6e1dbc24783e7028a30dc2088b0281072e5c25b84b5083a100c041875f07ce2b5461d8c1b15fe29cc0a287550ede123a041c4bb096e12e425a87530ec62b3c1c0808300fe2afc38a8b11078e16c4519846714511d8e3b68753096e12d45398c2123222be21bfc373172e12dc25a8c5106fe2b843b18a73184a0e6462d841d08062c24620814523260f9a3b1c37318a21d8c5cb437f86e631445cb837f0ec71d5479b83e7080631021bfc3a718b60e74612837318a22e5c25d84b706fe137c20e84031612310455688dc8abb158c27e43878ec61e8a041c4bb096e020c2ae838681b70cdc06d4aad8eba1e7454b8bc48f13156c8cd87890ae92a662018c0081b7036c5cb4a73897612dc8cb44ff81960a2c1a843e7896e12e42e283e681b713fc27184b70972036c539836b06d20d9c1a98aa9189a303c02a90b908762cfc61e4a7381b6138c25b84b917de0d741bb837317b22a245f48055217210ec5f285c500f601d40fa8023163e0f9c862876a94db12dc25c85c514ca2b7c1f34a65896e12d48cf40db81b62dca274c089004112363b8848c81b713fc1b5836706a62ab45368a9f180e2cd467a8037164a30dc7b380550e8a3cec8cd823f183a2f4c1e08a6509d613a4259824115b200e4045831b01b529b625b84b5159629cc01b8b251532101c5368f5b0e8e1dbc200919f15492c9625b84b917f12b2e6098acb16492fe62e28f6906692b2e01b8bf904822b2a5fcc4b7096a0cd43a287471e761dbc8cd8bf90742302c8cfc66b0919304e27190b90876304c59784e3217210ec02a889704822b52609c05509fe12dc25c8b3f8b8a0f9c79b87471ece008c03a4aad8a2613fc27184b70972304c59f8aad18a242e401b843b188217147b38f699ed20f9a8cec08501163cf28cdc4bb096e156c1bf5199840a30fa8cbc081070146562858c3ea3272b7c2475191828a123a2e4c5c904c50e162ad83849f9706cc7e546cb8192031c06586caa19f43bc8678f3ca31f0c3c30d86b0989f1194627518980be46228c6c5450a7e13f28c5c59309aa06141e44f1f9e3e07ca8c4c5370699461e310844ca30b0b3c825518389da13942a95181802a02a40f887a88ba7175c2e986b0a2ff187435885d7089d45f67cf852b21fa017c3d445cd8a5a07c22e5c5cd0b961ac20a7c1a305e2025c0a750d38cb6434a8bdc1af22f30bb47944bbf835e0b7c7944bbd977e2ef40ce51778a2615328bac6170c2a13f22d6c58907ae16b28b9c5930b7510e6080845d0871449e36081b107be133a221c44300ba0d3a468c2f711a137ee6fd8ccb1d4e0dc47384dfba24e0de41b68cc29bcf379c6fd820503fe36628b8c563072d45be1a4910722db14cc358516b974615328b4d1590aa9459e296820ca2cb393c729866b1ca9458e81682590b3e441a8b0d09900423edc0298258a2bf071c12d515d835e3ca229ec6bb0a79456e89f83c2a2b30834296854c9fcb3f94061515789de43f28aac4e309da16128a9c077009e01541e44de79ca2379c6d75151869244fe1a780591e7944a62b08584a23712bc34550e78d4216e2835c5450a7e3e0281fc5410a8e3e0206fc0df008d03be06690a481d303bc00180e8a07714ac2a84ffd8a4e43827eec2e3129905260a281491af50abe15782a3121126664a789a905d226624c2c2e313093f5e52a8a5f091225fa7b6cd4504663862483c50f120d33be2b38cee85b3196416c4f498352446a792c61d21cd379632b8de48d1f187c3474291855a0a421fec61d07f933c632e8cf09e4718947ee4f1d8a6e3d22606c65f181911ce25b84729dab40fc81d4e35a07e3ff2719c0551ed938967298daf048234ca6fdcdfb03ee3702702c27d0d020a0a6f4c5b31da9379e0fd8df29b53449431786311d6501e6007801700f136867388e931acb0d4c73e4d5b9e46346c79282331a8d34a629385170aa132ae6558d5b1aca08cc6f34d179e3a090c68b82351a51090e12082429b3f01548354b5f80aa2d7a6cdc5270b41359e7cc83ae8dd342742f6411f823e1ba418a4099828a03b40038098995336e474b81fb1bf1278665489e09ab732ac7194d2b8a6207b268cc9e305522472677c53119dd32ae65582351a5532ae68c823b1b4d327e6558dd71ab6327a655cd671ab607dc6554d6799c207e47034d5b840607f46d04d2d9bae356c1198e249a373c8c11a8f24848708ec1218da49913322489f4ca99a5a36a411d8d1a991308ec1208c8893c338d46b382331bd125864b089e08f371e6c7eb46e783561b9a3cdc79b2251319e1188c668def013437b4ca38406328a652c50f1d69321e6cd8ca5193a321c0ff8c8c994b329410281f7195132966528cde9b37366c10481fd0406367a6eac1fd1b31366e7028d9b04023752702c20703f238128a7c53103dd32960fd8ca48f831f0428785111cf1453670a82351d51452e66782051915450e2e285eaa26b44d47369143198544d689a914306a6331289ad135198d45266689147991608d46565145a20a39da8a1c35f06d639aa8a0cca3191607dc66050f9a1f20dd41b38cc2a1f3331c1b78e6c9dcb) (ReplayFast.packedGroup 6 0x20e1b483671899008e01180bd202602f401180db097612e425a833114562124425808309360fbc1c7c62102f3196c0bc84fd071e11e2041c023096a12ec1988083097228ac83480bc82f30fec0bc4083896a12ec1988849097228ac011808307ea17840bcc61d2101020e05e8023010618842958c4d02f20dd4554803d093641440c58ed48bc312d425d83311096212425c8a2b017a036c32d84fd07ea0e3c77643f587de02f2198c5e1017a0fbc1984347868e2fa41a98c06868f0d6c1b38bd8868b164c3229086866302f40118389068e0cc40bc852b217218da198c0bd07120d1c011808301b60cc4626852b06890d1e25c84b5068d0cc605e83890bc20dd4198840905690cc605e8389097212d442885e10106036c1988345869e01641fa43318662166c29583451e7a2aa4055803d1ff5178605e83890bc118de31b8be906d62a7a31bc37506ce2a221fac3f51e79178605e849b052105f6224844703261a9c1e440bd82fa12dc25a85e114ae02f401184b9148a3d544f780830d26230c49c82ad189d178625b84b5097205f452280230b63186432244419e8a18648754317a03e0c5a1e0c4a909a102f605e817d8046402a0bcc023010631341b38bee817b0cc406d84bb096e12cc0bc817502fa12e425a8a451466215c2d88343068211042f0818d030a066405583c111860f7452a865f0e4a18dc27e85790f2a03e41d883ad14b225e404a8483029e24e4376806b01791c9625a84b710ae12e452283311ea1197e25a84b710ae12e4522833106723d422f0c4bb096e12d451985e11e7a12e452285b10682215c19880db071641b231bc4b7096a12e41f88a448bc312dc25a84b9148a215c25d8a330662036c2f045b1896a12dc42b84bb146612e4522833101b616c41e485e187e22af22d8c4b5096e215c25d8a330972291401180db0326461c22686a70c3a0f0c1c584fc893b0f0c1e286a707cf064c22743478786164c45d83dd14990ad61e183c50d4240ba148c47908f61a8481a422f82763fba011c7890eda12ec25c84b500460a441178a2b147a0fbc24e8b42845f08bc23480db0eda1e241488023096a3fac15a8f3d07860634196847b0cbe127443042b585221e247f5876d0d423bb2148c7890eda114404180db097612dc25984b9096a291451984691272295c1a38f3d0d421abc2c9916b171d008e3c4876d08a2020c06d84bb096e12d41178023146611a449c8a57056a26dc1a383c508760a421a3c4b5096e0614461806b14ca0acc7be8a16852312d425b8857097628cc42c84510d260f1479e843d0d42165c55e81e50bba27bc12e86370e4a0a42011c0db0eda1e24117845101062e5c25d84b50b622124425846907de249c51d82b50bc2126c23d8479031604e409a869f0cb6113c1a3852b004230f459e802307ce43140e845b18eda08bc2d88f3d0786063421d849b08f516c63b6822f0d420fbc776422f897212d43c4876d097628ac1e389d9096e291404180db07ea3cf41e180ab015e0d3c276852b093616c4501822f04322d821fac4b9096a214425d8a2b096e291442986a1157a0fd4776478988da128c23387890eda2aac846846708a2020c25d84b9145e282449282b314ca01ac4564a99892e44646f2465f87863cf421d8341031a120432dc65b0cbe13f2536c5931e7928b6287866f22851db625d84b9096a2a941c48abf14561db42368a2e8edb1db40418a2d18ae2a941c484b9157e12ec25a8a2b211a28242288a6d187a249420182b317de0dac5324a2d897612e455f8aa50712020c3b68ac7145a28bc25a8a2b211a282422880db172e1a6c2598175156a28c449282b314ca3bfc1b5866d17da0e6c62d4a2d897212ec49288ad07ba01ac54c8a2c958f12e425a84bb154a0e2455f8a2b0eda020c06d8b9708da12e425d84b51456423450484510d3612cc0ba8a2f156a249451882b30cde3bfa55fc467157e2a941c484bb096a11a451d4abf954a1db40418abf18ae020c1f78a6d18792afe06d8aa508ce020c25a838909760cbc1c788490ec611443498927056a26ac0f289eb055a313c4584ab59fc6195c0c390df22d52a963b6878908ce1db40418aa518ae1e245368c3d0876100c556cc0f06a62fba536c083172e29b41f38c5d1e6e0e6c1d1874717de2b742868c26954b12dc25a8aa50eda1e24228808301b624e425a84b714ae0ad44db832f097628cc1c588570ec61a4c0f289ef055a313c46142b580de0ad2552c76d08d21e2254ccc57154a152c03d4789810612dc25c84b5148a423450a88b9125e1e242368a488f131144159806b14c90ad615a8a648edb0e643c4839f17e60e843b68ac694e7421c2a6852b0791299634d817502f61a4c7a54789880210645cb850d07421e241f38f370e8e3d6c7b3803115691e261cf83a115aa31041208b2e870312ec25b84b507011dc61b58aa88ec714a430e84fc8703119c5194083870229cc1b48083158e0da41bb876281070e0404183690edb090458f4381870210543b643818eda0e045cb8771080630ec2e283e70eba1e7454b8bc08ee32e5c28080830b4a19ac532876f0ee21e343d18f6a870329cc3b68b9701060da42d2850117da29b43358be50f122f741bb8381151129ce539876d172e020c1b4835d17b2302c5368a9894e71db41b4835d082a2f623b6c373170d)))) (q (q (ReplayFast.packedGroup 6 0x31aa4c6c4830916207c2368a8c8ecf177c35ac1cb050519d635a86748eb3177c3f1876709161d623b3c1a11046198c40b81cb050603940a686eb08c71dd423187598642207a331c1cb03920bcc3a0413b8276198a346c609039609fa33cc1cb03920be44c646778cf21a3433b4699867a1d643b383bf0d323bba5c7c011003201d25c3c52d04163e9a5b9c43b20592d86009865d0cc246320a4c81300da1f7a0a1c14902852d1e0d381a503462292331c1cb0392198c16d4b43834a068c3ea4b3f822e046c6654b3d8a96083a563c73d06291ca61ac8a848d27025c10c8d268b931a4c2e446ff843232b21c9c5c5158d0cb629280cd07250cae6448bb080371ca437f40138036004c03a832b065a44d259ac6030c852cce30d829e965f0be4343458d86121632592c69f0d0d2c7e17e868696131d743ce914285eb0bd455a4b03813e2be257fce0b1b5e08d47294af99c1636bc1198d32829b0ba40a64ae1898a11ba3a0d0e305a516362c6874095bf08ac6ad42c39fa60b0a56ec0970f612b668a68dbc95ab38541198d40959f06443584acb8a223f62563d09f1fb12afe30d829a8ea31d4459d4ab5825e0b4a265c6b709952ab634f8644955714948634aa98ae2346a37bc0970ded2a96304868a8ceb15cc33a4a9f8ae634b2544cc6d18ce319253ed0650b092996133827e94b3062c0c1816c94ab152c32140a78432029a524c6c521123de45df4a458b260f0a053d01d1fea029a51dc0b11e7d28be30d817b0539123e27184ef0a7e123a515cf87050d28a6257842e942f14644f54a158b7216ec2958fb2941316146ad4a078a66186485c4a038abe158435849eb918e13f42b28f40930b41dc4c2896305de281a4c2c2e11309276630c9110936f1a9c323439581560e522fdc5ef0bf613f2274c1c900aa0cb401c84e892f312bc21849458c32112a372c5650dc924e635385ba8dcb2c44114808d04b10e561ca8f3c88bb3e54074443988ba04043728438925f16042dc44cd834e121c26649278aca29da3c9c7931b8608f46a349258c4a3e0a45dc54522e922e627784e70a9922b60f88f9d00ae3d0242cc03b1f55215e37080e890a706bc17580971fc9054e244815290a3164c1a183c88b5b089c05590ce817f1cfc3ad83d70b1202947fc80a507ae1cfc39e86d70f0e02fc2d680950ae20eca425c4c1202d1e2627784e70aa51dc679289348edb175413943f78b8a03348554135826a0fdc23d42c9859209ca3aac9e512891c9635c812309121ec237bc0a3017d1a6e113808d21ed1a4e0fb81f9198117266518df2899f118426740cf819e172231bc0cf03ad18ce2a1854909f90346068819c8c3b0ebc8b883b68c03035c225456989da13942a7455d89e613ac2a744d98392457a25ccbc31e3a3c8a188c3110b2a1ac225bc61b0539123e47485b687f71abc0cc8f3c87eb18fc7dd43ed835606bc43641498292343c0a38d3487cf12f426188b28727070437b438f8982130c1a0438184162cca1a3c50f09b2450a197c5c507d905ee0c18f7c82eb186422340bd8c0217c427e408391d216ea011c4b9096e12ec05e808300460e045144023865e1254846808308a20cbc05e80230bbe1a6c25d817502f61a4c25c8467083611b45178a09124a0acc3198063091e0fec1a0c52b0691020e011808308421344197c341097212d425d80bd1456008c2ef869b02ea05ec3499189065e020c2288469124e28ec1a383fb00c618cc1568f2313d50d1e25d84b519ea22c40358a7c865f12d405e84bb065e212c42484b9145612dc5198023083610841f7833902f23b54310818b20a10d0619784bb096a02f44258849097228ac25b8a3300460d04041840f08420e3c834434188a212d405e84bb097228ac01185df0d3605d40bd8693124e0d0451d841b168e123c1fa89ea868312d405e84bb097211a45154083817a18dc0418cf5068d0cc61f7847a865f008c28a851d09c602f41978ced07f50a464bf83dd10f905f61f383c8817b008c2fc80bd09360a4205ec2910726187401184b7096612d442c88570816108420b817d0682020c05e8abd09fa0cc434f86ab0c321d548b543318896064c0ca8f3d0ad21ac2148c02307260cc41a0855d0c3a12d425b829110ae17e442c838b0c1613f2198c0230bf218741c98291096e12d4198855d10ae21640118abd0792064c1c584fd0c4241f48c343318662008a2aec61d096a12dc148885710b20e4c01187250aba12741e185cf1579157601185f90c3a0a4439284b5096e215c42c8abd0ab91c96011851d0e49157625a82910c3a12dc1c9834110ae216401188c307ba29542ae84fd0eab15e47a3429187260e241f782908e4b14641d6465f871240da1c9c65f0c3a12d425c885110a612dc52280230e4a434c1c48291081e0eb428c8abd206a0e4a392c4b7096a12e45228389096e12d425c8a4500460a4415a8405081e14ac04143938cb613f41c9847e8ddb06147be465f8c3a12e425a84b70936291230ec4a309a2119c2688451211a008c2ef869b096e05d40bd869309722aec45c8a15125e11b40358a49056618ca2f0c52b2171157628c85150b69123e1b5835f17b10fee1fd877117dd0cc628e833087f70da424743f5855a18ca198c515065f2ab41b4875481b70cbc28c855c817b008c28e85150107020c5f4837317dd) (q (ReplayFast.packedGroup 6 0x1cc6564239907a121441b421d81ca420a0bdc1a5200505260e581c7157d01de0e581c703920b54169869f1fed01b605f814900ee0874036823902f5087627c87ce80ef3e3c10e81490022006403b81cb003e0724146828f013e2a243a082bb8ff2025c3e9428f8396072417a8011003201dc14687d3014206c41ed8f311e6a1adc26787e4851b02840e482e7043232c20a4c011003201dc0508f8f043a072c0e487df02920f6c14682f5107a086465b428d8fbe007c0e48011013e200c04b8a888473072c0e482f105ce202417a87f4843b218410e81cb03920bc4173883905ea200210ec7db0032071c0088239043a01cc653421d8fb608e400c8011043a01cc6474239902201a43f5421d9022006400881f703f201cc66a417b803e004479580c3813e087a050c0c302f602841eb828f07aa19d43ee40a182f6030c05081cb038e072484c87b904a6161c35087dd031a061416d8f7d0fa607243ea81b305be384c6dc82350f350286050864b0186071c0e487b904a6061405f880b063e13ac00f84f7039200440da82fd013e282205fc1c7171e0832050c17b036212d4061821d038e0724362823905760af43318711017e426412986a70b0e0284602828d10510af611c81cb039238ec15e8e1285770aec189828f0cea11dc05281b1038e072484c82530d4e161c350818d0326301441682bf054a1fba15fc6c506061d0c7e58eeb0e7e120c228875b077e0ef419d837b089a11fc42a885b0c26040c2394239818605ec11c81cb038e072484c87b904a61a84878883a851f08740e381c90f72213211cc6c5036208740e582391f9a1c4405f88330276211c24384850ffa2f5c42740bf890602fa11cc21d05ba118c41981c9051e279c11c823f1b4d0a3e0e48237047a369a0bdc17b01860874424867510ba162425d81cb038e072484c82530fb60f5c35386a1014206340c28c0505b620ac41c828d1efa2102146c3070396071c0e486c3035e38ec7098df9057e0b04146828f1c4519d60e381c90f71192e06181c703921ee432546738d7245ea325c0c3043a192c33983d70fba0f54426467389d613cc0fa81c70aa232a2325c0c303ea05ec0e381c9002221741eb8fc31efd0f5e0bd80c3043a0f5c32587da87af05ec061821d07be0f5c4244663982a3f34325c3d30fad13e6036806f0f95136642282e7106111de42182df1075118e0e581c905a60b540c686a109b10ba6251846d09a109866908d1503f231aa10ec0b10b3e13620bdc0c3038e0724129817b095607560c284d482f7030c0e381c90f72094c0c2801f00223f8c04f81c91ab604b627584f70b09030e10e812d103205ec174845103aa030c1e0881f0e22117c26384af0e7e208c39a85fd04c1030e0bd81d50b02030c0e48caa83ab20840ea82e908a205ec1ec83c1103d0756096881903aa1fdc41082e901861f44608873d0f0e1b0c0e4885306f2356c2b885aa85d307543fb80c30fa2025c174882107ba34f2174c17b05d2207c3e884a90186006427981c90b0232ac4f083d108ce206c1a7918a85d30ba410e812d103244841ed87d084c305ec2c080c307662e2c7d4868314d60dec618864b0cae205c23b881c83ab05ec17f81d484bf34f41198db882f705ec40f8825025a206435c821d05d23ca439f87790fc638bc3e8417b9ec220940ea812d0fee0c0409d812d1032087435c881d0246122456e87d08187004400f809f03aa0bfc09688190fa207540b3817b012a0ba410e882504c21ae48bd873f0dae3d8440f901d1036030c12f8fc8818704b440c86b90fa245ec39e87870e7e1b5c3bc81cb038e20842b983df224e362c6e18dfd1c7e030c2d581f90232317a174c12d103206ac3f14261904a007c008809f103a04b440c821d1ec21f4440f848507b63f320bdc09503aa087409688190ae205ec41286b904c21fdc18081a50276054c40e4261825a20640bd88250d7213ac27b85850746025410e8f610fa2207c8ae873f0dae407440d85931e7a097e05083db09f105ee0ea817b05fe1fda0eac21d03aa087e0e4905a83ab075410ec12d10320b7c17688170cf220920eac17b0fee3d8440f87d107b639720bdc01f002204fc04f414d8cae1a1a096c7e303aa208c18e82fd05f620943fb81a108c60754411831d05fa20943598663102e193c17d87f702f620543f182ad05d205343978785025a19cc11a8dae83ab05ec40a82e90396007c0e380110fa2075479587f7013e025c6918d4f0516352a0eac1d5100a1f440e38b3d104205ec40a81cb09d6007c27b8011043a0bf40da88250b0a1fdc04f8573012e34941458d4c843b071c0ea8805167a2084275801f09ee072400882fd036a20942c2809f153d07560fa87e305d20064008875903aa19d43e841d58eb20ba40e48e0d039a073c3e48663102e0ba40bd88150eb2087c10e87670f7a098412f81d48f7b072c71c476785d2071c6fa475982f620543f182a9003e072400882fb160505ee0e581c702f60a62174c2dd0cc6205c0e5827f04fa182441282e901f61fda0a6c1cb0bbe053416e827e8ceb01cc0348c8e829b05343fb85df03960bec07d8284829b177c0e5814d104a0bf413f414d827e198c40b81cb0032007c0e380110eb21f8c0d0876701ca2afc40a898d029a1bbc3de867510422cf440287d1013e01cc154809700d2) (ReplayFast.packedGroup 6 0x11a122c50d1f823fb2110ca3d07a2233a0eccc1f08e230e20dec1b30f3505ee0a38bd0827714042828b40825317142e38be7024f1f9c5cd4125895e17f47d441218d4e166c2cb8103817a191205fc91111b20b8c46d40a182620afc19c874080ef15e42bf847280e715ec2c1867680d30c2c2e94067841e01ea00fc11707ed006606683ea8023143433586c90669002603b800900ce07d400c8011003e025411981d90172040a00fc06901420024036801f038e072400887e505ee027c6898d1f03ee2be2034c00900ce07d400c81c7002201a403991408143002405f80a1039204840fc8fc4824302840e381c9043237ba05fc009014207d400c81c9002201cc37f406780ee019c3ef806d05ba028400f81c9002208643e9813b05ee0bcc3ec87cd013e1f543268489155205ea03bc00903ea00640e381c9002204a2033c067001207d403680a10032071c0e480110cf20bfc09287f880cf002403682dd003e071c008813f05fa19e404f8b4300ce048403b87d3057602fc2ab8d1f0daa07dc5634067801207d40508019038e0724008867900ce1f4c092c2190251019e03682fd0cf2019c36b801f027e004404f80a103921a4c05f410380e6322a05fc0a10146007c09f8011013e00240e382bb0aae1e5c0fc8d1e80cf007c09f8011013e002403682dd0142071c39f80bf0146155c04b80671a3e20c40fb8314817f1cfc399806d05ba02843ea87d31f623ffa033c0a1043201b416e871b0e66088434b8ffe801302fc0044065812e4152004c0650012204a032c7cf014201b400f81c9002219e417f8809013e1a4c3fa40098f9e1f840d481030032004403980a101461f1c03682dd061206f40e482c10fea0bec17b880b10120b4c33982190e7e1ce46568e131b4605fc38980b900ca019c0938125048a0024382913685831f3c0d481030142028c184806d003e004409f8097013e0b043d382f30dea20223d3c13f0cce01b44058301077a04ec40747878346025c7b847859e7a0f0c0c28f4508d60d3a0a7c6eb029d1c6610c8719200d1dee28985848ef301745ab47698c122c7a3b3c12b02d51d8e048856d04551d6e05780208eb30bdc80d40018002001407547439a123bcc1b58f0e845f42441d0822e8a7b124c23384d303064142060c1a900d6030429e44638a5a071c231452f8a5e45b23a0c4b102620afc1c4809d075d004e00989ea8e63004c50b45fb802617ea247c013091d1cbe00990408e5b004c45d4633802618ca05ec013017905e600981788cb7004c32d472580261d8a041c01301051bbe00991608257004c09546b3802640fa346c01320d519de00991748ceb004c7f8466380264632325c0131fa1079600981e48c27004c88645a780262af227ec013172513ee0098b6284d3004c13444f980263dda27bc013118d13ae009902689b3004c3d344cf802623a2265c0130f5912ee009877a896b004c7c444a180263e02082c013020911de0098f328043004c0104473802613f2231c0131e9a15ac05e444188d2191221bcd110476365a08fc1ab023d0fb635085ba87af063c56743bf834e132a1dec2ef0e490e5628a8ffc851b13ec146427187e209c211cc4fb04710cee23489d8863f02bc42842c981ba0b2218cc50523310c4e0d983ec862312f4188430788d61102182c49b21a50c0e044918485eb165c1ca42d380462dfa160c02315a1091e009824701423eda04cc02d01310afe24d8e34857b0c4c398428f85663d3a146c61f20f509c627790da84bf16242d3424387b632fa11cc61f04e1087e85387b2843b17246cc8daf03fa322a0ecc1c902a3097c70941299b460a346f741038396071c07f8101100e249440640c39a4e08c46894077906204843fd406d8d1a007c00881d901860284036821903920764706406d80da0afc41880770d7204a40ec84eb09ee0af42c28f6110720c6411c873b0e7e04c43b486d70fa6087c24180a10396071c04a83a31896407423d847f098e20cc1f7869f0d423f241e18835032610dc1508103104d04a60e482c100da0afc0a888310252076403b8e630956128441c883703662f820a8c1d90142072410c8e2702a20a3c714415183920b02094c2bf03b202840e4812920321fe2094c2bf00ee01b405081291062048480387330dde053c3ea41298252076403b80a117f61cdc39c872d0e26401c1218151046a126c6ed4151814201dc5fd87370e721c4c396900704861e1439f86ef043a076403b8ddb04660542147c3ab043d090e15f81d904860aec1224243803e0724008809f1a2d04a615f81d900ee01b405081c902520b4c036807703b20afc09480a10392090c41882191c4e087614783ab057904a605087fb0ffe1fe4094872d0e6e0872169c83f106e1ae410c87b712b609046d242438246076403b81c90d7206943d8824317c10b062b889f2857f072c0e482d3025e076400f801101850af60e489f2851f087c0ecc07700da072c0e482ed05e2136455a87fa80ef01b40e581c9108a01dc16f82eb107a2ad44014077839602841478219043609fc30181cb04fe09f441e841300ee20bc0368845014206f40e38863054e109475b8dc71bfe3afc75e81d90a220c12147c06d108a072c0e381c91be2387c710828b105e052443182b30fe5087635c915d17f61f320a8c1cb02a2087433b428d83f2))) (q (q (ReplayFast.packedGroup 6 0x11bc15d433d8836400215dc079097a13043548647126a2a8211dcbb300f2011c1ae8bb88403305c03c804706ba30d20a9c15300f2011c58d8b2104022d0433c859715720df40a28a9710ae1e8a100c079097a1304354841b0c8e24d459b415380f2011c09d8a750fda0d5c593413b80f2054c22b84bd03b21304237807902a6011c22b82010276076425e84c1097e25dc49a893b12822cdc62a84850dd22d3a100c1d900f2011c25e84c101be107c10089350f59076603c86a921aa190a0a9c0790d5203940a981d904762a4c321423b81ca054c0ec87e70312065c0138079008e066c25e84c1032211bc49a8ba5177a032c07583710dc22fac3d1840f18aa171c54b41d980f212f426086a902820aec5f3841b0c8e24d461c415380c6039403c804707c2050406f820102a611c40ec860300f2011c25e84c108de1a7449a83651811076603c84bd09821aa415d8bdf0836191c49a81d882a701e406f81d3097e0854478414180f2120c25e84c10d52190c237842a80f3120c25e8189032212fc26187b300f2106c20e833d02a60ea41cd816b06a205041c388cd0f3622cc60c8ad308e21c6a0a0c351090606443d98079083a06240a983a902d60e6c19e8141071e2a3c5488a6904762a521a8c7b300f210740a9839b067a2bec1a88afc870f120c0c887b300f210740c48153075205ac1cd833d071e045c5d98bb5158a2ee411dc145174d054e0a087b300f210740a9823b077e2aba11dc33d0f6601e420e815309660e1c290851115f619441ce8ae904762ada290c07902822a44328839d14f208ec5344511822e2ed4328839d16ba08ec56244b382a605043d98079083a106c3cb83bf0cd62f2c08b8b0e877f2c2c08b8bc682a71ecc03c841b0d46120c341833d0312107420184bd032212fc26188cd02d60e741df81530cd6296c4578c32877f01e424181910f6610740c484bd097e23340b5839d067a130c4968943127a0f34389433d8f6601e420e81410806106c1c784830d4613042618c0316022eec54d8117077e12cc341892d067a24da259c7b300f210742018b011776050454d81170312120c0c883a902d62b5c6158145017221921dfc7b300f210742018b011776050454d81170836311c0c48483097a064425f86670cd623348598c42870f1ecc03c841b0d46120c2b88683083a0e3c26084bf098611c451b8a4b067a305c57b85c511ba0e1c3d0435188e212f425f84c3115d0bee58488dc82a701e41ce87b3083612f425f84c3186a30a423888ae82831ecc03c841b097a1304354846f00f6295417d41119e761d7429040798f6612f403c8141098211bc313841f02222fdc2038be70b8a1edc24186a3097e130c590850f0bd21e7438e815304ea1a1c5e6866f047a08fc5648bf507462f8c5ef8471077628da0a9cbaf032e1aa414e8b9b170e2bb406741418f6601e420f811117ee101c5f385c5175e12f425f8a8b01f62c84014850f040604540e886670cde1c0c4668bcd0f0609d42f48b9b055a18da08ac02904060d1a088c1110f6e0d4c59641118a222a1c08881f5040629fc3d98079083e00ec7d586c8822301e43d9841f1796101c5dd85c5097a13042378627048a2c6a03cc7b709061ef42178b750e5201e41a98bb880f30d4401a81970d521f9c14e8b8702222eac5ac828b00f23d9c2888b4080f3032c26084bf0e8a1c2438e8aab04c607d42df807907fd04460cb86a90fce0a745c387b3098212fc2868f5b0e8e1e0c3c08111018a0ffc27785bf09ce17a4313855303ea2a1c58c41119eb61d1c3c1874b0dc6143401a84510d5a066c25e84c1096612fc26183e501da044408a81450282051c23786270bd217b412c85c30b8219a433583bf02a6276c2c68a328f033d6c3a2871d01961f1a1a8c1970d521f9c14e8b8715e22c3c5778ae70a1a0a2c1a88fed15c90d462e384c1097e1d143a387090e3a1e0c55583510bd207d406286270f120ffa394cb7509061ef421787b70f021ca41ac8a6e8e531ca43f387c901960d6454047c98f961f2436d874501d63d6c08b8ab28f972a045d5811707c91f2638e87c90f8f171c3e386f88f930d6455947c78a1a3d6c1f28747055a435a3c0c781006a00ac537478195e6009c545447588ea09dc3c0417b88ea03a4066817a8f7b1ecc3dcc63f154d1ede1c78b27071e2f6c2888a870f660e3c5d98483032e130435484bf03ea07dc1018b4d151e2eb45c38053053a3e8452346c9962e2d140fb86c8870b0e1460447ad8f5a2cda3d9c4bd09821aa45c4908512690bee25e84c305f51ec649a8bbc8f5b10941608bea8f4f302408d8af6857f066c0cb818903220afa3cdc4830d46437a3cbcab30cd62aba3a0c52d0aa11ce61c78359164d1cce1b9836106f224ca38dc14511bd0b8e617837706ba0b8a389c47118310b8e1718aa08dff04fc03e46f58aca1a042c246c98f822c5c5438b74870b0e14550835b15290e161b1835f185d0cbe1c28007065d165e2e285c70b2e2cc234bca4f0bd11a4e26084bf17522b3462146798d5a12f426183a9165a16d4459467381ca00cc0e887030f0619cc3f38403158642d456d4673890612f4260842b21ba2b5a2cbc7e71631155e0fd8a86862b220c43d848510f90c2628180351ecd0bee4598b8085c71fb460442c1961a2b2a15fcaa1160a045c5de42bb86e2) (ReplayFast.packedGroup 6 0xb242d781410519140e752866b1d550a3626288b30a96150400484730a060a3449a8e4d07b621a22d7c517080611bc71981410e490b267ae803d00ea01ec26288b30a96002467a85171efa06040a082c9080611bc3928e328593145c26288b30a820024239854b0a0624d46c284231ef63a9483288af090a088210dc00900f633d428b803d0436402c45985410a960b247be8f5d030205042818473126a361421184111ef63a9474e88af072e11c474442c999ea01ec80582c91166152c2a08517007a22cc0048f5d064a0a340a08472864b28344ba8b5110d10b26726835b1c890a9e45a886907ba16bc4f2891e8437002403d820b19ea145c01e841b083a10542018d8d15d635c46be8d871ad2360c0e0852504360ba403a8f5d002e0a9c2a684ef0a522d54141828704e60b2417c82c705c60c6c8aa8d5a854f361c5758d8d0a8213540a0818108e63dec1cb82831afe0d5c19385b31b15086e20e8d831af235f400481f50a2e22cc2a5821b141a3df4237818302821c94227421b8b8a143c19285250382170c82c82a715561c3438587830e3e1df451680cf0ab235ec6bb821b209235ca0a0c58f028119a638a822b21f613b42dc85508ca33eb41d945998b32089c0a883a91e3518de84882b08bab175452083d9147917561e783cd14bd174e22d8a508b97049410f45c393ae0f44449422184420f6c88b45978cb611fa196c30d16c2066a088ce47064e392a076c325065900b60668145005a044436d80ec89c3171446e432f9b8a36dc6e18d991b7e36ec0e083278a0e156c19384710b8a1dfc27087531e6e0cba196c5c50a0e0204016855b06591636185837c87230e4423d4137826e04ce09980208aaf145c29a803d22a514d62c987aa8a5f22241e883db1355111622290228a43386c5af8e2a8a230b7c89145038e4a18e227cc513207513ae02d8057032d00662e28018898705540cb44c18b263cf41e39062897f17e439844bb8a2612ec894406980d212fc08e81191ad512fe646811b18f101a66b78c98808f011c03444bd808e1de2231c04708c512d6023852e8967011c50140d1808e0342069c04701a511d6023869a88af011c3b64439808e45fa1f3c04722d50f96023910087c3011c2e943bf808e172a1c7c04722dd0e1e0238f1e870b011c8c7437d808e2e8a1abc0470ba90d460238a3e867b011c27c4317808e13aa184c04720290b8e0238f26857f011c3da42bb808e1e5211dc0470a69087e02384b48403011c7a641fb808e3d620ecc047043d06760238f748337011c3584197808e06720c8cb532295062602385150b7245aa0a9c1a505c20c5c7da41298cee1912093c3c7204903160238779069901e602381c70cf615ec29a8472808f049c59180470252049c06280791716130c67a835306ce10646044047824e011c09480c50986115c67a835315ed011e0938129018a130425f84c306a60da41b38c2d1812011c3dc8bb3182e14347ad87810e8e2e743c18acd1806171448741298322049c02384c30982031461683570a0604a422b80350312018c03c8b8b082e10041848c1718061d143a587470b8a03343ae86e30f062a5c1f280191eae054c2f4419182520624260812700f22e2c25e8afd0f7200d461a850d080230ac2e281d908dd04a60948189985e049c1aa81910e66011a093c07917162dd41d286ad0b720f9c5ba819b024e30d46198c2f0a0e065c0c48c2a83372dd403c84151715065e0938b75186a171403c8b8b074e2b4c06287ed17fe10d42118afd019a00b40cd83ea831301e42048b8a825301e420c8b8a824f180c26084bd126a049a062ca7f0402062403c8b8b097a13043548029040608ec0cb8415080211bc3138643071e031428790a9025217141ac8c02832f065c0fd423b832e01e45c5841703f508061008a75032e2cda100ca7500f22e2c20a8b2104021ce4023420186e22c820fdc1fb05c6011a0fdc38f0709066e06685c50eca1d74371879d0d2e03aa0cbc37906c60dd40238191871e2ffa0c4c19b032e12f4260818903221aa454281fb177a24d41b18647071e2eca0fdc0791716105c03c8b8b097a130435481fb08de10543218baf071e0d645d941fb8336065c25e84c10312064435486450f6107663138a6682f7171c14586f91e862a5a0a9c1a1087105062bc85b88277146437a412780f22e2c20b842117d5037e00e822c818b2acc5fb8359182d01e606281d9097a130423780c503b201e402384bd09820aea062c0c502821f9c14140c58fd201e422b80c501be046c15f80470fda2c1c3d340df80f2011c2418127175e140c09d843101be155c58d413b897a130423780790d522cd2093c079097a1304354833d00f2066c0cb84bd098206240c886a90c8e1ec2062c079018a115c09384bd097e182407d88cc818b01e409380df008e054c0fd8505187e429438280c50dc21bec23a817a824f01e402381530a0a120c09d8b6d040a08040728c5f085e2a1c093420180f2115c03c804702a62db4102813b0d52190c28284bd097e2a1c5fb862d01f6239449d8487128104ee09d87ed047601e41a8845702761fb402381530a0a081418c8c5f214a1c1438180cd0dc21e0c0748145040219cc31683a90bda19ac349435180f21aa43218047097a130420e82bb926a0b8a09dc0790d52190c09d84bd0982)) (q (ReplayFast.packedGroup 6 0x19f41f342db85b6197433047d58a5a0e1a3e9c51322ee455433f83e68fa32d2c78d47cf84ce0c023e6c931091612144bd47cb8d4e19123e4c6250c251bbe2959186833b0c340cd819d0ddd1f1e2b787248f7b03d401047438e861ef467983671a091ef61b783751de11c8646b872121411ee632e82da8f6f117c23089208f6b363c7688d531d9a00b476947b3896616123d8c45b14990b3e2b582ce8f5b42bc21747ab8b0615ec31147a780fa022417b82268f3b3d7c81642cf859e08a23cdc2db06011e5e1c68f3c84bf15cc12f4795897a0d3a3c4c62303351e0602b81f080170054005477f80d622323bec5ff0d051de643382a511091db615289968ecb11448854757847607c23aace3108dd1d4e2b086ef8cba11ca005c00b0ddd1886425862108e51d3e5118a26888b278c2228a1e835b06b4435474d87c210ba39cc5fb2021198633084728c47188c30f84728e6715b47cc80bd1f0d1cc637282548e5f023c58847298cfe066a2d7c5af0e52339c1a98ce48e530d7c1b58ee0888b0ab448e405d80ba111238fc41507651c6e4b582e513f91c4e4e582a511fd1c3633b86428e17021c04f429783a60ccc1ab8297096611ca37dc5ff0d0904ae0f8812b020a065a377c0170ddd1be650683cd114105b60c6818502d91ab634f86428d4737743518c9106ee377a351c36906d6327215fc089057e40c2117c0890ada3e641178396872b1a841ca86868aaf00ec143433d8aae000a15fc089057e057402d833c8d3713048c445af9dce33a41ac8ee28b3319dc10f443f887e0d2a1c0c03d201d0d461ab83bf04fd0c9605e90108593191c32485190ced0a3606a802083b319ac3388e6883830d9c6dc4189809e41120b8c4a10d05000e03d800302e20e0401e8f5d00ea013c34b81891d3236e411f8ee50b32076472e418980f6000c34b81710d95000e164803d00063d847ae809e80070a340018009007a16bc03a400385920e9c0e080e5000610ac0b883810a2e00f47ae8075013e1ab4143804f00a20c6c1a886a280070b241d384d102e233d401e840f031224d456c807d059205c41d384d1007a33d420781890d3624d456c808900060e0428b86ad036a21a41ed83248d370b241d3817119ea1a6c20d840f09a2062449a8e928d370b240b88f1b0112429c0e080e5007a0a1c18d869a8dd3133c2dc42c987020a3401e82c90dd11bd66e28f211d691ba60b8828d1eba050456f469d8d520a7a153c30d059e0df2146c69d051a145c0b88003070200f419f82a70d951b3e2858241214a033469f46cb9d023a6234ec28d0a2e44240b88003070200f42a684f309da0cfc44b82a7002e3c6c3978b4a851b145c2a6852909e605c467a803d06420a347958f5d013e1a72146c30b0a2e1534146837c8d373be434d469d807a3d7488e869d20e50a360b88f7d1eba0c6c8c28d5a82e31b2c2c0817122ee0a34185831d0cfe0df2146c171007a145c1c080030d96160419f857b075201ec367828d1eba0a9c11581508d9f1b2c2c0817122ee14a467a88b30d9d1b8e6dc8d3d047a3972367c009007a3d7434e911d1d2505c6365857b00120e941d4807b0702145c01e86970a8602f433b86330942423c0b884031eba01d42ee804f02a20b1c2cc46cb875201ec28b86cb22aa16142a685650d2e0542365c1c101ca01ec3678009074a0ea428b86c90b661b2c141828704da0d5c180818f030e05aa367c00907360e9428b803d06160c8436785b30a961b240238075077e16bc21546cf8616433489491550b0a153427a8f7d0402034c322818100ea10ac30c847f002e0ffa365c6030bf21b248aa854c8d93150403b46b18cb611e20c4c449088e065434f86a70c760622356c009020a0a7c19f86a98d4e16e2352c017112d043e06c810e8d47103c8578282867f0cfc02880748d3b00f4201846f1c6601d2292c9e513ee1d5221aca11054a27b219fcb33053e14a42a640ed8d4a11fa05dce111d0502de6df8e17046a3ab2001c003013307d403d400380060e741cd8e24809b119c268402388d2113c34f86a70d5616e41f340039c92000c3568381038233d47228e4700460ea402640818a1e30fa026c35b009a100c726404d8bbe0442011cdaf0776008c287803303a21bf438287030e123cec37086cf0f06013404083831c9e37cc5b484df0132051455585e9016e02ec36584f0809b1d746ac835b1aae100c2708d5480071ab41c081c119ea0e9420483a7082a03b40018dc91aa2090476440038d520eec00186a30d39000e6eb8ed91db6381c28785c5086a01342928003067d1a8e1dd8b3b0eae1c1c8ca86a281db38047668d531d8a3b5c0768ed08d5b392467a8e451caa106c1ad8e4c8d530d6c76746a386b6374234ec35b1aad18de6ad86371f311a6e17180748d2f152c349c2e9116519e66c58d690482343a001c74f0e9a1c1c79b80028ce71aac322421b8c3242020e0c07b03ea33d410d8db91c9239ec6c0841d084a10447498e9b1d2218bc28784350b8a17a43ce87a50eba1c1c001c3eb00060742088ce451be6394c0e085250221170e05e8128822339540888e4e851b002410586728437002403d820b0a2e00f4146821b0b8622cc339c2e9210e01d400b872e8b870a3410d807b041600f4164c7a9009e01d2146c07b098a22cc2a5800919ea145c01e80751eba) (ReplayFast.packedGroup 6 0x3960ba8069054623641c8824501ca0c0c04482a70c4e20dc6608d791b5e44ec01381cf08c6203c1418e5507ee392c1c290ae854f15a453b8a2b054e0aa628a854e81cb039457f424581ca38920a9c5670ad60802034c1750aaa054c03485b683f31bec34f908e80d3189c13d827500d2390c72a8daf048a38da034c2a900d2236428b83a70e8207e2154ce2502a70aa40a9806d0a2615ec41542a991b20e4413d87cb0fd10a8e230806881cb0394151815283f33dfc26381f91ba50a8e289908f0c2e1542130c4af0c1210c2034c06902eb064446c406980d21552072c88911b101a651a80e500d2250c49f857311b205d43a185170e82327a0bac0e502a7215c3bd40e591b2423c2ff869f0c2e186c034893f1212154428985170c0e1a0c17f82f905fa120c4708913123a10b415186c301ca054a034c8d90c062ab43e588e300d20aa42f68603155a1f2c03482a911be047442b877b0ae63342034c60300d216c43d840698c4e180c42b877b02ea01a46c8857300de338c66b8c7f0bce00d4475406990ae145c03485510a5a327c120823504c232bc474ca2b14ed05d6313860310ae1dec0ba88e90ae601bc6d78ce319ae07342f388eb9f7e0cd2474c06f19c105d628b84110aa214b42958c9f02ea15cc2e948e38c062ab48478617184615422f6c38513e1179e2f684db0bcd237e1c289f491b3236465e449b8936197a46cc8df08a6118446c88ee91bf23cc22d89b111b3180c2d847bd81fa1ef225cc4b91f3922264448f18910b185c44248d78432266a463c6ed1e79230e66582031b7922ee24488c283f333740fc8e02911314b441b48858c2a01da3f4c8570a2616142a885290e511ede47c88f511e623b44758573036616242d443df8f6e1fa216bc0d508550b562d383c2844726fc1ef888e82670b5416b82230265139e06580cd1d75059627a84e682c3128c1db415b895e0eda0acc16502b6065a06ec16102b2065a06cc0d901b91c6e485871a90f71aac32148678a3212cc33d858490cb356c16387928fdb1fb48974863843e1ca403647ed90c61fb4736486386ce21861b68e969087210c3b2869f0ead2176187861b096520ae33b908e8f130c3c3c4476d8eda20aa42dcf8d1f3228ea018c0370061215e27684e50aa11f3e14387cf050521561ae8e8290a71a7c320485185ee06ea427c6a70d4217742d3484d8ec6356a3dfc7bf076d212e476898f054a2682424c7f30e52030a273c4e70b0909162e38244908f36a48928e510c56395206dc0db075d21062d383c8806300c468941ab8356069447147cd9c9634cc7238e4f005a35e2396c4c50f990afe85e82be80f3160c03c40138012004a0f2c62503c9132e00484ca87231cb45b5433b90822daa09cc139072101de0048076820f041c19d457d8afa15dc00484728477074c11d446588ca44721a2c6a70689211687c913884d3430c13447fd9ad235cc1198d0e8fe31ff473047e39b6639dc1208d368fbf2ff456647d980121f62216c283215e10b214cc7df038e0a622cbc1cb0b661f8a138c27108dd1206240840d0b2d19d686186748fd70f8422544658fe2119422f87ea888b277c222484388a244b206ec0dd032d1cb619981fd14f5040e29f872d0205210619981f7162920fe420883e905720ac491476d8eda23e2420c99905de0b844cf483f92aa3f744a747ad8f5a0a1241ec3e10d6120ee23b844a8fb3133c3ec468d8d1a1a1241cc26b099d1886310819a906f17246d742a1861e15e403b862306ae0a8241ace091bb207e467448338b2a34aa3fbcdd519150d561aa881d0fed20c607880f700411f1e34f87c6864b163c2c8832484770ccc11d40ed831e03b211bcd1d046e36aa11ec23d046234ba417cceb0d4608c4659482d9c4e35741198dda905726a415489e89053337476e82071ba5209e35b8f648a4324e4323411f8a4216ea07fc0ff023d209647989a3054a26420c8c19120fd14862c98520904719dc19643559cf639b41aa8e92904336e46fc81f71c91207e69b8db30466383a40ec36706b639aa038c02900e11e6e0b3879a9037336c40d837706d63b0a40dccd706d2337a40cc6430836191a3cdc2750f35007e013801e902f36e472e823f1d3120262b582289007200c404895d05ce25ba21bc7ef0656080c0fe8437193d205618784730c460d5c87448138ad6066a2dbce411b5e08fc729448f891e424c2db86430b1e02f221fc4bd087e065a408cac11722090458a480f861a0b1c1008282901b02ec833910506b2451a405c0151f3d202616f82ed12c9201e05f88e6900b3e7c89a480385d60bc41728a009003322c1b58db28fff3a641af8e828ffb3aa411f8dbc8ff7322c6da83591b651fe65ad82311629030e82d80c3047a08dc6d145d98bb209fa3f9d0ad0fe51e4e3c98db11a6a090473347f79aca39c23face431c920d4c72247f396b6417456047ef9c1637dc72947ed86e639d23f4c91d08ca287a3f3c50b19491c8671e8eaf0e423a7a3f2c5631e791f8e1ab86628fc342040c98f3c8fbf188c14e42cd8b660b323eec7dd176d0b361ab82cc8d93002436440478616011c1df842e8fbb0dac54142cd877e0a0a047c08f05991f6e83a88f28b1b154c392852b0b1a3e4c7f5844e8f7f12543df474d877e1d323ecc56f08e51f5e3ea820c8cfb144c3d946618a2a))))) (q (q (q (ReplayFast.packedGroup 6 0xf223cbc0210d3a1e5a3bcc7ed0ef11e261608ee28ef33a4c4308e6c86e30dc469b476d84a643023a1c4270e860ffa129cf8d04a51d968b180ad01620d2a129c2532312138c7de475b88ce410a3abc67b07cd1d0e88a84308c0b18145304701938e26fc24589528df7171c69846e9a05a3d5486044cb878a0f0c057914e84a73e348c484cb22ae094a025c04b0389091e1238f408d870f6c1ec888c8d6f252424588e48b4316840cd469d81561d6a334c0570791168611d85a08ccb0df478c462189421a1a2dbc20719d112f6098847a892b1a7c3538620850b0a1421787df0f59123e34f86a70d561882104c203041237aa06fc56b05a2037c22b4455802a2c421fec3fd14420bc44b443fd85da0bac4c14065836201921c8cc0d147211ca112c4550e01024e0078d028027024c07b8093042a004a10fc62d0a02007a009c225091e004c004857f043e0aac3348839072104f61fe80c5069a005409e446ba20e040c23582aa891f024c40d42258b7a024e1068013044a024c29f83210a2616cc0048f610b0215e42be88230c7e0c04398881510062dbc2ec80d28127024c00982250642144c2d9839185560c3c00485810af219a43c4862306ae099c332829f092a43b2049c013044a0e4419085130b6600247b085810af2208c1808092872308942d98a15226508960098f47044a152c2be846b0b72441c89a43258d661a0a119c6090d0508961068013094613540c1821f044a1a7415542258026402c23385b91e8e441c3fa421f8642004a0afc009091d004e112801301ef002419285ba81e30b442db4013844a004c0048abf04d6198c42e85450dd1004e112801316e20e44185854b0fba209405f83db16f902fe3bc8886814f39a4733866b1cc50186085806081273904660883f00de02fa009c225014e08cc35b85b30a8a14fc2a58009002618f431f80d3065a087c25985d906021b942cb9135001208740a882830a5e03c40ab815f01ee024c25e46b78a9616cc2a2853f0012004c31e863f01a60cb410f84b30bb20c042cb8167050508ce7b782330c2f21341d84233844a16e42a58f6f1e8e42fc35b40a7844a3df40c287a90a960c7417981b50d8616cc05387a9200a054440f836b191632b41198c68814f0c7417987a9200a02541d583a3043a3cf429780a71d2a185c70946c38b723d1c87786b7843a14bc78d45d98bb2181a34dc06b119908961128e2a86e335141b88c68844b0834112458d8d6e1d3a112c6c30026460c2378f23044a0aac832831d1efa0bcc0c182290b1a144c34d8d5a8b1b11bc8c180090b191a6e4068f470a561a6a377cd0f01723602030c0af00c11bb6853881314ed1b0e7218cc106d6392215ec2bd12ae236c156896c8d373bec7cf90fd07c62a7406e467590d20f6c222466980120aac2bc829a8c2f185c24588d71311185e4a582191299029e17e82f3014d12f625e80208c0b122452b40a79316267c44889af014e27022fac5f50c0a11ca30ac6ef08e61c943f5460784fe43641434569a27e0d0205fc0bf100e248c170891686df330415cce4306de393200dc2b900360742072cd750ad203922f6c3a509a116de2b5866482074624081457da016004a2a7c9f320661e4a26cc5f90dd1017602e83ca8653164c8ce903084bf0d3c8b18328839f3e447f340fd955a1a0a072ce4d167e3612034cdb9198e080c724401381fa28d400980fd00d22e1412f80e50f96073c70a8b851b7a08c43f48e60839f144c0e481ce84bf14ec0098e4d01fa01a475484d90a2e230c6de87f115b241cc11f81c90112010442b839d0cd2154453b867710560f1c29682f30cea097c3db44d9802644e212fc993104a1db412f884a89730df423940fd802601a407e8cca886f0ea489840fd8aaa03f20bac623053d040e791834916f214cc14f4069802600244228dbd227a01a4081858f0b720ea42b28ad481fb3a9c1bb8e9280d3004c4228ccb1ee639f41af8e92802705d407e80690a2a004c48141258a5a22b207ec013043a32f2034c013126a049407e801300d232f48c1854f0a5a12e47d987931ab610dc71887651f321a6a21bc2ab23023e5a216c11d0489089679187a90dda0aaa092c0fd002601a449a8cbd23060e442a7852d097216540928a77049a0afc51541259e823e340c9805721fa210a07eccc106ea3922009c60300d219243228619085a18543e58aad070a151429f867301fa153c3ab81ed00ae004c7b740fd8c0601a432486450c3210b430a87cb155a0e1400481030a7e19cc09280fd050e09fc07a80fb044a09ca216c7db08c2116c4d840fd8c8a18543e58aad070a002432481030a7e19cc07e828309b206d4179842d04e642bc007801d002e10ac04f85cd074a10dc7b7822689b30a0c26c85cd106d136600b857d05ee09ca07ec3850a7e03d407d80fd0afa20dc1c285450a7e16dc0f684d9002638922bec301044b20dc3ab81ed07c6089457c41258c8a1854324853f0afa04922e4cfb90ed101a603481748537188c14d45b7836a0e142db406991b201a42a7852d0aa2145c42245b787c617322b4c11d023631f22a7c5c90fed131e28b874083fb07f464d42a7a1d23e72151c7e306de09166688c8b048231a20fec20303fa3672034c17500d2180c2aa40e58a2a18ec2ff87b280d303940348286839f155442b882b0ef5) (q (ReplayFast.packedGroup 6 0x1c2c20f840700120e4c16c82e107463d740688467211a0d2c16f871b0ff60f3c118817281a303ec8188195083e107420c808b075a0e8c16e8f5d0726002420382e1007e1c2c03e809305b2034409c81dd04fe0b7442e86070b9213bc45c81bb027a2d221d1c009080e107c07d9031032a107420c808b075a0e4c170803f0e16034404283e30b363d7421f42e18b0602141d1827505c110fe459843f05fa1e240fa85b70f8a20d221fc1bb087e16822cdc3ad08ce166c7ae834b0b432d243e985ae872703ec20e84192062022c1d68195042603ec8188f5d083a38aa0eec46f01a303ec20e84192062022c1d68195010a0f8c2348f5d0b360d2c06882131691034607d83e32062022c23480850b360654236803f0e16107420c83ad001215ec0398583223e0e4c25d85a10e821da40ee80d0872703ec20e9031011611b4234808507c6166c4598f5d083e101c7bf86270725162623b844e892b1cb47eb42579f22095c45681f28917122c45d43fd8a96150c310821285c3213c8ce41d987fa0b841ea82de814f029c0ec866c832b2a7424a8195083a19ca0cac195030e10747a28b850d56104443a4495a14e09ec0d644379b7e350c1208eac884f051c1e9c03515c50d9e44b830980a6019a15fc51909721d5a109c51322aa084c2a642658d5e1a9c2d9867c811b02343684251878609441e242138c7a19f20efc2130af904de03681370611043e0878282837b16241e981bc815b09ac403404b80da17fc3464025a016109c29e83670b66144c00486c90af20f8401284950c2a111a012c5b30a7a109c2a0854b0ad200941d289351b410096213853d0a8216cc2b4854b004a24d421b8354804b14f436485b3084e144c00480ed0a8215a41b3835707c215e42a5804b0ea61b941168a77041601fc012404b8a7a1b242d984270a26002407685410ad229141b3835707c2152c056807f01120ebc0018025926a29140ef8d611dee3c1467f8f071d723c34012804a83bf22bc5d0835f199502b6213853d0b660d9c36483bf06ae002438a81df05060afc132803f0159077e29e85410b6615a452283670d920efc1f083af000608340ef80090f7a10aa213c5130a7a0d9c2d980090a82158c23983e1077e0e6c1cf84268b9b125422342f189160bc222ac5cd08aa04921adc35b06ea33121b3c77116fa2e1446187e106ce367c5b848c396fa0d6c5bb4771830e3d142a586c9032a1dc45c247e194f60dd45be46158a5615a43f08614915b150410b489f8a56223628a90e09113051c07448878aaa240c00947ad8a1e00a410181d0868b000c1a2900f001200ec3d887ac910b082c03d4875889624d22abc55700e9219e481886180f6004a42fc68310be1954329863290bf1ab4341485d82062c72429c02f005231a2368d18504a2066a360c1f51bd207d403d81908923143c2f281d080bb064c02e42ad855a124235eca2b162115de10b857c8973145433d85770b660efc25c45b5a07a45f22c5c643110a16d2060c0a30b16030234cc0a50f861a6436846bb8d761b0435e46bb937a1aec4df484b86160c3c15542c385862fea421c06d0ea617621c9c7c11d3636e473683931d211f463e886ca81a306ec068453d80f615f2249c5130b3245da23ec49307de14f4269869f08f90afe12682be8cd3430433481f281c7063407140ff80d603fa103cd1318d2081c6a2483d8952160c310468587b22582320c06d0c82214c03986848cdf1c7c1d8412da2aa146c096897105b50d966868cba85d70d946af42e58cd6450a16fc2e512be0b7c4b342e585ca0bac4fc41d98cde076475a466d9d5a19b475740f186ae03c40cd472f8f261cbc0614837896a0d3a40ac81512a51f5e3eb82168f131e246ec482d96563d4a1d1c3a3209a3cf2415c1c700be0082414c63f0aa908261048828889f123c22745b79dd216dc6ec4497892e25c23fcc69f10cd12464fa8959091227ba189c145092104ce189813287e70c4c1f981a91149038e0c980e30d390fce1898133123909667b68dc0836300741f9883a835b1fe45b74133836206b2056c259015a04ca411ce8f1d5e11c475142559f221e0412a413382661cc2059c0850165206e135807685e30bc441348119626236a3f5cc7512311f6e69e8e871b021fac74a42059d2e36e41028e48886b1f6c74a42af855e3462104c2091a16081464d42b3856610d2378c4670de1028600480a08d731ae48bc47c78fe62042128c56704a10a360e5828c85430024150473383921cca095c1c70255120632d8480897f1a9c3e3429783960a5a152c009097d03061ee80c081ff0a9407f48159376121c4df426f85aa0f14137869c8c0b18144c08987090a25f2389c0971a790ace159885e847b1c4c4ea4237847a08dc416449d81c212720a1c14305791816302848b090e2972409c5630ef5203e34e8f3c892f15947d19004829b125c0a6425184a2418a11ec23d1059201e277861f21d1200e311864a8fef0f741e8806b12511c8e4c283dd05c31c8c43a889f05c2220a076c4ef01da20f22cdcf3d078a166c1a740e18bb603843f447f5920e3a423f6cd351af6396c731802d1cbd132e1e38f1d09951fae0168e908fd31a743efc5a71e791f76742835f19a51bc6378840900991bc637884488fb7333405c8d428f6f46241e386e88f63003c7ea47ad8d3a) (ReplayFast.packedGroup 6 0x145c19981d30d5e0664425820d000607645394169953a0ccc0e9830d030e063c185853b03fe05ec5b382a7055a09dc1078b6f02d220fc2ff884a855b14ec0bd8b67054e2bac8588b83172a14043168b390f4a1c1c18c8b14854f0ccc0e98279041e0a9a0bdca9d02f61094199828b03fe14ec0e9830f172a21ec316820f132905ee199828b15d60ab40bd8b94855b14ec54e830f0d56106c40c8b850c62046c48642a790f6212a150c52d054d0a760e384cf0b2a201c419428f8d3a0f12142c509084d02e674d80b91a9109c6066882c83bb22bc2448220833b06746b68027192901763b18475101243bc02e819a80e3080c8524005a14a001403841b1804a0b220a4c14903b902360cc808c801f003c0d8426f8c3e2ca202ec6a700b90656233847c82670fcc2628132813f00fc04f815d032a130a011c0230891072e0e5826e84a7072c24e42479092356a070c1cb01c108c6295856881bf1a8406f40f9830a03e434e41f38cae22a20eec61b0c2507662dd800d0b7103b630480ec839f024c30e41a388ce2b320d0c1a10346069443540ed83b211b425481d903e608c47f18185211a160c256856503920774353848f0c4642b459789271f32073c79e841d08060e3c1238869057a149404b83dd01d9091e3da82471d8e0d7c66f424786ba0ddc66c41dd895242340ec81f3046242b40cd868705f2160c2b28229124e3e640e783c7083a100c0ee42318b0615940e4869f0d42196433f84a104523e6458883c7002a119c1a5853903d217620eec1c90d4e13dc0ee8b2905561f320f9c1d9215a07cc23687d283e73f8c0c284a90b0642b42b281c9072a124c277852b0a5a0df442086590e6207ca0ecc3c103b107ce8568565039240146cd865906fa124a0eeccef042907662b2877b12e2146c6fd41cf924e359a0d6d08d082a135a0cfc44b089214cc1a6419d805200cc641416d896205b20b9c067042904e681e853720bd04de1418a2b215d03fe069857c81db31bc1758d62801b03b41d5800c81db009400684190fe60b3436440479cda0b046dc400d804a11442a585130b6615c400480ff008e003400a801d0b021b243cb8f9f027210741d4839b080604dc16e8173001203b43ed8003115e08840ce83cd07b60a840d38878833b06741e8887d09123a2c1dd8e7e833b25cc4588489086905ce00a800d0ece2d940c3843908dd04de09b87db02de1fb418e81d88273002401285b30a82152c07f8047002a003400e87970d9206741f08139035a091c0b9819e835b0ac404483ae833f3d74009419d8b020c2c18690ad0f8e06b404d830082e7144c0b981f2808f1b2411880ff0a9615040ce85810af2144c2d980250012011c068819f075e11bc8b88725039d011e2fc85b3008e1d34217830f061a42b41f883010509067e00482710f79067628985410736002401284030d620ce420d83a9083a1b242c08579046203fc228854b0b6615c4237829d08661c942c4847703ca067480781dd045a0c7c12988af044219343e6828f06160c747be835705ba067c15082ad086a1c8443e88930e3222c2156c605055a2332150c64d090a209a147c635088a0bc415e42318a821b242d980250a9603fc07d828f073608c41d48b65067215e4289800908de0fc42c49189054206d414e86750f990a761d487da84e30c7c237425f831a06140b542318b6600940048a4507f63cf42b4843b06860efc0c68185106242cc21741dd8a82144c2d9802503ba0ea40048473153a09c20eec1dd0012150428984730b6620c411883f1089e0d3412f828f953a1d3212fc339073642543b3423181fe152c237802483bb00242a0851308e603fc2a5802503ba43cc07f854b004a11bc00485410a2611cc2d98725089e06741a687bd04621604180839b118d08c602389c9085d077600485410a2611cc2fc854101fe152c289800908e616cc01281dd067204dc11680c283bb0024239846f07e21ef421740ff84621b2407f85411d2a009423384d5030e06142d981dd0ad23cf413883af000639fc1af8ccc846313540c3823081ff13540c380ff046316cc1a886c881ff150407f81dd804a119c26a8187030a060484690290a2616cc004856308e63dec1ab858106021ee43b182b104be417a07fc2dd03ba1a7c306802509aa061c0c085130b66002423f82310b0215e4364862301fe09c61d480d10e9903fe2d984d5030e1b241f081851e7a067c8469029004a11442a5853b075e10743ed827107a203fc1478611120903fe4f680ff125509c61e88a13141612244b3423189aa1a7c0c0847f033e4234814802508a2152c289853b0b020b7430680090af2188c43488811dfe21dc45584891145077628980090a8213540c384b308e6002426a81870b66066c35985130a8206748469029060213d428984d50306002440181870b66066c2a083bf1085073e32d83d71ef505ce2378f23052e3d7a09ec193053a1e02068c41d0832065401f80fb00fa40c41f1808501160eb406883290af215fc09e817308ce0d2c7ae84d50306004c2d782750532095a0b9c0fb083a1064818808b075a0344194803f032a02141f1807d1eba10740098173042e1b242a5827104ad05ce0099189039e2d2209ec0fb20620344194803f07c601f420e8f5d05ba201441740d181f6107420c903101160eb401f83e300fa))) (q (q (ReplayFast.packedGroup 6 0x342a0800904ae106c1928f47065200342418f6f04d90ca620d848300120e74358831b065219ac46a8883046606b423388ab10e61b9c46043299d36208c1af88af1dea3a1218dc483027e3d8416d866b1d36208c45742db84420d2a151c09b00a2002453683c7031a061430983e4811b100c241800d0766023400684830c6d095e201825684db21341d94257883a106c00681f5033f362c7508027033d08ce24588c9090e233a0cfcd8b1d6a370c0cbc0810e0a1b8437e875d068e3d4c2448f56811b100c00680510a8e150420d808d1f1a164c8738009082a0ecc1c5847304de19a4106408d801a439c35485470a8202341e38fad0bba09b481c408d801a1d8c337405180463d740468197112e0144027832a832f02340068792811b0b8c7ae800d0d52082c6ad808d1ab61ea481280030c2d055672182c11b5d040e22e8322810f021c2a58547041600342a0800920e63894151842508461bd48058437064a18bc49a842d01af25044a486b7090a0e4449d408782aa0f8c00487bd04160214044825701ae02242a3800d011605542a0808721ce1f62043c089010e151c2a080090bf21a3c135826f04fe060c16d86531efa0c0206bc0890a8e0034004808b010e035c2a08413020613d42ed85d7053210340c1823304fe3df43cd41038902311206bc1550a8e082c0cb8183030a0c6c06b808904ae2f0c194810281af00fc004802101ae067c41d846314d90c6e01f800d0012005402f828d8d5218e20cbc155007e082c2a0870b007e00241ab8197010a0224199810d04ad065e1ab8477051a00840cb8f5f01ae0c3c058819e82ab05740aa835700120cea0b3c16720662b62011c63f0a2a105c202841f0932003418d849d1eba414c7b08a59112e11bc02a8022894338cc44b431b893a0b8e00480391eba3be418d82e30d4a008224ec499001a105c20d83b68933106c31f851510cd124e4008db888ff14347b3447d8112414a23ac38b05a9118e247838b033d05160a28d8088af002426743fba07216b21f0c67b07f60f8221fcd691b1608fc6bd42d385a61bca0bfc2d302fd10e616986c685ff182417f41678fe2059c839443586ae083217fc0fb05fe0a1a1ffc8b30dc50d8e0aa812f0e5d0d761ab81f086a71604459434b9b7236043fa8e9a8677026c418432b813e0a1a178c3b51f32356a167c63f00490afe17682f0823f0ea408f80090a9614fc01285b3075218f41968351124e0eec430813d1e820a8215ec515062e11ca077c11701dd091e3ce876c842304fc07441eb89f614548bb81eb08e506de28c857b06a611ca0b5c499026206dc0b541eb8ac208020e2c1f70581068e03d8886828739341b18e4482231ce41ae40ed8d0201b415f40bb841a15f2048c60900930ba4024407f9b96373c2388dd2809306e425480bb0092134403f839b07522a64048828303461f341558523042d0246254841d09a101fe25484d5030a012405d8337001212b40dc868b0d0605c417c865500fe10d404883e3173203b410b81ea81db08441558afe812312a4345868305f2195403f8a6b1f52091a03fc22d060602441d9404988720ba425483370012153445c852b009207544204049866e1534295852d0676195c32c9087117202ec25484ad0372000c076809307520e7487f834b009a134403f83ff083a0444434852507ba36046638e871d2a3a4471d802700920712076c003066e0cec32c80bb095a06e4076839b1f320cac3f78869057a1fdc38940ed817612a425681b901da0e1c268841d0806050c3e640ed89520eca05dc3370952002426a818301da1a2c3418fa902e21954325807b053e14dc0f487d1059e02ec1af914881db12a426a818309a20cdc21f80090af60ea43d5880300f603b412386a1053e14c4201826f08e510fe00484a90b0210fc7d4817109aa14b4889443f98a616ea21ccc53125d10d62ce8f40884f164c32f4169998e3a6c6c08db91d22143c00f405d82d2017212bc16904ad084e0b48212857f05a415f43fd82d20ff21fdc16909710fce0b485cc87cf05a441b40f182d203c21f2c1690fad0f860b4866481bf05a406f415382d2054a06cc16901b105660b4815887af05a43d943cd82d21fe206ec16901b90efe0b48862877705a42cb43a382d21ca21cac1690cc10e4e0b48794871f05a43ea438782d21f4a1bec1690b950d760b4859886af05a4275412b82d204aa062c16901890d4e0b484b486a305a425940d382d2034a1a5c16908ad0cee0b483e6866705a41f2431782d20efa187c169070d0c360b4837c861705a418b42e382d20b8a100c169040107ee0b481fa833705a40cd419782d2065a15dc16900121a0c15d85f485e31be41ed8a0c849f05a4127846285d7395c1608db085c31b0c44583dd137901e60b4807881ff05a407f42df8c8e15242e142d98c321102166c00d0012145c26c42c98a8200240a085f482733eb409c876285671df42fe86570ca61d0a158c1690a2618ec2a184b30bf61eca156ce5d1cb20d4c72b4251a0be1d8c12842a78b2608c452241ff80f638aa0d0c4fb202106661b59144831f1c0c3c18b38830f0acc3f5892a82f706847a4881082d32dac0b48b8d02f6061c5ca8a9d0d56191420e8aeb0c4e0ccc58a833b0a1e020437e87030e3a1e0c59c8b83216213fc5b341878c0605a45c6817b953a) (ReplayFast.packedGroup 6 0x1ec04d801303ce03ec05c8f41015209a404e80448173003404f823d00f6026c00981e70a5a093405c81fb21963e641d883ad013a02240b1812a8173003403d857d013e08f407d809b002614b400482ff0ad60af43ac8f990dda0a1c141829501e205640b58feb0979027e006807b0136004c29680090a7a18f404f8545001a01ec04d8013001202e4267826b053902e6006853d0c7a18fc2a2807b0136004c2968009070a0cb405c81ef0542202400a810900ae0a5c06b8d5a8173003403d809b002614b42a283850172003429e863d00120cb41c280fb00f6026c009852d096e04f47a0856b14ee057a05cc29721cd027e0f68833024a460407f832d2095026e07d800d00f615f404d800d00f6087404f83a5074e3d1c255852f0d95027e04d800d00f6087405c863f0c4e40a404f811f1e8e100c2978168813f40a404d800d00f6087405c81b516ca2ccc05f81c102f20f6c365409b817214fc00682ff0136027c0f688331ede09548c08025074a1074069918502dd027e05c861b013e02ce20e84250c89027e05c861b0a2e0034004809f02f202e204fcf6f0b7220e4150409b8a7e145c0068009027e047c1d380411ede1aa47a38bcf0136050415080b31f3a041404f9071017a0b6c06e80a68173003403d823d0afa145c00689031e4602e211ec1b5055507061578824835308f447d88fc820304040d4806b0381089679e80af0f0907061e886988223160c2bd8110833f21fc46988a710de183c45e4179804a0b3c31e828306a20eea0afc4b116c9039e08f815e81af037419540c5801a01ea059c0570165016634f861907cd013e02783ca80a300340b9403f8b7a0036028900b007e0032007d02d04190036007800d1c4a00342a5817900a2402c0fa80590582031473b8d8b1d32046c06b862f059a3ad206bc94107b621c2062c1f5001a003c02c82c10a9605e4028900b126a151c2a086790236356c3f186cf08120fc4328405980a2402c0bc80e7038236ca010c3df126a111422f80d712920bb47e6400f80b2152c00680510a82151c0bc8021001207d480589350d52003c023881d09d243e202cc00d0a9601442a0854702f200848738009201624d406283a100b10316004843108520eb42e7847307160d5467690f8804300241ce83a72016439c49a802100b31f6427a83f11e4a03141f94021a1ce402c49a86a90012003c15d8041011220ec232882b0042103c1c0805900c201040048935011211dc03e80dd014e088440b417982f2014400681f520e63aa46de8d850b4601041ce83a71d123a942ad819f1d56103c7548dbd0a1636148a687f100fa04fc13b84e709e1067e28580810cd608920bcc051001a41cc028800d0fe20b8c422416788721cda085c2c11ced039e00680e71e8e000a073c03f1ad200346e180510a8e152c2a080091916009c08c89350216039c6e281671b7e10241cc86a9088e03142254167926a035c335845f1285039e21985a30842103c6df8dbb019a059c466813f01ce1b6c36e875d0f1642841f58dad09be136c13b85750ce236c20b3c0090cb6109c0bc410b801a002425782c9064900fe01f8051001a021c2a58934807f0144006803f010f059c839403f807e00340288f47010e33d410640c58316060c0c98a6d018900fe0288087007e042c823820c807f00fc0288547001a00242268449097e10441468089033d0a3607d800d00a21124208840d20620eda0cfc40d076900fe028800d0012067c01f808b051a067c0458009007e11dc028800d05460d0c354860100410a8e0cf839d19ea43e20cfc051010e00340cf85b51099067e02885470a8200240cf8fad0ada0fc41f9419f801a356a046ceb5046a387200cc7af003101460468051033e44d20bec17d08dd067e0068f47033d095e73782c11b75067e04680512312004a0a3c2c10fc502e67b0846e811b105405c808d083a00340a38403008207d46c38dbf1d3e142c06684f10dfe02da0a3c00d082a023421b40b9811a003420a8eac811b00342a082fb0546051c046846706921ffa046c00d04ae0bec05c819f011a100c1518147073a002424185df064a0c4409f806b01d21b6c7508e8d0eba1382188c483073a003487384790d350a8e0068f46828f02e4335800d011a439c3548095033e002424185df064a0bec12b854b00d60a8c84690290622248c4738949125a240435f814707a2312a151c0b9033e19ac00680090906177c19282210a0e100c0fa85a3054615642ba87910f1a1c1c3c180812286378a151c5410a8e023405c819f0cd6003400484830bbe0c94110825705f601ac201839d004e168c23985bf0a0e19ac3d087a30f3e1b843c580eb0aea03342ad8f02833f100c00680b904ae10742d1819f073a36046c18d8b1afe19ac283855b08e215d43c783db0919067e17d8257083a1bba05cc25705f6106c05c819f1b8902e61ce80b8833f100c20d82fb083a00340fa819f001a120c1d986a90a82151c00484030d62106c1928339083a08d470e807d05460c6a17dc41d00a2106c2018cd3199207d463e8c8b032f00cc0cb426d8b8a0bea12bc41b001a014412b8cd104da014412b866b19a509b6028825709060034004832504da331c7a3822084db3d1c04881d919a2106c2338cd3220e19ac45b8cc4846708cc18a42578806120c20e85470a96)) (q (ReplayFast.packedGroup 6 0xa5406c80df04e6034c45c41398a5a026a099c2950505041604d8282805300a4082852d10b204cc77d9132826700a442c857c820b21640824029841607d42968cc11b5e00a409982b90a2e109420880591caa392c313850f031e0742099cefb083a44ca061c515001a016c296854d2146110c7aa80c28257051469e412580f6331a08fc4ed09ca016208ac0d301ff0c3402c40fb926e114c4a140efa2ce1552061d0c1049e1db2059c2411b6d02a67488e9b1b72065c6c040a79b263b4c7848d011e22087c789407f8cd61e0c3b785e30626189c57040598aa600342a64049803e145c02c910300fe15341cd852b22aa0f0c02483fe80ff440c00f8517001a00947d98903083a0c34061828105a21b9202cc793003f007c02c839d001a03c41e380410a2e002408e86a10b4e047c2ed826f03960374860820c80b30e7402085170a6a042479e82311ee6002407d401f803e03bc1d480590006145c03f80a8810b21a41ee852480b3007c001851700b201fe006915880b3007c00180590a2e0ea41ce83a70aa6240c28f857d0806029a00fc0ef000601fc02c8115003e03fc34f80b2803f04540778085000601fc02c83a90a2e0e741d385430012007c20e8aad117e15bc2e1401f8c4e0104141801f080641c4556856f0112052409b411585d201fc34b852e81df000c03f80590a2e1a9c29380ef0aa60ba429780b38c4e0ea41d386450166100c00f40ef87520e9c353800300fe016428b800d210e189c32280b308061a5c00fc19d01de141c08a87a50e0e44dc64a8dcd1ada007c6f141158a0e179c2f4866b0b8a3c22077cd051e723b5c6ca8f0b0a1e03ba054c5b90d261552053c32f1d2a3a1c74c80a91d2102161438411074e0ea4345800300fe01640538085198e392474881151b71021628b8085001a26bc1e88890823b04741e1411f8f96100c427411d9e7a08c407dc1070d3903c628b91091fc21532042c5d5035a0ba42a6852b0de202141e78947144a298c3738a52810b24b45098a430dce28c203fc07f03ea0cf4034407f83ea0cf428b807f1206087203fc1f5067a01fc263821c80ff145c02083a7073a07d419e80fb023a11a4174840307521ad407880590a7e0a9c3588171044222bc03f804521fe0f8c03e8085023e327c33581fc823f3e440f7411d83ea15f207dc1f5067a0412078c1f5067a15f420e80f103ee080c1d4839d074e073408f80fb024a04741b2412599fa08d465a411d867a15f4201841d00b20ea408e866b1a0e32142e2847111ba1d84138411d823e0cf42be8403083a016428783a9023a08d4683826d1909047e19e83a91a52163c2ca8b4b229104761d383a90a2e0cf42be841d0d6a100c02c839d01f631ec6508cb90a5a240c265862906fa1ac417481dc81f703ec14340f183ea0cf40788105883a15f2078c1f5067a03c410e40fb94560c0c53b80ff230503c61d383a90a2e1ad41ce852d1206132c174817122ca088202cc10500b237141018e5480b303c408280fb1b1a3a6c28b8059001a04742a6852b06ea0d7c7808ecb1bc2100c28580ef1df9047600680fb0506037474d8517073a0e9c0208693039603842158469001d016674d839d023a0ba4170852f148a0a9c18f80590881047674d80dd1ee61f72078c3a901e23b7a084c535078503c61d48ded01f6363408280271d36045c08480eb019a3c5420180f08213080c01386df0e061f9c0e840d781d6035c36d40dd873a0372082c0fb07520e740208cd300060a1c6e283c70f4e023207dc39d01ba334c20e8e9b06ea3aaa078c3751e2d03760208003031201d206bc7090e3a2a8c82740bf801a14f205ec579036102e6295809a815306fc193409b911a00341fa405787b23fca010c057008a008404d9009041e085c0f18075112e3d7401e8227013f207c12c836902a1026e010809f05ee2992010c057008a16f405e802119e201dc0f0820e804302f405f809b036a3d842228133008a16f42bf857110d2027c02b82ff20721cc40c381e107aa01dc74d8e970c5a02e4010874f05ce193c6308f631436120c8724021813606d47b0844510d20f5417f80a9026600242888bbf0e7e1b5c3e1811d004102f604d81b51ec2111402285bd0afe15e41f68869013e035c0c380dd0cea3a6c74b862d0179037667888d10272130206bc3d51d363a5c31680bd05ee234438b87ba817b06a480280bd1c2502fe04d81b51ec2111402285bd0afe21a404f80090b2a164c26781a9030e33c41ea90ef1d363a5c709862d017b086405cc91513fd02a6362858c813f027c0ec8056813f00242fc860b099d02761078a71042d015e02b809b808a03da02bc07b001208f404d801300ae146c04e857902e9027604d807b0026015c2be80fb082a0ea45b2409b808a16f4022809b00f608f40568f1d00122d2428d8082813708f40f381e90b2a026c7a0819301521a3c03b823d008a356c849809d04d1026e02285bd047a09340f4881b01f60a9414140578b7a0116006809f047a01ec04d8013008a1a842ca858f0b66453c86582290212015c05e4045813e003411e807b0136004c296804503de005408480570172099c11380bd0a260a5a05ecd5b01ba27ca05cc00d00f6026c009852d01f60024141814105790116006809f00f6026c009852d047a011430f80770b710116006809f047a) (ReplayFast.packedGroup 6 0x1ec0758ccc825f04bc1ed83dd127d04be43783d910d904ae3b190fb0009049629580f0823319dc3234113818e15f201bd0110b1500ae0158037191502360468dc480cf144c1fe40538eb610c2028c06d107900ee203803b04ea09ec004807b00a2411c0298067001a144c109863d0a8619fc1df85dd0341014601d807b208e014c033800d070d00ee5388051080e002401d807b00ce411c3d88513067e084c20c841f164a09fc1fe8e331f721294237405194e2014403d410186020b2c14140db870e37a4109863d0745029611983dd092902860b2915501b502568958d3280cb00244598389056a01942718337075e02543508bd508f20f8c815409587123cb48ad818d066101961c48135060a169c3f4849b0672196c8aa83ac804f01944df8321012a270c013888e812b269c04a8065814213140528701138e254c447811900ca2fc40bb814f0ee902960508953111e025c26280a50d76090c47b40a5911e02844a98097034e13147e789ad014a0f5480e86d30daa1bac3bb810113762054266812309921a54169814b022623da080c88f0142254c04b8fcf135a407436a873d0b02195c24f868905ba1c4417e89a68143223c1ed81251386223c0da89a703660bfc4e386b905da1cfc7e691230dae121422889bb0afa02840804125836a269c0d984c504460bfc4e382ed0ae604947e69123037a318424189ad13760e2423d83ef08b10496097899d02620b9c63089ba8203018c3e189ac812b26fc80584a308a2119c47b807b136a3d844a9888f020226b455d918b137640b404a80130122271a08cc3db111d02565fd873f0e6a0bbc0d2848917c23f7c1de857106f6025444d402787ba009c29e40eb8efe23d2074c375199d035e04490fe81a70f6c50e40cb91660002064c79d157d031e00682168173344c6db8db30ea20c8a05ac073033502a61848b9880e314742e8845680d30bcc428404f809e398202ac03d07023d74232404f9c8218c47324047831e0202011c0231051006e28a8058800b01540274001808e000474b801b000a3a6c0548d811b7214142078e91019a08148524047808e02a46c080271d26046409240479b7207d40008e970a0a02a46c08033000a3a6c00d840f1d2203342108e95004e3a4c852876b20c21bf4095875d073a3a1c238845b07d100060028e9b003614740548d81004e3a4c724811b008e07d40068069198e00f4001820b081e36e40048df91d22000406685d1214a169c2858139018501a60348e91000a3a6c207801a80d3018c023820d0a5a39240548db90ee6360400680271d26046c0028e9b019a01c42858e99056203c2023c01b067a009c2be401b815236040138e930036046c724401b9b72001474d81330a2a011c0548d811cda00d40138e931c92006c36f80eb15ea032c7488e3b04ee3974444840b1d29006e3818acb03ea034c4104005804e0014422809900350016002801b03ea0cf4102401b815236046dc8033004e3a4c724811b0a1e18bc1fb8e910bbe0a0c12e8b7b0102006c85286fd0e0a1c0c00380c9018e1c3c37087830e5603a42f385e9056e0b0c0d28bfb09be1704144873b0e7e04dc393817f1c260a4c12481c2800b02a46c080271d26392408d862f1b72143c01985df16f6331c0348379000a1eb4038801b1d2e1c1438180c9018e06bc00f86e10f0634f407485e7016a059c5fd40a9804e3a4c05c8e970152035c315813c81af02a406b83a90152050c71d82791d3602e46dc8e970a0a1044748818f1b7234f401780b9040a1dac74b41438152035c05c82051b723a5c09e850521361e9438390c9005e0ea469e40d79b723a641208d3d058a3c6c45f8e5c817302a405c8e911b72009c74984251d36035c2e28cc71c92143c317909f0f5904f62128e9a81af145c021834481731044054c027108a0dfc1aa4027804e100c054407f8a2a45a2013c02700fe3a6c20d8e2d00fe3a6c20d80b901ad01fe0138cc700fe04f46dc407f9d22171437e87030eba050c20e84151b023a5406688dd07d63a1c219839d073634f403f8e9882871c143a48027198e39b4015847e827b1eb4724413987363a62054c027008f01a402340278272009c20d813d067a07d420a840301523a5209ec02708363a6c6dc850f027236047248e97063218b438187831672100c7484139883a009a099c205008d035e0139134819f14ac02c40278132011a000ce3b019607d41458001198e009c08b80d6800338ec14581d3019607d41078db90066075c74d80010836103c7498e91019e3e2c57a40018516032c7368acb0dfa1c14384871d0dc22aac06782631cf63a4426e8ab103b63a4c08d8000823b19ec2c1857b001217dc23982d5061a043e1cd8e1a821b0c5c03c4105909e203a078c51300b103be342871a81bf06245cc40d3818a1d02061c11d01e1016e07791768053034c296805b018600340f8829500520412069c0bf018700a402d80c301a604cc08740d381a6030c06f802903261f2c0c58183021a0e3c7a0852d050e04dc39983c70435037e06f820b01a614b42a6851706dd037e069853c8187034c442857d0186050c66040d98a5a0162069c52d0136036425d80291af214b40e38ec122ee084c0fa862701a6199c0d08daf1caa16fc28785e5010103662968efb15fe094467781390052064c0c182831456)))) (q (q (ReplayFast.packedGroup 6 0x1402a4049811600a201fc0c5005100f67cc871e806f00142dc402da07a032a014c0050b790096002803e803b00740e7400da21e3e92002c00d004a001401b810f148900160148001001a009449c864720ae211c1a9800500ee013c13b80371c3610940894029801a13440128037074a386a006c00d006e386c0008037073629142bf841d074a00b41d4800d0092115c10b802902260c8426a80710bb6060c80887cd0d1e00f2024c00d0b7500a60c8852e801b15e42c0857f000200dc00685b30046045403d802907520e6c1d2841d01ea04241dd8903043a14bc075832102020122014c69f001a16cc2bc857f0012004c44383bb0cc60cb422a8a2f0052425a031c67b047500f60c383d110d100de01b803d23120194009841d07520e941cd8403043a020c03180010f9a14bc2dd832108d5020e006821480ef0afc1104065807a01ec67a918902e5018e03d85b300c500f6032803d00f50196063859322e6018e01b8513022a04942b083bb01923cbc009841d022500de29e802500c600dc3db839b0ef1018e012820e806f00dc02f9047018d00de29b857f0af2226403b40298af216042bf80290602197401b83ed001a068a01bc0090cc600da014c6a10d3e15e42bf800907da07640d1886107760cb4014829908a90156004851b00c602441a9839b0af6019404180550c660ce405280d501850196031809106a60e6c2bd80650012146c20d870d010a0e04031809106a60e6c10b82e10996321a042c4030a36002409c83c480cb018c048833907360e941a980090a36019416a811d07860a3c7c283f905ad01961c0851b0012018c048857b06a60e6c1e381df0a6e1ba4837902c80c7021428d83a500c601944b883a9014e08dc2128277018102161d2839b0752018c0d682e90bda107420d84030f9e02143e640d59166002427785f1002e1a7479e86c120220b6400782e0802f005c083834e818722cc1e3800907860b541478bc9078a1b0400b8239031a06141f282e080c70ea41cd80090a3643341d280c31ec222ca016c06300f607d401640c3825a3cf2053c39b0a360e9405383a90b0a433400488b31e7a0bd4057883104bd029e28d90cd0736029c0048339018622ca053c51b073605941d280f501aa45548668339116601948ad825301c20d0c5cc8217014d0356004804301aa1fa445940f58a36044c1cd8411083a002402180f5020a04cc004851b116613f40ec853c82270a0c060c0c10836009405480250aed03ae7b0825f01d5030613e813b1c0a0e6c207841b00120e941d4851b02ca044c19c80c111660542089d08d094e134c0c08112814f029c10482e0808f143c023402d883600b209ec201055104c681085aa8243150c32440e380be1edc1a6838d1055036628b80d881bf145c02c4027842e009a060c0e30fbd00b6016839b0152029606f8002805b107406080a519a60e941cd84030242333463e802d1991048667d8c81032e33e2060c41d014a0e941cd8c9318f2326c0168403192d029620e83a9074a31cc201813080cb01940524045808a455205fc5430c76008c0e4815305bd026e00481210449022e05f8023880a106c011800d113e01b431f85150136421c20b852d027a022c82f83b7075a0754117825a811718fc011800d0a2a105c20d889f00da022c5398145076d022e31f8023001a022c45a8000811704f4233813d1ec2008c036800d082e106c1db83ad011604f431f811f02920e5c060839520190306011800d0012105c202806d083600041db83ad011618fc08f8149072e42440a1809b0a5a227c22885150bbe14ec391817b0182092c042829b04ee0ab2060c0c1079e0f440cf4149804601b4006841708360edc31f889f0a2a29cc0a2c0af112e44d2060c8a1139e283c060891882870c8409ec001013614a42028023001a227c31f8515210e05f445941398326113c23740238046145431f841b110d01162ae83e08053011401441378b0200242dc858f0b2204dc2fd801a826f33dc2dc41358f96191455680b51f51048e09180a30f0d04ce20e900a8263318c6388c77032e3192096c0af04be02ac41840fb81f611842e9411986d2207a089c12d0601033e28b80ce81db195432986330d5902b64818f9d015a115c1c240eb94da14ba05ec25906da207a041c4f90211015645c812505a90016832808300aa14f4002803d8b260762002c53d01da020c02a8113219a16142b18005017a225c03a803d075d020e27984ef09c64554012808280ab14f426b80ed01d603c408c83a9000222cc49c8fc71eba015438a9130823303ac07880ed19da27ea05ec3a50179044e28d85130ef103ae07585190a921922075cf7d030a002407684d701d6158c2af857906a2281c1e580ca81db044c07681190d9a29f208cc11f0aed03b6366877309ae3df407581850ac6157c2bc813081d704640368128817b12bc26b839f01d600247be8185017a00240b280ed02633cf406540ed89f626da075c4af01d600943bc40eba2aa03c43bc406d801a01b4004915501e217cc0f5400f8bc2003a036c00d01da1a0403682b0809b00041708131090603ac02689b281d704cc075807b11ea06e422d8135004e11b466541358dce2692099c1310906423417489a5004e23d409986e7136504ce4e281310906065423389b9211612244a841318946) (q (ReplayFast.packedGroup 6 0x8401580d10006141c7b38747048210dc3c182e51a7d008600185df1ce639bc33585c500ae390a00dc40708321074001807b03ea0b047398e6f0cd60d1c01780d11a6d000e00d802119a2370c001807b03ea107408540038042334475480251cee000c1c08e82800700846688ea9004a39dc00183611d61009672980251bfa07146e14025804233441b6807b04163ac2010c01b004239dc012841d1d5100861b580008037006c66880211d5200961ba80008043006c66880211d620ddc0004021800a006c6688e531b86080c0108d8b0046145c75a91690c4e011c2018ea08043394c00d8cd11cee370c10182c0803701ec00d8ea900423ac4012838106c23a0a012c07b00363aa40108eb106da39da010c1f50006042c6e1401b8036000c010401b80f607d46c58eb11b8600cc8688eb10002006c1c088548043006c3a587071b1639dc6e1802100463ad404c80808043370c6c580351d6202643b5401b9cee362c7ad8eb500463ac400ac3690001004e011853c800b00940108037007e0054009821d197a012400d80051ab641cc20e8a2b0079005601b80210036009400287931ab600a408f852d00e6023c0f8835d002a01a41164073800a006c6ad8037023e01cc00a81e7045501ce002801b006e03643f1811f004a00fc2be82451ab600843aa8f9909823e7c3fd906706b234e201bc0f700ee00dc0128021000214bc2ca86a1018a1514056821c804301dc012807b05d200a408f801b000a00dc2c880df0f7e202c89a401b804a01ec01b8073003600840118545004a1a842ca80ad003e004a039c01b0a42006c2a2853f02820352010c0e7003700a401280730026006c01083e301163f9a00dc073002600a4296811f003600940028aff0afa03444744073866e00a403980fe8107034c02c80ab013d0166069807900121de428980a500b2026c3bc851300f201642d8834106a901be00180a880bf085c0c8808480bb020c05a82ff00960bf417c80cb08d206ec02f805d000201ec00482e1025e01bc8a440b58bfe0024257810e8097012c2ff80ed216d012e2ff911b009611b4004404b8bfe02f40258857016a07e205ec5ff0c8102d628981288163005409540af82ae0d8a055c0050425012e002804a80a30144004406d800a0e1a022c06d008902960028812814700144b840a1800a0592045c0051edd01e6002915480e700148734067800a0282031c0050259017e3b2885a80af1f046d98e79198617ac84e87ac808b00141e680c7027a0804022402d8afa01b42bb4009800a00248aa8165005a084c3bd851304ca204c078812d0aca032c02b800100e6454417a8193128a04bc0c680d3000a144c2a881f501e2005c07c805f075610340aa913102361ff202fc3af206210c202bc009000a00b43bd80cb02ca144c0984055817a44c2016c02d001200148aa8055031a061487e83930162015c107830f0c4a0f5c02a80050012455401690fd0162015c366851b041e06140c6830f01561c541c9800101ea00e403c405580c600b402a820f00be462400480d3000201cc27285190d9a155c033841907560e7c1e38283209201e608c825880e700142c290cd0fc9019e00480d3005a0154107902d087a2dcc10b803b085e001425080a080ab001403d819100a9018e069877880af00140168f1d1bce01561708000805b0004006c04f1c3500260048073000a00341c38125220601b406583c9015e155c0028009001a0e1c881812501960f240c680f10a5a00b42bd90631f360c7417f8001009e03bc2d7400d81a6386c2bd858300e6083c81680e1001a001406580550746017c2ab8001009e38aa02ac20f00be40b40f280dc801b160c002868100f204342e880cb0b3e047424b8246801301cc004820f0b0615ec0888063020d002606d8073000a042407680b50196167c257800900ce0b742c384510a760bfc2b8805700aa0f640064055800a15c402a83dd052222945a385a880ab00142b885ab00aa1e645a38fe90dae229437b89d080af036c0398005021203b405a80cb0b3e12bc004806705ba11442bd80c90a760bfc2b88057143a25fc4ee88cb0356025c051869105f2281202bc005019615c40458fdb014a015c1ed887e814b02948918faf07b6121c46240a593a6029450c88a7090e048a045c0050452044c08a90d3011504564e989cd14922252089c96b10fe29244b140db80e6001408484af00120bf4033408b800a022c44e88c50432121c70b408b87b60002039c2ff000a032c2c184af026601cc08986430012036c6f4807b022a0c7432c80050002013c077808a822717bc33d8113023904ce00285550002013c0ff40dd8b3e43d2069c04f0001029606988a680070cf41058003207a0374052839b10990026004813481db002407640a18012028205ac009016904c6004847482530024094411180120442096c00903d5044e00481b6821f002442f410980120ac207cc00901f1019e0048066820f00243864105801205c2039c00900e50406004883081eb00243e440eb80121e5a070c009091d035600485c28193002431940c7801213ea061c0090615030653b85670dd9029e2368554811740ec2d7408580520132041c137005101de0028f4680e325e421d8a2880cb06648a44057a21e448c4b585ab0db2015a02ac96910fa25fc0d78130809f) (ReplayFast.packedGroup 5 0x3c00180170ab619e4283801d0fc63d6c1e98745000e3cec1c1846d0069004637a8003003a006c14185c7001e1f8c0188011083210da00ec009003a028403c80d300b2018c28c80a300a900763c9800f000600243f190731c4a0074689801f0cf2046c081809710e615cc01b401f803a344c00787e3000641cc19187470f063894284827b0dea18bc84d82751b590076007853d03ea051a00dcdad048234c200bc0b31a75003e0378004801312bc00480030cce18245528fa905f2003c00b801b003a030488280b7011a00ac19a80110e8e171c3c185e7101a01c40688275010e18bc71b401d803600240ad401b8012005c25786090036145c048804900ba03f200bc06f001212bc55282f905c60bc2007c009095e2a9400b82e3003a005c0078009095e18242bb801f04c20acc49a8086803b003c00e4017801e005c00ec05d08dd005e00484af0c1241cc00780fd1269003e25780090c121a0c32981f305fe02443a183b70126034402940098c1200241e08017095e144c00780d305fe002426a8183030a00840288b2500960a040a686870a5a0a7c023801d1f71008600482e900d9005e00780d3000a0d9c7ae828705f22c4404f400f807600160028e2b00820004002803d01d244f2002c005108a145c00782e90091003e00288450a2e000402d8423084a013c001802f001e332c281835f00d639f42958105004e0f64467400f800a211428b800100b6108c2088043084a00fc027800306b60dd429580cf0066041400b87cb01f6038c03080ea800b015c89a802108ce003c00240578042145c23680488043008402b8e2a8083106c00d402180020024010805b00be064410b804080bf00a4004800300460a1c00f828315520b1c1fd405b81ca00ba010c001084a010c00d85170042104402480870afa02ec090835b002e038a02bc0010052002442280650042008c51583fa800b0014053404d800a01fa024c00522d1011e0028a7280830014170403f800a22ca01bc00510dd009e00288d2803702a401b8027007e394400d80d30005006e7598ccf0f5a1c143708571048235140208235003638646c4807d022e084201fc0050322085c026803f0001009e3248847004d00fe02785a5000500f61bb8373199500de0008dc1009e000c2d280a900bd009e0c88026806b0ee4014403399a619ac666402f800a04ba014c00501950096066828480430344012841d0042124a012c41d226a001428980092076003c02d843b060d008600182410042009437a841b06e10096002802100060904103879310a6177c04a809d009a15cc24882750df5008601186f50037107420c84070036))) (q (q (ReplayFast.packedGroup 3 0x1d401480b10b3e002a00ccdb11b6636fc0128dba802f003c1438011800e003c4f980890a9e034405780f302ba040429e80c30869003e00282e3000f003c0b08e2500361d1c3c1801700361d143ae8003000e001403d80110dea07d4007801d0cd610dc20c84010cf2006412b401b801e1f8c01883350005005e00886f50bce004437a80050006003c3f18509000e356c3168c591236006c7ae811f10ca08b200acceb047e1a8a003c0070023000c00e802320f2106c00a87e2800f0024007800700063df4190831d00d200a41dc800500f6356c3f181f51f320b0405c40078dea356c3c98011173e219413a8301027e) (ReplayFast.packedGroup 2 0x240508045003a0d9c0164003800e003c4f98089002e0044001839d0836035c0b68001094e049c01f4003802e003c4f98003001637ec00980bf0099002e001800f13e6001c01c847d094e002a001c00f002210fc00b8023080a105c001801900f607d41754003801e00540014019801e000c11f80188017)) (q (ReplayFast.packedGroup 1 0x2001c0090006001c02c800500763d7435e8082800300040018009000e0164055800c800f002400180a101a60114003841700ce0d9c00240078006) (ReplayFast.packedGroup 0 0x280030ebe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24197 : (runProg 6 (evenMask 217) (s24197,get4 s24197 0) p24197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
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
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4174,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5662,Z980,Z980⟩,⟨(R u106 Z2163 106),Z6579,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z3005 106),(R (R Z7336 u92 92) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4766 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5980,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2347,Z6740,Z2347,Z2347⟩,⟨Z3221,(R (R Z7536 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),(R Z4965 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1550 u86 86),Z6148,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2543 49),(R Z6865 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,Z7790,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),Z5188,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2793 102),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4358,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,Z5749,Z1049,Z1049⟩,⟨(R u106 Z2179 106),Z6615,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3061 127),(R Z7423 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,(R Z4851 u72 72),Z300,Z300⟩,⟨Z1393,Z6012,Z1393,Z1393⟩,⟨(R u102 Z2383 102),Z6764,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5010 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z6196 u82 82),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2597 49),(R Z6920 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3560⟩,⟨⟨(R u15 Z759 15),Z5260,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),Z6428,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2855,(R Z7186 u82 82),Z2855,Z2855⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1095 22),Z5836,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2229,Z6667,Z2229,Z2229⟩,⟨(R Z3118 u128 128),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4893 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1465,(R (R Z6046 u24 24) u88 88),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7645 u92 92) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z678,(R Z5052 u76 76),Z678,Z678⟩,⟨Z1808,(R Z6232 u82 82),Z1808,Z1808⟩,⟨Z2680,(R (R Z6954 u24 24) u88 88),Z2680,Z2680⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5309,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,(R Z6479 u92 92),Z2016,Z2016⟩,⟨(R u49 Z2914 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3881⟩⟩,⟨⟨⟨Z139,Z4718,Z139,Z139⟩,⟨Z1248,Z5871,Z1248,Z1248⟩,⟨(R u36 Z2260 36),Z6708,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3165 127),(R (R Z7517 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4917 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z6095,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6827 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7688,Z3418,Z3418⟩⟩,⟨⟨Z711,Z5134,Z711,Z711⟩,⟨(R u36 Z1826 36),Z6339,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2731 113),(R Z7017 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3703⟩,⟨⟨Z950,Z5600,Z950,Z950⟩,⟨Z2083,(R Z6542 u104 104),Z2083,Z2083⟩,⟨Z2976,(R Z7264 u82 82),Z2976,Z2976⟩,(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z5726,Z990,Z990⟩,⟨(R u106 Z2167 106),Z6584,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7346 u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4776 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5991,Z1341,Z1341⟩,⟨Z2358,(R Z6749 u82 82),Z2358,Z2358⟩,⟨(R Z3227 u128 128),(R (R Z7541 u24 24) u88 88),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4987 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6163,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6876,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7819 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z746 79),Z5218,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4438,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z5823,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2184 106),Z6628,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3075,Z7442,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z340 79),(R Z4857 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1402,Z6019,Z1402,Z1402⟩,⟨(R u102 Z2388 102),Z6776,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3258 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5033 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6204 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6935,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3582⟩,⟨⟨(R u15 Z763 15),Z5267,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1969 102),Z6444,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2881 u24 24),(R Z7197 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4634,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z5855,Z1141,Z1141⟩,⟨Z2237,Z6675,Z2237,Z2237⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4897 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1479,Z6064,Z1479,Z1479⟩,⟨Z2476,(R (R Z6800 u24 24) u88 88),Z2476,Z2476⟩,⟨Z3324,(R Z7658 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z691,(R Z5056 u76 76),Z691,Z691⟩,⟨(R Z1812 u100 100),(R Z6248 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,(R (R Z6958 u24 24) u88 88),Z2688,Z2688⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5432,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6490 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3915⟩⟩,⟨⟨⟨Z158,(R (R Z4738 u72 72) u76 76),Z158,Z158⟩,⟨(R u90 Z1264 90),Z5956,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2271 106),(R (R Z6717 u24 24) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3189,(R (R Z7521 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4924 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1510,Z6112,Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6832 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z7715 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z718,Z5144,Z718,Z718⟩,⟨(R u36 Z1830 36),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩,⟨⟨Z961,Z5607,Z961,Z961⟩,⟨(R Z2105 u42 42),Z6551,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7285 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4238,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5730,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2171 106),Z6592,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3025 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4783 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,Z6000,Z1364,Z1364⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6754 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z568,(R Z4991 u76 76),Z568,Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6901 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3527,(R Z7827 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z750 79),Z5243,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2837 127),(R Z7116 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1081 22),Z5827,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u106 Z2188 106),(R Z6644 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3091,(R Z7471 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),(R Z4879 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1412,Z6026,Z1412,Z1412⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6782,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7564 u24 24) u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5043 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3594⟩,⟨⟨(R u15 Z767 15),Z5299,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6458 u92 92),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2885 u24 24),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4678,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,Z5859,Z1171,Z1171⟩,⟨Z2242,Z6683,Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4901 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z6075 u104 104),Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6804 u24 24) u88 88),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3392,(R (R Z7667 u92 92) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z696,Z5070,Z696,Z696⟩,⟨Z1817,Z6272,Z1817,Z1817⟩,⟨(R Z2696 u100 100),(R Z6973 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3661⟩,⟨⟨(R Z888 u26 26),Z5460,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2037 36),Z6512,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨Z162,(R (R Z4749 u72 72) u76 76),Z162,Z162⟩,⟨Z1277,(R Z5962 u82 82),Z1277,Z1277⟩,⟨Z2300,Z6725,Z2300,Z2300⟩,⟨Z3197,(R (R Z7526 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z491 90),(R Z4932 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1520 22),(R Z6124 u92 92),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2532 113),Z6845,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7752 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z723,Z5167,Z723,Z723⟩,⟨(R u36 Z1834 36),(R (R Z6362 u24 24) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2753,(R (R Z7054 u24 24) u88 88),Z2753,Z2753⟩,Z3747⟩,⟨⟨Z967,Z5647,Z967,Z967⟩,⟨(R u106 Z2112 106),Z6560,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),Z7296,(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1025 22),Z5744,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2175 106),(R Z6604 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3050 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4836 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1388 u92 92),Z6007,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2378,(R Z6759 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z580,(R Z5004 u76 76),Z580,Z580⟩,⟨(R Z1630 u24 24),(R Z6184 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3540⟩,⟨⟨(R u79 Z754 79),Z5247,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),Z6408,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1085 22),Z5832,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2214,Z6656,Z2214,Z2214⟩,⟨Z3097,(R (R Z7490 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z366,(R Z4889 u72 72),Z366,Z366⟩,⟨(R Z1420 u26 26),(R Z6036 u82 82),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6787,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7613 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5047 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6220 u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2645,(R (R Z6950 u24 24) u88 88),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u79 Z794 79),Z5304,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R (R Z6468 u92 92) u104 104),Z1977,Z1977⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5865,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2250 36),Z6692,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3154 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4909 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z6083,Z1497,Z1497⟩,⟨(R u49 Z2509 49),(R Z6820 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R Z7676 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z705,Z5123,Z705,Z705⟩,⟨(R u36 Z1822 36),Z6292,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2700,(R Z6978 u92 92),Z2700,Z2700⟩,Z3680⟩,⟨⟨Z935,Z5495,Z935,Z935⟩,⟨(R u36 Z2047 36),Z6535,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4760 u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1324 90),Z5972,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2342,(R Z6731 u82 82),Z2342,Z2342⟩,⟨Z3203,(R (R Z7530 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u106 Z503 106),(R Z4936 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u90 Z1533 90),Z6139,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2537 113),Z6857,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7779 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z734 15),Z5183,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1838 36),(R (R Z6368 u24 24) u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2782 102),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3762⟩,⟨⟨Z973,Z5655,Z973,Z973⟩,⟨(R u106 Z2119 106),Z6571,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,Z5694,Z984,Z984⟩,⟨(R u106 Z2164 106),Z6580,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7339 u92 92),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4767 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5982 u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2348,(R Z6741 u104 104),Z2348,Z2348⟩,⟨(R Z3224 u128 128),(R (R Z7537 u24 24) u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4980 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6151,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6866 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7797 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),Z5189,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R (R Z6378 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z7089 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3771⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨Z1063,Z5750,Z1063,Z1063⟩,⟨(R u106 Z2180 106),Z6620,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3062 127),(R Z7429 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4854 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1399,Z6014,Z1399,Z1399⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6765 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3255 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5011 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6921,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561⟩,⟨⟨(R u15 Z760 15),Z5264,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),Z6430,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2859,Z2859⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1096 22),Z5837,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2230,Z6668,Z2230,Z2230⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4894 u72 72),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1470,Z6052,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6796 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7649 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z5053 u76 76),Z688,Z688⟩,⟨Z1809,(R (R Z6238 u24 24) u88 88),Z1809,Z1809⟩,⟨Z2682,(R (R Z6955 u24 24) u88 88),Z2682,Z2682⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5310,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),(R Z6484 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4730,Z141,Z141⟩,⟨(R Z1259 u26 26),Z5872,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2261,Z6713,Z2261,Z2261⟩,⟨(R u127 Z3166 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4918 u76 76),Z455,Z455⟩,⟨Z1504,(R Z6102 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6828 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7690 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z712,Z5135,Z712,Z712⟩,⟨(R u36 Z1827 36),Z6340,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2732 113),(R Z7019 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3704⟩,⟨⟨Z951,Z5604,Z951,Z951⟩,⟨Z2095,(R Z6544 u104 104),Z2095,Z2095⟩,⟨(R Z2986 u42 42),(R (R Z7272 u82 82) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,Z5727,Z1006,Z1006⟩,⟨(R u106 Z2168 106),Z6587,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4780 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,Z5992,Z1343,Z1343⟩,⟨Z2364,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2364,Z2364⟩,⟨(R Z3229 u128 128),(R (R Z7542 u24 24) u88 88),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4988 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6164,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6878,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7821 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z747 79),Z5221,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),(R (R Z6388 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z5824,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2185 106),(R Z6632 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3085,(R Z7446 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z341 79),(R Z4858 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1403,Z6020,Z1403,Z1403⟩,⟨(R u102 Z2389 102),Z6777,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3259 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5034 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6206 u82 82) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6939 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3585⟩,⟨⟨(R u15 Z764 15),Z5288,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1970 102),Z6448,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2882 u24 24),(R Z7198 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4636,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),Z5856,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,Z6676,Z2238,Z2238⟩,⟨Z3124,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4898 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,Z6067,Z1480,Z1480⟩,⟨Z2477,(R (R Z6801 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3325,(R Z7659 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z693,Z5058,Z693,Z693⟩,⟨(R Z1813 u100 100),Z6256,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,Z6960,Z2691,Z2691⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5441,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z6492 u92 92),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z7230 u82 82) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4740 u72 72) u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 Z1265 90),Z5958,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2274,(R Z6719 u92 92),Z2274,Z2274⟩,⟨Z3194,(R (R Z7522 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4926 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u22 Z1514 22),(R (R Z6114 u24 24) u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2529 113),Z6836,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z7734 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z719,Z5145,Z719,Z719⟩,⟨(R u36 Z1831 36),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2744 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨Z964,Z5628,Z964,Z964⟩,⟨(R Z2107 u42 42),Z6552,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7287 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4250,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5731,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u106 Z2172 106),Z6595,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R Z4809 u72 72),Z244,Z244⟩,⟨Z1367,(R Z6002 u104 104),Z1367,Z1367⟩,⟨(R u106 Z2375 106),(R Z6756 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z569,(R Z4998 u76 76),Z569,Z569⟩,⟨Z1606,(R Z6176 u82 82),Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3528,(R Z7829 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z751 79),Z5244,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R Z6396 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z7154 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4482,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1082 22),Z5828,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2189,(R Z6648 u104 104),Z2189,Z2189⟩,⟨Z3094,(R Z7472 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z349 u72 72),(R Z4880 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1413,Z6028,Z1413,Z1413⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5044 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z6214 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨(R u15 Z768 15),Z5300,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6460 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2886,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2886,Z2886⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),Z5861,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2247 36),Z6684,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3151 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4902 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R Z6076 u104 104),Z1494,Z1494⟩,⟨(R Z2502 u104 104),(R (R Z6805 u24 24) u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3393,(R (R Z7669 u92 92) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z697,Z5071,Z697,Z697⟩,⟨(R u36 Z1819 36),Z6276,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2697 u100 100),(R (R Z6975 u92 92) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3665⟩,⟨⟨Z917,Z5461,Z917,Z917⟩,⟨Z2038,Z6515,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4750 u72 72) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1287,(R Z5963 u82 82),Z1287,Z1287⟩,⟨Z2303,Z6727,Z2303,Z2303⟩,⟨Z3199,(R (R Z7527 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z492 106),(R Z4933 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1527 90),Z6132,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2533 113),Z6846,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z726 15),Z5168,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1835 36),(R (R Z6363 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u22 Z2768 22),(R (R Z7068 u24 24) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3756⟩,⟨⟨Z969,Z5648,Z969,Z969⟩,⟨(R u106 Z2113 106),Z6563,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u90 Z2995 90),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4338,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1027 22),Z5745,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u106 Z2176 106),Z6607,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3051 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4838 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1389 u92 92),Z6008,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6760 u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3242 63),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z581,(R Z5007 u76 76),Z581,Z581⟩,⟨(R Z1631 u24 24),(R (R Z6188 u82 82) u92 92),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6912 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3542⟩,⟨⟨(R u79 Z755 79),Z5254,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),Z6412,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),(R (R Z7176 u82 82) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4502,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1086 22),Z5833,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2217,Z6659,Z2217,Z2217⟩,⟨Z3099,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z368,(R Z4890 u72 72),Z368,Z368⟩,⟨Z1447,Z6040,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6789,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7618,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5049 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z6222 u82 82),Z1765,Z1765⟩,⟨Z2647,(R (R Z6951 u24 24) u88 88),Z2647,Z2647⟩,Z3616⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5305,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1978,(R Z6472 u92 92),Z1978,Z1978⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4698,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5867,Z1181,Z1181⟩,⟨(R u36 Z2251 36),Z6695,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3162 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4910 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z6084,Z1499,Z1499⟩,⟨(R u49 Z2511 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7680 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z707,Z5125,Z707,Z707⟩,⟨(R u36 Z1823 36),(R (R Z6294 u24 24) u88 88),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2706 49),(R Z6980 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨Z941,Z5499,Z941,Z941⟩,⟨(R u36 Z2048 36),Z6536,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),(R Z7244 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4763 u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1333 90),(R (R Z5974 u24 24) u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,Z6733,Z2343,Z2343⟩,⟨Z3208,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4953 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1538 90),Z6140,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2538 113),Z6859,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,Z7782,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),Z5184,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R (R Z7084 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3763⟩,⟨⟨Z974,Z5659,Z974,Z974⟩,⟨Z2121,Z6572,Z2121,Z2121⟩,⟨Z3002,(R (R Z7317 u24 24) u88 88),Z3002,Z3002⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4194,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z5702,Z985,Z985⟩,⟨(R u106 Z2165 106),Z6582,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z3008 106),(R Z7340 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4771 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5984 u92 92),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2351,Z6746,Z2351,Z2351⟩,⟨(R Z3225 u128 128),(R (R Z7538 u24 24) u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4983 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6152,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6867 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z7798 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),Z5191,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R Z6382 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u86 86),(R (R Z7090 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4366,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,Z5751,Z1064,Z1064⟩,⟨(R u106 Z2182 106),Z6623,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),(R Z7432 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4855 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1400,Z6015,Z1400,Z1400⟩,⟨(R u106 Z2386 106),(R Z6767 u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3256 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5030 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6199 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6930,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u15 Z761 15),Z5265,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1967 102),Z6432,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,(R Z7191 u82 82),Z2871,Z2871⟩,Z3849⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4550,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5853,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2235,Z6670,Z2235,Z2235⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R (R Z7503 u24 24) u88 88) u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z406,(R Z4895 u72 72),Z406,Z406⟩,⟨Z1471,(R Z6056 u92 92),Z1471,Z1471⟩,⟨Z2454,(R (R Z6797 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R (R Z7653 u92 92) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z5054 u76 76),Z689,Z689⟩,⟨Z1810,(R (R Z6240 u24 24) u88 88),Z1810,Z1810⟩,⟨Z2684,(R (R Z6956 u24 24) u88 88),Z2684,Z2684⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5311,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),(R Z6487 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3885⟩⟩,⟨⟨⟨Z146,(R (R Z4733 u72 72) u76 76),Z146,Z146⟩,⟨(R Z1260 u26 26),Z5935,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2262 36),(R Z6714 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3175,(R (R Z7519 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4919 u76 76),Z459,Z459⟩,⟨(R u22 Z1508 22),(R Z6104 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2526 113),Z6829,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z7694,Z3432,Z3432⟩⟩,⟨⟨Z713,Z5137,Z713,Z713⟩,⟨(R u36 Z1828 36),Z6344,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),(R Z7020 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3706⟩,⟨⟨Z952,Z5605,Z952,Z952⟩,⟨Z2096,Z6547,Z2096,Z2096⟩,⟨(R Z2987 u26 26),(R (R Z7275 u82 82) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4230,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5728,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2169 106),Z6588,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3018,(R (R Z7400 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R Z4781 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z5994,Z1355,Z1355⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6752 u82 82) u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4989 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6166,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6879,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3503,(R Z7823 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z748 79),Z5236,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z5825,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2186 106),(R Z6634 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3086,Z7450,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),(R Z4877 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,Z6023,Z1404,Z1404⟩,⟨Z2390,(R (R Z6779 u24 24) u88 88),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5035 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6208 u82 82) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6941,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩,⟨⟨(R u15 Z765 15),Z5290,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6454 u92 92),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2883 u24 24),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4638,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5857,Z1167,Z1167⟩,⟨Z2240,Z6679,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4899 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,Z6068,Z1481,Z1481⟩,⟨Z2478,(R (R Z6802 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3352,(R (R Z7660 u92 92) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z694,Z5061,Z694,Z694⟩,⟨(R Z1814 u100 100),Z6260,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),Z6969,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3647⟩,⟨⟨(R u22 Z876 22),Z5451,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u36 Z2035 36),Z6496,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4747 u72 72) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1268 90),Z5959,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2280 106),Z6720,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3195,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4929 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u22 Z1515 22),(R (R Z6116 u24 24) u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2530 113),Z6839,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7738,Z3455,Z3455⟩⟩,⟨⟨Z720,Z5146,Z720,Z720⟩,⟨(R u36 Z1832 36),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2745 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩,⟨⟨Z965,Z5630,Z965,Z965⟩,⟨(R Z2108 u42 42),Z6555,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7292 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5738,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2173 106),Z6596,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3045 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R Z4810 u72 72),Z247,Z247⟩,⟨Z1381,(R Z6004 u104 104),Z1381,Z1381⟩,⟨(R u102 Z2376 102),(R (R Z6757 u82 82) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3236 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z577,(R Z5000 u76 76),Z577,Z577⟩,⟨(R Z1627 u24 24),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3531,Z7842,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z752 79),Z5245,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R (R Z6398 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R Z7156 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1083 22),Z5830,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2191,(R Z6652 u104 104),Z2191,Z2191⟩,⟨Z3095,Z7481,Z3095,Z3095⟩⟩,⟨⟨Z354,(R Z4881 u72 72),Z354,Z354⟩,⟨Z1414,Z6031,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6785,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5045 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6215 u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R u79 Z787 79),Z5301,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),(R Z6464 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R (R Z7206 u24 24) u82 82) u88 88),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4682,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),Z5863,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2248,Z6688,Z2248,Z2248⟩,⟨(R u127 Z3152 127),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4903 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z6079,Z1495,Z1495⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6818 u92 92),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3395,(R (R Z7670 u92 92) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z702,Z5072,Z702,Z702⟩,⟨(R u36 Z1820 36),Z6280,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2698 u100 100),(R Z6976 u92 92),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3666⟩,⟨⟨Z925,Z5462,Z925,Z925⟩,⟨Z2039,Z6520,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R Z7235 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4756 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1320 90),(R Z5964 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2304,Z6729,Z2304,Z2304⟩,⟨Z3201,(R (R Z7528 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4934 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1529,Z6134,Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z6849 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7771,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),Z5178,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1836 36),(R (R Z6364 u24 24) u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2774 u38 38),(R Z7070 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3759⟩,⟨⟨Z970,Z5649,Z970,Z970⟩,⟨(R u106 Z2115 106),Z6564,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R (R Z7309 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1031 22),Z5747,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u106 Z2177 106),Z6611,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3056 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4846 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1390 u92 92),Z6010,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2380 106),(R Z6761 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),(R (R Z7552 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z585,(R Z5008 u76 76),Z585,Z585⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z6194 u82 82),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2575 113),(R Z6913 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3553⟩,⟨⟨(R u79 Z757 79),Z5256,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),Z6416,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),(R Z7184 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1093 22),Z5834,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2223,Z6663,Z2223,Z2223⟩,⟨Z3105,(R (R Z7497 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z374 u24 24),(R Z4891 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1452,Z6042,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6790,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7633 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,(R Z5050 u76 76),Z669,Z669⟩,⟨(R u36 Z1770 36),(R Z6223 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2664 36),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3617⟩,⟨⟨Z811,Z5307,Z811,Z811⟩,⟨Z2001,(R Z6474 u92 92),Z2001,Z2001⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,Z5868,Z1235,Z1235⟩,⟨Z2252,Z6703,Z2252,Z2252⟩,⟨(R u127 Z3163 127),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4913 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z6091,Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z6825 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3415,(R Z7682 u92 92),Z3415,Z3415⟩⟩,⟨⟨Z708,Z5127,Z708,Z708⟩,⟨(R u36 Z1824 36),(R Z6304 u92 92),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2719 49),Z6988,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩,⟨⟨Z948,Z5503,Z948,Z948⟩,⟨(R u36 Z2049 36),Z6539,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2961,(R (R Z7250 u82 82) u104 104),Z2961,Z2961⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4764 u72 72),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z5975 u24 24) u88 88),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2344,(R (R Z6734 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3210,(R (R Z7534 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4955 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u90 Z1539 90),(R Z6144 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2540 113),Z6861,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7786,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z739 15),Z5185,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1885,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1885,Z1885⟩,⟨Z2790,(R (R Z7086 u24 24) u88 88),Z2790,Z2790⟩,Z3765⟩,⟨⟨Z978,Z5660,Z978,Z978⟩,⟨Z2125,(R Z6574 u104 104),Z2125,Z2125⟩,⟨(R u106 Z3003 106),(R (R Z7318 u24 24) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4202,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z5706,Z986,Z986⟩,⟨(R u106 Z2166 106),Z6583,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u90 Z3009 90),(R Z7341 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4773 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5990,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2352,(R Z6748 u82 82),Z2352,Z2352⟩,⟨(R Z3226 u128 128),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4986 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6160,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6872,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7818 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),Z5192,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R (R Z6383 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2806,(R (R Z7091 u24 24) u88 88),Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z5752,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2183 106),Z6624,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3071,Z7440,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4856 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,Z6016,Z1401,Z1401⟩,⟨(R u106 Z2387 106),Z6768,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3257 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z5032 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6200 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u15 Z762 15),Z5266,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1968 102),Z6440,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2880,(R (R Z7195 u82 82) u104 104),Z2880,Z2880⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4630,Z88,Z88⟩,⟨Z1129,Z5854,Z1129,Z1129⟩,⟨Z2236,Z6672,Z2236,Z2236⟩,⟨(R (R Z3122 u92 92) u128 128),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4896 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1478,Z6063,Z1478,Z1478⟩,⟨Z2465,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2465,Z2465⟩,⟨Z3323,(R Z7657 u92 92),Z3323,Z3323⟩⟩,⟨⟨Z690,(R Z5055 u76 76),Z690,Z690⟩,⟨Z1811,Z6244,Z1811,Z1811⟩,⟨Z2686,(R (R Z6957 u24 24) u88 88),Z2686,Z2686⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5312,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6488 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3907⟩⟩,⟨⟨⟨Z152,(R (R Z4734 u72 72) u76 76),Z152,Z152⟩,⟨(R u90 Z1262 90),Z5942,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2269 106),Z6716,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3177,(R (R Z7520 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),(R Z4920 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u22 Z1509 22),Z6108,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2527 113),Z6830,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R Z7698 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z714,Z5140,Z714,Z714⟩,⟨(R u36 Z1829 36),(R (R Z6350 u24 24) u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2739 113),Z7029,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3716⟩,⟨⟨Z960,Z5606,Z960,Z960⟩,⟨(R Z2104 u42 42),Z6548,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7276 u82 82) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R Z4102 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5729,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2170 106),Z6591,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3024 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4782 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z5996,Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6753 u82 82),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4990 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6168,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7825 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),Z5239,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),(R (R Z6391 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),(R (R Z7111 u92 92) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5826,Z1075,Z1075⟩,⟨(R u106 Z2187 106),(R Z6636 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3087,(R Z7454 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z344 79),(R Z4878 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1411,Z6024,Z1411,Z1411⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6781 u92 92),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3261 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5042 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6211 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6942,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R u15 Z766 15),Z5291,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6456 u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2884 u24 24),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4646,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,Z5858,Z1168,Z1168⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4900 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,Z6071,Z1482,Z1482⟩,⟨Z2479,(R (R Z6803 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3378,(R Z7662 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z695,Z5062,Z695,Z695⟩,⟨(R Z1815 u100 100),Z6264,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2695,(R Z6971 u92 92),Z2695,Z2695⟩,Z3651⟩,⟨⟨(R u22 Z877 22),Z5456,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z2036 36),Z6504,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4748 u72 72) u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u90 Z1271 90),Z5960,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6724 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3196,(R (R Z7525 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4931 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1516,Z6120,Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6841 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z7751 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨(R u36 Z1833 36),(R (R Z6358 u24 24) u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2750,(R Z7048 u82 82),Z2750,Z2750⟩,Z3746⟩,⟨⟨Z966,Z5643,Z966,Z966⟩,⟨(R u106 Z2110 106),Z6559,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,(R (R Z7293 u24 24) u88 88),Z2992,Z2992⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5743,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2174 106),Z6600,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3049 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4827 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1382,Z6006,Z1382,Z1382⟩,⟨Z2377,(R Z6758 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3238 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,(R Z5001 u76 76),Z579,Z579⟩,⟨Z1629,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2570 113),(R Z6906 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3536,Z7848,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),Z5246,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R (R Z6399 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z7173 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4494,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1084 22),Z5831,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2211,Z6655,Z2211,Z2211⟩,⟨Z3096,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3096,Z3096⟩⟩,⟨⟨Z357,(R Z4882 u72 72),Z357,Z357⟩,⟨(R Z1418 u26 26),Z6032,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6786 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7567 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5046 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6216 u82 82),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2636 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u79 Z788 79),Z5303,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6466 u92 92) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R (R Z7207 u24 24) u82 82) u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z5864,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2249,Z6691,Z2249,Z2249⟩,⟨(R u127 Z3153 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4908 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z6080,Z1496,Z1496⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6819 u92 92),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3397,(R (R Z7671 u92 92) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z703,Z5116,Z703,Z703⟩,⟨(R u36 Z1821 36),Z6284,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2699 u100 100),(R Z6977 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3670⟩,⟨⟨Z926,Z5484,Z926,Z926⟩,⟨Z2040,Z6534,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R Z7236 u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4757 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u90 Z1321 90),Z5968,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2319,Z6730,Z2319,Z2319⟩,⟨Z3202,(R (R Z7529 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u90 Z502 90),(R Z4935 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1532 90),Z6136,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2536 113),Z6853,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R Z7777 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),Z5179,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1837 36),(R (R Z6366 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2781,(R (R Z7082 u24 24) u88 88),Z2781,Z2781⟩,Z3761⟩,⟨⟨Z972,Z5650,Z972,Z972⟩,⟨(R u106 Z2116 106),Z6568,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u90 Z2998 90),(R (R Z7311 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4354,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1032 22),Z5748,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u106 Z2178 106),Z6612,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3057 127),Z7412,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4848 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1392 u92 92),Z6011,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2382 102),(R Z6762 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z590,(R Z5009 u76 76),Z590,Z590⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6195 u82 82),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2594,(R (R Z6918 u24 24) u88 88),Z2594,Z2594⟩,Z3559⟩,⟨⟨Z758,Z5257,Z758,Z758⟩,⟨(R u102 Z1958 102),Z6426,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2852 127),(R Z7185 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1094 22),Z5835,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,⟨Z3111,(R (R Z7499 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R Z377 u24 24),(R Z4892 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1464,Z6043,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6791,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7637 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,(R Z5051 u76 76),Z671,Z671⟩,⟨Z1791,(R Z6227 u82 82),Z1791,Z1791⟩,⟨Z2678,(R (R Z6953 u24 24) u88 88),Z2678,Z2678⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5308,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,(R Z6476 u92 92),Z2002,Z2002⟩,⟨Z2912,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2912,Z2912⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4714,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,Z5870,Z1247,Z1247⟩,⟨(R u36 Z2259 36),Z6704,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3164 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4916 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1502 22),Z6092,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2518 49),(R Z6826 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z7687 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z709,Z5130,Z709,Z709⟩,⟨(R u36 Z1825 36),Z6316,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2727 113),(R Z7002 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3701⟩,⟨⟨Z949,Z5596,Z949,Z949⟩,⟨Z2050,Z6540,Z2050,Z2050⟩,⟨Z2965,(R Z7254 u82 82),Z2965,Z2965⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z4765 u72 72),Z194,Z194⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z5976 u24 24) u88 88),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2345,(R Z6736 u92 92),Z2345,Z2345⟩,⟨Z3212,(R (R Z7535 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z518 15),(R Z4964 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1545 90),Z6147,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2541,(R Z6864 u104 104),Z2541,Z2541⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),Z5187,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z7087 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3767⟩,⟨⟨Z979,Z5661,Z979,Z979⟩,⟨Z2135,(R Z6576 u104 104),Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R Z7332 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24197 ok24197)
