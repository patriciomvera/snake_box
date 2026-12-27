import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s34999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7748542331546732412970) (lf 57349)) (node (lf 88859811120682653817520134) (lf 954858784151683096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 122604673761288) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867109) (lf 7674692286165279014920) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885804043) (lf 131954482479128) (lf 115455969345584) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 954848888547082268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510599237781) (lf 882810541465698342) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846119099) (lf 118756651433996) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 1135020368882270286) (lf 1098989367538040888) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 9150548923247225389096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369885) (lf 14966161464) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 945837291111579668) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 136349106503732) (lf 990910678565617734) (lf 51131384569877)) (node (lf 1728707) (lf 1135023662652096564) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 7748263089678137262088) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 846767993437683750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3187075) (lf 945853783786012720) (lf 1089541)) (node (lf 31339370061833) (lf 864791188308672536) (lf 31339370061833) (lf 31339370061833)) (node (lf 132505178595473) (lf 1004384090159480844) (lf 132505178595473) (lf 132505178595473)) (node (lf 138555110105330) (lf 972891877848776712) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1206980094170578948) (lf 963877533915988008) (lf 7231970451485188653106) (lf 1206980094170578948)) (node (lf 64324987412501) (lf 9297996768450533867548) (lf 64324987412501) (lf 64324987412501)) (node (lf 1540295949585891350) (lf 945860936517435434) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304224719037) (lf 7674692288364302270476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 117108525670533) (lf 105562780467224) (lf 7674728343549600366652) (lf 117108525670533)) (node (lf 35738222026781) (lf 7084369475098456277038) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 945863686705791044) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 909808493555810324) (lf 3326221) (lf 3326221))) (node (node (lf 8117288054694580748428) (lf 963875883037933632) (lf 990906274479308880) (lf 8117288054694580748428)) (node (lf 5436399685) (lf 8855301946572114755638) (lf 5436399685) (lf 5436399685)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 1098969576328593446) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 107212853870620) (lf 909830483788398640) (lf 1105927)) (node (lf 102816082649227) (lf 1135012667535654936) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 1004393986301149204) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 6567707499954620760076) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 119859854393396) (lf 972891880667349042) (lf 5301985295)) (node (lf 135801968418983) (lf 9150566931048665137180) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376788) (lf 115461539381296) (lf 14564376788) (lf 14564376788)) (node (lf 2105591) (lf 7748569336651822268428) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 981870490338148380) (lf 9002947960054632546364) (lf 14429905047)) (node (lf 16980123837) (lf 8855392014166615818286) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 118760813355082) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 7305793440084505690132) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 1080983767000940634) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 8855392024062220468288) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946225) (lf 8117333079141820743688) (lf 62129856946225) (lf 62129856946225)) (node (lf 3277139) (lf 9003001991155533185062) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677795335) (lf 138551552508028) (lf 118760543928368) (lf 1677795335)) (node (lf 1071961176664260774) (lf 7084306414808068325404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 118760074805268) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283609) (lf 972868788372684812) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 936836693155233932) (lf 954870335869190202) (lf 945863679390810168) (lf 936836693155233932)) (node (lf 35737953542185) (lf 1134999473396023336) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003407855819) (lf 118760075051058) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 864786795630952494) (lf 9002947964452679057476) (lf 10537361555)) (node (lf 70922862534705) (lf 1116994970222805044) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577781959) (lf 14497079404) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 972891878654083092) (lf 3244337) (lf 3244337))) (node (node (lf 532513) (lf 1134992876326060056) (lf 532513) (lf 532513)) (node (lf 990906280788394124) (lf 8855419056655101018196) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7986896947) (lf 8117369107938839773192) (lf 7986896947) (lf 7986896947)) (node (lf 3408225) (lf 945849385739550762) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 9002920928561263624234) (lf 155659)) (node (lf 100616656707719) (lf 1116988373152940056) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 882810539452432392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 846751503984590856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403029131) (lf 107212853116956) (lf 134154915053616) (lf 10403029131)) (node (lf 133602945163411) (lf 1134992876326256668) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 990896932522786854) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926889558125) (lf 7674647252368028483596) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 29139004465171) (lf 981902379597906006) (lf 1098992666072973368) (lf 29139004465171)) (node (lf 103916399648939) (lf 9298275998224501112872) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 1004411581171810364) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 1098959680723877908) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 963870385479794742) (lf 9003002008747719229510) (lf 85837127663781805736280076)) (node (lf 14295801989) (lf 1135024762163740724) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 9002641686692668473352) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 990883183661023270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1098976173398310960) (lf 1409392645)) (node (lf 1384615) (lf 1116992771199516696) (lf 1384615) (lf 1384615)) (node (lf 50033618231379) (lf 860285394758287372) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 8117513223126915891208) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 878301994572759086) (lf 9002857882564526833714) (lf 10537246859)) (node (lf 64325524299797) (lf 8043645193033766928412) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 1098983323848310826) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975676) (lf 7453367388276404027404) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 116558232961156) (lf 131951059927064) (lf 882808888305942588) (lf 116558232961156)) (node (lf 68723570860061) (lf 9150404811357684154414) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337443753263136) (lf 107764958199876) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3277077) (lf 990873288056438804) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615890572) (lf 1135012668878323776) (lf 1098997070428012626) (lf 8117414157133615890572)) (node (lf 180325276237892) (lf 7822284280641524072506) (lf 180325276237892) (lf 180325276237892)) (node (lf 7449731119) (lf 7231871349203642138632) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 7674728331454972461094) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 9664225332) (lf 990895278289027120) (lf 4765048839)) (node (lf 1400973) (lf 981901273039798296) (lf 1400973) (lf 1400973)) (node (lf 8043744303020015894674) (lf 122605479002132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7305577262904345001996) (lf 2039929) (lf 2039929))) (node (node (lf 13892722831) (lf 136352529055796) (lf 1098976173398786098) (lf 13892722831)) (node (lf 1107989974220062870) (lf 783718697629237288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 120952453586992) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 9002947933666353479692) (lf 2056439) (lf 2056439))) (node (node (lf 10330320810210796666888) (lf 783718703803252776) (lf 9003002003250161090620) (lf 10330320810210796666888)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 118761216008272) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 972885281584218132) (lf 3227943) (lf 3227943))) (node (node (lf 1237135) (lf 1135039057157390448) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 9298122889031309770816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 882780298319101960) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3424597) (lf 882798990016774186) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92918464454791) (lf 3489947672) (lf 936859778536783920) (lf 92918464454791)) (node (lf 62125695688745) (lf 9297915703657241051164) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510599237843) (lf 122605479493652) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056315) (lf 7231889365801174908940) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 1135014320964337722) (lf 1098986069003108408) (lf 3422724115)) (node (lf 66524279119913) (lf 9297978760649094119464) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 1099000916571226162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 7453250299084138692628) (lf 1056889) (lf 1056889))) (node (node (lf 12550627475) (lf 981880385942798382) (lf 990910678431400004) (lf 12550627475)) (node (lf 106115624304800) (lf 963875879145439284) (lf 106115624304800) (lf 106115624304800)) (node (lf 16175128745) (lf 1098999268176199772) (lf 16175128745) (lf 16175128745)) (node (lf 3195187) (lf 8117513229723985657876) (lf 3195187) (lf 3195187))) (node (node (lf 105563922071696) (lf 837761893560287256) (lf 105563922071696) (lf 105563922071696)) (node (lf 120960239304844) (lf 9298140915524447191126) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577896691) (lf 882780298319167496) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 1098971775351849002) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 990910676686569514) (lf 1204357)) (node (lf 1035927981531660455) (lf 105557411659800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434528969722038816768052) (lf 8117450172732132589576) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 846774590507515954) (lf 13624270987)) (node (lf 133053122240658) (lf 8855256896282189807644) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834406084) (lf 1099000915765919782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68726792364093) (lf 882782497342423052) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46731190542357) (lf 1135039060579942512) (lf 120960775323704) (lf 46731190542357)) (node (lf 138001260109995) (lf 927837185984856110) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 990896933999181884) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 7453286327881157722132) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 1135007171320184886) (lf 118760812675146) (lf 121506572230805)) (node (lf 6912860231) (lf 1117024657037197364) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930667) (lf 666607515399782408) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 846767993437749286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 111055640920112) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 1080966172666970136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438002440724053245970) (lf 882810539720867852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 118756383490056) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537279629) (lf 1116999921649516590) (lf 882803390747803698) (lf 10537279629)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 12818251824) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204125884) (lf 882782500026875916) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3691192343) (lf 783712106733486108) (lf 8117459208518689669180) (lf 3691192343)) (node (lf 68723570810909) (lf 7600923345159537033262) (lf 68723570810909) (lf 68723570810909)) (node (lf 827427) (lf 1004417079401119814) (lf 827427) (lf 827427)) (node (lf 3424537) (lf 7305757411287486660628) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 1117005966950203470) (lf 1098999269853921372) (lf 221207)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 8117315064743311228936) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 8117459196424061763622) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 107215269789760) (lf 909834881834975280) (lf 13355786375)) (node (lf 1433647) (lf 1080981565829988376) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 122605479067668) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 8117234002149041668108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 878307492667850806) (lf 936852081955274808) (lf 13892706439)) (node (lf 31339772813337) (lf 819747494782468136) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626072694859) (lf 134155384815664) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023663) (lf 118756651925516) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345582600) (lf 864783497096069160) (lf 9002902928456405270596) (lf 10330428900450345582600)) (node (lf 516143) (lf 954863182198259764) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 1099000918584492112) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 7453376399873705295892) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 85765396856856) (lf 1826959) (lf 1826959)) (node (lf 14832722117) (lf 9298239982621621616704) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132188794928) (lf 945830694041813000) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3490135) (lf 990885382684278826) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92368171745412) (lf 107214866432024) (lf 1098989367538040880) (lf 92368171745412)) (node (lf 11216124835161333678120) (lf 7600842270470639566876) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785989) (lf 860280998456541222) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599027) (lf 9002776796880513089548) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 954870336271843392) (lf 990900775847247928) (lf 10134659219)) (node (lf 66524816023577) (lf 7822284270745919422504) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241869909) (lf 122608700391480) (lf 6241869909) (lf 6241869909)) (node (lf 1056833) (lf 9002776801278559600660) (lf 1056833) (lf 1056833))) (node (node (lf 14698373275) (lf 100065222246452) (lf 1098986069003436100) (lf 14698373275)) (node (lf 1597507) (lf 1135012667535654964) (lf 1597507) (lf 1597507)) (node (lf 136355549855912) (lf 5460866824533992112136) (lf 136355549855912) (lf 136355549855912)) (node (lf 3375413) (lf 1098997066267262996) (lf 3375413) (lf 3375413))) (node (node (lf 1384581) (lf 963862685005709336) (lf 1384581) (lf 1384581)) (node (lf 43435743043599) (lf 1004379691844468744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 945830694041878536) (lf 16577880275) (lf 16577880275)) (node (lf 3260771) (lf 7453367404769078444074) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 97860293378096) (lf 1597575)) (node (lf 1384489) (lf 119852807651352) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 1004423672310235144) (lf 7583965263) (lf 7583965263)) (node (lf 136905641320661) (lf 8117459179931387346952) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155085) (lf 878297596123529256) (lf 945853783786061874) (lf 1155085)) (node (lf 31339638579221) (lf 7822257242551085383708) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 122606955462698) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245789) (lf 118756651499532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980732527781374738436) (lf 95667175669784) (lf 1098999263142838328) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 1080959575597154350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 891820491177246788) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 9002812830075578630164) (lf 3195149) (lf 3195149))) (node (node (lf 121508719763613) (lf 1116994971833925690) (lf 8117513262709334491216) (lf 121508719763613)) (node (lf 1035945575865442498) (lf 7600923349557583544374) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639371844329750628) (lf 7748299118475156291592) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178821) (lf 945847186716295206) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 9663963160) (lf 120952453529648) (lf 13221601413)) (node (lf 11745452171) (lf 963875879145439256) (lf 11745452171) (lf 11745452171)) (node (lf 118211795902611) (lf 105012756578316) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130791) (lf 1098953083654602760) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246853) (lf 107215269134388) (lf 891810590002561074) (lf 10537246853)) (node (lf 93694038668630720082395158) (lf 9150539909450900865052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 107764957872176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007727) (lf 8117459182130410602508) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 864776900026302492) (lf 8117477222917199183932) (lf 12282159251)) (node (lf 12685107357) (lf 9150449847353957941294) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1004423676470984774) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 972880883537641492) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 1117009265485086804) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 9150512907644345892928) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 7231889363602151653384) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 9002956955159259398182) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 119859854835802) (lf 990899676335603760) (lf 13355901063)) (node (lf 96218744414351) (lf 1135039055815114776) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 1004410478975811604) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130805) (lf 747674507715854348) (lf 16712130805) (lf 16712130805))) (node (node (lf 114909770817677) (lf 1080971125167358006) (lf 1098981670956531768) (lf 114909770817677)) (node (lf 66524816023607) (lf 954855485616848936) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388745191309338) (lf 1004406082942500914) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1958079) (lf 747678905762365460) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 1134999474738790440) (lf 909834884116725828) (lf 3959660571)) (node (lf 1564847) (lf 1135007169977434164) (lf 1564847) (lf 1564847)) (node (lf 1892551) (lf 122609640243282) (lf 1892551) (lf 1892551)) (node (lf 3326251) (lf 9002902902068126203924) (lf 3326251) (lf 3326251))) (node (node (lf 4362346525) (lf 954848888546885656) (lf 4362346525) (lf 4362346525)) (node (lf 14027366541) (lf 9150666037728258162766) (lf 14027366541) (lf 14027366541)) (node (lf 1990771) (lf 1098953083654111240) (lf 1990771) (lf 1990771)) (node (lf 3539291) (lf 9002812842170206535722) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006739467) (lf 113262784528408) (lf 114356457701424) (lf 1006739467)) (node (lf 32439284441139) (lf 9297942725255005323292) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112149942421) (lf 105014500982822) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 891789696731316236) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 1116999922857476160) (lf 945866977925742648) (lf 12013723795)) (node (lf 1531963) (lf 9150449844055423057960) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 14497079352) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 882786895388868628) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537051025421) (lf 116557896908852) (lf 972891882009526342) (lf 33537051025421)) (node (lf 680003) (lf 1135020364117164084) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 630578718380752904) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 765703199876530214) (lf 3506487) (lf 3506487))) (node (node (lf 56628003266567) (lf 95661001654296) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967755) (lf 1004396184519131144) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 1098953083654176776) (lf 16309182643) (lf 16309182643)) (node (lf 3244397) (lf 8117450191423830261802) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 972888581595545642) (lf 90117)) (node (lf 100617059377319) (lf 963865983540641816) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 846751500964691976) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 7748479262460251439112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033385995) (lf 136352529055768) (lf 1098993765584617520) (lf 5033385995)) (node (lf 92487031319405306755432466) (lf 981870486713958428) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704738771141) (lf 1004410480183771174) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298289549712696230074) (lf 990868890009862156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 963886881576763476) (lf 118761215098936) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 9150566937645734903848) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 134153237332024) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227907) (lf 118757188304916) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569869) (lf 138548129792052) (lf 118760544239686) (lf 51131384569869)) (node (lf 1613893) (lf 981902372551442484) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 972854494452875272) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 882796790993518630) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3219847) (lf 118759201587248) (lf 872488965)) (node (lf 10920724719606218145800) (lf 954863182198259736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16174948497) (lf 860278797688422412) (lf 16174948497) (lf 16174948497)) (node (lf 136355885498580) (lf 8117504215927661133832) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 147336437276676) (lf 1080971124227833896) (lf 7305757427780161077298) (lf 147336437276676)) (node (lf 33538930286613) (lf 7600923335263932383260) (lf 33538930286613) (lf 33538930286613)) (node (lf 1540295949585793046) (lf 118760074985514) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141304224522429) (lf 972880883000770572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85771907383428) (lf 113259361976344) (lf 7748515319844572790844) (lf 85771907383428)) (node (lf 68723839311931) (lf 7600878309163263246382) (lf 68723839311931) (lf 68723839311931)) (node (lf 193522637176912) (lf 1004418178778546244) (lf 193522637176912) (lf 193522637176912)) (node (lf 3391763) (lf 936830091722686484) (lf 3391763) (lf 3391763))) (node (node (lf 8117414157133615939732) (lf 981890281547448384) (lf 9003002014245277368400) (lf 8117414157133615939732)) (node (lf 4765294601) (lf 9150449851752004452406) (lf 4765294601) (lf 4765294601)) (node (lf 7584211047) (lf 6567788562548890320904) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 7231970444888118886438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 107213659177000) (lf 936852081955274800) (lf 2617319431)) (node (lf 129205167055019) (lf 954876376337989656) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 860280997248581652) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 666609714423037964) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 131954482479156) (lf 9002947954557074407474) (lf 9731956875)) (node (lf 855784546461073558) (lf 9298140883638609985564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136354006221012) (lf 122609640030256) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105583) (lf 972891878117212172) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 1080949682140479516) (lf 990910677894529084) (lf 13745439023113)) (node (lf 139101174472861) (lf 9150539919346505515054) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 1004423676739420234) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 7453367392674450538516) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 1117012564019970138) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 9150539929242110165056) (lf 15772377291) (lf 15772377291)) (node (lf 70926084186193) (lf 801715503818473480) (lf 70926084186193) (lf 70926084186193)) (node (lf 3293523) (lf 1098969576329019430) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1677795333) (lf 107212852920344) (lf 990900775847247920) (lf 1677795333)) (node (lf 1071961176664260750) (lf 7822176177757792567324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 122610043224084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114393) (lf 8117315066942334484492) (lf 16712114393) (lf 16712114393))) (node (node (lf 936836693155233928) (lf 963877535123947578) (lf 118760409694264) (lf 936836693155233928)) (node (lf 35737953542169) (lf 6863008542915004121128) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855771) (lf 990896933328093234) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 765693303735009300) (lf 1056893) (lf 1056893))) (node (node (lf 10537361547) (lf 927837190414254126) (lf 972892981386952772) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 1135009369000722484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 134154915668084) (lf 16577781927) (lf 16577781927)) (node (lf 3309873) (lf 8117504222524730900500) (lf 3309873) (lf 3309873))) (node (node (lf 10805813393) (lf 783718697226534936) (lf 10805813393) (lf 10805813393)) (node (lf 114362766885004) (lf 9298140914424935563348) (lf 114362766885004) (lf 114362766885004)) (node (lf 8255332435) (lf 801715507710803976) (lf 8255332435) (lf 8255332435)) (node (lf 3440993) (lf 118758664765482) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 972891880130478122) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1135002771930857496) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 1004410478170505224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434676557187077582389332) (lf 9002857859474782650376) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 120953527566384) (lf 11476770955)) (node (lf 133603213598867) (lf 6863008536317934354460) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 1004423674323501094) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 8117369110137863028748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190509587) (lf 1080981571400237142) (lf 118761349333048) (lf 46731190509587)) (node (lf 103916399648923) (lf 819750793317351470) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733455517) (lf 909832140706365500) (lf 121510733455517) (lf 121510733455517)) (node (lf 3318163) (lf 801722101290909716) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 981884783989309494) (lf 8117504252211544850506) (lf 85837127663780156267462668)) (node (lf 116561454579844) (lf 1080983764853276724) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250155) (lf 6124985639985762959368) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 91266713255974) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 103358120001584) (lf 4630618117)) (node (lf 11342766217) (lf 1135007169977434136) (lf 11342766217) (lf 11342766217)) (node (lf 50033618214931) (lf 105012756152332) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 945830695786921992) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155211) (lf 878307492130979886) (lf 7674728338052042227762) (lf 1155211)) (node (lf 11363716799950966136882) (lf 8855301932278463594524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804250415303) (lf 1099000916034355242) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345000124) (lf 7674728317161321299980) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954848892909928580) (lf 136349106503704) (lf 9002893916859104002108) (lf 954848892909928580)) (node (lf 35738221977629) (lf 9297978763947629002798) (lf 35738221977629) (lf 35738221977629)) (node (lf 193522637078560) (lf 122608700719172) (lf 193522637078560) (lf 193522637078560)) (node (lf 3293461) (lf 81371108671508) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 954876380364570702) (lf 990907373990936658) (lf 270363)) (node (lf 180324605132808) (lf 9298023806540972556346) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194347) (lf 7305658325498614562824) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 972885282792177702) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 13087408180) (lf 103361341259824) (lf 9597689991)) (node (lf 12684976269) (lf 1080980466318344216) (lf 12684976269) (lf 12684976269)) (node (lf 8929188018558074372242) (lf 860285395295158292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440393785) (lf 7674512144379207122956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222795) (lf 138546787147828) (lf 882808885621522488) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 7600842277067709333544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 120959097602096) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 8117513225325939146764) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345598996) (lf 92368640835624) (lf 7453376426261984362564) (lf 10330428900450345598996)) (node (lf 532543) (lf 837769590141796404) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 122610043715664) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 8117450179329202356244) (lf 3260711) (lf 3260711))) (node (node (lf 1564823) (lf 1135043455203901560) (lf 1564823) (lf 1564823)) (node (lf 14027415749) (lf 9150566950839874437184) (lf 14027415749) (lf 14027415749)) (node (lf 13577312605488510795824) (lf 891787497708060680) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3359063) (lf 909820588183650346) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92918464454789) (lf 4496719896) (lf 118760812396592) (lf 92918464454789)) (node (lf 62126769446959) (lf 783712100559470620) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530437) (lf 1098959680724000788) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389615707) (lf 7453250294686092181516) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 927848738507571264) (lf 909835981346619448) (lf 5570207763)) (node (lf 66524279119897) (lf 7084387486198430908456) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 105015977410616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 972870987932844052) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 1080959577745129518) (lf 118760410021956) (lf 14698111123)) (node (lf 140750441922748) (lf 981890277923356724) (lf 140750441922748) (lf 140750441922748)) (node (lf 16711999657) (lf 1099000919389798492) (lf 16711999657) (lf 16711999657)) (node (lf 3227955) (lf 9002956945263654748180) (lf 3227955) (lf 3227955))) (node (node (lf 319523) (lf 864783491727163416) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 891787497708126216) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 7231970447087142141994) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 118758665191466) (lf 1597573)) (node (lf 1035923583082487942) (lf 113254932578328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 1004418174752014344) (lf 1712209) (lf 1712209)) (node (lf 112434676543674628493180980) (lf 882780301003620360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476885643) (lf 1080971123422527516) (lf 882803388063350834) (lf 11476885643)) (node (lf 133053390676114) (lf 9150404801462079504412) (lf 133053390676114) (lf 133053390676114)) (node (lf 8117540287063797563540) (lf 105014769352746) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852675792889672658419804) (lf 891789696731381772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801155093) (lf 1135043458626453624) (lf 14496399416) (lf 46732801155093)) (node (lf 7010609527555859234970) (lf 954858784151732270) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353237) (lf 105015977803836) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 7674647256766074994708) (lf 3293449) (lf 3293449))) (node (node (lf 121508719730843) (lf 864793392700719162) (lf 990902975944425546) (lf 121508719730843)) (node (lf 5302181895) (lf 1135039055815114804) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930661) (lf 6936642379230459625480) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 882796790993584166) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122437) (lf 3441023) (lf 114354578456624) (lf 1122437)) (node (lf 10994736874783047434250) (lf 1135009369000722456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 1004411577950584844) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 1098997065461956616) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537279629) (lf 1135014320159031342) (lf 9002893911361545863218) (lf 10537279629)) (node (lf 31339772796967) (lf 8855364982673246896156) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 14965735472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056887) (lf 9002893890470824935436) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 85771571068956) (lf 891816087560699964) (lf 5838675991)) (node (lf 12953559227) (lf 7822284274044454305838) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 1004418178912763974) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 7453331363877431509012) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 1135020365459718222) (lf 1098999263142969436) (lf 221199)) (node (lf 58829979639883) (lf 9298276008120105762874) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 9002758780282980319240) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 8117477210822571278374) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 113262785069134) (lf 936856480001851440) (lf 11208351879)) (node (lf 26941189349415) (lf 1135024762163740696) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 860290892853379092) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583224) (lf 666609717912698892) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 13892968591) (lf 954870335600754742) (lf 118759872757816) (lf 13892968591)) (node (lf 66524279136309) (lf 837761893560385576) (lf 66524279136309) (lf 66524279136309)) (node (lf 50033349713947) (lf 105015306289202) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 990868891083964428) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 927833891879370792) (lf 7674755369545411149892) (lf 1269787)) (node (lf 1581247) (lf 963870381587218484) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 118761350226002) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 972886381095862292) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 819740897712504856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 9298276011418640646208) (lf 13624713357) (lf 13624713357)) (node (lf 16175194321) (lf 118756382998536) (lf 16175194321) (lf 16175194321)) (node (lf 3359067) (lf 93465736511530) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92368641532038) (lf 105557411520536) (lf 945870276460675120) (lf 92368641532038)) (node (lf 1369155862660497448) (lf 7822203199355556839452) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 134705007206611) (lf 105014500917286) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599019) (lf 76969572433932) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 963877535526600768) (lf 108858899480632) (lf 10403094675)) (node (lf 66524279021593) (lf 7896071247040891846696) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369947) (lf 122608834625592) (lf 8389369947) (lf 8389369947)) (node (lf 17249050873) (lf 801722100888240148) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 102264245534772) (lf 7674755370644922777670) (lf 8043618171440365453450)) (node (lf 565315) (lf 981897974504865844) (lf 565315) (lf 565315)) (node (lf 16108011688) (lf 6124949611188743929864) (lf 16108011688) (lf 16108011688)) (node (lf 3424565) (lf 990873289130475540) (lf 3424565) (lf 3424565))) (node (node (lf 1376388) (lf 1080956277062172696) (lf 1376388) (lf 1376388)) (node (lf 12322920481182758551566) (lf 1004384089891045384) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880243) (lf 118756383064072) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 7674728333653995716650) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 846774590507466800) (lf 1204363)) (node (lf 31339370061863) (lf 131948911951896) (lf 31339370061863) (lf 31339370061863)) (node (lf 925777) (lf 122604674187272) (lf 925777) (lf 925777)) (node (lf 139104664576213) (lf 9002902895471056437256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1206980094170578948) (lf 107213658423336) (lf 118759201636402) (lf 1206980094170578948)) (node (lf 64325255864371) (lf 8043618171436002656284) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834291348) (lf 860290894329774122) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139105067245757) (lf 990868890009927692) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 83418980840614172431630340) (lf 9664102424) (lf 134148204101688) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1116988373152989230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1004411581708681284) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3244301) (lf 846758097833099284) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1135009370343440442) (lf 990910679236706384) (lf 121506572181645)) (node (lf 963883583311200390) (lf 7822284278442500816950) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441600868458) (lf 972858892499451912) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195205) (lf 118758396330022) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 9664225304) (lf 7248216112) (lf 1220741)) (node (lf 15772016811) (lf 981890277923356696) (lf 15772016811) (lf 15772016811)) (node (lf 133605361361107) (lf 1098983321835044876) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155205) (lf 113262784528436) (lf 9002902918560800620594) (lf 1155205)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 122608700391472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 9002902897670079692812) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 927827294809604124) (lf 972891881338437692) (lf 14429642899)) (node (lf 16980091067) (lf 9298023799943902789678) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 122608834936902) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8117414150532183326740) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 1135023663994601556) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 9298086860234290741312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 7453250292487068925960) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 990910676418134054) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 131954482741360) (lf 107759387836464) (lf 13356032135)) (node (lf 131403384971431) (lf 6420223628153316507676) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 1004411578487455764) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554777) (lf 7231871351402665394188) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 720655664502898824) (lf 1116999922186387510) (lf 891820483057057848) (lf 720655664502898824)) (node (lf 31339772715033) (lf 963862685005807656) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 882810542271004722) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 7231871355800711905300) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 95667175718958) (lf 9002920942854914785348) (lf 6107144219)) (node (lf 1581121) (lf 864793387331960884) (lf 1581121) (lf 1581121)) (node (lf 1892519) (lf 1099000918718709842) (lf 1892519) (lf 1892519)) (node (lf 3359023) (lf 8117477200926966628372) (lf 3359023) (lf 3359023))) (node (node (lf 270365) (lf 981870486713761816) (lf 270365) (lf 270365)) (node (lf 14832771213) (lf 8043744303011894837332) (lf 14832771213) (lf 14832771213)) (node (lf 7852679251) (lf 801715504221143048) (lf 7852679251) (lf 7852679251)) (node (lf 3293533) (lf 882798990016839722) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1812045835) (lf 116561319460888) (lf 1098992666072973360) (lf 1812045835)) (node (lf 30240126951443) (lf 819740897712701468) (lf 30240126951443) (lf 30240126951443)) (node (lf 134704470319253) (lf 122606687027238) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 909804095509233676) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 118760812396600) (lf 14161207443)) (node (lf 33539064487979) (lf 9298023796645367906344) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 14967046200) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 891794094777827348) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 117657408553012) (lf 8117504250012521594950) (lf 18143888187405)) (node (lf 1614019) (lf 981901273039798324) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 6936606350433440595976) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 7453250308979743342630) (lf 3522871) (lf 3522871))) (node (node (lf 56628540137479) (lf 819750793317302296) (lf 56628540137479) (lf 56628540137479)) (node (lf 114912858300559) (lf 105012487651336) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 7231970428395444469768) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260781) (lf 7453376411968333201450) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8117477213021594533930) (lf 286725)) (node (lf 96218610196615) (lf 981880382318559256) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 860290892048072712) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 972880882732335112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033517067) (lf 138551552344088) (lf 120960775323696) (lf 5033517067)) (node (lf 102816619585683) (lf 1080949679992504348) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307415701) (lf 909832139229970470) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 1098955282677366796) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1117009268907638868) (lf 990906273405468728) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9150666016837537234984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788973043740) (lf 134155384815672) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3260675) (lf 990873288056373268) (lf 3260675) (lf 3260675))) (node (node (lf 85835946946058649289785356) (lf 837769595913191478) (lf 1098997069622706246) (lf 85835946946058649289785356)) (node (lf 6778560517) (lf 1080981565829988404) (lf 6778560517) (lf 6778560517)) (node (lf 16040943819) (lf 8117197971152999383048) (lf 16040943819) (lf 16040943819)) (node (lf 3506491) (lf 936839987327270950) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 990889780730806320) (lf 1409359877)) (node (lf 1333096279248805896) (lf 981884780365135896) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 131955422773392) (lf 860280996711710732) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554908754132) (lf 9002947931467330224136) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 86321394720907) (lf 1116999921246863400) (lf 7674692309255023198258) (lf 86321394720907)) (node (lf 64325524332597) (lf 7822284264148849655836) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748167) (lf 1004423674591936554) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664395965) (lf 8117414146134136815628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 954848892909928580) (lf 116557896908824) (lf 972885284268572732) (lf 954848892909928580)) (node (lf 33539064504349) (lf 7822239238048180518958) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520221159456) (lf 122610043617348) (lf 193520221159456) (lf 193520221159456)) (node (lf 3178773) (lf 945837291111645204) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939724) (lf 1080969473349779520) (lf 1098992666073202768) (lf 8117414157133615939724)) (node (lf 5436399625) (lf 9298023804341949300790) (lf 5436399625) (lf 5436399625)) (node (lf 7584211023) (lf 747672308692598792) (lf 7584211023) (lf 7584211023)) (node (lf 3375433) (lf 7305757421183091310630) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764803079) (lf 107214061830190) (lf 945859281344233520) (lf 4764803079)) (node (lf 1053944579064422538) (lf 1080977167783411736) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361344659) (lf 1004396185324437524) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 136347495333923) (lf 1098997068280528946) (lf 9731956871)) (node (lf 1107989974220161190) (lf 9298239962830412316700) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16644776150) (lf 14497079344) (lf 16644776150) (lf 16644776150)) (node (lf 2105567) (lf 8117504218126684389388) (lf 2105567) (lf 2105567))) (node (node (lf 31337759285257) (lf 1116978479159509020) (lf 1098997068951617596) (lf 31337759285257)) (node (lf 16980091037) (lf 9298113871936450363438) (lf 16980091037) (lf 16980091037)) (node (lf 133056612319426) (lf 122609103372362) (lf 133056612319426) (lf 133056612319426)) (node (lf 3162407) (lf 7674728321559367811092) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 1135026962529484890) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 9298113881832055013440) (lf 14698504331) (lf 14698504331)) (node (lf 70926084186161) (lf 74770549178376) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342675) (lf 93462246850602) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2751668233) (lf 107213658325016) (lf 108858899480624) (lf 2751668233)) (node (lf 1071961176664227982) (lf 8855193845887406506012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1004423673115541524) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018073) (lf 9002758782482003574796) (lf 17249018073) (lf 17249018073))) (node (node (lf 936836693155217544) (lf 1080971125435793466) (lf 990899676335603768) (lf 936836693155217544)) (node (lf 66524816023605) (lf 7084369471799921393704) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 765693304271880212) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 954858788178526254) (lf 8117513256112264724548) (lf 12550643867)) (node (lf 96718788228421268288176160) (lf 927847081589604404) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 134155385634932) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 9002947938064399990804) (lf 3326257) (lf 3326257))) (node (node (lf 12953329821) (lf 92362466721816) (lf 12953329821) (lf 12953329821)) (node (lf 120960239353996) (lf 9150666041026793046100) (lf 120960239353996) (lf 120960239353996)) (node (lf 8255332403) (lf 9002812823478508863496) (lf 8255332403) (lf 8255332403)) (node (lf 3473761) (lf 990885382684344362) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 8117513241818613563434) (lf 1106053)) (node (lf 100617059360903) (lf 100059182432280) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 1004411577682149384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187077582389300) (lf 7674728314962298044424) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624254603) (lf 878304192388087836) (lf 1098999263142838320) (lf 13624254603)) (node (lf 102266796662930) (lf 7084369465202851627036) (lf 102266796662930) (lf 102266796662930)) (node (lf 134705007206549) (lf 105014501408806) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 9002812825677532119052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944596496389) (lf 1117012567442522202) (lf 115455969345592) (lf 15944596496389)) (node (lf 138001394393267) (lf 837765192095268910) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 945860937725395004) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 6936777493816350752788) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 1080963975791640630) (lf 8117513259410799607882) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1117012562409111604) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 666607514862911496) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 1098969576328527910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 107756703383600) (lf 4630683653)) (node (lf 1384585) (lf 864793387331960856) (lf 1384585) (lf 1384585)) (node (lf 102158438020456222141603906) (lf 122604942196748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 9002956938666584981512) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321394720901) (lf 963877534318641198) (lf 972885283597484082) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 9150449837458353291292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 105015306240048) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606779068) (lf 7748515293456293724172) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 116558702747780) (lf 138548129792024) (lf 7674737350748855124028) (lf 116558702747780)) (node (lf 68723839311925) (lf 7822257252446690033710) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 1098986074036666436) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 1098959680723943444) (lf 3326229) (lf 3326229))) (node (node (lf 270359) (lf 981897978128842830) (lf 9003002015344788996178) (lf 270359)) (node (lf 180325276237832) (lf 9298113878533520130106) (lf 180325276237832) (lf 180325276237832)) (node (lf 16175194343) (lf 7674593206973476683784) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 9002893904764476096550) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 107214598701110) (lf 1098981670956531760) (lf 10134560903)) (node (lf 1548429) (lf 1117009263874179096) (lf 1548429) (lf 1548429)) (node (lf 8929206032956583854226) (lf 1004400583371014164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693423836756623476) (lf 7748299120674179547148) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13892706443) (lf 138551552344116) (lf 891816085010481208) (lf 13892706443)) (node (lf 35737953558581) (lf 7822203205952626606120) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978123) (lf 12818677808) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056415) (lf 9002956940865608237068) (lf 2056415) (lf 2056415))) (node (node (lf 10330428896601853558792) (lf 819747500822282280) (lf 7674737355146901635140) (lf 10330428896601853558792)) (node (lf 516155) (lf 864791188308672564) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1004423677142073424) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 882786898073387028) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 756690501989793816) (lf 1826967) (lf 1826967)) (node (lf 14832771275) (lf 9298140903429819285568) (lf 14832771275) (lf 14832771275)) (node (lf 111225898279995991998988336) (lf 909801896485978120) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408215) (lf 936842186350526506) (lf 3408215) (lf 3408215)))) (node (node (node (lf 756683911430455428) (lf 13086654488) (lf 990902974870536240) (lf 756683911430455428)) (node (lf 62126769446953) (lf 6715398554930970476572) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704738771155) (lf 1098983322371915796) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389615675) (lf 7748398199865981878284) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 954868679756480547) (lf 936857579513495608) (lf 5570453523)) (node (lf 35737953443865) (lf 9150422822457658785832) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956382669815962) (lf 122608163455032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056881) (lf 8117333085738890510356) (lf 1056881) (lf 1056881))) (node (node (lf 12550627467) (lf 1116988374764159022) (lf 1098997069488488516) (lf 12550627467)) (node (lf 1153027620231151776) (lf 1080969471201902644) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081577) (lf 134153237332076) (lf 16712081577) (lf 16712081577)) (node (lf 3309875) (lf 990910675210174484) (lf 3309875) (lf 3309875))) (node (node (lf 352291) (lf 927833887449874456) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 9298276025712291807322) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 909801896486043656) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 7453331375972059414570) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 990885383758381098) (lf 1138823)) (node (lf 1035927981128999046) (lf 116553870114840) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 663631) (lf 118760074706952) (lf 663631) (lf 663631)) (node (lf 112434676557187076642734132) (lf 9002893888271801679880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13624500363) (lf 1116999920441557020) (lf 909824986230226994) (lf 13624500363)) (node (lf 1089973376620322962) (lf 9297978754052024352796) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9003002018649834406036) (lf 860285396771553322) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658288700) (lf 909804095509299212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190509573) (lf 85771570872344) (lf 134154915053624) (lf 46731190509573)) (node (lf 9224227824150620029098) (lf 963865983540690990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 1098983325056270396) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 972875385979420692) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 954865385248292922) (lf 9003002010946742485066) (lf 103914654638229)) (node (lf 47834057990151) (lf 1135043453861691444) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 7453151213295266594824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 909818389160460326) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 115454224302128) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 927847081589604376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953392339) (lf 118760074739724) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 990866692060708872) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 107214597963828) (lf 972886383109128242) (lf 1187981)) (node (lf 65424767508531) (lf 8043735265026314502172) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191327264458147414166) (lf 105015977410608) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056879) (lf 7674737324360576057356) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 819740903752515612) (lf 9002902924058358759484) (lf 3691175955)) (node (lf 106115557187741) (lf 7896071250339426730030) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 118760544919622) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 7674692292762348781588) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850932691550222) (lf 981901276663726164) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 50033081278475) (lf 7822347334334842257472) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 765686707202113544) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 972891879862042662) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 116561319952468) (lf 945863679390810160) (lf 13355835527)) (node (lf 61026184060967) (lf 1135026961187029016) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327672045651) (lf 1004406080929234964) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756623416) (lf 9002677717688710758412) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7600842263877932630150) (lf 963877534855512118) (lf 990895278289027128) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 864783491727261736) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696388745191374922) (lf 122607492333618) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023615) (lf 9003001976861882023948) (lf 2023615) (lf 2023615))) (node (node (lf 1946378259) (lf 1080956279210246184) (lf 7748542345840383574084) (lf 1946378259)) (node (lf 1564859) (lf 1080963973643681844) (lf 1564859) (lf 1564859)) (node (lf 1958119) (lf 122610043732050) (lf 1958119) (lf 1958119)) (node (lf 3244331) (lf 8117459186528457113620) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 837755296490422296) (lf 1318945) (lf 1318945)) (node (lf 14832722061) (lf 8855392031758801862734) (lf 14832722061) (lf 14832722061)) (node (lf 17248952529) (lf 990866690986606600) (lf 17248952529) (lf 17248952529)) (node (lf 3391835) (lf 1098971775351783466) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368641532036) (lf 105557613084696) (lf 118761215098928) (lf 92368641532036)) (node (lf 1369155863667154984) (lf 7895990175650529263644) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510330785941) (lf 860285396503117862) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 846753699786522636) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 981891934036115520) (lf 1098987168514752568) (lf 12013707411)) (node (lf 94300641436780481776877608) (lf 8043645199630836695080) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6241869853) (lf 122609103093816) (lf 6241869853) (lf 6241869853)) (node (lf 17249050865) (lf 81367618945044) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 105562780467252) (lf 972888583474593862) (lf 1286173)) (node (lf 581699) (lf 1080977167783411764) (lf 581699) (lf 581699)) (node (lf 16644882600) (lf 6272523563778688778248) (lf 16644882600) (lf 16644882600)) (node (lf 3359031) (lf 9003001981259928535060) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 1116985074618007576) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758518798) (lf 860278797419986952) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846315731) (lf 990866690986672136) (lf 16846315731) (lf 16846315731)) (node (lf 3342691) (lf 7748515309948968140842) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 882803388063301680) (lf 1597587)) (node (lf 26940786663433) (lf 136347495333912) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174948559) (lf 1099000913752653832) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 972888579313844232) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 147335430619140) (lf 878307491728326696) (lf 990889780730855474) (lf 147335430619140)) (node (lf 33538661834773) (lf 8855274910680699322396) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 882810541734133802) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 76973062160396) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 83418980840616371454885892) (lf 100065222246424) (lf 7305793462074738245692) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 1135002771930906670) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 909834889686761540) (lf 1827035) (lf 1827035)) (node (lf 3260685) (lf 882786895388934164) (lf 3260685) (lf 3260685))) (node (node (lf 121508719730837) (lf 927847086018904128) (lf 118761215328336) (lf 121508719730837)) (node (lf 1035941177349128326) (lf 7896071254737473241142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441399517284) (lf 8117233999950018412552) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227973) (lf 990883183661088806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 13087408152) (lf 134148203675696) (lf 13221666949)) (node (lf 12550758539) (lf 1080969471201902616) (lf 12550758539) (lf 12550758539)) (node (lf 120410819158163) (lf 1099000914021089292) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286285) (lf 116561319460916) (lf 8117477217419641045042) (lf 1286285)) (node (lf 93696104730989123407757334) (lf 8855401011470265925660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043093) (lf 111063492804656) (lf 136903762043093) (lf 136903762043093)) (node (lf 14093889000144529899582) (lf 8117477196528920117260) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159239) (lf 954848892573876252) (lf 8117504244514963456060) (lf 12282159239)) (node (lf 139100906021021) (lf 8855364992568851546158) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1099000917913403462) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 846758101054357524) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 1080981567977685078) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 7896161332227578953792) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 7748398197666958622728) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 118758396756006) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 136352529252472) (lf 1098986069003108400) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 756690502795198492) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 1004413777510744084) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130777) (lf 7674593209172499939340) (lf 16712130777) (lf 16712130777))) (node (node (lf 7674566190327676371080) (lf 1135014320695902262) (lf 909834881834975288) (lf 7674566190327676371080)) (node (lf 66524279136297) (lf 1080956277062271016) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1004410480989077554) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 8117315071340380995604) (lf 2105473) (lf 2105473))) (node (node (lf 6107127827) (lf 819750799357165614) (lf 972891881875308612) (lf 6107127827)) (node (lf 35738222010417) (lf 954865381221548084) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 120960776134748) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 909808495837659156) (lf 3506479) (lf 3506479))) (node (node (lf 4362346521) (lf 1080949679992307736) (lf 4362346521) (lf 4362346521)) (node (lf 14832672909) (lf 8855401042256591503444) (lf 14832672909) (lf 14832672909)) (node (lf 7852679219) (lf 6936777487219280986120) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 909820588183715882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 117660831105048) (lf 118761349333040) (lf 2885787659)) (node (lf 32439150206995) (lf 837755296490618908) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510599237829) (lf 860290894061338662) (lf 121510599237829) (lf 121510599237829)) (node (lf 16846250203) (lf 936825693676109836) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 1080977173353726030) (lf 990902974870536248) (lf 12013756563)) (node (lf 67623924949035) (lf 8855392010868080934952) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 120952453587000) (lf 8389369941) (lf 8389369941)) (node (lf 17248952513) (lf 909808493555744788) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 119856431841332) (lf 9002947965552190685254) (lf 33537050976269)) (node (lf 1630403) (lf 1080980466318344244) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 7231754255613330292744) (lf 8255283307) (lf 8255283307)) (node (lf 3178809) (lf 801731996492890150) (lf 3178809) (lf 3178809))) (node (node (lf 88858040197222780681601030) (lf 864786790262095896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967751) (lf 1004400582565707784) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 7305757404690416893960) (lf 2007157) (lf 2007157)) (node (lf 3309933) (lf 972886382572257322) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 909820590465564714) (lf 155655)) (node (lf 127005338443943) (lf 1080959575597105176) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 1004406080123928584) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 8117414143935113560072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9597722763) (lf 878297595318222876) (lf 14496399408) (lf 9597722763)) (node (lf 133603213631667) (lf 1116978477548339228) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771093) (lf 118760074952742) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727732084845) (lf 801717703244398604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46730922074131) (lf 1135023667417153620) (lf 114356457701432) (lf 46730922074131)) (node (lf 94905178124557991190806554) (lf 9298239969427482083368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853205) (lf 882810542942093372) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 81371108605972) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 864791193677463606) (lf 990900776921169990) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 1117010363385823284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 630578721870413832) (lf 16040943787) (lf 16040943787)) (node (lf 3522875) (lf 118758396264486) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 97863783039024) (lf 4630585349)) (node (lf 11342766217) (lf 1080963973643681816) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 105012756086796) (lf 1728595) (lf 1728595)) (node (lf 138555110105300) (lf 972892977360420872) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 9731940491) (lf 107214061076526) (lf 972880885550907442) (lf 9731940491)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 105014769844266) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975708) (lf 846753703007846412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 116558702747794) (lf 119856431841304) (lf 8117450201319434911804) (lf 116558702747794)) (node (lf 68723570860085) (lf 7896026214343152943150) (lf 68723570860085) (lf 68723570860085)) (node (lf 193522637176864) (lf 1004423676336767044) (lf 193522637176864) (lf 193522637176864)) (node (lf 3195157) (lf 118757188370452) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 1116998270368809024) (lf 990910679370924114) (lf 8117414155484147122316)) (node (lf 5436383241) (lf 9150666024534118629430) (lf 5436383241) (lf 5436383241)) (node (lf 7584210991) (lf 6936723444023752441864) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 7674692302657953431590) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617368583) (lf 9664102435) (lf 118759872757808) (lf 2617368583)) (node (lf 1548459) (lf 1135020364117164056) (lf 1548459) (lf 1548459)) (node (lf 8929206034056162730178) (lf 105013292957716) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 136347495456820) (lf 9003001997752602951730) (lf 11745239183)) (node (lf 1107989974220161174) (lf 9298275991627431346204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16644776148) (lf 14967046192) (lf 16644776148) (lf 16644776148)) (node (lf 2105535) (lf 936825695555420172) (lf 2105535) (lf 2105535))) (node (node (lf 31338296188937) (lf 1134992877669023772) (lf 990895279363031100) (lf 31338296188937)) (node (lf 1135012671898730652) (lf 8043744282121173909550) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 1099000918181838922) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 7748515297854340235284) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 1117024658647875696) (lf 1826971) (lf 1826971)) (node (lf 15772246155) (lf 9150548936441364922432) (lf 15772246155) (lf 15772246155)) (node (lf 62129722499121) (lf 846751500763267080) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391829) (lf 846770192460939306) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740061028098481635332) (lf 107214061027352) (lf 1098987168514752560) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 105013293449236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284696) (lf 765688906225369100) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 1116999922454822970) (lf 107759387836472) (lf 1204243)) (node (lf 31339638497305) (lf 9150404808059149271080) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191345281055680184474) (lf 105015306715186) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 7231889370199221420052) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 963865987433283630) (lf 9002956971651933814852) (lf 14698127515)) (node (lf 96718788228421268019740704) (lf 954868679756480564) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712081639) (lf 122610311331932) (lf 16712081639) (lf 16712081639)) (node (lf 3162419) (lf 972892978165727252) (lf 3162419) (lf 3162419))) (node (node (lf 12953329809) (lf 819747494782369816) (lf 12953329809) (lf 12953329809)) (node (lf 120959836651660) (lf 9298239993616737894484) (lf 120959836651660) (lf 120959836651660)) (node (lf 7718199347) (lf 846751500763332616) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 93465736577066) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 9002956957358282653738) (lf 1138821)) (node (lf 127005338427527) (lf 102258474123288) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092566125265038) (lf 1004413776705437704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187077582258228) (lf 972885280778911752) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 134148204101680) (lf 11476787339)) (node (lf 133053390700723) (lf 7822239228152575868956) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704470204565) (lf 1098983323579875366) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329235005) (lf 846753699786588172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 29139004497941) (lf 1117024662070427760) (lf 1098993765584617528) (lf 29139004497941)) (node (lf 138001394393259) (lf 864786790262145070) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 118760075132988) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 7305712375291212873748) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186389) (lf 1116992772810670134) (lf 9002956974950468698186) (lf 103914386186389)) (node (lf 5839118407) (lf 1135026961187029044) (lf 5839118407) (lf 5839118407)) (node (lf 1126030764498567338) (lf 6567707497755597504520) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440961) (lf 9002812839971183280166) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 108856349229104) (lf 9463472261)) (node (lf 1400875) (lf 954865381221548056) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 860290892316508172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 990910674404868104) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 1080971124630487086) (lf 8117450195821876772914) (lf 9731940485)) (node (lf 11363716799950966136852) (lf 9298023790048298139676) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116164807) (lf 122607492284464) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054572732) (lf 972885281047347212) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237015) (lf 756690508969213980) (lf 972886383780216892) (lf 1237015)) (node (lf 68723839311901) (lf 9297996778346138517550) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 1099000917779185732) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 7231970434992514236436) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 1080977169931173966) (lf 120960775454812) (lf 270351)) (node (lf 180325276221448) (lf 9298140900131284402234) (lf 180325276221448) (lf 180325276221448)) (node (lf 16175194319) (lf 972868788104249352) (lf 16175194319) (lf 16175194319)) (node (lf 3260747) (lf 972886382303821862) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 107214867136570) (lf 891820483057057840) (lf 11208302727)) (node (lf 12617859212) (lf 1135023662652096536) (lf 12617859212) (lf 12617859212)) (node (lf 8929206034056095482002) (lf 105013293023252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 972858892767887372) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222791) (lf 878304194132918326) (lf 909830483788398648) (lf 11745222791)) (node (lf 31339772813353) (lf 9150368779262130241576) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398212635) (lf 134153237332016) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056383) (lf 990910674673303564) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598984) (lf 837761899331797032) (lf 972886384317087812) (lf 10330428900450345598984)) (node (lf 516151) (lf 927841584031383604) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 122609506025552) (lf 7449927719) (lf 7449927719)) (node (lf 3424553) (lf 9002893894868871446548) (lf 3424553) (lf 3424553))) (node (node (lf 1564815) (lf 783712100156669976) (lf 1564815) (lf 1564815)) (node (lf 14027415693) (lf 9150666030031676768320) (lf 14027415693) (lf 14027415693)) (node (lf 13577380161132323012656) (lf 936823494652854280) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3424599) (lf 945849385739485226) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174032212100) (lf 107214597963800) (lf 111057922768944) (lf 79174032212100)) (node (lf 1369129474381430824) (lf 7084333436405832597532) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 119311307530389) (lf 1099000914557960212) (lf 119311307530389) (lf 119311307530389)) (node (lf 8255135803) (lf 972870987395973132) (lf 8255135803) (lf 8255135803))) (node (node (lf 82814444134824463330082835) (lf 954868679756505152) (lf 118760543928376) (lf 82814444134824463330082835)) (node (lf 66524816023593) (lf 7600923341861002149928) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 107764957872184) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 765693307761541140) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 1135002773273673774) (lf 9003002007648207601732) (lf 14698111115)) (node (lf 140750441922720) (lf 1116998268757737524) (lf 140750441922720) (lf 140750441922720)) (node (lf 16644964582) (lf 134155384815724) (lf 16644964582) (lf 16644964582)) (node (lf 3326259) (lf 118757188796436) (lf 3326259) (lf 3326259))) (node (node (lf 417827) (lf 954855485616750616) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 860264503768612872) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 936823494652919816) (lf 16443662515) (lf 16443662515)) (node (lf 3228003) (lf 7674692304856976687146) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 9003001993354556440618) (lf 1204359)) (node (lf 1035927981531652230) (lf 117653515960344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583965263) (lf 122610043125768) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028083) (lf 972886380290555912) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 936846584397103154) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 7084387479601361141788) (lf 33538930286643) (lf 33538930286643)) (node (lf 9002984002601856041108) (lf 105014769418282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672121417788) (lf 936825693676175372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801187861) (lf 92368640737304) (lf 120953527566392) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 981880382318608430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1099000917242314812) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178765) (lf 801722104780570644) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 1080966174814896186) (lf 972892982192259152) (lf 121506840682645)) (node (lf 118211393151111) (lf 7084387493895012302902) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 7674512142180183867400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 936839987327336486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3539327) (lf 14495973424) (lf 1155205)) (node (lf 12550791339) (lf 954868679756480536) (lf 12550791339) (lf 12550791339)) (node (lf 133605092925651) (lf 1004423672578670604) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130803) (lf 9003001974662858768392) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246853) (lf 107214866432052) (lf 8117459203021131530290) (lf 10537246853)) (node (lf 31339772698647) (lf 8855392004271011168284) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 122608163455024) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007735) (lf 972886380558991372) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 837755302262030364) (lf 7674755365147364638780) (lf 5838921751)) (node (lf 139101174472891) (lf 8855301942174068244526) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 122610043633734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7748479269057321205780) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 1080980468466057300) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 8855365002464456196160) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 6936741458422261956616) (lf 16040911055) (lf 16040911055)) (node (lf 3440975) (lf 8117513239619590307878) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 117660831580246) (lf 118760409694256) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 1117024657037197336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 882810540257738772) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756607032) (lf 747674507178983436) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 114908697059469) (lf 981891933365026870) (lf 103361341259832) (lf 114908697059469)) (node (lf 35737953558553) (lf 927833887449972776) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765696388745191374874) (lf 860290894866645042) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1958111) (lf 747678905225494548) (lf 1958111) (lf 1958111))) (node (node (lf 1946378251) (lf 1116985076229275688) (lf 972888583340376132) (lf 1946378251)) (node (lf 1564855) (lf 1116992771199516724) (lf 1564855) (lf 1564855)) (node (lf 2023655) (lf 1004423677276291154) (lf 2023655) (lf 2023655)) (node (lf 3309867) (lf 891794097328144404) (lf 3309867) (lf 3309867))) (node (node (lf 2214830105) (lf 864776894657298456) (lf 2214830105) (lf 2214830105)) (node (lf 14832771269) (lf 9298140911126400680014) (lf 14832771269) (lf 14832771269)) (node (lf 140753663541456) (lf 74774038839304) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490139) (lf 801734195918815274) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 107215269134360) (lf 990906273405468720) (lf 1138699)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1004400584578973734) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980598971) (lf 882782497342357516) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 1080971125838446656) (lf 936859778536783928) (lf 14161191059)) (node (lf 94300641405253634983526424) (lf 8855301938875533361192) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718605909) (lf 122609640030264) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 846758097833033748) (lf 17249050817) (lf 17249050817))) (node (node (lf 15944730714125) (lf 113259361976372) (lf 7748569368537659473990) (lf 15944730714125)) (node (lf 614467) (lf 1117005965339246644) (lf 614467) (lf 614467)) (node (lf 16644964520) (lf 630578717843881992) (lf 16644964520) (lf 16644964520)) (node (lf 3424567) (lf 1098959680724369428) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 1134999473395925016) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 1004393985495842824) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 74774038904840) (lf 16846315699) (lf 16846315699)) (node (lf 3178861) (lf 972885283060613162) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 873778601320824964) (lf 3539321) (lf 936846584397054000) (lf 873778601320824964)) (node (lf 31338833174537) (lf 138546787024920) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 860268902083624972) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 8117477194329896861704) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 147336437276682) (lf 927848736896958504) (lf 1098976173398360114) (lf 147336437276682)) (node (lf 64325524299827) (lf 9150422815860589019164) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 1004411579963850794) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719069) (lf 1098955282677432332) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117108525670547) (lf 102264245534744) (lf 7453367414664683094076) (lf 117108525670547)) (node (lf 35738222026805) (lf 6863008546213539004462) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 1004417079266902084) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 891794094777892884) (lf 3293453) (lf 3293453))) (node (node (lf 6936696433977169445004) (lf 954868683783176256) (lf 1098997070293794896) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 8043645207327418089526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868452) (lf 666607518889443336) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260741) (lf 91266713321510) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1613957) (lf 85771571191836) (lf 882808885621522480) (lf 1613957)) (node (lf 15772115115) (lf 1116998268757737496) (lf 15772115115) (lf 15772115115)) (node (lf 133604958691475) (lf 860278798225293332) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880279) (lf 666609713886167052) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 117660831105076) (lf 9002920932959310135346) (lf 1171471)) (node (lf 100617327796375) (lf 8855419025868775440412) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221012) (lf 122609505796144) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105595) (lf 9002920912068589207564) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 963856091828633628) (lf 936852083834486844) (lf 14429642887)) (node (lf 12953559197) (lf 9298086850338686091310) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1004417079669555274) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 9002857866071852417044) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 1135024763506229334) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 8043735284817523802176) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 972870987127537672) (lf 1974385) (lf 1974385)) (node (lf 3227987) (lf 990883184735125542) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 138548129792067) (lf 936857579513495600) (lf 1122313)) (node (lf 855780147877691534) (lf 6862945485923151052828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 1004418175557320724) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018101) (lf 7748380185467472363532) (lf 17249018101) (lf 17249018101))) (node (node (lf 936828446616682632) (lf 878307492936286266) (lf 936856480001851448) (lf 936828446616682632)) (node (lf 66524279136281) (lf 1116985074618105896) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139035) (lf 1004411580500721714) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067577) (lf 747678909252026388) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 837765197866680366) (lf 8117504248913009967172) (lf 6107389979)) (node (lf 35737953509409) (lf 1080966172666970164) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911015) (lf 122610312216668) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 9002920916466635718676) (lf 3211569) (lf 3211569))) (node (node (lf 270361) (lf 1116978477548142616) (lf 270361) (lf 270361)) (node (lf 120960239354052) (lf 9298122900026426048596) (lf 120960239354052) (lf 120960239354052)) (node (lf 7986896979) (lf 972875385174114312) (lf 7986896979) (lf 7986896979)) (node (lf 3375457) (lf 936842186350592042) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 119859854393368) (lf 990907372917112880) (lf 5033271307)) (node (lf 92484965266054652776169490) (lf 864776894657495068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134705007239381) (lf 1004406082137194534) (lf 134705007239381) (lf 134705007239381)) (node (lf 16846250171) (lf 945832893065068556) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 1117005970372755534) (lf 111057922768952) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 9150539916047970631720) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820701) (lf 12818677816) (lf 6241820701) (lf 6241820701)) (node (lf 1157563659344281792) (lf 936830091722620948) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 51129237020685) (lf 131951059927092) (lf 972892981521170502) (lf 51129237020685)) (node (lf 1663171) (lf 1117009263874179124) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 7674476113383164837896) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 91263223595046) (lf 3277113) (lf 3277113))) (node (node (lf 88859811084653856798556166) (lf 927837185984806936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 105012487716872) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329415253) (lf 7453331357280361742344) (lf 68727329415253) (lf 68727329415253)) (node (lf 3342701) (lf 8117459198623085019178) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p34999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4a227c381089d11261c08448873f0df41cf44bb8a3e12ea25cc51f097112de28f84b685870d5c16142c786ae0b1a19ac35506690e761be839c87330df41cc439b86fa0e6a226c381089912ce28f84b2896b147c25a436b86a60daa1b4c35306d113b628e84ec89d3147427444e78a3a139a275c51d09d54b0e1c092c2868707941a1521186ae484298cc80b0c214c5e0a593158fc61cc640d8730a62703dc095473d8e7a06d2395c7dd0e56046a988c53b0c411d3e40d874ea61f1de43e8c7e90fa11dde40d8776a61b4c14308530b846e0c4a984c165033d4c1e00681f2a60b1e84408530383ca0db2980d28910214bfe06780cb003d4bf629e801904254bee3788526a5f33c14824817d1d05471e0b691c6a5ef1bc427f811125ba497c97a4f679ece117422c8f489ecf3d9c232916288970e0422552f583b20c84979c159030d459622e9164a5e31ba497584290fa61f5441788270fbe1f3429381ad09414bbe37484ff25ba4bb60ed87eb030e1ce63cb8738a59b078496652eb82be19bc974c42909ad4b9e33b8314a5cb156c2ba52e38b5a16ac2a252e18dd2149c32692df8fc6206640d8818a5bb076c27f8526a5b702c40d352d7a5ae4b6c0c081831ae14b6e6ce817d1b094b662ad8570a5af364c6bd817f1c0d46b67ba916f08b646b296ac6c10d921a9a225c5f908954b4e0b180a9033d4b4637a86a8a59f4174784845b2105112e080844aa59b1bc4293924506c94b2e1bf858d0a890c5e1aa83168feb160403e853704661fd43acc7890eb14b2607b844ca58f004c00c806ca58b147c261404f809e0852961c51d0a3e111a2b1c5630abe1b6a960c23706290a060f78280a57f116c70752bd870203dc22552bb8cee0c5a95cc38108951c4e3ee8712a56f0df42ac839ca56b156c108431986aa0c62959c3550cee0c62958c16503494abe36f86050d294ab60f180b101c109961ac8264a5570d4c0f28368a5534a7c95152a784c24a962dc85b50a894a8e0f6807d04694a8674c81451c9d4a7e8f78716a53b2e8c94e929f169a0bc45ab529f85ae0b7c5b7529d9746287450682d914214a6e01d8122a5331b8434a529786aa17ac2f7831aa3cf0ddc2c191e725214a56015928ea5270d542f585ef06294a460f6808504694a3e2a48386a51b15242c0837303da01f401582350ea20e1a3d0c7dd0f414a2e01f81f2a5131f74395528785e61842396c7890e594a16942846308ae38b2942ce2908ba38da941c5390a761a0a8ebc56523ad4a0608b8186a4ff1bdc356527d8fca49ee40288030b9d49e606380e086870d0c93bc6f706d949d63728362a4e7079c1b652719cee093481f526f80fa48a28f6c54723d949b60728724a4d7496c37986da8ecf021411940e590421d9a06fc0e50376037a934c03b03e5499e134826d12c1037606480dca4cb040422742bb869e0aea3cdc70f0f35498e01380231d5549061a592408513007c8ec8289058d498628f91db003e05840e9475b905e1d6a92fc7e124bb209c39a525b8ce619c42a252598b0a16f21b7c3530df60dba92bc35306dd49560f380e4a4a7056c26c52518b4e09a42e7524f8cf210ec274524d868a1aba925c0c701bd49260f09241248f14a4922c7930fcf1fa43f3524386821aa2920c1e106cd48fe01a86b1003d48f6337815f060548ee1aa867f0b561b6a91cc1f3007e00ec24d52378bf204041485235818e06a60f380da834f069c0db81a8a44b14dc912859ca4670a8423280e902391c3e411870ea46316c42eb522f8afe43ea916c6f50d4d48ae345859ca453008c04e52278b3214dc912c7f710421fb2911c68b08c6184a910c57f0b31487e1238fe2a43b16042cc521b8d1a166a90cc03300dd485e2ce92158f3a1fe640a87f8a41f1a343094751a41e1d42909c7f70b311c1e383880f0c2548463238141058d483e4108798a41b152c0168465070d482e22e80eb023948260ed81b50a4e1cec41787de8e53200439447ab8f56208438b52078cb2197c36d520582fe028a901c7330fd22072900c48700e947fe20e91fd8b5e175a8fdc1bb0372099436882c8825b16c413241278cea13a203ac12d0022049a039c075001a01ca8fcc56f0b3f197433286da8b37167c296859aa3ef1ac409151f58afe16728f9c5450b7a17ac36d46b181e603c40e9426386b2098a357c6af0d7e1ac2206c52108191ec63d88750a3e320843d551ef90421d42002c0050006160411951ed8d1a16728f5c5810afe3fc23e0c7070f8147a63d688150f7d479e1dc91e58e161d5a8f1c59d23c31eac3d8c8210fed1d1e411874684bf0d6412f470b8e161ec28efc74710461d4a8eec48507151d16410874487170dec1c54755902a1d528edc13b027e007a8ecc13d0272007a1b6c35306d9475e02d8214866b0cd40f2836c86cb0d2c1b251d581ea0a428e9c06900d6007a5d1d1d317460bac1698a209747474c5d182d1147d474e17282cd05c628a28e8c0f5239f17bc14851cd837207040d250a5a14a473484b829f2211473615282972185429685290d1053645028e5c1bb038606928e4c53b050e085a8e3c6c70d7e08f418c51c58d8e1afc0b28316a3872144422c84510b54706135895ea37f0b8c1728882908b09ac42251bd80a6015c0e951bb84d625b28dcc6c50d7e05c427451b7806a04aa8dac1e106c5) (ReplayFast.packedGroup 6 0x37a5abc38f118f18d409b84a2918b2a1c5ca850103b623141a3841b063a2dbc4c086e3251e14a49a087eb04d61e5458d8815046e031c12f82032539231628086e303b64a3c1998b61069a056433688c51302079c05a85d124f249549ad80bf03922c6c29485a7143a1f7c3f6870d044e18a409882c916ad23163368159069a140437181db063a104c29487df0fc21e0492e880f060a0c0c0c381890d2e4a648da807d0b02177401480e91302231c462841f013a2ddc38b85a501ca1d043f686338c660a029b5c67b02d20a2c18d5369818e4d8611b82629057497439e47398e7220aa9adc41301c2032420b8b76a663057c3378304a51f4d8499886f5251d4cc6998936b26d24d844c08adf16de4dcc211935aa6e74dcc9b7c42313014cc69b5936916de07845ca8adf063a2a1c1a3850126624d029b5d36f1302104c0f180b301c203249b5537384ce2c6c4c09371818e4ab29b7d369068e260418e8b6f03c22b7c998934f0f1e1d3c20980b501be017c112936d85da28729b5c41516ed4c869908528a6d34d8437e928ea6b72dbc9ad8adea6cf156c10953658ab210229b0d28f26c24d941a286fea6cb0cfc9b0d28f0dba2e4456f831d150e076c9b08b6f04da4d4c3c987e7083614aa9b1c5a507e54d8654381db251e1b0c36e8b9115be1bdc5ca8501083614a43f2880324a22c6c1238263018e26029afc15b09f619ac26c535d877a13aa9a6d34d07e54d6e50e82ed20654d661e08096a6af0ef49aac1710d0213aa35ac6d10971174605a80e08b97174435a85caa6a7076499fc6ef06c94a3e9478345267d4cd6209841f26694d460638262a69f1bc41b2534d87620f9a9a5d25f03114d16063932ca6831bc49238364a67f260454381db251e2b7c99f84ef26824a2c9a253418826108c20f8b9116ee1bb49a085a5268f4ce42e7533f95be2a1c0ed928f063a4d1c9a592cd267d4d2e56f93411722175c9a4c5ad0ae94d1e2098423083e14945c88b770fca1bb49a085a524f54cee378933aa68b02d41f453438b4a0e3c1fa48098f2a2022019c03303e54d06136933f86822dba99cd3330a554a3e99c84ef251e2e542798b8d02ce2b7c18e8a1d00ca260450e81df15be078c05981a1020a4cfc92b8b6ea67f0bb440a8151267b1ccc3c95339943a2e5456f831d0dc6077c29387eb0f2a4ce45b7933b85da1e5a99cc33f251d4cde0ad866b25d14cd65bb85a50b9d4cce3f38806a51f4a3c56f8a1d00ca2a1c0eb8b95063a2dbc1a382ed102a1e3c3a78225266309b41338b9113022c6c997c0c7046e4cb62d88262a65716ec13153298ab215d2993c03300e14c963e0879ea6331ef498c53238a4e4c8634b931f901e1f8298ec0b303411cfe3d0873ea63740ec7e2902d251a39ca985c7ed0fbd4bc60b38b8c809b120403a404b809601340e952c18e121cfa0dac1b50fe14a9e2d7840e80db0054036528fa4ae079c4c052758dc649262808526a467116477c522b8b6209823c3c7870fd5488e08085f9052548166eb85491b9147ee00680170255479e04c80dea36b1a542a386968feb07b43fa428986ae0a2241bc62d25e120d61ac92a690673d9c8b648318dd2149a417c029240920b62a39222904f151c915482586964922411c3552615208604291e690370d649604815869649d2402c373251d1d9e2c187668fd31bf42eb47dd837a47ea3ebc02d246509fe0f7827e86cf0d2c1b3425786a2095a118c1ed046108d60f68234846707b411942bd869e0af2100c1eb040107fe0f581fe83fb07ac0fe43b986ee0ee215cc34f05710c061a68300850707bc1414797869646d21b1c34b06c50e1e1b9838688630de4218442d86f210b2217c379085d1cee3cb873a8f2b1e5c3ca47878f2e1e1a3bdc7970ef506d63f481b48e6f1fa439b47bb8fd21eea3c4c7e90fad1cce3f4873280171e2400547658f121d92390c7890e411c563c487148edf1e243b747098fba1c223edc7dd0fb51c7e3ee871e8f871f743e14803900a200a3dcc8050f711ea640287a88f93206c3e4477390361dca3e7c81b0f9d1e9e40d87a681df209c077480f904e20923eac8270fa91f1e41387c68f07209c3c147ed905e1fb2386c82f0e191f4e41787d28f9720bc3e547b5905e1ed23c0c82f0f011dd6417877490032004407477f90021dfa3d6c8150f591d8640a87608e37205438d475f90461d7a3a0c8210e811c0641087008f7b20843de46bd906e1af23f9c8310d791fc641a86bc8fdf20cc35e47ed905a1af229bc7f10a6d1d0e3f785368e831fb429b473f8fe614da0dac74103691cee3a181b48e471cfc0da470d8e7606d2077c72301dd002e386800a8e131c2400547058e0a002a381c70300151c06380800a8e6b076c29487e1104e1cd40ac8187104a19b434a87df105e1e041508302860f0d3418342ff869a0bfa181c34d06050c161a6830487770ddc1dd43b786ee0eda219c37908654bee0f092faa5cf0d5497341278a3a049a95dc35525754b261c092c8a4831bc492052918b064a4293cc1e724f149962fc9264a41b0dcc906523d869a48f2927c51d249d04b61ac812c84c30d6413044118a421042272c51d09c90f261bf83c88817148420544098a421022207c521081d0b161ab82c485930d5c16442cb86ae0b2a223c381088d0c6e1aa831a862b0d5418a431386aa)) (q (ReplayFast.packedGroup 6 0x19ac37181db271a0cc49e240918122021c1f154098166078c0d2540782e21a0427454058de6187433353c78dc64f1aa01c0c3018a007aa00c15927ff19b418153fd86764aca9fdc33f06d94fe60f3836e8f071e0c3f9477b857a1dec3f5523f811648fa5ecc41b17b14fde20d841515654fd620d8beaa697076c0ad84f52696149a07fc2df01fd0af616f81310c5e0af29f9c1810306393a9f8c14109754fbe27989e0829f077c0a753ed8c5a194207fc13127d903ee07f80fb03a54fb6374937d83be4df29f5c1dd065a1b941718362a7d3059418c53e78dfa47fa9bdc167078613aa05cc51501720e241f441618a2a4dec0b0801e97b310545ec53e5938e10644d853e38b76034c2075359819a4d629ddc13727754d3e0f0934e8be703d42f98292a7c310544d853df8a321ab295dc16525754f7611b8318a7af4f5c0b5828ca7b7010c10053bd8b764ef29ebd23727ae0a3a9ecc10f03ae061a3bcc7330ef11e163c28186a7af17dc27453d5806201ba9e9c13905851ee63dc87e4a56302f419c92b082c3058408f81a0a7a302f40cf53cf84f248f29e6c4fd03be4f1a35ec1370d794f2e07a828ca793050425c53c78a4e4f1698f86948d7b0d3431a827905761dec35e53c3889e1262832cdd707464192990c6e326414f0697f8264a77f0e041bf84e6a77b034c13253bb8c6a0aea9dcc01702454e6e1de939aa51f4a3c3db53b7851215129cdc6bf0d864e6627581c308194d4e92b86c10d864d4a3c2c7370f091c8e3988722a717084c16447358a021cd29c4c23904c54e1e1a687810e1a0c0c097937784ee0b1a9a0c20304c2097c3689340a6db0f342765353840609949a0c1c905914cd62b2805b073d4cae10182c491930ccc46452f181a64caa96dc09d25a71c843d141558e121d5a084c10902a949ce1238262a4c30e9c86551d38d9e1ab28dcc67f047e0c62664c0310096007a4c0d31f0a4d01ae03580b5130101ae4c0806b08262dba5cac561073d2e46247838a971b07849a04b8781ea04a25bfc53f0c451d7611e875c80d726040358b77816a2dbe06f8b61845a00ca58dc7cf0fc52b7e3ea87e086cb0d940c48a878e6e1e4a50ec6f5246123269c5823706da06dc0dd92548f971b2c9b0478b8f961f7c295406b9302108c035475d850a007a182c16102c6474a056c0ad24c105e60ac8304815f05840b1801e80d701ac0ef8a1c80d726045c886ed015e23240bc875d150e078c059878b16de09b41358adf16360d6406380db00be01a40358a1d26ee14ac3f18731029e05440998105170e4b4c930478b8eba2a1c05792aa8ebb260437680af11921d745b7826d04d62b7c58d93770a561fac3ca879706420cbc5b0938717291d763ae8980860b0ca4182475d815e1d6e0f3836884af11a426341799302107c5bb8b9102f2030458d8257150e1bb45bf8b6f130202cc057939b172a146496d878b24d1095e5c881791302107c5bb80c11636095c3768cc884af260437680af0b9a2e549c687e510064cd20bccb9102f21d743768b7f16de0d9c4c080b303c602bc46482572396069406d816102c6474c9b68ade84af2604059841f16ee02bc27785190a522e5412787df273208bc3ad825716352dfe4c080b303c6107c5bb85a50dda0d0c5ca92f127691d7637693748b9b079c93b417997224edc5438981015e02d40bc8b6f0b9a2e54357875d1cea3a0c19084ff09ea4e240c08b6116fe2e3471f847b23711d760578981016a093c1178b6f083e2ddc5c886ed0eba095c58d8cc98aee1e2e0638b6f119207c49a9475d8eba1d6c3f3878b0a52060c9a745cd8a020cbc8244179930202d49db8a87083e2ddc2d286ed015e49cc36086f7172a14049c690491d06332497c87df0fca1fac0bc873b0f6a200c097934307ea17345c3838d0d1a12e4900908ca76f260420f8b770b4a1bb427793b5a4fa14a29d9c52b262a05429d8c6c10d921ab29d7c7210ffd4eb61149268a75718fc36d53a98b520fca9d3c5f30db54e962b4925aa74707949d0c6fd06d9095e2d48256a6a74d4c9cfd37506cd4e763618264a73702bc9cc91cb26de2d841919378a6df05949b75399815e13bc9a0824f064608dc5b05397805602829cac58b04894e4e33f8318a5e302bc27784f325e206929c8c22f049d4e3e19786e506c94e3628086e30a514e2e11b86bf0d860c640e19360a71302bc27784f50d5a19d45c653878cee08dc959824f03860f6c9b086c30d594dbe11b9255a6c21b2c18c43058cda0c12057c0af24aa2602057d36f015d4e1634b878d901e1e323c4c78909ad4e0e1d793818f521f929bfc1c902594a3e3e784a2815f2e4420d80af068a4a3a9aec16726b94a3e5ca8b9113024dfc5b781e10dda4dd45b7928f063a232499f881504d64ddc58d5339a67217329bfc33f015d4df62959315029d4dee05c812103410bfe164929c815f260405782fea6f34dd49a75377818e07c49a9d29d0406097c13282390da223168ec82c885ff2e4420d8981150e23141a0833b16c22e445b786ef02b20764947831d26a609ac58d80c70a561f7c3f587810f2a0bfc3cb53538dde07649a993758f261f9c295537381820fd217fd29d0406097c132822f0da20bfc13b82c4a6b71a04276415582aa061a462c8c517222604057c42324a9029e05780a7003d495694780b5045a) (q (ReplayFast.packedGroup 6 0x131c31d84c0877301fc2bf83b8a41f0aa4907817d10224a2490554858e5a046aa41c64727e1478e03f857f23c60ee2a40c23d02da0c4aa3fc1ff04e61d843a44ca986aa0d4c0ce8ca8a8f70acc61554738de214a2a29c2531989512e40f8650a4db17b4331862286cb07641b24d0d856633fa653c0ed194d32a63528346994f179c2194ca180120a0a64dc5810b39207e3ca881e975f2ebc27a8aa0991f08c40f586cf0d8e0d5c1ac85fd0d1a1aa458e922503ee2d62639c8010ff5310e08e87290f3e0e1a040cc8f1021011e0f58081008e002a61dc35506ae0d4c5a58b4d064229ea61cc4cb08653096074802d023649b414045338a660a0260fd47b0ffa1672306c23106aa0d5c1ac947528f20a34147801b0a7e09143068c6d187632a41268d15199e094c68188cb86b20d4c151947e8c1b0d541ab828d051e14fc1ac801b048a17640738c3928f251d4a2982311a1a307c306824d18623094613825311951836a3a947918720d5c1aa828f0a7e0d64146801b048a343460f85d901ce514c64386cf0d8e1aa43068c9d1942329c64d460d854e08c42c0860d0d1a341c46582531969232e232802d054e0d5c1ac8353161631cc587460d846207ac1ab835906a62c745b88b59119607dc16c87411016183260fc2310d9e1b1c1ac8c1f188609343548c53188e0a946b64d0da8ea313c1aa8357051a0a3c29f8359003609140738c3928f2514c64382310d9e1b1c6868c31193a09343548d07289632e26b6c68d04a62c72686c2310d9e1b1c1ac8c2b049a1aa46b68cc11a1a3284a25c25305521a3458e4d6d8d9e1b1c3548ceb194f1194016835506a60aa4346920f16c62dc44088321289530e6a3c8d6d28ea319c61c8cff054e08c41aa835706b20d4c147853f28e609346538d13199a094ca3fc35d161d514ea29854b0a8e34a2a29c35506ae514c2a48b911ad951f61c392150b3151ee3d0920ca8f30d541ab8b90a8ef010c0a28066a41f11742ed920ea8a709dca29547586aa0d5c9e5427184a609c2a39c35506b2022aa38c4590c2151be22d8386a8db1604413546b80fe132c1dd4bef97de009c0118c3097df30240158beea8d31ff438f9450846308c41ab835904524ad2a33c483071551962478128a8c7198c2b7546188fe131aa2fc07d00fe3274a278d1ca8bb067409253ed82664fb4a2dd203029551664008610a843508456854578a7e1882a2ac00d002e04a2a29c35506ae34b45c88cda8117022c122545180fa0272a27c35506b251362c6809504891f463e887f0a8974a2408e54498b060ee2a23c91d05b22482a21c56500b6085aa0ec0850b060eea943c07f0141477625284c0991f1e841c34c8d801e0912643c35506ae320608085f9052931f601e91dc98f31fe42ce4c75807e0e2a639c2d905ae30fa638c5dd01d231c4140876d01ca4a244059287023531c616d82dd187f046c980861097eb108c070423184620084a0e822d17ea009c0128c81187e4774643423198e608c461f8c7118fa31d4a0e822d18f22fd41a9835d191305145084c7184620934638941d045a31e461f81cf037a2fd406d8145123531c661f8c7906aa0d5c14c82a718e131d61aa835705520a74638cc8f18ea2e462f7828e846332346448231191e0d5c1aa93cb18ea1b3c3638353172231f4354829f0d1a2dc45448c2386422d8a5c8c231191e151c644835706aa4f2c63a8353068e1a145c8824d18e2308ca1fc58100fa16743fe943d8e3e0272644cc8d06ae0d549e58c7504622e446388175191e1604a1e824d033a308c644807d104e4ebc050543d991e1b3c1aa86c718fa1aa414f868d05f62d8a5c8cc8f0d9e1b1c1a9824718e632343548c7d053e1a345b8835d18f108c61aa8359172208c403a8175287e31c41248c23014201dc03f943ca87f05d4a1480bd184550a603e80a0846332345c88451091e32042a488050f321e748f787f9046209341238c2318e201f42c09428990b123403a4b91991a2e4439087ff0e2e47bc118cc7d06ae0d549e58c7506a650fc611824918e631c417d8581252208c46429443288e32243488bab04d6166aa23c48d288b066c03a54438d9e1b1c1ea86aca87f31f41ab8355279631d4a1f8c89254631c424680750a3200ec1aa83590c4a14fc1229441803604a2951c2fb0b024a8aa1fc0990d9e0d5436381bd038a0d5c27781830d2206943568a95154209e45444b918e421ffc01d835506a6091c6468c710b0250fc1a3868517221672a1fcc8d0e421e8c1a2943f0c4e1144247880519012e462a48b91190150fe3318c86a87b32142c68244a87700f45c851b7833646daa1cc19f02fa50de53f8a7d06462a22a1ac2d916b550ce25292bca8631294a17c559073d50b62f380ed086150ae07b8128a8530d541a9859d014250963428175068d507e01e838aa83b50941ab835906a6507c5a68ad1283a2c2aa13c5dd0c215096a0f8353284231e2a11c5ed25915086a1082d505b62842a10c9e505ae2b52a0fd41b18ea49a461f829918f150761338c72a8370d541ab828d254f00440f9442188424a9aa0cc32d1029505e1a6866d0fd94f460dd81c327a1110e29d839d088612ea9d3c5f7274d50563368696a713007c97f9388a827098c132823b040e1512a08c62d0c99503e0dd840ca81b1c04392811aa75303049d4540b89e6) (ReplayFast.packedGroup 6 0x570e1959574ab831054aba55bf8c5e0b7c32a55bd8dda557c29547238e46052aaddc6f126f94cf60ee810f06564cf40a655b98d221a3488c55b7898e10d426255b5865655c2ad9c49d098956c612981af23be1d9aad7c17102d21132a4ac14105914d361fa87b50f494abe8f795428f770d0c313464f890253d20d7c553292906b686f8def074643b20d5c7e70f76148c29584ef035e4d320c6ce3122d60e8c8c1418b831606ac0c64151a55e1adc327414d82a206b40a655ad8362061aad5c6e30e695556acf805b2aa956a6276851aab4f14541f355a5898e131423484ba974f2e9cad2891b05a62472ad2c2df05d625c25d3c98f00d60b444954a5794ae01ac5aa82df1435295e52b82eb05a6289a52bcba705a2295a612c465056617746124a4594a20e3c52255a38a1a1a9aad0c1710635567e02d8212976f10545db559d83ba566e1b1881f0ca912b602c84ad073d56660ef862f02621ba429587e32b2f1cc43bb88190576052c1508650855f044c30382aeab2b1b7c3028650836b1b7c31781310369564e0ee84152add5646374958f83be14aaac6c4ef0d4d562e1ec80e2a42b485440241ffa3be07faac4c3fd00b60e72ac3d29f28a14e069c0852aaad31ba4ab4558583ba55baac1c7610f3956060ed9568aaff043cabed3170a5555ee1c784a2aaf3044c0a55577866e0a4aabac1e12add55ce0e480daaae34bec9228796aadf1bc49ba8796aadb079c92b556b85ca181488d5569a99e14aa051c62f0ca9027e0518003013d014602892b6aacf00aca545565a5be14aaab1c1e30166036aab0c0c704bd557e3f288030b912f3e5e7955f05ca0b8c52b555f80d60bc450d4bcf979e2db41758a3caabb096c2de555b836e070c06d555983c6067aaabc051073955562dd9528aaa7107c2de555187fa54a2aa7c02b293155360f180daaa9703a4a854c71854e31c2a09d2a528254ece0ef93b28513150c144520b88ae482a305c5470c1553ae2a494eaa8df00b4a375477843e51da9f7c6df27dd483e2a3920ea79b1b8c9e64735864e1cd2a8cc1db2a31543627a950c9873115c61c549180525242aa4c02b070d551e2a491f4a6df0ce49b75343882e4d0a99bc4f9266d551637e9256aa4b04f4a9253f18c8e4fc2a00c329280150ce2379432a6f7143c9bd538f83b24e3a9c6c1db27194d76287935ca52b0dcc94a476783da1d9a3cbc6f10f2d508e23d942288430324210554380fa1604119545d80765172aa0c6b1025554fe1e080cd081554f60188128a793191c9e4553b8aaa155c36d53fb83ca4feaa9bc50b2a6d0aee31782baaa7314a43dc83f4aa6f10d4a9ac16709d126b620a89acaa671b4436585fb25c554c629e856eaa5f54bc1d383a5229d54be70b83a11c1d54b60e081b90341110e00b813b088554ae2c283c8935f106c20a89aeaa5315741ce552780aa074aa92c2090591548e09481a0aa43078c06281d2aa3f4e9c149551d8a4203240e9551b83ba052a9f8d3f1028211b425c551989ea149a43ec87d0a892ae64ef81131571545ea8b951916ce043c51b5519822e0444508551793ae29fc0898aa4855b09e415645cd86821732a8ac5b30a8920963788824a9bb0ee42bf83eb29ba1662a89c6c30d961a9a2e8c41f0192079c2e855118846175aa86c15b2a19543e0ed8186aa1b076c0c4550b8bba0a0261cc0eb187154262f6844eaa0f17bc31054b9890652e2a82c6e92695524e265949328d5540e11b93fcaa03115c6aa54ff88a231d2905c2a9241553f607a812aa9f71174308520b83021a3c90554f98e1e1c9aa7bc1ed04a61d9aa7ac19d00e953ce05e8074a9e304cc17194ef82964cf699e83629a8b35142658d5897d72fac56254ed88e64b0a305c68b0c1553ae01583730b0207b43a18741244a1c6c3cc94290a064a52a74c37308be51b490a9294a9cf08649454beb89ea2faaa72c0f50245538e245838aa9c30e1c96980a0a97b067428e848d2979528623a94a0a9bf07843788367248a4beaa6ec5bf0849536e008838a872b10ac1ca8700a9b3147c26254d788a652e469254d58bde534e07a8292a9a350a49698804a6031a442c085490b39482e2ed930124152ac628e852107da132c5584c798b0231e440654cfa5be1952a66c5150251532e98b8526a99315fc3df87c10f5a1e7c1dd80031009531e0f580430e010ede2bf84cb076d1c1e383879ea90b52143d154c58a3a2aec27a8be2a9872f145f3826b1689530628e8521297f02542c683c8a97b1a9428d54bb8bde0a4aa5cc51f098152de400860aa96b06fc0e380bd034952c628e94b0a967147c28e9264a6034c0430949db93b613d42808a54a963292427a89d8a95f0b2414754ad81d6176c96054ab8e361c423c8c79106cd52a640292d329191c0e38d8702a94f19bc3c193cea4f706b42954791a4f61e423c6c1e10de219ac279832d28321e3434a54a584a607faa50c51f0a3a5282a51c0f525354b0e2f692c2a94303dc224526587024992a4fcabb156b13cc55a549d8d0205c418c549b865e0ca451654998afe51f62a4947c8bcb17943368282a92f4b7c29353ef89fa180c41892df0ca1276e9f789daa92b01240ff54938a6a10ca08ec11d0e531ca438e476d8f861db2a48c2a902fa482aa47c67509c9523603f809ca917131ca4386f90db552260b384eca90f)))) (q (q (ReplayFast.packedGroup 6 0x4b8c1c591792c6a2f4c5dc8ba72d97495cb50c1b9059157e671096a122052f4e5e98df2a8ff10544bb51799c4245e47da95f900c2154ca3f5669ac2e174c2d7969d098a1b0c2d0952f06f607c4971838b06d65a4c5dc96499be6440c5e9c3a521dd2f1e4e5850112892ee65dc82eb05e22dc45b28b0f16d21b7cb344bb980d60b8c5dc8b39178e59245e956c9834a12040cf56c793ae0b644e956c584f21e12b61c37f06f6108c1f156c1809251fa4c0c50113010ab6087866d05590ae633682b9102d5afe11e8096ad7b1bbc1b156bb81265a8a808cb6120214e0611382c8875b4e041d656a78dd60d8ab52d6a72d065a92b5cc0c908152f2e27a8bcaab371bacacd56b7818a0172b5ac02708b65262b59d4a30672534ab58c023004a393aacec6eb2b395abe02280431f5d5ab621c84b6ad570bacb1456a983c2076c0ef89d6a30345a471783a32301404e7de825320254046b4396169f7740441298fbaad4f2a145b6832f17255a965e8833115555a8e2c38244aa5f54bc710915d074645e2b50c1451ec15a7e376961aad3b15741cc5573837255cab4dc015001a08248ec805cad330a7484f5091a1b23c6c1509090a79f28ac51993cf14a95a5e50889d706622902b4ac6eb2b595a4e36586c30c361aa2b48caaf09ea2f32144d52505114edea9293b6ad1f5a3c8df806b05e221b2b47c8b911f20bac43b4aa1863e0cac1968aa081c706e407146b38da212ec359838125c55a3608787848ec71c4c3b1566d8bde59b2b45c6cb0d8614243565689816a037ab43c0b52c595a165c9832f15095996ab8879709de1e3ca8988192cc92d3e1c78b4e830b07641959641150e06125afca6b065e2c7254eca9d150a0c845af4a9d86560c7c54e5683acfe09acb40c32b065a29e2b3fc32b065a2b12abdc31b068d1ede31687b6a4f707843dc47b7871e0fd43db87b50f9e1f7c93d957a8113022404381d292a710544a9430b81fa0c2c146567d80aa0e72b3dc01105194eee13c93baacf311142745333a6665712b3bc9a9282e264ab3ac38f140559ce249849b2ce317b4310566f892203dc091566dac0a125ab35c2eb15a959a60ef87b8accf1b8cb0d56658bfa194ab31d211244612eab30c10f03ae1b7c3029638acbf0e3425d565da4460b1a3b8c7710555054630286e902a159460b89650acb713d40ad9208acb3141ca03565785be2c2ab2ac4152b315846099862d05d65842a2dc62d0266516c32a563183ae58c2b29c11115b15946283924e8d671acc25d564f8bda186c2639608a62f1b2c36186a8a5df4c5c0d8811125dd565e098862f2b2d593627f961aac9713bc24c564983be1b8c3dc56478da2549490881412a52581425d54cb8dc6532aac4c55d2b111ee620a838f0f7214aab22c5550ae51ee63dc9372ac87030420a8136ac8307641958362ac7f104caba55ef89fa57baadac2e52b6958f6087806a855b04c4156827905721dc2b1dc53b0a7e16f2ad6c10f0656075c1b1878f0f261cc439b95acac7304c431795e8ac6f0b1c162813d042558d630d9600ac671b8c08785012c35038e0e480e2ac63043ca2d562f8d9610d4a4184e50aba0ef492c46b38d6612e2b16c42301bd512e17893eb0c0a512a96fc1df2bce4b7c37480a2886f10dc25b562b836e0db239cc5030e7158a636f81db2c31589e36586c327bd4a060ac83252501532e0ef811309fa532a070c1e3019202cc20f80e08ef3043c13c814b0ef20aeab12c43b077a1392399c1df02621b9c08787330295588e376841b2afd588601a8122ac3f14540d3561da5be194ab0cc3312c31586e0eb85270fc61f84398925d2b5b56b40a556198a0218140a8c1510a4d15c62aa85708f0b500419481590f09585e2aa856eaa2b16dca8a53158982199a0a4c4ff0222149498a8148ac2b3d247a983a31b35584e17194ef83ba53bab08c1130c0e57a2ae1c2cd2b85582e25e960aaaff04c40ef82d12afd583e171806aac1b080ca4a54ef821e0caca77560b886e582625b84b3027e0e72b03c38106fa12cab02c3810bf215129a9d35304061f7298bc1df02224c5c96e56038cde057c26b46b3886e131a32bc5ed0c45194e32b86b30ca558062899512abff1204a2e55fd81aa074aafdc609022e119aac0c62f0dd256020a8c7e30fc220644078150aa4712e4a9184b2abf33ed4129900aabef044c53155f582260444535528f818204de09b928eabe7180c3028a148e731a540c3c739030d57c6304806a860319b4180498193025052ac2c2f12b094a3e1c78635251d57be1969570a7df11ac25d53cd83be4fbc30186b7279957b628084fd09e624e44cf9537134557ae38180a0abd3516c328538782b219b49c355e78dd214aa15cc7750571579600d801701a90ae63c082b904a60c02af1c141059557860878331271a14043f187e10e6249740a481b12a1d1af633686e30d79128609b84a0abbf5784aef8a84abc3043c0888b7cabbf044c55b54a7869e529a976d2ed0a5157763748b04951f566454755db883656f2399c733103a028aae8c41b2ba12ae60878ab8abb31b8c27e8526a51f4a3c1fa55d788521282aeac1e32a39574e280832f2ae157460ef95bcaa4704ec22641638036058ca9155cf82624df2ae6c1310575491e37892470f2d572e31684a2ab931bb429555c78262052aae2c6ed0a45) (ReplayFast.packedGroup 6 0x1e0e15680a30b5e40443c1878d0fde24ec4998605082a24cc17581df2c3a579a3f7c0a303be1b0c2d790110da21de43ef87ef174e0bac1b5895b12ee0c7419980c1270e25ca3f7c6e903be16bcb0c895b12ee105406081df0dd2586428085a12dc60e3437481df0d86168436887b906d6495c96f897b066606e4b3189708f1b16bc4b789471366260c08780c1082a1b0c4c182eb0dd2077c2d086d12bce5664abe87df132204bc09987b5058e26fc1fa836b071a0ccc3c2d22329051e0e0ef86c3055a4044368806b128a272c5e38331021e599c5d3836b24ae0ccc0dc93770f050ab680880a30b5e0ab2399c04904010ab6b2a96a9055a248448a891b125624b43789618855b0ab449c89a9134e58a44ba42adadbe1bc41b1878f0f2620643f387330f0a1de415689328f0b564c4d94733928a272c9f0938c855b181432940a381460ab4157c3452c4d0ab680886c301464fecb2a8e6122fa1b0c9fd96d12dae59a436585a103be0abc156831d06724f340a8963109e61ccca9b959c8e671e144d142af8c0a5b6c4d2944b0f1a57bc31689c1136e54dc4de42ad8d961b0c9fd96d72cd2077c156895d2da21814b6d82af0e660c9c33693c7279a13bc2799631034e04149f689bd2a6e57b43c2c26b12d10abe36193fb23861b2c0b28317050e0a149f48587047a1b440f8801f23b215149c0855d2d36472ca6693d0855b1b0c9fd862f069e5b44b6d86cb0b42077cacc959728961fbc4d2866b0832268c9ae899c8147404436586c30da2028c157836b24ae0c74199834103aa06dc0dc82c704ee488c156892b122a246c48f892d0c0a19b428093c6855b4bbc3c192490f0a0ab44e452ef928a24cc4a382eb02a213bc27984e9128149263c186e70f0a0bac087961b09de13a4b19898f89ea27123c2c973130650043c387788f0701ac4cc89cb178e5a323bcc6df24910abe80896691cc2028cb6d87832caa5b5c3bc9635134a250c3c7879306561dcc39b8785055e26da3c2d0111cc259a4b2a96d7134a043c3c2899725ea13bc4d296db09ea53bc4e081332c5e26f23c2c9a506765a2c4e084f52b691de680880a30f065b5cb2a96692de21de40878785131e3984b6d86cb0d864bbcb4f899f09de13d44d1962f0d4e26f42fe93ec931f40443c187852caa59947304785adae59543bc832b063a3984b6d8785133e4b74303961c8f0b1b2c36185130d591e0e80896691cc25b44b6b878312865a941564783ad561de6b3b89388e6747044c942b9ade624e4194899281474044b11831d2b360ccc1a080a2855b0bacb1940a38b421e140518929123a245448d891f125a1b9c1a7862f04f219b43c1940081471e145d380a3131a24d4399897081471e145d380a312fe250c4b58997055a2722051c1310f0a18bc5d380a3126224cc4a389372b2a09e415c40a38dce1de4b30895b12e65b3440b80a28ef3075c09889830ef2266a3c2c92b00d6263c4a289991396075c0878279178e1e12b66c7750f020af41298178ab374044b34895d1cc2588c18e96d72d9a0cecb78813105be566c49c877913255b364ae96db2dae5b4431782df2896598449c559b8c5e0b7cacd5631adda267ab11d62320222e9c361836b0dd259a4b54895d2dae5b3431781312b2e1e3cb189634ac474044b1156f7864a0c9c55756f586560c7c49b56f386460cbc49b56f183ba075c49c56c5821e5b12b77c99f136e5bb61358964add713cc554541983c214aa9bac1e126ea0784ab7941913060c8c4b95419aade506418f899aada35b444d456e98d961b0c12686a88e67077c37496190e662642b73c1130c12119a93fc3410a2649fa8bec6c322fa09341b556dd8b8a106c39a567784d624c2b23c101089956066fc83a321d145f62aa86d12b025494b0b85af073a591c2e9901122f91ede4d38961133a268406084150dd21eda93dc06b12ea256c4bb897b0dd249ea8bec02f22fa5956b2a9677134e0bac490567785c60b94495565580d625d4178891aa2fb1314b244e25a2c245f41d18e24ab03585c80885af253a5b7405e9581130e24844ce965512e956062d79581063a59dab6ec0bd2db95b9631782d92b3500be017806eac8f15542d585af2c8d25764c3895d1319511eb72944705e20b7c4c356e5934e24ac16b898eadc71b8ca9c56e1868249fab3bd6dd2cca59dab6fd6df065a0cbc49956df928e0cac4c155818b5e5b74b6f8987133a24e420a9580adbf16bc36586c32cee4b4435685fd09de194c40e87e725f559deb3b96df2ba6570449d56dfadbe26cab3bd6772dbe574c1968932adbf26444a38983082a570ab6ec9a700d625144c793e12b8559de49d832f1365262637596a7103e2622acec6e9137a18b432a959d2cee205ab6dc6eb0dce26924aec26b12b95b5eb6b895aadb30e5c02e56d792fe09ac4ba56d58d961b0c92156239256271c4a2898f2c4601aab69c6ed2afd5b464b7826b13915b3e1d19184855b18141564e6f83b239bab18c26b0dce24e44ba96310ca95b364b5893112ba1ccc4ad49bd92ce268413589bc9cc339844e35669925224841358918ac6b26944bf96411285262632a80a30c5a26228ddc415136545e6283844f092d39be195959a9cc346ec4d34bd39cc2094c7374bb9acd2585c2e985af2d3a16fc262901104321b0c2d086d12a5e0dec0f88229048e)) (q (ReplayFast.packedGroup 6 0x103206ec1e301b94e169c28362950f2a1c1b1571b8df247fab8cc1c909754d6e0b8935aae2f1434272467d8cf219f42a257158b5e1032b89d6170ade156420757118aae18fc2a2570f8dea175ab86c03d08f20e2a3e1c7c310215c2e1138070811b11d49644087810e02342065327845a4c9a140c5e70501493628c924cae131bdc1b54b1b8afe0eea251d5c91636128ab83c6ed0a51491e0f09246ae0b185ca8a570386ae18f436d456580b61592b80c5670a8946f68de82168acb15941ce56ff80ca246ab7ec6430971241e29c8574920b4e9c14748bd917a241c4898607119922f6af889050c0a22f2af8c6032be15bee2fa85f10db55be631f86db0bea12eab7ad2b70ab259f402d812c8bd317ac2f486daac4b19e4b1256f38bba03b4a85876d08615bb637c9230a78b1b8c27e86090cda4f142914cfb865e45f267cccfb19f2074a9cfc6ef03c2106c9cf46398c7218dc2a256e38c5a1952b6dc1c9081d1eaea4687ab0771572e09995caad9f1bcc35356cd85e24902b63c59b275e027ab60c63b09715aee22284eca67b0b8c99e56b580720e2a4a4c94912a95a961cc969d0ac3158436d5581aa7615ba719d16d2d9e38ca87ad58121e95a7e1d1905cad3740e481d868b207925264a8826b12915a5699a82650b765a72b46c97f082e25dab45c37f06f60f9aa84c49b2a12124ab33c327065a2ea2b32c56f2cc714ec311564f8a7615bab23cdcb2c6b15642b75375a6ea415ab18c53b2cf9543ea879059211a1194782562f88c24152b13c39f00aa1032b11d05920fe116c782561b8a261aba9a3c6e708364d1ab0cc0bd034d58360f0939eabdb1b2c35f85d6abcf159c92d55cd8ab215ca9dac6ed03b64ed252dca5b14ca09ac530559f8aaa518aacec17f03063bdaaaec37d2ab9566e5308afb06522baa5e8c6ed0dc62f42a3bc02528ed483e014920e906f13c441b53ef8b0e4fba989c19b262510de31f8436ab2f18f4b0653738b524dca221c63f088552563239494ab1b1594acf537b8cfa4dea95dc33d2575323e2a38c8e872b0dd41ca5249a4925722aaac55f2aa9557e25d84c4aabb15742a2422384461d3c3c755378aaa16f29aecaa509ea2efa967c45d1d592a4e9ae8a93259d543ea878f0908be3be2a87c46308c24172a77c26704da2d02a66d5730591532606380daa897157c108544993e627ac13589e2a87b1bb4aaf8528a7df157caae53e18afe16047ee53d1a4de4a7caa153cd8aba0ff42de53b7810a5122960d43d0ead3e6602492c09f2b08747cf8ed91f263e54b5a8f98a70f2b34578826b15f94e060139498a6f33c7479684591e494dde2af8212a1c34384232845b221d4386874845d21c1329ea648ca6a6eb42242328f02a62700d423a9312a6bb4b3c22e846520a9417e400904f8bb6184a6e5cdcb20a6413c6e44dcba0be413c1d08dcaa0bf417c6e7504f874a0e9c82752dfa0c2415c1d18dd291474b7c83a489d84d227f244cc899113a23dc13488aa913b09b413388ae9133228c44c826b11394ce6a4184c486cb0c841b252ef8dda4ed296fcdd3074e415a92cc40324b149f62fc9646a0bf0e8c82f527ba05a40bc1d18dc4a0cb419482d52498dda49f21b2c15906c948ce26393ef09891e0e3c182f12d8d470e368855d2c125a727b4cf6908b23d2a8bec15b09ea543a5dbc41b176d2ee63778366952748cc78049c18dda4ce24dfc1e113631bc49bc480990124cfa40fc481098d1fbe05a83e28f6f131c21c84c48f1b08dc0b2833906311e1e3368159030d1a5e335815b09f6135a0c3c1870d2d1e0e54982d713bd1bae07b85fa8d674e343c381788a13154cb604303857226a2047c6d90dae161c12296bb011e074a15dc2bb03620c0a157c5090d4d0ab630184fd278d028e15682af01460ab436193fb0b5e4044b2a86b3125a2484491891b065a5702359d0110d860ab49fd9655014616bc36585a10f1a1bac4d4897512c2267436f81df018210543db95992bda261ca9c81410d651bae80880a30b5e1b0c15693fb2caa1e3480886c3055a4fecb2a80a30b5e1baca3f91bb0ca7181432993ea8dd7077480886c3055a4fecb2a86cb2bce1bacac287e302ca0ce418b877704ee57343c1478d939626c403589a7065a564a375c6eb26e91e0e3c6832d10c21e0c4c8478d855a0ce4808884b0f0625c2156c6c3055a1e341a0836a8d670e34359478da022028cb2a85af0f1a2454491891b12420cacae0478d903e404405196550b5e26fc3c6893912765bd4ac9478da022028c2d782ad2caa207c4df878d0b5a16ac36586c3021e270418e8bb90fde1ba4ac6961a9773028c15685af0b5a1b2c36186d10dd653bc99e95ad025e017c2778bb90d4e593c359837d25c5270680880a32caa16bc2d685ab0d961b0c96886ad09de5a543f749bf926625dc4b989750642564a40fc2ad0d861b2c19d86ad09de404440f89151256246cada8920903f028c15686c30d960cec35684ef25a24044b2a85af0b5a16ac3c6881f0fde1bacad6884112761e0c20a92df12691fbe2d086d10f6e21443f7481f8b421b44425927b0fdf593c2a2478d928a26c403589a70656564a329c81f0ca51e0e05185ad0b5645f4368824f03e208f49db473593520cc44ba42ad855a1e0c05185af20222454495892d12461ba420a86c312361cd448f833306d5) (q (ReplayFast.packedGroup 6 0x358c0058b9119c1002e0e581cf037a07140058ca3036a093468781f9052e33e20fcc24d1a1e0bec118835506b2514c58641b5986a00ac0058ca30a9206d40ba824f04620d541a983470d0a326c66287f704a64aba0dac23128521c5c8f7815da8a6550a005c0051ac6152411881cb06aa073c0de81c506ae1b541ac944d1a8215fc0058d0f036a05740ba8249186a067c03f80a10e2e1c848f887a307760e1c264942319f212dc6a982b3052e10a45a941b58056092461a415d8016343c11881cb039e06f40e28cf900a30acc14b8c3a80170d641aa944d000a358c1c1824b0016014435283e6801700146b1835906aa51346a0823103d6092c0058c610afe15240ae85e71aa617b40de81c5034211cc352862482bb0d641aa944d00163184074824b186a0c740028d63070608c41f386a500a205d40da81fb03f205720dac35906aa51346a0807f00560dcc11881eb2bd50576277835506ae0d641a98b1f16562c8433681e1278d01461aa8353068d002e6a080051ac61b3c0e28ca909d63574a118d530996114c6534005800a11646a9846518c203dc22f8d5d08a2002c8db8c34801700142328c6108be357422c8d5301ee1144a2e8d0f0d1a321c670854900163504a278ca319361ec4951400b800a1194630845f1aba11646a980f708a251746878c8719c2002c2ee83730afe323a005c29f28bd00162a4837306aa0d640028ca3289a35042bf8249186a00ac94a807f0f321e8c3cf91f10e5a20041dd83b907d6002c63080510552091c68740518f7a15fc11881eb0692011c6708c871aa6176c0758431209e13441ca87410c22046c31695cb0d12153c3e8404781ca07ac2ee80e90e821c040fd950a801708c40f5834928ea33842ee87410aa615442a78d3500a23054021800b01da057402386110c261b7c343868b0f121fc2023c1cb039e06f40e2829b19f10016023800528de354a023c5810a9208c41a48c61036a4a5402393ab19c106d663085810a920e0c11883490c1a33849068047854203a42ee802d06e607ac3cc87a30f3e03943a0872d008e2004a8582830a9e1f5c08d86110c26056417e81d703690016946800518694a3607b8c8719c253a49468d5d05f611d4a2fd45d1a1d00162a4823128be1fdc3fe8cc523de1e841298005070d51be9d58ce10bba152411880ed28de0e1c94a8c35198a094c00291ef0fee517aa37c5810a920dcc11881eb0f321e748f787410ff2517c61a807d2a8607e40158700a8bf16048f6940d849a343a9d5c5810a920e0c1b9823103d651d4643860d18c2354c015807d252a03ac2ed87990e0247bc3a081f92a852d5e1a0836c8f171e2c5ab53798a3e4eaa5fac0c703c602cc5fa528f886a596214ad3a705294616ad5806a944b07945124c3f8bb603ac61f443d82d610f4273473f8d6204a22f3c37328de179c39f46939f8a406417d902a8c0318042c986928f8f1f1c3f04e758a522b7c26c45d18ba224926b5c6fd06d528be1a097088ba334a44ec81e70b9a293c1b495450666292c50a8a2f2b5610642e88a429acf1bf4ab64d4d8a02276269cc6fb27f534a60f2833f06d1347619382ba9a333cac22d90e69a0f43849bc4cef8a7214fc149963699b749f4a41428181da0a0265cc56b0a8932768c2914e98af14e42b74c318c7a0b1a604c29716952fbe0f58043028a5032385c23106aa0d5c1ac8cb918ae32746a6870b1862183466d824d1a0e0bec58f82b319dd1c2e65c82311812315c64e8d2919723534aa187530e8e08c40d78d190e16347436c8bef1a7234b61fb805097df315c64e8d2919723534aa187570e3e517c04c8bef01391c2e62b8c9d1a5232e46a695430eae1c2c38f809907720fac0288bef2919302610e8b6118113486014817d0141315e1ac8355289a34746948249186215fc1238d0718ae336c5b08bef1ace523469687210ffe47b262bc35506ae3204a3c94751a4234b49078c569acf0d641aa944d1a3a34a41248c3128be0ddc11881eb18122fbc021948d0e2e47c43808b1b01da03a42648d212846315a6afc01b001e048a6a6c23104a6327269cc559045a15cc2ba86f90bad349e3318574994b1ac4a9e4c8b8b524a3a632d59d1c7e060473a4c37a75e50a260ccc190dae1b142908c3708260f9405a85d7135d30de60c84132e6a349c01f838b2e7234e46af848518ca0dd41e994c1186e32946b3802900fa16046454c19983235326abc1ed00fa1c0260ccc191a4e2d84b9b4d438cc612fa672c2d112b930661ec83cb186e350c6b3837700fe15fc64580231831322e01f8c8b1ad6519c6af4c8bae7234e42a38d572e7a322c2a98f9919ca319463e8d5e98332d8460c573d84524a2ab9dc72902353e660f58f98ae73147c2909728ae6f306428f852107465ca469c57358a4235341d083a71a72014460c4ce581d603a46724d578bba176c672cce52966355a8c2d18508b245fa3bac0eb08ba1dc62ed843283ff07fc11942bb85a609e433686050ee21dd43c082baae6756340698564ae6314040ed93c6ae5f06e492b572d8c7612ca3e6c7d50f995cae30c8544ae5315641cc572182de5c82b93c663098d289619f93a085b35c9c17882d914495c9e51d82df173d5c66b8c840ea7330ef49cc572582e21a0418b5723881a102c2d9955cae4305ac00f571f888218fcb04571d877a) (ReplayFast.packedGroup 6 0x237c3f780b507ce104c27797370a261f84478925d250222e2418c0c70a86007400982370676097c97381f31057080c148477b85760c2441586d1057634a4058968b09de5cd447a88fb0ef623dc37080c726de237c0f194c900be4dc4209837d0702145447885230fc61f7c39887d325d623cca4184bb10ee2344097814f05a222e2415c2bb0162031c0f194c90032004cb8582648ef72fd415d430986f60dfc059851907cd0aee42882bb06111de639887e310610fbe098834f10564f621a1d3532e890cd643f935b10e10aee15d8841066a216c1a18a2f10c10d0e37e83431192213cad5884a8687104c9184335857621040ed96ad10a613bc37684190a521f8492e833510ba1bec464884f107a05641b5831d27b2212a19ac6ed09de0aec42081db2d5a214c20c85290fce16941be83811192213c1a683350fe218bc316884d2906215a19ac37f070219a4336866f10c2216437b83412c5613b215dd6ad10a613bc1bf838107de21341a78d3910ba1ba431782bb10b6169420c83350fbe1fb4334948910b219ac28c8860866b1ba429142bb8dfa0d0c19a9303057621821f7c1e507de0dbc42e43ef90960df41c0948310ae18b4374935310865ab442982e907de216c20c94cf0a450fbe9a9884305d20d0c9d18861063a20f40a8c1df02a10c26428801306120cde9a981f2861321343bc830910ba18bc42a86e92d5a214c2a1801d06fa0dfc1a197431082216427a877b063a55dc19b884b109e09e4a5390b707de42f23bdc6e9274206ec41e812d03ea1deca8c4779909a0c2442e885510c2457c9d193a1108207540dd883d0ef204b43f181f50eee0af28afc8610612217446482bb863a213442782bb10950c2642a8309003214f4aa281bb025a15b410a43098dfa16c41ac8543003a150431e836f06d606dc0dc81bb037e4efc618932d0db655dc184868290ab54c4b56917310aa216c4298417084a457c27f84f11082572c42c515f86f60e048cd915f23321164b9391a2a2e7216cb568853082e0df41bf83812c0e215c1c78d39108210948bd917322ee132c2808859291e2182b30cd1d10dd581e25e9606919f233c43888e7116e598447457479116520c4485745802607ca1b6c6bf06d95d0e1bf8381291d27062d289c0ae8306ec99656078c76581ab9fc37d070218bc31688d1290623cab9ed5cb11e95cde27785248e73045c3048738a82b0ca4a0a571786fe0e0433a9716ae6b143cae556ad8b765ab2b5fc8df0cd64d6c47a56ad86fa0dfc0698410acb30df41bf85af0821469e8d3916908b246c2afec22d24d157ae1bd837f017a0f9aaf1c5af0811572e0b393beab3b1074204490386fa0e0409881331205561e20983de9207234ca418902a9df3ccc79d84cb1e6d538ea5d922301fa049aa37c63d058e06e41b7545f8bea111aa29c6032c7150e6b99826298470cbc0fd4aa183f62a846115325a64a10ca156c323055950de2898498a81b0784171956e89c31b6c27093aa89bf137c0b953abadf61132990d44d07cd4abe1729574a5470ce4984528d82da5afa933d15d233e11947b0517983b613d49765127864650526b6c50103b64c82187c58b061e09126b1cd6315a92b9617182d115c9358e56e826b1591022604495fc9aa7354c4bf4d61922e09b44904d5d8bda18926a9c97504da252a6a4d5df13ba045c50d4d41956e2f04ae98be69a6b18f4a024d0f83761b0c13147b1a43a1ec43b34ca98a1a049a513ca2719520b5c1688b6c986b04ec61a4ce58c765ab2670c6170a8933165208327145932a650d82cd14792ca61688b28994f255c4e3826d134d2eae1988baa97431b2c1304a2796aa289c1718ba0994753dc7f9423384a608ca650d29500564b6a647cce52cd13186289849a9877561c1a44c358c7612da60ad4ef166609a45e0454f8a7e153a54bd26712d6099c4d24a379f36094c7f147d7a2f2126a3e8c5b101451e262e88a368f0b0bec65082348ea7031c13241b582b606d239ec1db09ea14a22f3c6472bc5165e26d927c8aa308fc33f831a8a9f08ec41a42738ea61d7c13944d187ee15921dcc215256a014c131439781de1cf21cad14908ca449a17ec59d0f624a420c4c15906520622141c5af072e103a0fcc785242106d60ed84f52e0e2b7c26b415d8a7e1892002c1b51a1e093461a8d61048e328c1188cc504a6550c3ab871f000a50a40118b6118290016367815d06a60d540da8d0f02ea0d1c36386a71aba0014385824d186a05fc630848f00e905761a981b51a1e0d540ba83470d0a08c43528d611ac6151c0fc8c3505060bf42cb87f723de091c0ae8ca28693094caa142fd86aa0d642c0857f194651346a042839ac20a0c6a485c719890a0e00283d70e1507e6a0681b5836a0c7436786c70d5a001438581f90497122463a41b5836a318418e80050e160d540de81c506a6092c1ee8c35033e05f40fd424b836a318418e8355037a07141a98d5d034606040fdd43715425bdc54b41f99ac60c7436786c70d5206d463082a904620d640fc82491ac2328c6b68cc483f306d4630831d06aa06f40e28353287230d20dac0050e1600f4a71835506ae4f2c67081b51ac60a7c18e86cf0d8e06f40e283531aba1aac3478b6316e20bec1908ca3151209240d241b5800a50ec3854005800a3582005c45f2a9100161aa8357000a))))) (q (q (q (ReplayFast.packedGroup 6 0xe040ba95ad0246592a45cc1332a3522b62a185410a7a0df41c0862d0c5e21f4a41886e91570b9c179806a9153169c9a3472f8826105439789008f7316a43dc489986fa5ab421088988a17142cae542bb86fa0dfc15d433586fe0e0419a48a186524bca17ac4c505e9227e1be83811152520c456488f86fa0e04316862f2e8d222e1be838127da58e4484948311ad21de37b8b5690e309b44124861881221e242cc6ef04d6173a428c8e726b62432427c66b0dca1a52414c34b06a203fc4534813838e1b6a3f7c8b5290622fa3b7c54b0bba0a043b7881328e11dfe31e82c48ef7152c2a3916a8e97417c3fd473382ca0c4a1fac01303e608b417a43718e2e47c4a35433798462a8217ac37b06fe0bd48ab833706fa14f48b5857f0ade16fcba2838122c6453c1b882291f5607ac2a983f522da176c2a3922687eb0bd41bd837d2e8a086419b853d22d615bc2df82291f560fd48a78543003a1ccc342859b0fee1d140d582b105660a448564733866e150c31044d3828a3d221fac37b05ea438a19bd74506f60bd4707837f22ae0cdc11490e31f560fd4892824d048e3abc8b58ff70046134ca4642f58a860dec1be837f07020bd41d1802722ea45fc39985bf031a52642288c9d08b63d4c934856d0c451cce17a83a306fa0cdc1bd95310a7a15cc87783f5225e08a47d7818d06fa009c12682471d6e30ec7fe44d3a53e0d221fac31d06ba04941c2c6fb06d50bd6269837d066e0dfc70b8e1d07ea0e140158d832e8a08641148df31b5e06ac3a587490efe1d543fc877b2a621ccc12682f51bbe0a5c702477b86fa0dec2df922103190fd61bf8e1d0702389c1be837b0a7a0fd410c85730b7e0634a4c9269257e366a1fac37d1c2e0e043bd822907ea4bf4a4196ad11420e3c44f477b86fe38741be8e1709a60dec6d781ab0e921fe43bd85bf031a1524910477b86fa385c6d781ab0e921d543a5877f0e9a01240f5837f1c3a0e04713833706e214f42b995311be60bd43998ddf01da0a5c3848e05010a091c6df473386fe387419b8543003a0a44149863d05f20b2494881b9039236fc1b78249046e049406d884485eb150c00e88b505ea18f416288a70e470a4c386c23726810bd644d86490ada0bd413588c289a7150c158801d05220fd41be84d3074642d487782b31f5d134e6ef8df3056636ba1fac0190a7a0fb611482148687125c3528492867b12341f3433786f60df496f43098d921afc33341ab8aa61cca0afcf7108b646a20a9c6c90d5105261d18eb4824b03fc2a0853d06fa0e044558351024a23ec428815f0356223c0ed83370292107cb8b8153084623ac47a88f70b7a13d437687b9241223cc097851f096a12ec36486d523f106ae09288fb061221420afc37d10a20dfcb5c88eb082a03fc45580c10b52049447d835107025c5c0a9815f11ea223c27a81db0a4a1f7c3da870d07ea0e3c1f688f282bf0dec28c80b307d1054e09288fb2e2e23d4428815302b6057c44788df0a320cf4a0441258fde0d0c26981ab024a223c28a872311e1134e092888f09de13ccb9e434386f60dfc20988510ef60f8a0d5c125111e57ac428884f11e21b8c092888f068603fc455835106f60df41bf83810ef6216447b85a7066e143c1f188f5083e23ac29181ab0fc61f7c41487f10f921ed494c862926864d8c18e88f3097621dc09781c103be1c34aac84d3020a119a42cc77b2d85213e092888f0a2a1fbe09295eb111d1dee09280b3111d1cbe1be837f2bc51c8e30488b887db520c468813110ed0d0e1bf83810cda5afa092c149024a23e436f973f01fe22ac1a8837f0702076c28085270fbe1f9c3f894172d7d052607f88ab06fa0dfc2d085a70b5223dcace88ea824b0cdc3718125029223d4b0388f301fe22ac1a8965b026621da19bc0ff11560df41bf80c110a223ac15dc41f2d710526092837d06fe0e049ad850709ca4efc36581c3082223ac46f83290a0205d4342837d06fe22e41a395ab22620fb489c412583b61b8c1bf838111e204949ad88df02b20ca4336873911710496478850103b605d4342801d06f6004c1be838111ea146c15d88f32906234443b8125026204447aa8f4b07420e8c0a442bb8a02076c371933715be149a07fc2bb0ef6213c07f88b9109e0aec3bd80ff2d5a23ac20a82bb0ef6213c07f888f07020dfc19b935b11ea056c47d86e30662076c27d92ed021e21da19bc2bb0ef6213c07f88df11f6223c1bd837f2b56104c3f740ff83ce0da40f3836f00260074091854311920a4cb56837b06fa0e0431080ff00d623fc44a891311ce220c1a6815903ae043c1a188db04f25b1416881311e1e13bc24c85430c420dfc45e8f5f07e21c8a07fc31d0026007409188c901fe1cbc430833710b1218645e85430c4223241be838110c223a447088710dbe045c17581d727da233ca4188e290c3150c00e88c905260d0c4309661110921860ac81d7021e3c6413c88d311ba19b436f87388e5f0c7407f88c90e5e218c44288710cda1814b98472f8a861884009801d02460dec1c0849909de0c7407f88c900320bac05a923500be01c49a98859021e233c0a681590e5e49749ec4859911a225c68e888a81ff02d44368019002648d493c805f082601c49a980ff1169213e15d85cd109d215626094870975213e3bd888f03b60aec1bd837f1062) (ReplayFast.packedGroup 6 0x5340a795cf00de581c082810f025e04cc07f8543003a2354448863d03c602c416392a305250dee113837b0a160e8c86f4423844e3c8a210c0710dda089c9be93b30226240a1d6c41300e216fc1d6842500e216fcb56878b024a03fc210836f03ca01c4376883d109a55fc42043ad81fe1c342098071044e108caba826b063a0cb4195831f075a22cc44b88e9018e4dba1d6c0b510c214641278887046e2232038c3ad10b60eb41be837f108a5ae442180ff27f204940ee807111b204c41c086f110462054391805f0c76038c25d484581fe4fe409288c300e223642a1801d0522089c20995752b860cb418f889312224aec47243ad875a5d12421d74501fe15b4440478b908a108a1b0c22706f60df46f483611bd516a62d496428847089c1fac6f12c1901c61fa878b07ea03fc1be8381290601c4421882925fa5ab42114843839259641be83812906108e9638843044e0df442b883d10ba214a038c3f50032004c03884232c5a03fc41492fd04924d12432c3a31801108e009801900e2108a42ec06510b9142e113837b06fa436c1d390ec87eb142c1be838129060eb4440886510de21fc1fa88fc90ff142c113837d06fe0324b5c95630826224caba832b11850fd61d688810a160df41c09483121604cc43283f51046018c2608451044e0dec1bf838f21b643aca4c90f290df242c099805f1047089c1be837f104656ea432c3ad10b521761c78dea8a170494210c0ff0df60dac199887e86c30e846f742f58c6a0bd2113c0ff10ba15b442e822d06c20dec1be8dcb044e220428584210dde0d8420985cf100e1f9ca0c485d844e108443282e110d9208e20996b910291e2e29e8572884303fc09286fb044e10821b0c22701fe0d8409286fb084355b441e436186c2089c41e43ad8ada03fa1b0c35b084222641b0835f044e150c2a0853d06fa0e04432887904420b5420a83ad10de0e3c411472391fa23643c5890a88430d841af82270a86150429e837d070221b439182cd10ce21bc1359483110221f421087b910f1208ea41887c8e47089c07f8543003a21b4166886f04061c8c3bf4227904603fc113870da7f20492113c5430e1a007414980ff10ba30c40e4877f06fa0e04a4182271046077417682e3113622dc10186f1114e220c1be837f04d6221420984192d7222ea442c9b10642558c444485d904603fc9fc885c844f208c07f93f9024a0b8c16b870d0032004c113807091070df446188bf114e10843dc88ba844f089c07f8543003a0a4c3bf88b490bb2174092487f81fe150c00e829328dd1dbe14d876e9057154c0758f989047208c38680ff0a860074149884b28de0b8c0924823909a0b44425470d90460b5c415882305c60bb4425889b05761c3445d837d0702520c45f81dd114e1bc43dc485d85ae20ae17188b48847108c071482381fe049437d882306d520a631e82c890470ccc09247f1a24e4c7c97d42ad8cda078415642559d56095476042f58852128207fc0ff098e0fd215ec32d00d5095622c8ec881ff0bd442e82f5057a20a445880ff04aa1fc4aba425585ea09544878829116203fc997887e84ab0bd441488b101fe0af444181df04aa150c00e882304da22943f8956f063a21fc11b92e71056558243fc2f511ce0c7c03547f18fe20952430c37b06fe214605a83e69053094417a82550b9a0494411826704d6229448780a30dea5442411c2bd04aa173409286f128321fac3ca87f124810af612a841305790bd612a82f52a62208c4148423082656443f1881906fa0e04a4186e906f6213409882df066a041431786510bfa50da414d5311046108c41e433583be55f217ac2f50a8214f419a854310fa09541bd838100be208c20995910fc61cc42628513092604140a682eb117d208e15e8254902f028c2044815882a106c47e47f18b9a5a3a397c1e301625322285c5a70b4a219cb568878866b56cc1fa42bd86f60dfc28983de84ab095448983f5119a221426282eb06fa0e04a4188dd2b321cbc20d891084ab0af412a83350fe2220c4569595103a1f9c40b86df06a20df41bf962910c6142c43f866b09e61fb429185a10b52104c43047f184aa0cd42a1862106f60e043f888150dbe18140ef88230a16145424c8105111613ccb0e852690471b7c00e837b00260e04091888f093256542779496902b22541bd837f017a569a3f8c255066a1dde1989632866b0dfc1c0968f066a220c69488950dc6077c1988501021e149c3f0925d22fa228442843358c0a0bac694886306625cc4336866b06690af612a82bd237e03fc43382eb11610af612a85430c420af444188b101fe1b9445e42bd84aa0af407f8867024a0fd4b5584c5110e12740f2833f113e4e84acc841b115d0af6196837b06fe55c4aba84ef2b0d095603583f506fa0e04436825501fe229c15e82df267222d215ec06b057a1b7c414837f0702212c3bb87f10fda505c33588b726b623023f8c37d0b4e16a4461842111751dde40b8654857b0df41c0862d0c5e1fba12ac06b0dbe20a42a1801d06fa0e0417881dd2ba6233c44487e30fd61f9c285877710321e544608815248219ac18e8323116e059446888bf29060a4445a88230c5e0af445382550fe1234636f96e2919f4bec27995d31182142c44448bda7d61e4c3f388bd112a142c48684f325f522f600e837b0026)) (q (ReplayFast.packedGroup 6 0xb7c3084a8f84865ce4475846f1a66176c5478a97096a34ea54bd7390056009c6198c0d045a02d40394a8f99e60a94684824d048e30cc64f94e91a752926159828091fb147c290839a87db156c1f64243839a06fc47e86c524ae1b4c12182c9136215b447584ef0a3e1474934928b03e60044a8448fd8a422d8447e89b583a206fc05a80da936307440e681bf038e4a7467c48fb8a42109447d42438452156c47586c50da64b9433388a7048607ca47ac1d1039a06fc0e388f49303305c1d18d24848723ac27786d703a2073428f86d30a3a00340088389042a084ca8482c704c6090ca6a4949971e13d45444941983a1a2c60d49138ab615ca488c25327a1243e60383a31a11242e4858d1f07463042486c4cb1a7d242e1d083a518151dc658d80090ee12426697868b1a55240e309853523d924064d78d4a91ff251c279894091fb26bc2128d4a91f726bc65f48f98e5a1ffa47bd20d005a52120d4c0b5035123d667c8c17028a318a475c8f711e223e447a851d11d61b140df925726ba07440e681c719f20b8c47c88eb296123e647b851f11f2115c47d8d43283e318a47dd4d711f323dc96188eb11f2348c230807518bd23e647b92c311f2507c62f48f991ee4b0ca5c950091ef1b1436684ef0d4e23ac47c88f7298923e6278851d09fe13f456148f791d614742808ab491eb23ac28e8b7b09ea2a02479c5210ada1092478c663258923ae47988f10a3a13f427888f511d60d1419f8bcc91eb0d145c748eb91e20d1447984f109fa23c418e851d11d655d41718a5491d7074420992ad11d523ce478831d09de06fc0e3851d11e602f419f81a116f62efc082851d0de2078428f8bdb29e22922479c8f1063a13bc0df81c709e623cc05e833f03422e045e288f505c6293a47acbc50a3e2f7c08287970f1e1cc445c8a4e91e70d14478c4ef296923ae47584f109e626ea475c51d136a13f44e248e9a61e4eea19ac1330669239e289861d25a9194e175865291cb22042eb48e3a936275419189d6894318d4250406d801e01b2470c5dd0a8e1a342c08613101647bc072878491bf0a9c0a28c3e91bb0a6c98c942c8e0f03ac22d8430896b152c22f868b0e0e2012003c007027612d246dc6752b45236638b942891af18ec33344fb82b613ea2e7c6ed0b9d235664d91e12839234e0e681d100b9234633c84452a69233628781671199233e02c95269107220c0d048cd83c64c72462c0d1003d230e17195708a8319b42a048c18166556245fc15b03b639d2003c4b3279218fc14840018002001c08d427384e6550a45ec55b0ab2017400f48bb8cea1aa245bcb0f16ca2d346458b68916b29bc5468aa319162a9a0fcc1f90aca5252459c345034d22c62ad865f240e17a42c585448ac317bca5d828f0022080c0f944218aba158217ac42105e9004e0098ce0915f004c9e0454f8026153a456c0131971229e009972a8cfb004c33e48a580265c4244fc0132e4102b600980ac815f004c057489b80264e9244cc0132bcd18e60098638912f004c462489580265c12449c0132e011d76009875c860b004c182489180265452447c0132a65223600993889117004ca0148898026504a0b0c01302c1221e009923e910b004c952488380263322053c013014d220600992e2906b004c41a487f802649aa43ec01324b521ee00991f290f3004c8ec486f8026476a00fc013003d1516009854490db145495848678b8e5262431c013240e162cb9548618d16166a42ec82f0d161c7439088010ffe184c29a8826904751b4639860a8d2b0ce409146098c1213f434a46618cc20f8a409c1c510251fc637287f080d3076c411401980d2006242dc6e5224d21662d38858866f0d6c19b48578a765c7a157c675055d1e4631b879090a712f4672484d8de25062141c0d10505002e2a5800a909705acb5d48458de22f42421c5072c49210600992fe907b08847ca483385d62a3a3c3c3290f0d20c60ed92ec90471b8c4c048158a7659b23f7c1db2bc11e0e1ad87828f9b0b9473742898c820a223c8c53b2c151e2e17195ac8e470c7cb7b470d85d65662330c3e90a1e0f22288c511281113ee27d93d88a8700aca14454182b21ce229ec25f0d8606ec92b450b89ea2e32211c501171910863e692ea86db0b1416186c12e5d08ae18981b706da0c52027c55b0456013a20bc4a526690eb6016854b18e10e060f084190b4a01ba1bfc4bd2d810df632d86610db5057e7b3815f10650dee009867b0cfe5c021b0c5531f310aee63292f8844f0ca45b8414f952e2522092c125065a0cac55d412597020cbc54040ff8282191cad293c880e305146e9406f8dde1e4200ecd611251006610296b68027007407f870d002601bc436801900e21bb4009822706fa0e049be95cf02661fba037c01300e201bc13588a7018e089c00c957500be558c44495d30642233441888b680df01c4113939e803b212c009c071029e004c20b8879057620f200cc41b00e1004e0a783ad003a0dec1b0837f2a7a1084211811700e2089c07f8019002601bc43193f926e20494433826b20650dfe1d6837b06c2053c038822701fe150c00c85410a7a004c1be837f2c0e21f403786ed27f25ae4092887903c255d43dc832b10ce4dc4431442190f6053e1d68071044e03fc00c80130dda106c0ef852b0fc61cc41bd83610842) (q (ReplayFast.packedGroup 6 0x7b463d88d384521f0e2ad87c303e507b603e81ed0086234a484c42b038e07440e681bf1211182e21581d1039a06fc0e38cf90c160a74215829f1a0a31440278c19091a23c2305c60b054210ac0e881cd037e071c6828909952e33e2480c229260e0fb2479d66902265bba305c42b0c1631440f7842b009e3064a508cf706f203b45b093ad180209341238d0118f630b464c8cb30086008c03e88d382aa0d22384c00d2771182e676842b809e3064215860b0e1232bc4698c49054632dc35295070cc6331a469c03b091a2e1a384c60b0856013c60c8299052e3124a5e8cb68c171b140df925708562d840e881cd0da6182c38488d301b623cc1638ba30cc6318c0e686d3058e2d8414c8bfd028a23f648e82cd124123ce21586d703a223cc2ad822903e60034008821326c252ea479c42b0bde06fc5b081d10c161c2446980db039a1b1492b86d30a420b245d182910cc600440f9856d11e62402469c42b0d9a07340e386d3006e093412481f318aa0c64114829905922e4466c47098c1610ac5b086cd039a071c369831d05460a5c1ae8c4d0bde1c2401b824903e60c6411494ae8e1306fc362925703a2036cb2a89210cc623d2305c6c5037e495c2158b61009e306436681d1039a147c0e386d30a3a00ec9d6848d297a0b245c383170c160a5c1ae870901b6267c4c3899313460bd44d0470996c200ec0278c19091a2e1c1ee91b7002e0f6c47e890b19bd182e01d93ad009e30642468b8703a21b5c13286d3039a0b24a5e92690d8a06fc92b8b6118fe3364159860b136a0f6c2eb895c8c171b140df925703a2036c4ae856d288d10ae5b081d1039a1b140df86d30c1607d4164890924d2495c215829b054a1c2412680db11a523ae02788eb1831234e36286d30a42511c333856d11e65ce463e89af121634c2384c03b0da607341648b610d9a071c3848cd8885724240278c19294200ec36981cd0c1607d41648b610d9a071c6ad842b1a2e0a5c674870981ea4f2c18c823d003e5ce4469442b86f230740218cd103ea074436b826503d6147c0df851d049a091c06d8c3d195635bc011807d0692094c3ab896912ce10ac3844909837e07345b086d30c1607d4164804f18321b1428f92571746199cb9c84c108fa2424486cc1d1a5e0e8c69e490996c20a9c62c8bf310cb0e8c62d460b809e306430582a705360a9443293ad18ee31fc475c0f5033a4a6a432c6d703a2310462a82290ab6091c0f982630f870034109460b8dae074464893ad0452156c63781f30546003468b92730425090e0e881cd037e071c67c404f96c2090c475804f090a2194305890d1835182e484824311d6013c241848516c221944a085db121e147c262864908a21f0c30588110e3e2a0c52a8c5d29820f4c622926f18412a0e48485db048623ac28f8b61098a19242288c0f2982208c5fc4a55828a33d4a6083d3193249bc61649419a0a2d5c637490f90ca2d8412188eb009e12142418941121a1a2c682814518dd243663481451a01219612188eb009e120c36286cd09de1a9c48481bf090a11ac0e3851d0a42276c0d080b307b20f4c48688650d1635144d68d4e921b013c27781c7048623ac24281bf0a3a276c0d083d307b224242908a4714aa10544864909848623ac027848516c211ac241973909de1b34362851f0a4234cc62f8cf71826051448486a7148e0e3c5294909848623ac027846b0906356c3458d588f87090c475804f09061b1436684ef0d4e1214b9c851f0a3a14842658bd717d20e3c6798d3d18b60a9c2ed8c390f8620b2432c04f07a60f6412188eb09065ce428e85211a7a35446a384cb135a02cc2808ab08e8f47c43de9492809f090c475804f090e1d1c6978cf109de07340df86d312120a6c66e93ad29460b2443249098e8e090c475804f090e34bc2378d2319e22a3c22881cd0da6148448493ad0592320c48794a319ba0acc5a796f2921f33c427781bf256249345ac93cb05663372484c747048623ac027848712111da628084f315051d1e5b0824311d6013c2438a8f0ed21d1a432d2b127951da602793ad151e1da41d18bf68ed31da44758243009e121c54784ef0d9a1b1428f852110ca0c7434786ab17120e3c5bc4865951e154cb9c890f009e23ac121846f151e093412383a31826306c5f88bf90bb653aa3b4c86511d6090c027846f151e2a8415287691826301c9d685db049a091c5fb8c1b17e22fe42a994ea9543090c475804f090e1d1c54748658ed22d84600476987462a3a027cb61009d0806906879901ca03a4100404f809e23ac2778aa109322a3c55a876907462fca3b4c86529661da4153829919d11da6a59876901d20e8c5fe476995be1da447584510e4a1e6408d920d16af051460e4adf91d611445fe8ce9028a23da3b4c0e511d611443a382018bba0804aa5474787463072100c54b241a23dc3cf82df28b1013e0e686d311d613bc550849929660b1c2288cf118b234bc66e82a701d2177456f804f1816051408d9289102220b4695404f81d233c41538a8f009e320c2a980490566542c3b487470402086c65d4adf96c22ad655a802d004e2fca55acc59004a302a550c243152f198ca6c4a8f84862a3c33194d904852a3eb9c8d1b19e623ac22884ef1a7a152c547849918b652cc90682a719be1e643cf80e90bba039440088f72a96) (ReplayFast.packedGroup 6 0x287a69dc017243134de4ba891b05ae25c2699c4a7098934c60ef89209a5f250424c4d2b8cfe1512692cebb1d660e8c6c449ab883226aa657ccaf1c61348e9508d829a3f136ca5f4d1ba97e14341f44d1788b6119476640fb81f64ae2684ce471caa116472646a38d461482682c51307cd3406680846108c643a2680d0e508ca446267cc45f1e5133de232846322d11086210839c99eb1914320854499e701341f44cf18cfa13ae44f84ea99db162429048dd8bba2372674c2d100d53396081884099c3272c3bb894499bf17dc3414c839906337c6fe83a11bf5337e1d283a72239337644d86ac99b3439c1d39106995732ac7024cd59bce432c1d190cc99a335e474883a31d25332615996f2998f43449308de6896301642584cc39b6a3f7c1d38fda997f52542624cbb88fa0f923dbc7b72abd32e61b4836b03764e7265bd55b2ab132ce77381451fb532be0a28f6e9957051479c4ca58de61aa264fd11b222e118c79540af842a02bc43c81d2882b10544ce4c99838606ec0d14c9185161512641d12d1c020e8c8904c818c72219263fc41d073131ee6b5836b0df615ba63bc0f5003d31c63458691209931be23b8d5c98d331a4637891b022e2452637c111022624ca634c92512f2043c49e4c65a5525142631d4bb051e04e46194c5f8de6317643e86a68487090c4534c5b8cfa302a62cc06b2cae27e262ac86f0975314644f84e8989b07140de81a098934fe46b38576988b08fc2c74c418cfa13923b8c771190130fe36086d10bad30f60c08691151130e62b787e9253930ce41482c90aae15ba616c6910d1e4692611c22d25151f6e63e846b1e4914b63ed87fc81df03bc3f9442d899614b4297946b23d210b2217d1f10f7a2c6c004842e96a72da450b82d716a530862e38860983b18ecb044bfda05e3dfc81d81eb0aa62ff260dc8a70a392ff681e8bfd20713066842868b21112fde8308f870aa62fda60bc5ab0bad304e92783c8982351446ab8716823b00a408e809e981f21fc1484c0d882a106c5ba4c0b8b120f22271c4e310250bf62c082fc980f44148688691220d300633e84ea8e97151c345874b10c10dee1aa837b0a412ff68188743206920ae1ba882a97f3176c61c4bf7a10e41f48358f87210a42240f5874297eb488c3b8d35524c91d0e2a3857f06ee132c2ed87430a6e1eb43e0877097e700a4b9d948c9057176c2a3807f005215fc4154bf18a421a9c1aa8346878b0f142734be982da2f7e0b4801e972b5bb497244b189622e525edce05074644ba5ebc41b10992f46ab6875b0d820934a664ba3ab224914b664b8f819a030c21248578732215ca5f4b8982260b8c378832b2c992de696583e2848309040b6925496af1484027955094930a6c5244b4f80ae014c0e94adf8bb61c1a55ac48318e92ac6150954a95435554a1c958c952f12dc09d8128951f0b343cb4a87950e2a3c7b5845f1e8d2a3e22984551e9d2a1e7b48f7495074844a2148cf8cda0ca4b98404f809e233a458c04f1161108602784209107013c4414863809e218a1bec04f06f9241602789048113013c04444e1809e138252ac04f27551cfe027873e8b3f013c2cf4295809e0a524dac04f194926c602796f89303013ca8f4967809e56024a0c04f2df517a602785e8921f013cb52490d809e46f2484c04f2e0523ee027954091eb013ca9048f1809e54ea443c04f291521fe02793a690f7013c44340fb809e03ea025c04f0095158e027856290cb013c43f4837809e481a36dc04f24751b5e02791f88da7013c43d46c5809e47da358c04f0d61148602786da83a7013c0e9451f83b20c8454392f48a3b18e4333442b809e233c1ce4243809e161c43141f7a5a648320e6c32f248d013e5b0804e838f14ec2b941bf82b645e2027c1c7037e30040278c19048611f46789739074633ca0dfc1c708a223c40278c19039a147423e846909022ad43699739037e0884668842b0442192465d82210a96237c66141bf8a3a23c43699739038e1924362804f1832120423e8ab508d206fc22881f70a3e14844f889ed121a0e3c62d8d331a36152c61f46d3a9b21472362c1c7009e306428e848108fa07340a28c592e72219228ec1bf0a3a49a447a451d839a06fc0fb8cc703a308844f241cd8a3e305c26288f1183a013c60c81c708d2304c2ed847d1816152c2408ab508a207dc32480810c2106fe36281bf24ae1b5c0e881cd0ada08a4132851c839b0734369929d0d9b08a4164451d83ee26d4b6b88fa838f1b140df81c724ae1b4c0e693ad059223c428f851d098626c228ec6c50a3e1b4c98a41c78a3e130447881f70d9a1b1428f81c70da61474333806b1aca23d4af98a151432285c4a08a1f106e355450794b306760c5a478c90f11e2243c0278c1929da35544a0890911e925060fb851f0a3a285450c8429142d242601d838b1211243e0278c1908fe1224484490ba9f2046a484d739130234da475cb69071e2d92305c47d18e910ae4328c5883ef182c21586d70d9a07440e686c50a3e06fc0e386d30a3a33549328cf706f2242468285db11d633b41548c5116c24eb41648c7b04ca4f2c0f583192982092467a8d010d52036c2a3857f0d1a48944c881f712dd23ae123842b16c230043058cd511d63144012851d0a3e499467b80eb049a30b41bc86d703a232646808cb304c6)))) (q (q (ReplayFast.packedGroup 6 0x99c51e4a8781f246da523ca47150e118c6a2489d84da22726b1c9e7059a27aa4f4ca1f13a21acc50742f393d22732134c2691ac50b7617982dc93ef0cfc0d349e993ca27a4ad589f695cb0b9c572531d9df2114c780531985da2852514c3cd09310b3e1678a2895cf22ac1688ae6a61f3bd481e82a120314c0e8d28fc4997354d41a34a2185ce0b841678a209633091c65c4269963209b41348b0ea5ff229c009851aa5fb156c3a952fbac7617a2676c58519d94be620d8afca5eb545c78152ed981654ac484414d821e053242ec46310b94b8e26d8448a4b7496c016802b1c7d4a8e2c08c649ecf078c9514b1996da099c58c4445888a3d9c97192e785e2583a971d66b15f1158e4848562a4ab252c491c97f04d2256a205c9290832248a1f7c15b07dd023e205840927c606ec0e4808e947f1bec31e96ca85bb0b7450646b58d6a28fa6acc3571ab14916767817d1ed9296e92a924504da296a96ed2b902bd08062328200a5a7074c12c882896f314e45bc52c7898648442cb9482a58b1a440c196c69efb3df47c18ed7075a3e32961c5390ae54a86950824ea57f14843a9830e982b30549c352a1a5425132958cf611d8605f489d5255a4aa2aaa954c6d10d9617ec44852a5a09a3bdc232903ea5435c94a5f529f8b1a0f9a68fc3e31a3e0fa28d4c453235110ee21d8c40901b1c6c4065281a84e18442ed902095772a6455d8323154949e60de819ea4eb2724134896ea4e72244207526b910a099292dce7700523be292aca5b04ce29da922ca5b04d229ba91fccf5112d3ff62288ffca4771d9c8f2941ca46b06e40cf48578a76215a1bdc6f906f50806150820091bf117446f48bf89ea22fa918c5032bf5238614f88e08a830c9c2a046098dc618228d6c1df2af145ae36f916a875b11941d651a58056534240ac53f1029449e8d691a4878b17dc893424183b649d20b7c16f0789032e0658240a45f1ba496e48538276214a425c67910950fbe0eb83ee97df00945f7516b85be514a39cc3310e711ec62a487b08c031b9c3004eaf864e4f125d5c16917551dee82b8ff722da3eac8a7916b1d5e42b43bd825306ea154c2ee87f4a2d345a48b684631e91489ea4e926496f314fc5bc521987c60f24904c50707d1481e0ac93d895e72bcc1c78aee9027174c2ea8812a3f321e41634d4588ae35148b351f7978a0cc455251f399ea0b221a1c33b24460d0a8f4c2eb1785478617282e3149914262848fdaa3b7439487883a31be945be8718df3074643ba86dd16f23120e8c71b4509a1b614247c94273946e09cc7f15179a2f248bc88951d9848e55ea5d5cbab063146fe2ab8559098e131443784bb087222f28decf9b206e08746f951b781fa074a8d6c231043e086c5fd51a5846232c410e8bfe9f2340ac6f3821d1f2145fe5b09686991b162c646517ba91a4ebc9105179a1c63a6488990fb0a9200ac2cc93af291945de4e68a5d05c629826a1c1d91a8545d61298272a2cb0a34221828e9a871b949c24c91913645ca5d5c23f19220c5a113c22716b51c8e3918baa9a5721bc25b44df84924a4c312442ba56e129421584ab002e126426f881294a722046954a47a35a350c8b28a8694570cdcacd4a0b90de129402e45a9948e294c50585a9145545ce37a86ad28c24b428afc5650ab252541cc450984a614228abce23028a3d8a321c6430a4101a61948068a2630f54274512f8b62512a893c30d051d304e6098544a1e717a431142ef85c20bbc03550ed8d961ab2866d469243942f662d89089ceb1b2473a50b99c0a0e9489750b78bde2202858cdfb21960514797489f913e139a82fc1c1012e21e27fec44b02bd3ebe18c8169181e0c527d2c13129953e66371932282c323d40b04a3f93625bf42a244459156111417082e9147d111603582f305de2842093c445024d2b0e00986a889e313c45614f958906189a7bfccbb0715237e01288de9ed34adc1cc800d097a0e2a56dc04500863e9256bc3570a8a33d443f963686c30dd41b04ac995b62b4456485a915ad3d9e4f289eb05ca27d27aac015256d3d4e47189e09e273d4c14d82a71e253d4e7b2829921853d2e67a82c69e8f4a0cadb84ba9c2f11ac63a4de3828a11942318e109a5f051471b84611c2923de23288f698b317a46974b2998b2378c1758b289bc7385c5044d2b8b1e151232ac6e70ca92e166f190b9074642c25bacb1916aa2dd46458b84939f57d44e7811713f1259e34d896686370c6c33d8d2a9e1f125c0af85d08d731ae4ae8490d8ab6243275dcaad14fe0b4c5464beb8bda30720b0c0c302c12afe5f5850109e62afa75bc6d10d86199a749c67b0cfe22b266cccd91bed34fe2ac96fc8db70d5429086db1a7d072e36a81cb097139d62c788a48edb1db4a164e6fa1c6440c1d38df29bfb1b246fe4e4da1ce37dc1d190f29c4f1404b7540ad944228e44fe85a91469029605280ac9c2f0b4c4fd4dfd8b1e33d26d7c6812b4136264a682d1122d35be4a092b8839f06f40e780da9a93577c6a48a4a9acf17a43104d65809e0e7a6b0c221043636ba6adc1e303411a8e34e86a29ab333d42904d558d920c341634d5180a608526a7c6f31211352e252969c9a8f16c41ac86f90c7214822b1c5630429001e91b80069a8b11845434d43950e11948d64d3f8cf61512321d3790c86151269ecb5905be) (q (ReplayFast.packedGroup 6 0x4d523bdcd7304a635d2383c4c5292a0b3a284c25312b50a0e6bc821d1cb109ceaba895084e30a0c18e8271122210743d88273098e1314123877b043215a466183e70b7e1144483922b22fe14247cf8fe704a6258cae089608a13127422885bf1e8e4ecc23684871026142494a937d0f3214d42c087bd1dca1c1c7f0481388a2174c2ea85bf09564adc00a8c5b10261484609870b0af24df2661c5d30baa0f3428985151cea1b6c1a3477b8b7e1ec41418273098e11441238907098a525418e827122fe15d42ac8cd11c9a1dec648d389237a0c3a3bdc95103c21dea488c2830b7e39bc26384510f62091c75d8cd919863d1c2c0937d1bd224447c947b1849a0a0a3bdc95112ae5b944a6430f9b6a08747bc428385060c3c3bd84c5098e174c2ea824f083a1ec404a944f0b1a0f247c188a52b6e4a3c2ac824526fe12ea3d8c283061e1dec263845104e245fc2df83e71a0a207c28a87b10e6a435c865954f219d1ec67488615274d1dee2df877a85070c3c73784c7098a30fcaf6824f07d20f8c9048469012a52fc2d793bd05065c64a268559175615d40f8801e861f09c468087b1274215a46488249061d10ae06896d8861f131c22884c50ba617548bf85bf017a10741e780ab03d23d4c1878d6708561cd466a442ba56e1c242155381a05a371481d938120611ec62df90e3222640dc1248fe3146e1ec48b9c3cf21f5340613895ed1cde45cc8bf80bd198e1cd6b6f8735127114269c4850899f3340478e8cf91e5945e66f48d792a9e37b23bdd1131d32434c8bc92c5079a4442187c70b19fe4eac5ff42719ad64ee413984c708a20d4c9d185d30dfa0d046b3835b0b7e1dec10c8247061e0f3448393b321ce3e7c74e911b1fce152caa4958304e14ece7a393b31f2645d47ed53b3a52a4df43ce85810ff23f944308fe89e8f35e47488e67004e4492483d02d207639cc8de8fc4861f35ac37e9257037604b49d185d3277209cc8ff877b048e08642638451098a06e41a985bf07ce4ecc73a881f08d20c3cad2477b898a0ccc1a0925703720d4c48385750c8622942ac8f4684e716fc889877b206e3a641238272a77309346b553b3a05a371481d93ab804e4eaa187d2b70956010400a8521061e4ecc8738f931fb645d474853b386e618549d393ab1e5644347f380eb18214eae9f0947ca74f3a74a4c8e94a7471bf492b81b91ad6175c61f91fd1cde16ac263824d07d248647aa95a49d7740b46e283a720651e0e3c18ebaa73b0a84849537d805651f28dec02b224b1604a3e505f8392417a785c29f05523c2a85bc0eb17dd283656a8aeb064e2bea16ec1db12290b3e50682cf05b93e0e2c6809518b6190a677c61b0a8931fe05b80a9112d2fae3bf82d4888f2504223477b9ac246f2010d1250ace42dc9458c7f1ac2001489285670df216fc5f583091d6e199c48486370c7618e49be85791ad60ccc147926903e64e84123800d002200841cf87d7031a1dec6b7815f28f92fae8928cef0ba616bc5f5969d2a5d33be8928659000a159c37c8863266e0dec9158c1b1f061dfc41480f919dd3e0e89280050df245fc2b38863245631fc6b0937d2a8a06e40f9800d23fe4adcb608d89159136a67c1821b044236a27c1cdc9043e3e0a63fd1250ace31fc85bd0b70ba64e8c9ce50b78ace1be4b768c3f0bae4ad4b1b90b70ccd4e7637c83090cce242431c939d04214e8e2e981f504621be432c88b10bd20dec1dc889326724cb40e48561186131fe8928df3251640dc88985670df2438c9d385d32746199c63f8638a747001437c85bf0bd24e8c44953a7a1c64e961d3910297d7159c37c85d723fa2fac4404c7f8b561be42df83a321de4e8c333863b18fd4e8e002865910c633b47f18a370f6243ea892d125088a1bf49729355a6aa155c2ba5125a51615d42ac916e97b72f6c8925355888a5b2c6b08a0d941a0b726b0cd6126a94e8601b81f2a73b08ec1dc53999bee3e7c10e903aa71340b46f4821d1f250b5616a937ca70f589cb945385877a146a3a5c4550e953d4e1aa86db0d92294c43f831491c7238c7a98a41064228ca0b9c01702e54df616d9420a6f3162c3415371a2fe15da9b7ca8705210cf6247833ca6c7156420853618ab23592431c863266d4d7629088f10b794d5681b8dd3043e3e1a038d03700e23c0a9a9c4cb24754d1620780d126cd2d3e478854489630b1425882c289a7134c70743b98ab60ee20b9c01502e62d3a6b1ccf505892ee6007838a95cf58dc95a4615804e00b46c8460f8b0e162c41b452f8c2a14bc3074ae58a0e4e62510c1dd1771283650689f505a6279a506c2eb15cd0b6e5728d6285ab288416d8a1105aa283216dc2ed05b62d3299cd367002e33ba99bc65f0cb221942f48624a65f17ac34c8624986b37d43458df691572a1c14942e9852248dc61a42cf91560ba41674bb3864a0cc45d951f79122102226dc49709b6126a278c4ff09fa13c2092c12523ee2d9a65cd40719712aee9978abb178a0ca45d44d43865e350a997cabb065e0c845d649b3939210644d95235a51a007a4e0c4191381346e68d83e28333070491a41938332064c0e953238cea49fa6fec67d09d12b463688dfc85bb01ac16e806b15a20b7c4f2531f912e46de360836a9a8b0a4cb1d898097633bdc82682a12035281e198832517612276a24889d140e) (ReplayFast.packedGroup 6 0x45e615282a71ded45b673082eb2cd1458e59c82f113f1451653f82f113a12a1e815903d05523bd2181ca8705190ae618182b913360c844a351358bf2040489551339fa22084836512b819a5c8a55ed1c7003d0bd65ad8b6b169a0bd45b4445da0fe3c1422e908c95670814446463f8c7e2a5a548cb3b27522eea025c195031e012a53bca7715222af46458ab295370c9c19884f315352ae6066840e9067043c4198ab8a24f106c4bf50cf86aa0a3285ac23919c1106620c89a490db079443649b5936a067a856d0672d3e3762853d4a309313d4e75d81fa9bbf09ac5894a8b9bbe42b41d190b493ab3d4c19389d50e1a2a2a831d27512b13fb689591350746382a069d695019e034c1cd4fe1906a4dac6704faf93920cb44d249998a2a27da034c983126601a44b946358c6a26627c8c88b2469023ea26808e9f073e045194999928a272cad589989ea727843868a948c6b3d4c38689352d562642251c63509453de67bc91451ee20a748624f81906a10fc670c84104bd2ece670892a953f2ecc5638327153d3df6584850114cd3de67bc82a90542429a7bccf15053e3ce27a9c91d1256247c68e892c8ca31ba432844918936124407b929a9e8f415482e845520b13c3eb1184572c5d06460c891fa815302a405b801e9d7700d4b1094e501e60c4a596cb13063e2cb252fc31f14bd2ea65b38ba9064a2a92737d2f10aca20d4b18825e9c3700ec5c34ce5824a07ec2fa8a468597528c94d80f1059533162fa81fa9467097c0e181c919c91bae130883504be1b44365884101ea1baa391c35306aa07ea113ccc5063e0cb451941fb844e07ec19b8722883310644ce4227866e089c0fd4dc3a3a248dc24948c58a02272a066c0cd118936ce91392229a07106449d4acb8b4e169456541979a0612da0c8c1970322074a6d6c00f288117de9e591d50bee4fa26d5c67528bd368e1468905051e2a1c200963a9b13250495e4d019a02469a5d6d667178a0c7c5d64d019b12117c6804d89a35245b2321c6c10c8535ce5078a1f064628422fad49d24fa0c5418985f52b5d0e561ca8f3a8c871b2436886429acb49f4a4e92229a13342468bc28f2c762412684c3191f5e070cb1d936e9a071b2436886d50c85340622a916296732c3c59c82eb13f92b4e5698a5d06422b5266cc67d09d9331e6848d17259e3aca661c32f171932be2c0857f1fd9324637881be8c9b1ba4ab286e90c99316662c82a705363c3262ccc591e7d323600b942e98b30a648544a4d890e188a515c3a31aed28361d1913292c700b40138d9292a721f4354491189020fa2483c9630442086c6d348fda42a166a41ec4ff29bd1ec61f4938507c51386526878905ca285225ac8fd1a6d0eb644d922c861f129c27042f38982108425d40d5802e03545434283ab72446c347911684e70c449bc42719e760514703402184e21be42b6856700420d5c3bf88290c7a5b2ca4a8cc3038206e409c86670982359409685ab0b5e174c440828704e60a0c12681f3001e4862141c8810ba615b4b498cc7190624441ae8a0c84e709c401083570efe18f44148139025a174c2b381b9038252546b28dca825b1be41bd8980804309c42b6917f00420d4c3859127000a0b543318d03195e252c14f941b19a500861d682710ada0bcc16a812d063a45fc2df80210b5e0c3c4a98272804309c42b68021075a0bcc16a812d063a330c2b386f922fe16fc2eb859f082619f41418272875b09c42b682f305aa330c81e812d0b7e40b41269269048e3bd4232890685e709c42b682f3025a330c8bf84b5107a49a40f983332cf60eb225ac2710ada0084179812d198645fc25a85d30b3e0f143d8883d9b12252a3d8d2690f6112d62b686f90bae47f46e593072a510bce13886f924ae07940968cc30ace15b48bf85bf0042197425a883d0826174c2cf837b10ca19f41798283a732093493481f3048e0a0c0088c9108a22954683483d84e21be492b81e50ada45fc2df85d723fa5b54199830f12a60bce179894b12b21ddc497430fa7124e641269269048e15241418615219a0c3a25ac56d004219742b385bf1d76174c2cf88650cfa0f1425a9269261d04b6138856d1ad60b5466185670df245fc010865d19b2331c20985d306f62194290883d191a4ef4096854f2dea070c0dd81c9112626c426093a118b25b245154c8da74207cc646824e907b159c37c856d00421974290867d06f616fc9cc93a124d207cc127800f0b16091444993bd128252fc683883d22f1331e6b5856d0df245fc2eb95ed23fa16ac9688cc7274207cc00786610e6933662b680210cba35ac16a8cc30ace1be48bf903b2056371481e868d1d76174c1bd8865120a406414f96ff15c1330e2b68663004132be893835317fe0e9c13943ad9b5208841d647b19b523df410f87b0896b40ec8168dc5207a406401385dd096a40e428d83cd08d240b481e903508b24e0262ccf9104e5304e826904b0d1641224b1cf81043e371a215c13f085524466e58da90442086c6d683a11b550eb610d8d8b1b460eb46d947b19bb2370c1d68d8c8e0f0e8470d44d3897a31649e1427189a609c48bf965489a735ac13886fd06661c1c12681f106824fec2df87b1292a5b2c1b684c519ea5394a8392230af23ff47878caf1a464df426948139baa418c1d190588f6345fc5d347078e0e))) (q (ReplayFast.packedGroup 6 0x3ba62ed94fa844701940ee86ef04460d9a321c085009112ce32184b29d1b120cb5a4dbba0be2b4416447298e522d846dd47298e5239aa2fbc5f7294539ae05a824e8e53017c1268e6b01be3f748038e8d1fe231d422883d72006401424284831dd24024394885c9d1b400c8bf83a31ff615642b7866320123c641268e8d07063f7410c8f7b00863e3c774864f07cd3e3e2a5814508ca1e6a78cd17f25163fc42b9855907463fea746d17f1bcb08a44894c898ab2518a394c17f028a0094153900908ee40040758729105d19e62bb92e5004111262ac80f72866129422486792e520ff436b4b37966e093412390c91d1a40a47ec8b611bca008ca28871723de0d24aa18f8f04a2234a59bd0a9213e42ec7468037049243248148fd906ba2d849d082291f1e094c85f8c89166e42cc1ee90c70d5e1a4459d4b37a15242ec746803704922d849d08229213e40a47ec8f8f04a642fc644835d21920e0ca0d8f19166e171c86150bf870a343c1b68b289e3342ec74690a9017a02d41ed86af0e6932266f2909f20520d743758f190546322285dd0bb16c2379285dd0a9213e40a411090c5216642ec7c7822912a2491285dd0c9004640a486290b32152427c1ae822100be07d401083a70746430c85d85590ade0e143bf90bf0e321c84387875f0f4651dc13792951e320944228941d28aa107c95b50bf813e52340c190bf079a431a862c0232152427c94582291f1e4314388871b013e52340c191e0a18b51dc78c941f090a43129cbd4ab00cd49161d185730ab242ea8f4c48b18e9478685f83d1218d458e8b18331065e2b528b1ca5d065a29826b6c66d065235b230fc66308fe2d3c30f4f0b807650aa66ec07f2a8e4ebc9cb4b399e165a647964a09a2c62ce417282e3141131fe63f91cd059122ce31e8c7f239a20a2270c4e1116647848f448b380d60bc45b345178de615ac4a94121a49a49141a281210de615ac43e93de824333742b79245068a02f428b88b323964734b32811f0242123c11688bd049e025468245178a2e5992a25c6171159054e3608152a4f3071493c5245868a02f49349244969f1a7c34c85e9169d4b3e5cb9603173d337637a8345017a14649228cdd24d13d1ea0d926880e701cc01046718d4e19cc33888ac9ceb3d1c9678e74a60740ec7399303205936e6a1493af193532ce6598db8a8931b1c36786aaa64b176c004800308b24c941c353d7a46e501c9eb52e982b64ba2a21c27919ad46b609882d123590d9e13682ed06cd1de637695dc8297077c3bc814aa88311bca1547bba402121c3dd543988ea50aaa16c2c50bde15129aecced26b908d62c0823497d72fac22245719d6e15c2404c26b10122162a10d17f144d315631d8c54903f207c1f440498aa60122876c6c321d925468bf831d06ba35ac4a8541d991e5b5a301c6032c3a5762a0dc229045a00829f9c6910b394de69de8424a48b14640d346c583864de206bc0350166035a0b0d5732ab6078c0b0954c81b3120424283e681af035c06c86c49d473a8c9f992449d473ce4751817f22851aee35d9568a8330f743574cbb99760f8a92cc55d24b1504e0ef81e11421503e06381a8895312541eb849681f712a407d4fbb9f764212a01c68f18e2423a9fdd08b0d1a4232139c87f04e614829f6c17d1d6107fe150885c8093094c02481fea7d3132c46a53e19a0a302e46d8c0b0d4d144628886632c9d069628c81a4a7b3198cb324ac7958e299a9e8c4651bbd4f1668a846518a51dbe159876ea147160460f50a1a14237741d190a29bbf2d9c6ef8b7ca7873bdc822845b207d336e66d9210a783154c3a153bfa13a3f9488c88e1222d4eee02d801ea773198c2bb536d8d024db29d9c4ff10614db69b69406914b229425d47298e5204628e9c6c723a5307e2a38c1ea75750bca9753a78c3a586a9d1d42f25bd1e6e01383870f36019a9ccc41f0731239e4739404a7131b0436493b1091a1aa29c2c9bf1a552c7658e8b9304d62dc29c0c0a72ae521762a3885ca6ff562c06d4bcb97962ab2698c1e11a614de60e4810301994dbe824908d211640944708fd09c4f268c27989a89a57389cb484439803610e46954007a792001a9aac2032779433e0ea81a12d51303e8678c0ea5a341c484684cb21054b3e22f845321054af69968d5104c1452e1b9837522954a5e8b696d6a51f4a5c1a34c09856630225d5c01b175609125efc31329022f7a183c159060d45162208cd89ed3252c4ba826712b53d9e8a2806a9ceb41fc22c908c957b0a1455e4a4da0be20a20a8c2eb02a1266605e89988a23198c526416b82ce1442093c16b024d378e0588f6698c717bc63140478542011a505c00d141534be3688e7489bf093426f4bed8ab23da24b3c6a112cd2c0e6f18d2e8e8711543a141ed804607b2561c6f3158513c6278949e958f13d458149ab935626da560cbed158e13cc5604d0f86d6343c1b4527586d60da4361940e908304042fc8840a46b471c0c181811c85340e681894292931da44a452158242047c00f4bed8a0213d45f651c79e3643540bf8e8e85bb077c16e51bd840652528d4c53b0c8258da420c841110a098a8b1d16300d545e68699115053e426a543d179150d42466fc8de908b237c262ccc59212123ee01d88faa03340ac81e829f2031469e10582c8a2f345e478482a32099) (q (ReplayFast.packedGroup 6 0x1f04219800904923c241198ef09aa331e47ac875f0ab208a42b94c7996c20e946d0495196c236843af8219043e2542638cf6516c236843af856f0ab20e947ac4bafae2626ba4a8c9131dc11d7e2df8f771e122ebc72a8b611b42008c3af8f4f18263bc4a0d8c71048e3cfc4a88f2c98e33c245b08da104423cb2609c54921991d7e5b08da1175e39540118f771826156463a8c79187e1d7c7ba83d108e2182c7af87ab07d65824b94475f96c236845d78e551eee16fc9628f3f0ebe49bc638475f9e1200fc7bb8baf1caa16fc9628bb31e7e31e4af684ef245a45fc38c875f04ea0d6c6a88f711c2e3cb40f98cb912fa15b417289c29aa33ddc2df87210ffe13cc2cd4ce3a2ea3bc263ccc13007e3c245d78e551eee16fc1eb841d1eea15949628ee11e7e2ecc8ba8c71848e3bc2609cb611b422ebc72a80231eee3d641d28c751eca3dc41e583d708a2385c7af8f751ed652343d584cb0e2e0e3c2174c09a95652325d9c21903e52ebe5d983dd175e385c7b84baf97660f64af6922d1eea2ebc7af8f7722fe3dac27284cb138a1a441268f3e97673ddc5d78f5f1e122d846d085bf1e9e152491082490fee3bc48f791f107464edc7ac94f707d615947704baf87a63d3c59783cf1ec92cbe1d38b611b41221e2d78886953f3b2c2528ece844f089c6b94a9b8cd613cc7cc4a0798ea506a4eacf5518b51eee0e482c71aa11da611b96d68e6721bc45247238d9654d4a954693a6ce008230dcfff1b820e8c7fc45f7a5521042115c6e30669085eb0b93630add066e609940327f5052e09e82c280d3406c826829b2055000e1268249000653cc034848f1a1e0f743578485006a04c41c280bd25363aeca5183d3087a4eb40a54069833601a407b8722833700d4a79824903360f54240929b07b6085c6978438842f4a6c69d8709275501a605e824d0006092401a813100d20e1494d80f30e12474411587bb1a1e5c24988861b042e052e0a590470bee40e48128f890e6630222fbcac10bee2a6c3b445f793b62ebc34982eb1a79052e5d3911121a6444c7f1909b146e1a445974131a556357ca51808880d3093412485f700d102268db91f880d353cc1268003049211441c28069174e4efc86a4069820a09341248003070a53cc11580bd00d202247a98c7120350226126800329e602f404483850d5e0924115810500d24a6c0988a9f0296106c31a414b957e10f41de8a071a062752098c089049a000c1c28ba70d5e092411580bd020a01a431a8bb30262250cb1489c88263171c86b40698d5e04c44c1897300d224cc34588ce826301ac48d8ba7029604c44b84733a092409417d8fd082a3338c82b4003849a054439980bd2402411c03a848f091a11446af824d04923aeca51803503f618749c491f9253a31e47e28693205a40e47ec85490fee1ff48f787a1046a000c1c34ce388a641f263ccce3204d0bf62a482fc8e6702f401a824d02a21ccc49b904d2056406c14d809918e204ac07b904512f2116422a927107ba4122638c24d209a1774815829b2096151c1248fc708a2411c0268485209240fc6388c791f1d1cce49b8249049a40043998ebaa0030934801961b2001400e800824d288a1aba7e9c1650625338e81d8fd3052e0bec03594351695186e33e913109d905460448151017a0924126807519c6586c30d93ad1069338e8018249006a4eb4375920119c5400e9d0807504924d0401a929d275a15ac375854f114d338e124824d19c5400605e81fa9ea740646b4c297054a2cda642c6f90ccd022605e824d1ad624dc124851125361c2407880f3190a4eb491593d3253a35a40f480889ad309346b582490b5e1074b878f5316c2008463e90d299c73d4c8694c85a53603cc0788709049a35ac12485110df247fc0f48089275a48aa0a8c151126f03d4391c0bd253505460a7824d020a054405e87231cc208a494b89370bfa59a494d96f127a62574098862f1909323eb278620990b59a473086e92bd124de35782832da11c8e05e8723126d266e9d890ed10c924de12680752536239c0788735186223eea0e90d28e4702f46af870902a25b5c1268035003e03c403a84872c365b441418c8f186245b20a8c19b190a066c03a819b049a0544b0d873482a3093427796d70e460544b0d96d082a339840a896688e4712040a7931307aa092475b83090b1e18e42fd88ac8d57333c22c8cc08a230934355851109020012288c6ab2626066c28886cf0d8e07141ea86a92b511aae04c90010c1a23ec28886cf06aa1b1c1ab835906a6092412686ab016a266c4ae96d12dae338c28080bd0e46510c49b4ce39ad2338c14f8d1093371b1c36786ab06aa333c6568ccb192632d434782fb13352cbe17d8b2e961b0bec586500198fa001247dc8fb006a07ca47dc6d90d8e23ea288c6d90d8e49a428888fb8bae0f64a0d45118a220012141c28321b2435434590d684b708e412d86d103e2225a0b2c355036e070c0b288fa9ff700aca704fdd83021184621c02d18853f66126824920563f14980903a93d702f43304783971a267a16cc78309ea0b624e0d17f138227aa7c7c54b0c253186b378c609e9b4fb47a6469581ea1a549e54a5d9f1e57dc52e4f8f821e594a577d2230589270657b8aef03be27027bdc58b095a219433e82731e953c66945881b96c219e23e5c7cb1035) (ReplayFast.packedGroup 6 0x308c1188051007e1b3c1aa81bd038a0d4c0028c7d28ce385c274827b2892068c0fd8d11046a276a13dc2310d9e1b6436386d506a609346268bf0846b3014675814518a508c6118805108fa0012118cc7500a1086e0bf8db8839f18bc32840a1864a264a028c27b046a01440508249039e08c413e947519d6086c66b427d846230bc0e78c5306b20d54a268d0b0e160d4c6758d13043615fc66b9479278a34549be82a70a8508c61ac8355289a08c40fa827f04fa2ffc0e7835506ae0d641a981fb2dae3414479941d189d09fe1ac8355289a073c1aa835906a63d1c13f81212dae5b44193832d132509fe1aa835303f6341403a40a1849e026430680b51299014611a827b19260d641aa944d197a32d4385823104fe1444613802b00fe01440ba80a10e2e1c8407291f10ffe51d46568cb1199a0acc14b857f163647b414084c9199e508c6604051996a09fc1188cb128ea0144656427f84fa2d846588c4717f6051465a86cf06aa1b1c1a988e323a61aa42899727000909f605e9278846b08d4666827f04fa08d4118825318ce232c67f427f846a09ec689427d84f614449c84235845e09ec11a8511049d08d6117827b04620d5c1ac823504a609f404c860d04fe314c6758cd705660a64585427f8462094c1aa835904fe313c669829d161909fe118835706b20d4c1ae88cb16420acc625423584f60d541ab8353188e32d46588b61054608d45fd8cad028a0b5494e8b910a2e089a11ac22f196a1c2c2a4823105f60acc074827f1fba093c3b58ccb0eaa0f5411a8cbc84fb093c13dc70b046207d413d827d049a073c12386ab17ff506c6a8494d992a086c64b46ab86ae0d641a996d72cd250746158c4f192e33fc089810f2349086e118835706b20d4c10d82b312ba506c4a6427d84f6311c118835704fa02640e786ab195a32c414c82b312e11aae385835506a6321ca3c8cc10d56333c075854b241a1e7c4008bff188650948274bff854e32c213ec24d184d09ee288827b28ea32b40e7823106ae32c415989710462144413d8c27199a51d4656824719262d845fd80430e160dcc2c0802b04f907f60fe954284fb319413e8c1084f714440e794750e160dcc118835706b20d4c9348b61048e506c4ae96d71852339c13d82b3059a3254129896084f708c46698c9704f62ffa614c23128f630a20e7cb61039d150e2df96d68a070d243ab91ef0e3e1e843fb8543070e140c2ce427b84f607b2673c2311a1a339a6a8d17f00e534461aa8353289207ec6884ae78ab62b9a690c8810b6246a48974cf78536509a003c0071b65195e23b865698f331e479e8e5303063dca2c1c58325224794a354ce5816a000a671d3a1049d27ce2ea85d31acd154e8bf89f2843b01142a9821d2949326e2bf807f23da4ebc690423585f6021411a4c7998f206040be8ed298f33a9c0bf914698e700a4636452f8d1a166c639852e98e30fa41f3841d297d31b6012802d1af9240e8b48cf708c246c2309c68d0a8e240a29ac6130a6a307a309c5470c264c1494a47858d1a151c2c08c9b0fee47bc07285dd0f0931ae2a3857f291a1c848bd87ff0b8e209c79a83d71e752ece22891dd15252cbe2a3917a95c32d846c64a698d960f54b3c952a83fb477c0fe4a0b802a282a4a9c03d28c925462a5932481af144406b436783ba0d9a27cc4f925d110e60088438887714ec21d487b8a2221ea0b5c34502d520ce1bb914a85e7521c17947b3863a3392269c4d309351ebe08988328ebf4ce495a430f861e35ba052c1e301491ad61ac92d28397072c35a47598ab24e1a26ac66b09e613520c3c5010dda056c33581bf0b8e061a318c61d2d9d16de8af93c8834b078c0588305068a0692182c3052ab514c622a8d98899f458c57d8ae1065629a2105d1c90a8a082c14844cda46a471c74d817d1e5110cea03944d113d0e5e063926a856f031c444423388a24b7209ac5b726c903be7b8800901de3d92004c75f00123794770400980123d3c5b08da103ea04d43af83a31eb21564256856f18661974123838504661b2c2c3955d07fa352c9e685fb073208dc8b242338ebe15bc33289531e7e2d842b98c6d026a092432e8f2d0dae19f4749827303f62cdc65b8147852e34da09acef1026a3b840048f4f16c236840138f771e12094c0a38e5500fa4b04aa1414796c236840048f4f0ebe0e8c7ac85590ade19946d080091e9e0e8c7ac8559049a3cfc4a98385017a02d439a41358ebe3792077c009165e3d3a004c03f176600247bb83cb1ebe15fc1bb83d91caa01fc5b08da100460f5c7ba8c6b026a3d64022928b01de3cb411485311dc21eaca4683f10e2e1c643a291f10e021c3c0d58b1b28d6019c15982b7099e051c1cb413596c2368400483d91caa008c1e58f5f1eee1d7c2ac856f0f560fac5f68f7081df00247bb83cb1ebe15fc1bb83d91caa01fc5b08da100460f5c7ba8c6b008a3cb494582291dc23c240f5855322f652342e285c10e2e1d148f887010e8206ac58d946b026a18c415984cd099e03ba004cf711eca1d7c6368f2d18e2254463c8f590ab22fb42b9800907a6100c72a859f1eee08a47498ee11e124ef42e3944d19c50026004803f1efd00267b28c711ebe35447708c791eb22fb41f5855907ba5ad47bb8f7508a211ac25e857f1ed64e1c26583b711221ecc3d785d90eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc14102820307d90c1638581a5060a2d84539873f818e097c3a985b90d961b0c368854f115a091c1248ac32496556c28d83cd0e7e3362539cb61018e097c3a986cb0a9e1b0c36893bd115a26d663a82492ab60f9ca5f84e90e7f17b42209314860b0694063825f03c61cbc0588305048e26d2386c24704bd1c2e11481a520221d4a32acd4d149d06960d2845d22fe28040ee8b4116260b8c18c96bc834b069418e845d06b645fc5898b2d06560cb453994c303c602c49848e1b2575069632a845d0e1629cc0d28b13065a2d12385c65508ba0cac589465588ba28040ee917f16820c6499f445d8e1645fc1a98b610caa2d0c589845d0f122f443ad824d164a037c209870c8e174fe422e40358e7e00c401a80da8cab11745b0940e88bb2ccc22e8c47154a01d4a8b878903ae45fc5e08bc30dce1384a2d8655177a2e6c8de8af116c21c2a623c0c7189511760638b6708ba104c6238aa518972d84ab14c478f1245fc5e086ed2b1e1f8c398957f1736053412d8af0829b0194173814c98870c94903445da2fe2f040638b67255a2a9403a95170dda1e2420d957f1ec22e6c260959715e22d840328d9688ab11746218f0108aa03ba2c1cee51e523c9472185831e4114c694280ef0a623672621c45d08ae118c84149f3821e05b2002c00513e530be00295d4910f0014443499b800a266a224c0050891012e002804a969f00145a7461f800a187a259c00509650586002816081f7001407d4273800a09ca181c005060530ae0028d16936b00144da4c29800a36220c8c0050321309e0028da2861f0014187412d800a04b2223c005088d134e00284d2982f001487942f3800a0bca602c005266d2fee0028d6e915700144554bf1800a4d820b9c00502e5218e00288628c1f00143074193800a064a052c00501492f8e0028cec9757001497d4563800a158a5bfc005257d1a8e00286a292cf00144b3490d800a2432210c00508412d7e0028c8096af00145ab40af800a02ba027c005009d22c600288b091070014441437d800a0df2482c005120929560028a548e7f001439f459f800a167a14ac005052926c600289b0930300144c04941800a25022f4c0050bd1243e002890e969b0014a8e48f5800a23d243fc00510fd21960028864906f001441b46d7800a1b5a369c0050da51ac600286b08a43001429041d3800a074a349c1f3251600343494b0d89e2146c8c044f189e213d427f850117c52ace19f80b116c249a465b4a958a02076c9c6925f0311288614c8b36848711841214a0b800a58ec4a049cd822e256630380ee824f006c5bf8623024e0f2206ac0051a8a006c06a494d864a05b2478c0050cca4d72471c88526a12376ae6952e91b30a7414f80ee8cab18bc46592030ca9232e0eb95c68d774d1c20d86ba8f97003c3e54315818e0c5212dd3410406096c3a9487984064d0411c88968f97006c85a476b956622ba0e6c50103991d7625e8cda8e1701946c841b184821f8c40c86e72b7d0616087832b2c264cf4aba81b100be104c8f381848db3355c46c46d582661bc4b0946cf80220a148fc46c78dea15a4b5a83d9182e33ba355c00511e119465af8b0e8c2709ec0fd460d877a10422a1c46924f914d6154868d0a691446154861286b308f400f43578eba082413e4355838e49ac0a742f18b5e4f8c9a2416d85e23cbc0b68f3d1dee308c6c98f1b04420d5479a85c718ea0d5c72283dd1e760d647468f3886af0bc47978c231b263bdc1aa8f351e7a171c78d822102da31d41ab83d11e760d642418f3886b303bcb0d868b139225642b68d6b2ca90d5e1788f2f1846364c01180991dee0d5479e8f3307ca31ac24480ee86ab0bc47978c231b263bdc79e83d907ae39141e58c751e76008c799857f18d65234077871708ee47c4a358f36866f11dc07743278a8a091433d8baa85e30bc41c1816d00be0e8c1d38f311e723cd42ac84ad1e360c9c0108c330ade3bdc1c2937928390c9e002855904523794aaa93352e664b948eb958d0baa12ac9968f7b0b3d090e22f80ee82db0d543248b611b260cdc0778f3d04863cbc2a4917f07460c9c6f28f311e723cd42ac86650ae612b478d882903e2107c1ce967d0732005c505849d1e6e116446e8f0d051a05b46074337866e0d565b08d9304863cbc8bf83a30ade1564798435384524b6219bc6631e71090e94580051dee2d846c9917f1e7a31d41148e6b016a5a2478d875b1c8a55cc1e5802318663ccc635929d01de15ac12143279e5e0e9c178cb611b25032e1ad8337063a06dc19382d705da0bc418984cf00d618f4a9280cb016a07c45f491b906a621e411e824e86a718f4a928829058e0a141054327836e45fcb42835b01962d7c1358a2106331e4c3f38bd6836f287c19789d0819707ec18e80c7046e098c3658319036e02d406d80cb00650c5611b82630d96032a189c313062a2d341978b58862b0cc41958ba486272a3453d832d15290a5e11b8fe084ff16bc3ac95e284fb08fc11e923e84f708dc18981c30f9505a61ed824e819708dc065831902d207c4118801e846b08d40fd831d038a093a11ac1fb063a4e8405d816d800a1b2c0e2831902da05a40db83150d861b4400f82312a4a3422118c20519c1071611b823f2a6d01a67a98068837b273408b89e483470f2c208405193225b944e5400580a2) (ReplayFast.packedGroup 6 0x37448dd91ff2736271426589471b991b6602888fe84eb1d942778c7509060eb411483ab18fa15b42b482750d1603bc3b18c3f0db21bf49f38d6b0fd22394b6584c50666223c221828c8ec745fc2778c7509060eb41d58c7d070615b42b483d907960024620805111fe069ca968247246634bc26246d9a2fe57b4b2a802509de45fc141910f1f420c2c1238cb906f203ac0218e9f1fd2014436c4275a2fe09d4277850109e624cc3b1897c84eb45fc13a956b10bf13bc462894509e6270c3b1c67d2a6909d610c917f0b7e09d430289a7144a2f1a13ac0ef211e446c7e182750ec651da3b2d17f09de31d424183ad04520eac63e856d1396217c3b28983121626a49f38a251ad613148dd8333292a18d2485c35b0d420b9486b8f9f221a3cac123824d008603ac0128fe718223a72443c90b28ed1d968bf84ef18ea120c1d6856d139631f43b28886928f0f041e9804a910f45fc2df859b0ffa260c38f8a87049a221c175892c910f39cc4178ef48ecb45fc2778c7509060eb42b689cb075631f42b482190b7e0c2c2cd87ff13061d9413a835b05ca1a84aba841323761dce27183e48d430c74b0c873489c70f0402544a78ada131a1d5c56d06c711ac263430f861e2fec52a8c01094e138a185c4ef22fe0f4c62082ab80a202f447f40518a02263a025d5ed009611ac443404b8ad215b41168c7d0d42012c8fe86f50dfa1b742d795ed187e0e0c10c917f0b7e31d4114860b007e114465d8ae5112e093c1df831d0a8a17ec13b830b01ce03e4145834702ea34c494e87b712060e34713805106c61e3c3d3877307560aac3458e9d1f3e3cac7f3910d0052010c1bc8c10855703bc74f82ab02390c2e61f889706160c748fe86f50dfa16bc146801f019a2ae419c842b00b2074c0ea917f0b7e511c4818ac11312389a481cf9d1d36445c7f2917520711a868fe86f50ada3e52025d1fd0dea1bf461f8c7d0ada45fc114860b007e225c12396190e6a511c8e38283128d00c601893d50096048a322c3c3188118c68738e9d00560e1c2288d1908b20c9488d43438cc6567c62b964f0c3d0c967a393d8824f2b4c0938a61064a2baa093c32b14bd0356352869b01aa18c463a824d0bde1a84322890911220cec09383e681ab17bc4fb80d50c46240c19d94d5068527de8bf89669207093455a86a507ce198c35086450bde1314263864727e219c45f1955c824f1a9435085ef0526538c093464586762e42160c3bf23ed03562f7833b051e27dc33880d5048e240c56840d58bde0cec14789f70ce20b04350869b1ab21914090854f01aa0d040f449f78c8a17bc19d829300361a94a7189f694c7277c4eb82e513a119162f7833b0d421a6c4408671051e1914505c8e50796091c52949f7849a2244a95842507c91066b4693e505ca1062093c01b25da049a481c3bf19e921861fe839882c7003c0b146718d421a6c290451998ee47e2255c6f30ce10966263821a815f0964057442f91322422216d22315250bce05982f2868b3c3c98e962285e714645b0954d068a472a14ad17f05e6282c964421ba2d2240c1218f6c8013298c004821b16c2506c33c421b8ab2174c2ea85bf18fa0f646119329043247fc95b97290aca5bd40068041002a005c24e84a50956519c1c585210db631742289395052a086c217842d00fe15fc91487170e4247bc8f887ff07762184a36954325a2094c7dc4861904e403a217d17f0b7e10bc7668e5f1cfe39b4345825312dd10be265842f0fee21847428e651ce21dee129923a8437086c6bb8d750ef64d4c6c0421b885a38b46cc8dbd0a8e1a2c014821a885b15fc265842d085e484a14ac4ab094a127444b8295153a27dc71b8df51bc236c46ce8a911c512a7624e8e51153e3b547318e9b1d162a461538cc893ef27dc83f900d22ea3eda4fbc02313ee45ec0758a738a8e03ba4fbc02306ee45ec6088547202d1e962f48544801315642ea91ff2aae159400483d9004100262e985d523fe5ca42558521094a4adc00a8041001a5bd42b2855914c60e342df841307ce31f4a3393290db621f433e8219272a29cc00483a90f4a1ea43da87e5109a2a444fb89db2b222b02004ca730d1600248c78ebf201200a41bc80eb02fe1b62539cebd20da3ecc8ba900494c70f2c69684d10041293e2ac8c1d2e51290e236926c944708a49724a019a5201d24f7d4d50bde4744934803b0c4a05941ab93fc93b30e0c1f444dd81ee5172046c481128230a404684a709ba14824b2c2d518621112394c07d00fe1ca23a7c5150a1e336c26042cfa7f20b3a385d17f2492289a32acbad16ce2d741918b80814324e4050897483eb09440fa445d8fa2175a1c0c605021e03ba112c1a512c9013e02792b6834b45fc22e835b034a1d3c0fa8a011682305411242238276029a0fac655018e06945b095630e9e11748bf80b52496556c20f95030e1607d4b22875283eb07d45258a4304da0e020fac1f504462f5454e9592844709b41114655818e2d84ab1874f08ba45fc4f7826d1446293c4ec86550836330a511c6f106320d9a50ac41316ed27be1ad8a4b05da35023a7c1a508ba2b340638b612ac61d3c4f7917f25f255d41718ad88e9f298c1958ad88e170b8498c430596c24b7a112c6ef06ce0bb43c7874f00ca0892102c20514460b3450a420585c60b5c5a841a5834a)) (q (ReplayFast.packedGroup 6 0x31d46f28e1708a2105209bc3d90da21b0c8bf961716c25914333955b07ae55cc2aa86cb0b424dfca648b57169a0f2c05f85bd2a2630042c383d927f22d84aad83d718fa433c6ad95730706104c8bf824f063a31d46f28e1708a212f4619834705f210541d683ab091e11741f7813688bb45fc22e843b04d602b4b698b98891f08648bf9421157e240a21dc8b704d62dd21d6d17f075a10ec2c1845d091e043c58e81cd116d123e8bf8a5104d628e222ec8b504d629da21dd42116a609ac05682d1173910563858bfc87df45fc59e8b1113fe2c8c53886ef2afd0eae1c783aa875b280c5a38b2714ea2c5427a83ee87574d341d4413796622c8409b8b348447029c06d81f1111504feab9813f044509fe394809c84235cb42f6952283ff00049d0411984221d7c56b405b8df2008408c805b0d92158a0a5c0012515046600086f90042199c002c8b1154100060a581190002001411485690ada16fc10c941b007e31d423c848b091e0eb413f8247055607fc94e87cb064f153c91f427fa2fe16fcb2a90371d323e6c88991751fc507fe01f85bf049e07fc8e6827f05564a7463f827d0be50aae74c911322224b14869427f85864a74889910b222244548bc874a83ff528c6af812301e64f4c1938551253a07ec869414b8dfa15b40a5845d02320014114856922fe16fc10c941b18ea28941eb8479091e0f2c1b5925729463174620824703720b0c36c8ba71205052e00086fd000a08a42b48f87210e506c63a8a250916123c81b9257294642148448c5d0372408c161868b05360acc5ac4119800a45fc0014005a836052c1ee811907a608a450383890ada001422e86f5187e57b43e88569000202ac124889714a630e421d81ff2221052ea0d8c230232281c1c4856d000a117437e8c3f0fa215a4000917f04fe0f44238814b2c120e64b2a964884ff000408c8005045215b422e86fd0dea45fc2df82192caa1a8474c8f9b2226434c8ba921e83ff45fc155414b881a09fc21c80cc800b506c2b4856d02321f442ea83d70002281c002849512820f2c1c4841d03fe457c9e48bf50452052c9e98cf1089d07fe1eb800507b200042b6917f03fe2e9c88841ff8002281c24a923722fe15b45d38e99222a426c79381ff222500162ea856d02321f442f483d70ad2001444d8a0b0d590d8e123836a823300042b6917f04323c0ca0d8c2318ea08a46e9845100e240dc7c3804306c6122423b908520fa04641ec824d0d8e30fc6b59507058a511a08cc0eb1ba60094740817f02321c9c1cec70f00cd0d8e0008f032836308c6e982291f0e40dc0388c75210e42241538363210a0eb43458a1e86c711441ee83d108e23a04835907d06ee01fc85b430f87b64212144c02324521c64387806700820e74b57408781aa541a042c37306ea453a028cee71e82012476d40018002506a025cd9507463d4201cd16122a20e9470a4009ae321312000c001083a00241ee847d1772012a004c00123fe1bd420e95ed187e4f9c2d780510ada15a4004803907a6021cb8a80cd0452225c05e8249049a4a74529936b03f64352004c001083a1dca000c051070608b42b685690b7e0d8c30580850baa174c1ec83cb00120c3c63e821918ea08a42288483051200047288f5b01de008c5974001804a000476a91191f824654604947680030094000918d1f6643f407582a7028a221a000c547004a48843fe92890e260eac15381450002019a1d5d17b1d350a266ce8d851c3e38dc7148db110563862042c60b06c6014463e822d0ada15a41448e8d2d6a0f4c1d6846b1882021471183ab1ba90216114856907a63104b5a8451075a15b42df808507563d8c8cc91a3220a462c01280eb0a8e0a9c0a2857f0b3223e408d4085ad6a1144782906d1f1241fc846903906ee03ac1538bef010a09247e843ab87a645fc22e91bb135a1bf405e824d0e6a51fca778283054e4522144c0510c160f94af68c3f0ada15a463a8e17045200fc24183ab259652fc04a85fb05124f5a1d5cc3f043216fc48183ab098a45fca4184bb288e06e4aa243aba2fe457c5d3436380a231f42b68415094e0d8c1d544a7894e3dca20ac0510ada131c241847d23650eae1d58051045a15b41148414894f11f42634415898e1314228847d093a3b4c71a91ab1f7e008c1bc85db01d6010c2188c110f8a40543969491048e451a1d5c05118fa08b42b6917f1d1a0f64b5a83dd07a60eb4af691a108a211ac84591b31c6a3dcc8c984e5235611740128377074a176c07586fd230e13148dd89ad082a4adc2b2849d0cd602f40208fbf086207ac3e287c10e0a1c541da94771a8624ea187c46b29b60c3a185c7470e2e4a1a13ac2471b6901460288483094d01463b1850122fe15a42b683ab09de0eb41168c7d04ea1d8c42f853100a238ac6cf8e39061603ac302811d1b0d01463b295ed0ec608b41d5827509de0eb42b685690d161a446ec8e0b0616117402886fd197101463b184f304ea45fc27783ad0eca0f942718383135a01423b2c569075613bc1d682750706104c1e58c4100a30ebc8bf805111fe1ea43f28a25109a389a3b1d17f09de0eb42b682750706272c374876308260ebc3d487e52b1e24b23b1d17f09de0eb42b683ab04ea0e0c2b48763061611741f286fd1352138c8dd938310991d8e11683ab04ea13bc8bf83ad1b9e) (q (ReplayFast.packedGroup 6 0x27a2022c045071a36a412791eb0c9e0144639814500ce1c4438d827f1cd23aa43218e5a80a301447a1807f1c8d058608e828907ce13bc03b86c32ada2d84ab984130b421b448bf837522fe289c05fd3330b9d012e20f811d05120f9c27780770d86035cab6917f16c255ccaad80350826155436585a10da20584b2285bd043215e42c3824f1bca0c743278829144e571437687e30fbe1f943e78781100617240cb821d02ea04840f188cd2ac623d419c8b57044602fc61380e700960d7ca0981df0f124f3c7578a2c80970a548bf804b05e6349415393d085e71524394827f1ff61c5c390846501ca1ffc59b859d053217949e3404b8a9203bc02582f30e521eac66e8ffb2a7217fc1d183611b150bce71e8e3b0c86392210ec64f052a15248bf8a270d960bcc10e84ed0a361a142ce87fd0e3e1e8413f8cc7100908763658d4b246e4764342859d0fee1ff43a2871f04fe0872179d517040a09ac4e74197852a45fc2de85870c92104c22884bd10c220140cb87a31a4a1c8413f4295805631b40138d70832f152440287990f461e7c3a28721100209fc0cb821d9c7a39246b8821d1c75065e8bf82a716a610ec5858ee90941058620f811d05120f9c27780770d86035cab6917f16c2192401a84130aaa16842da81970e5e058416a8a272d5201349f788ad287a1cfc12385d90a92114468284bd046a21844b1816d1fda2014153930c851301dc20f86c301ae55b48bf8b612ab61b2c36883cd17c623c40cb82d5115a0584a5f924f136905868bf8160832f2d84ab986d122fe0dd203bc41f01ae00d408e85550d961b445b0917f032e01dc81e8e731b8a40b40118289079a23c481c825108be069425e886124f50a268168e73207a0f9c81882890c9e013481581750d1a3372144ce7300fe40f477a92db241901de0cb841f01ae00d408e85550d961b0c5b0807721d23a7c01582892202523439090f50f4659f42108d4b252a558c3848d0680ef065c20f80d7006a04742aa8b6122fe01dc748828907ce3a542bf82950b7a161c668824f1cce0e64ac48d4b0c9e12f472c8cc704a6069214acb6122fe031c397804d1c86307c3468de50e1a3a3a144c41f01ae1b2c368917f11e20a246f287ca80ef065c2a3841f0d86035cab68035023a1b2c3688b6122fe01dc6f48023052a0f34478951321ca1cbc11a868b219650fc1a381c51fb50a565b08de9004645fc1f390dd291a15fc38b87190e4247bc38787ff1bca59148f68f930432432c02183490c9e091c659806680ef065c20f86c301ae2d84ab9955b023a1b2c368802b00ee0ec403f948d07ce1c5c39091f10f461ffc58d9295241a551c26484510d0a146c0f188f50e5e2d5c14a8f1f0746364203bc02b032e107c06b8035023a2d8403b809d0e421e8c94a845108b20bcc1e682891b5a33e2179cded21f20e8c6a590ea80ef107c06b8035023a15545b0917f00ee0a241f387291bda161c2de82510e5e0e8c02690eb1e420e646a590e1097a0692144c41f0d86035cab68b612ab600d408e86cb0da245fc1e68c0b17c623c41e4872f09d208d46a581610e5e08dc1a38cd4832f107c36180d72ada00d408e86cb0da22d848bf90e722363a742a5819700ee01fc03e90ff1fce0f3460588f1046e1cbc1a381fb21ad065e6fb8e9d245239343908d4b0f4618c488641619bca558209bd5bd144d035e75b8035806a161409b80d7067a05741798074826f00d45b0811d026e065c059c0b302c1065e8bf86d12c2e567c5b08555023a1b0c01a8137280a16cc2da85870b0a55b42fe84132d5208d405a957307ce13bc2838473238658245ed834705f2379461996b727460634b0a8c73032e33449518fe2832f45fc51397070fc2203c0cb8d23028a4a8c6df4197815a16a4135884f140904de2c2885102ba161c3528168806b2d848bf86c32c2e155436888a70a8a17b40cb8035026e0f341ed95632ab6336497f403580ea078c01a4197a2fe032406386d2826f45fcb0b8b610aaa0474acf80b50a8a17b400988a70d861b2caad95731ab613a40cb8861161904762aa917f2c2e04dc08e88a718e904762da85870af245fc09b959f16c25914b0b841f0aaa0f64aad83cb07ae3004a1d8d5b2ae608649fc84130d961b441d6831d18ea3794228940518660d1c8ec82f9239e039c08e8ecf222238bc7b68729028a0a2208ec9db1a460eac0bf83ef02390eae6cd8eeb2d62319209bcb6107b21b448bf83cb2ae604dc1bacde5059104de20f86d10d8645fcb0b8b612c8a199c1eb951307b231f4aad8d5b27f20eac09b83ad068e0be418e85551802433c10c8383082616845f685bd2c7607142bc855118ea379470b8291097a039c1ba8b1d116e10ec53589f916160b5c0e6437596c245fc20a8583144e56f4ae487e30f4e0ea41d7837507de3bb476e81ed1ca110561f78415054e43c46fa91171d363f947ce837503d910568c48fc1232a405c76a807f00910eb61ec855522fe093c2c39552826f1b44361917f2c2e2d84b22866707ae544c2aa83d92ab6300409b81bb18fa356cab993f9082616ec5f6801918ea379401f845104be1f2c11a8247003e05b407383ad07de452415390d487df276ca068d2a875b25247038ea5227243540a28bf28757107c36886c322fe585c5b0866707ae0f649fc955b18fa433c20985a117da) (ReplayFast.packedGroup 6 0x47bc1ed87a10fee44441c384f70b39067e02f800100b5050681b804907b2440c02f805b00020f7488991110b8e050488a868b049a02d4a0c89c8828340dc024911307b2440c1e990fb0b8e0f7488896b508a20934672847721a602dc88586910302132c2cd852d0a09041e1d583748093444c74c9037009243bc0a090e3033e3f8c12390d30046041ca46809f21f6060c88883cd2749041e2a483730ab2008c02f87170e321c8438787a3074e0e1c881805b043208a40f88f9b03d6010c03381070e0201fc87d83f710ae4b2a083c45101ce041c09480b6833f008c60994510b7e1c5c8f78de506923e6a0a0c04921de156402f90371d32008c02d82291f3605041238c3b1fc505061f78c7511ce000481b90d318f6067c8818b6f0b8e3ebc893404980923f8c12381d3055605041eb83a52205074e0248fe3048e434c81b8e990046171c8818141033f3a641eb803f079644441c590fb030615fc94387170e4247c43ff946b23da442c23b91148093017c81b8e990b0201f402d8219045201247cd41418746438a02dd28b1be6438c1d383a30282440c87785d300b619e20a0c3a32b9a43ba06cc0d9149609ac3c440d9834a249202bc2291e32156c02b8229042a0afca3780d9037207245b0814126ce070494593a10ae650bc6908337265a035c123819f0c26335206cc55b00ae08a49b38de5069e12b40e481b9265a21ec2d880f103a608540a082390476036427496ed05e20fa490c92c689d3156c2ea841d217a131206cc0d90981074e9b38c7d007a0d3c44689530ae106560c7819503a5139629c83ee807300e471244e3a5fa0fba268d2830d5512fe35583ee894f1bcc15744a1adfe252a247c59f07dd11ceb778e612dae23cc4ac445d8a420c344c0443b9512044450f4423802e4ae2210c1392701105601480251af50fbe2ba80010add023e9f1808e875b44fc345913c87571024206875910a603321bad61726ca15ba1b1ce930b3d0d863a280e50a664f6a140c76d05010d7e1e68d1e869f000478c83378b621be4000856706be306c19b863d12120dec642858b265a48ac2b087ba869b0d3c1a5834d172d05ce0b9821486bf1be42d883370c7a10bc4848c850bd6189219bc567000216c495e8863061208ec6a3430b93da278c4f88c8b13cd0bce1978422852b30dc90e4289805205fc185426387ae446405b83d91d3e20bc1eb83d918ea0f2c88091191d3e446c2bf871723e251ac887846b2229090e0759492816f090c1318f23016e0f5c78e40b79e56090c1318f23016e0f6c72140b78056152412182631e4602dc2df83cd22f63c8205bcb611b2200ac1c1824304c63c8c1d18f1f1e4e15641e694631e4202dca5442438486390c79482631e460a2479583cb1e4201fc2bf8c2318ea364491487170e4247c43ff946b104e0cdc792428984860f9c5b08d911e563c7479482631e460e8c78f8f270ab213441fb822313aa0084b9480ef19f215cc2b786d7097a1a2c25580351375090e79382891e3a3ca479582631e460f3c79082430afe3c742a491f527e61a2c78d823501dd090e3fe87a116c2364430a88050746090c13f8f1e8513098c1ec8f2284c70a2478e82951c86098c1e98f2084c70a2478e82951c865ad41448f1d04c61f6c7934263852a390c1448f1d04c603bc7468f2684c70bcc79484cb084e11441d885fd0bb63cac2bf85470d16098c620835f0b7e00042ca85750ff61924a5b435f8ae615bc25593f484c70a5472182891e3a15342ad826303d63b62179c2891e3a0a541ee8e42852b0a546c8828918463c7214ac2951dea0a2478e8f2b0b8e0f4479492c505e63bd42e3829505123c741e88f29258a3c6c01185470d1650fc1238ee485e73c6c07782351e4d0a5677a809905123c742098f2100fe48a439087ff18ea3cac1f285c70afe1224539859885132d841d38d9084ff1564111426387ba0f4c79487431e4108d63318f19044600044b393108447518c0008d26816f15642288d07094a218405b421d883657220d6c1ad0df647fc37d81ad043a495c0dd8219145e0dac19985730ab21aac3069282843b06b42d782192c89084e92b836b03761c320d6c1ad04322d8434981ad0df6495c0dd8363265906b610c8b610df655b492b836b038a26bc0dc83332516091c96181c71bca49a42b98639106a0b242ac8923185623740d686631e250716ab68424807300e41d38706816f50c4252801717f6199425f40afa3421a348d140538002289422282350df207140008b61029600842ad8121043a18f413f89090cfa014c1068213047202bc13980b71862091c0cc42138c7a156c00082630f764a9c09640538c7a156c000821315ce014c111427f80022d840a580210b6216bc2d593770ba600544f5423580022d840a58021024206e40dd821d1862088c2d8930726ed088e31e86f90ab60004484867d04e6098c3e1421d944a000416a41c5800249a20cbc82905a9058609995d682572d9451a82d11731047634c869f0a41035e44c859e80a3112ca4a9236809700ec3128121025501161d18efa806b02d48bf961716c255cc01a811d0826155436185a122fe035cab6841f00ee0a241f384ef02c2012c6f28829144e571437687e30fca1e9c40183a9075e17241c68045045e161c0e282470b7a4c5c3978235009a05b47f690b1054e)))) (q (q (ReplayFast.packedGroup 6 0x5aca048339020a2f9c5be865502c6515417193eb0f1e1cc445c86e32aea2f745ea841301491b8eac98a4a8daf454c6518fa8840f081c9de4399894a0e620e9c68503a51b5619889f28da71e9432f83ee8d9f1bec28e46c7a5be50748b746b9806a5a2235bc8fb208d1a86ab093788d3f48dc9119495244d16e620783cf08210b6616c8904848309043e392308aa716d475b85b9114d076692f81d883bb0cac95740fd92aa077457b86a114ca1a7c58385532ada1bec07e96ab15b91a860ee8af7067e07743ad8af68d3f07742e68af683bb1a8457e869f15b9043612087e1101e49743ef87d30a020cbc37281dd19f619ac54d934b26be04348da917a818b078c0e180c3018a48540d046a18aa61a842a98add171257bc5328121160d1a861718adc8d3f154c37882e316c206140598a6483b3076427a94728c9f18dc2fd420d801a005410688968c8724e4b3b89428c7347044cb463196ea09ac58541f5a2fe07d46ef460d90fa1bdc92145ffa7c6205a16cc28d05b20c0a12cc45104b117d620d8928806334ec01845f396b229ec4678b4a864f4d0411c83268bd745fc44e8a5b021e09a22f2ccab21a5176616a8048837b29740de4423a2fe28f4555810f16d90e661cc839b0a76108a2e7c6c10d9212fa293c2d112510a7e2ee829f0d1a3e3a0efc1df0a4e497c62145c985be232a2decb7b15022e0433586e3117d16ee2568c5889f3273c112416189f21adc0b045af8d32146a0cbc197088907ae0f593c0875b0eb48a045a985523bca2cec8d91761165614f87848b0f0fdc1f34583804e0e1a2bac67f188913ee19884fa8abb008c3d5451f8eba4f2226ec6e724a108c60068230895b067c59c44a78c3a129a23dc55d10c110d623a84dc87c3006c36743678dde0d9a06ec1c901b90b668bf84ac809711ec02541878a2631820b8c64905b104ee0ed8186826300ec09840fb82e24db206ec1b901f5032620989af01770ef421e884322560e2405d83e0814b30bc064813b014a078c44180dc857b06e40e488aa81fb255c50a82bd14ce03f45848435230a2bb221ac2bd01fa10d4199875b12ad10d62c3858281fb255c21a833b0b0e2c1415e8a670b9a2be428f859504d62d84567827b2a0601ac2ba80fd2ab60cacb108f1a8b2b147c2e68af90b0e4e7c582451f8b9a111221ac957086a2bfc57682bd14ce17344fa92f715f110d6576843515f217344ab4435857a299c4fa835b0b0e1de4289806b088a15d436a851f016e2c045638709086a19d401d8c50857b16a457c859d0b2a048415e89be8b532acc4ab459d8b0e34a45828af9194e09ac6238ace857b0af457c4599865a26fa2cac95722fe106c58242bd857a2c222c3d17f12ad160e5338af916123df419792cd160a299c57c8b0913ea160c2e392e70399160e5828a6715f22c244fa8f7d065e076435c8f988aeb27d4b1e8a668ae3404c843415182a242122b7c41b131915b64ef82e3155915a621289af0101158e48988348ac32ba43598ae28a9b107ca5f45338c7a2192298cb6b16e21a5c53f42b98c1e093a133c309034715ac602408d83461092005c00b03fe35e2005c5bf001636d46f4802b182637da005cde9004200042df82471bce37dc13385d50ba619e44588df924361ff43d09295001648348488df500b6023405b42679b8a091c6f38d6b000245fc2988939125e099c4988237143a0ae2298c001048e379c0be9269016d14b643186668a0b18f444b44ed898a0122256c5b10b5e5792243d39d21d1105e30e851309550c9698883ee85ef4a7402442f18ed2020215fc425078210420d1c0cd0345064623b865718de488c30780d50be9020683a808118fa121c1788081057e015623494330a7612b4a188055032102061788e1701010afe17b832501033bfc20b800104523e148198081057d012e07b804a864b2d8420b800118fa414c178846f20ee379419290331f0a41ec22f853109da020480f82b316a1012e2f6804a890f2d846e5441785e2385c1788b611b96105c1d5c0212b990bde70b82f196c20eac17b907b0906198c33c83ab05ee41ec2438eff2066120c114800101020bc217bc5fd0756141417b8eff090214b2298d03300760a6c0f993ad203e0004040452d99ca0fa2282d0730bb60eac2288b611b9e121423e8eff20ee00940759033054e051408d9289102220b483c43ab875641ec83985051dfe00ec63a905308b241e46728e7d252a1e64072852d170e407a296d03314924eb47c24505875631d417b44f78cc60004b31946287570eac1c18b6104fe372a040d03316c2372c27690530ab22d8411183ef246e373c83d86490cca41cc17b80270a9611642ed8eff007603d49e591d5181e0be414b853f24b216f483483eb0102184415288212086091c7e640818102414a276c8a31b9630cc274c55909590eae63a905285ef414c8398b611b9e41ec2a582f71b960d862ac83ee85ef192446f903285e30afc1148f84857f407c14c80e904320acc1168dcf000200940a283610e4a1df408d82f708a2192463a964685571144a8792c91ce904de513841b026d085603a9517016d074e31395f101dd067e15282a301dd050610280d91bbe0b445cd404980922d846f940498282438c9d28049049245cc8898fe30b02067c6f29037146e05048718549004e01243b3923b0eae) (ReplayFast.packedGroup 6 0x29c5bb4057a74207fc0538057049a39aa02bcc2307ba0024024824d0006060405e83d3040e015c1b085ff08320872103c56b2d6a229c2a78311283906060248071210a411c7818181054602f44e840a783fe029a0a3c6fb0dee323a053c007014e03e61268384814f02f400380a7016a00240248207028e0cf412680f91cde507435b8f0303020c3a19ec009009208b416a40f98012012416a83d9049a1b1c2a7833c814f1dfc41494950bde03e40e4813d285e029c21288910b71081e003800900920b3410383d9049237943bf8829292a17bc07c813d285e20d40538643005e4b7a103c00900920b3400386590cbe114c3078de50efe50b41038c6288a737940048049059a001c2298b611ac245da229c77f0bde196432f88ad17c607c452642cd859a29fc4e882d714f50b3622989d7059a274a229c2e305a22a3215cc00705720cf65b08de5000e196432f80090ad607c4a2588ad285a1e94453838b0bda17bc01a833d07fa470a19ecbdb0c261b1a003c147001201242729617191e04844b38a2f169e001c0cacea300af3d9c53182eb0ad9001eb0b84e5191e2d3c51789672cca0fbc2ad9635028e002402483d9092609240038056828f114c0a383ef0ab600240248c8f145e065494e41478012196423686590cbe33940a38be3067a05720a3c147048e49a42b5804b275a57f432c865f08a600ec00488ad285a1e94453863f006a11eca1d80750d4234e43634147a4d215ac02593ad2bfa196432f8ce5007650ec004804918f6093c30783430a5a50b44f78a97006a11ec545814717b511b6090940500e9114ea1d8f46832b0654a838121294506561b693d308a6048494d4059832a016490a4453aa0e515c02b4433801213941c584770965102e36096a087bf002402443438ad6197c004860f18350c463078c330efe07049c98c6284ff19645138c330efe50b40e08c630c1e4e4a11acf4d2251088e2728673106d087689d8f61256206041ee919a840f0c443554091ad1a340c4d986d50815015e6b1929c8013198c2728a43046a000464480570012024410e8e6104fe1312048c223148608d400086630ab6015c1a1961709ca2ad41038265084a070c04883df079232a4647421d8012290c11a80011912198c26384e500ae17f4219821d137a4fc44528d3112ba0724317864d08262eba10ec4330dd2198c02b823500020024b2785fd0c5a504440e87e70c425b5c09086432d521f3410e89a48867198c2628663046a00046448a4309ca09fe45281b9046a00043318877191d002611a8009013208b411a800100ae0d0c55a83e707d2109464483fb0cc6585c15f822303e246fa004c27f0446155c52182350002322433180572c2e104c00489ae84ff09fc52182350002322433180570686585c2728ab507be1094208834983922294262427f846a00046448ab501020f3c73b8e79045a28aa11acab516c2198c33c4077883e0f2202bc05722fe4ee202bc0b522fe32245b086632d12088cb0b8343046a4f6464784e3083e55cc2ad824f090611b468281f12d6e10cca5f400b9c1a05147a24005852a00146f7827f1bd1001614a800b00ae35e46fb916f000a00042ac83ef1bd237146f28da5069201dc1fe8424869300ac602886308a236d44028751069100162ac83ef0ae6174c002802080170a5402b86630446139429d85550c3e002c6fb4295956a0122005c00b07cd015e9d08de900ae37dc1268ce51b8a379c30a88050f3a1fe414a8df50d22551c47e8ded0b8e0f3c6f7429587aa0f6c6f688671bdd015e024845109ed002e1e58de90a9235e41e68df5052a55243d187210016015c04f429588a611846f8804b016d015e6bc81830a65002e6e283cf1af2002c0158549070636d42c080570a06369202bc55b00ae0a542a285ef0da61b441638900852b156c2c48585106e123cb1a916e801700ac2a483830b7e175400580210ba617a40ba855b052a4b2c6da427f8742012413f8dea8a67091c6f3428981d60a22009c04911ce04845178533002616b4299812116c228bc00986b90345004e5b0917f0de60b5496185eb0c7a34d4333807500261564b0a453391ce28bc036814f0ad6048432196d72dde045ca0e80750a6618f475b9525112a54a499396148b5b28bc37986670c7a0c243548eb700020934123851d0956163ca0e83cd16dd16ae05a842483bf18f495a406d80da077c50e88d280e7014c02b406d83be5c3c2d5806d000245fc2d682232a260f7403945ab8bae16ac00093488baf077cb8745ab8ace077c37a970f0b56004c28e442f913220da036c1df0dea175c2d585ad00da004e00983ee80db077c37a85d723fa0004b0088db18ea45fc01083e300da54aa19fc057058d077e0c280011e3106162e986f50002226421780d7066e2d8441b86a7256a0f5c010416b912a19c20b3c35b0f1234e4052893d0dda28bc4dd850100ea31a44bc816702da077c199899482cf24f4198897882c74b5433340a5814a26da070c0751a9202da052c0a5149617343ad8be7067e2df455b93f92d562f92052ca4b178202945f080e117ce1bc40908ab709ea1e2c5be40e182c602945f08bc114962df419693eb0f261cdc27d8ab701c2564c5ea41639782292c1718b7c814b2df40528ab71782292c17186f10309029605a8bc11496078c46681670a1e)) (q (ReplayFast.packedGroup 6 0x2cc228841f0706104c8bf8649097a00d413788450a5637943f187eb0ea61e9c1d783a9015a55d418e82a92b7214bc266826b14f102b614a88b5015a33f474d90fd02ee050c2ae83f10e75019e04d83d907ae2d84aad90cf026e31d40598ab5083e0e0c209917f04864a7425e803504de211429587e30f4e019c0b882cd02560ea41b188eb071e0d1c5e486d5147105c61d783a904422bca033c3d7026e2ad404d929d04de090c0b88413026e21343f288030fc61e9c63a841f070612f401a827103fa019c1d441fda2fe07f2138c137006a31d425e824306ba026c1eb841f16c2104c15c9351048e09c215cc2d705c645fc3184171882604dc42687e30f4e385c1eb83cb07b22d84aad84e718ea02cc20f838322fe05c455f89db158200d46f2826b05ae0ea425e8753164e0e3c5914243813604dc70b83d707960f645b0955b09ce31d40598451156a104c1218171052a26fc18e86af04390a566958bcb04df12ac94542439d0637548368f05211a41fc0a282a701d62fca0e2c0b7206a39cc8189039005207120d4c3d916c2556c09b8e17083e079c9fc81a9009e13941a441c58afe0dc4a464137826e01220d5c55326a104de5b0809b044600fc1ec957307ae0f2c20f841322fe090c09b836114460fbcb5b855705fe07143ad85cd0dba1afc2758333048e2ca47dd89db15820bac13f413796c24fe41eb81ab006a04dc8bf809b108a088c01f83d904860b346f283cb2ab615ac60096a907161144ab98383082614ac3f187a707520e34b60829506120ae48ec824f1d460c5c117970d03f62fdc137914285731dc4a5184a8852b45fc41b82b91d260d1a137d6a90046104c8bf8abf13b617142958d2b0fbe0b5c1358781163e2cac0bc8a6c844745fc108c03503fb37943a941ab81360b3c16a409b87b22d848bf8de52ae630ca033d17f148a2164b3a89fe8047026c1eb83d916c200d410895730486008c9fc813700ce31f41b1917f1bca30cc166834718f1019e1eb80350422008c03381378ad612ac1118b5e80cf008c5b083d92ae60f5c04d8243006a107c9fc96a922fe37943a98c3328420b348bf91af026e14040fe402396c20f64ab994e701360f2c51183ef06c2155c91991831c62464476896af1f7a008c03f809d0e2e1c643a2870f0356019c16f8ce88487556c059941f1ab5084601a94e7083e45fc6248913048645fc07e87530421090ea73917f01fa104c2e588070fce107c42689c084232b2cae8889c81370a541eb83d907962d846fb90ff1d3a008c0248c7d00fe445c05b8c9f02fe026c38b91f10f7a385c121910c83fb16942d38b3e8163078cab180b1038606820b2c63b04210066069801882ab0004a7e8a0123f607ec85282f117bd03b60b28316806300c40018c7d227605548f480ed0d1e466a0aad1e901da50ec057914081db47a489d943b233e50ec3578049054a308cb448982815f30b40574031800600c4a1d8c7d18ea1144245847902aa467c8cb85db048e03b20aac649144500c60018155006103b68cf919b233a208c80540318102093463e8b6f1d8600c4b868c7d232e0de47da803d1c42091c021919d2016094c0f681fd01da0ac434a90c082ab539c001400b80fa0554aa140038016000c13793bd1bca5bb41b0426f8006002c13785592dea15ca137c2290006002c2ac93bd0f96153c0f882971cde0fbc12482471a36448433081af870a07ea005d0df00062d84005958d0755002e005826f22b9002e1148fa900022ddc04096d70016091c2848ff280170e141b5836908162e9a001c08116ee06bc001800b16c254bc86f826f24a9002e5b08021000606bc9b3800d03e6000e116800121be0db4694952f04de2ddc48d800b000633ca1b6c1af16ee0204b6b952f04df2ddc0049161054e0a9414d8f45224242ac00180f52bfe0fa20d7cb770102437c0d7826f1c1a088486f92690016245a137c033035f437c9f18251229a020410c81f1045208b47d487cb064e383402181af0e9a1d2438987550ec209bc1248ce104be20d413086d7038629a2137cb770102498c033826f05ae0b8c4b8433f88ca14d210eca8704390b1619f82c4867b4c3c153829b1de50c4616b8b4b16160c3e191826b137d0aee8bf884484ff01ac8bf8a57165234f416f958f0b4e2d2c2f987df0c96505a134c2470d5d08760cd82bb1511072e5c5826b162d060650b89f90f72284a099c451007601d40948b87024203c4b688181039626f409994cb186250720e5c18108a201d409096d100763c2c6d68b8718aa2a0c2f3895d283a3e920c0cd3108a201d409096d11cc21b7c01d8b87022645acb08895d242226f20b1c6770676329207cc6391325038e3798162819f53fc22880e3070a11440af80490eb6033c1b583690d8206e40f88ba7058e35941ab9222819f35ac06740e3a55601d2067c3850aed029e134917f1ed1021e06486d8805f00bc004804901f2021c1b6824d0eb62e9a043c0872e12541a02bc53d04c100be004802f00ae07fc053804905aa2d845f58197292a17bc071813d106a053c9d1402f80ae07fc004804919ca00bc94e9617191e1394b3289671ac62d3c34f8492805f06040ff8ce500ae029c00480490cbe15ac017821d049a09fa017ce6f04c2097c2da80cf0392072c01793aa843b2d84004841b040f0204afc96688303) (q (ReplayFast.packedGroup 6 0x24062802324b645fc5d9809d1d0a48343d187151bca395ca3b8e72813b027403f872920de41c419f824720810276650809d03ee423a062c02316c2363477c8e3f1e0e3bf403f8ca1074600245d98efa815b01bc01180b524b6003c277841320d63a0484390570f561524045c0ad22f501be0078075091a00eca1c8123009a10e43848d5f29460214b5480b516c255cc037841f009201dc1cd802316c22a2c7198007010a104c4b2829b0a320c2415d85fb056e22dc15c818080ef02142768519253901be01d8123001e01d402684390e12008c5b093a2801f02d401183e7011602d45b0955b2ae6021400781e32ac630bc0d088f5018603141e4803b003e234400a84c70a320bda00ac8ad24d1003e05a806f0a76003c2a6807727ae0054a268397041e0fb200acb612ab6001c042801480ef2d8405a95730ab60b2200ac68123b25c92007c06f0a7602d41278085000e0d1c0078daf27ae238c5b09573234e07cc00680b516c255cc9b382c8801f01bc29d88e3016a022c03b800f03e603845b08d5f00360214003824f068e0c7429d96a92ae6008c209917f083e04ac00a8499089e12f425286ff0d56355494e80b721ea476c6688e4d0d162afc0bf8a7910122aba00ac01b002a113409ed2b710a904ae04280230922086c2b584e12c7e0852070c08b00ee003c0f9800700de14ec2b5862080df022c05a8b612ab6001c042854500de17b46fe854d251e093a037c08b016a15145b0955b000e0214011806f249e1534127834706365814853406f811602d403a83b116c2556c00380850046104c037824f0f660d1c18d960501f6291c27885bd034a09440708147207101be2a2807516c2556c00380850046091c10e813d289a07ec128816d025601bc0d284fd09fe2c0c4f0413d80ea001c04280230cf608dc18b960501f6291c09280e0825701d4042816d2c7e545a045c0b50046022c1f341279baa02c678281452071022e05a853f01160adc05882f9047e19fc5b0955b0aa246e418e83392d66001c8bf808517c61bfc2c283b10a7e001c0118413083e0f0c095813d05564c6c09384f10b7a051e84682a71e0904f60ae837d0926370c2db9264825720dc01180e1024f126c095849881c3001c042802322fe49f452381a5014a530c1359517154a04ec5df40b18a7e022c15b8539016a2d84aad9573000e0214011917f0162093c1a381f103c6558c61781a111ea030c06286250a323c2c95b83e70e4616242478d0125be03560a0916e816302d4011929e811749a405a8007010a008c5b080b103e6022c1a383e70b1a093a045c011001a14fc29c8b61016a556cab9823f0aa2238c9c5829080df008c5b0917f02da4124703839521aa051406c4007800e01bc011881a80df001c04281212d52049c209917f0c3a185c03a808b0b42221406a80b701c208542f5806e81ab049c30b808b110a001c0428b6122fe0b540a380d5112a04f467193ef032d051e16a86d12c6e157c5f5408b824e001c042808b0c7a196c2ec408b8242049c30e86f3000e008c338852119c619cc33a86770b5e022c45887528117022c9904007824e001c30e8146827f04fc25c4007824e45fc003413f96c204fa093cb61024e04f40a981210046144cb0d818725aa126419d965c824f054c0938121010a05dc94e4153824e02140e28153253a145c16a4153838a054c0d486f302c6199c0b884c0835307140a98127024201d4042802316c21114270813d058e079c911844b24fa06a445d41e7898e057a0e2c127024201d4042802316c20cec0e2929d09c204f40f392d52cba291a0f3c127010a071494e844504b62d8409e84e10676048403a802303ce190432384c304663ff451193d283cf1a8c16380a3085907160e2869d063a049c0908075010a008c20980351a9e1a8c16a94870c6e0adc00989bf25e907163798127010a45fc96a86670982071425582d4838b52542558912824f107c09341a9aa4a48440f88abc824f45fc0d4924d024e05dc2bb4127810a49342098127063a0712093d24d03520214209917f0d5e586c98b84ef00ea038410a80b710e2209492385eb26d2049a0d4c1a902420214011841322fe02d468283e701c201d410a84ef016e20941359247034a0c7487080490a2e095a0d4c1a9079a09a20d4c3cd0d5e0cec18e84ab02420214209917f0b5613b40fc916503520716aba821483532d8425584ed02421a140118187092202dca1b84a518e6334487a8e4d23b6151ca1f885d05423f5a0c3cb61016a55cc28992d5004605dc20f87090076048c0c392b70f6d05de25386f30046107c05a851327c2544c00d8d5f09a504f609e8420828f00d40d140db8b4a2d92042d3f922fe15dc8bf875b2ada00d4b2783ef09c6051c2ac855b049a55b43608b612ae6079c06d8bd10b9a1d6c01182471a520ccc0f8828f1116039c3db80491652021403a8177151638ccb0a829b2be210ea0bbc075009255b436e802316c2104c2e8827f0f5e5852042c571004602145b0845109220f3496f8bd30e5232847078ff703da3eaa0b8c41f03f104de8bf89dd14b2073451e412b897a4992056c5a5017d026e5c78096804704dc63e81a916c20f64ab981371c2e008c262806789ca0d84452402387960f641eb8023026e385c03381c5156a098c05b809b16c2556c86784e718ea) (ReplayFast.packedGroup 6 0x18c0458b61016a55cc065924700ca02148bf89d1150a0b341b3826b059245dc1018a6a80cb018c00784ef0826001c065924700de00640b680852d5245fc42285290fbe1ed4070808b083e324441881b300ca141c9ad809b014e00d42ba82471b5e48dc02882852a4a082a032c00722fe146c5c58a1916e6072c9a192e7046e2e0c25e81aa80c70214003806f0032038405a841f2d52003c2778b612ae6104c8bf80630a0e211429487df0fc21ed43e9925d00ca29fc2988b6516d6109c8be831d049e08dc58787b926e6597c5b44065810a5aa4209800f09de001c8bf88450a521f8492e87df0f6a1f8c398808b00de02d400c80630a0e0194070841f16c255cc0418bcd155e2eec8be957f029a0c741898afb062a2cec3dc937317920e341bf80fe8107003c0378019004602d4042800700c6141cb54841309de45fc42285290fbe1f4c228809d01f62aa421384690cd6135c26a8e4f1ede3d240418ca081f70214b548413001e13bc003917f108a14a43ef87b500de006407080b5083e2d84ab9809d154603ec04d8a6e81f71ee49b9965f154d0276007806f0116006405a8065010a5aa420984ef000e45fc42285290fc249743f1873100c6141c5b095732afe13ec0a68b9f15ea0b2412d88d280c70214b548413001e13bc003917f108a14a43f0925d0fbe1ed4037808b0032019420f809d03ea06940928aa5176a23bc4768bc526e620c40c581090fde0e4c0ab80630e0648a204ec00f00de022c00c80b500ca0214b5484ef000e146c07080fb084e107c5b09573013a2dc45b281d30206026c0534103810a001c8bf8845006a4da42ba8b0f0f722da422088ac813b0214b548413000e45fc42285290fc61f2439891ad2dce2abc0a6809c81c30d1c0fd816c813b001c042824115f61b345d2409791a60b22032c0852d5213bc003841322fe2844b4b8a4113ae28f40b686e10a5204ec1a387e314761f24283935b0f12109c9184019811602d4003808500462d84209809d0256114400c85eb012e01945088a4113ae56ac516809b806a4da2032c09b00ca38c47078d832ace387204dca61021e2b5204bc00f09de025c003808504da133c00784ef16c202d4ab98085082645fc9238de5032d025e04296a9000e104c8bf80fd0846211429487eb0f2a025c923933b05c2286a04bc00722fe59fc06540198256022c04296a9001e13bc003841322fe006404d8097108a14a43f58795018e141c0708a8527d62b12070c007010a45fc0878b1d021a072a063c0b516c255cc0038085082645fc50d813713ba29645138bcf2b5630c4a928a31050a07c47c8409b810a04ac05a802316c231ccb54800f09de001c209917f108a14a43ef87e10f6a1f4c407809b018e5a5c4eb808510ea001c5208873142245fc42284ef0826107c2838a3514764ea49b9866b0d2e502c1da83b307260e448da94ac818f0214b548413001e13bc003917f108a14a43ef87d3025602745b080b52ae6107c28380c7021e14c45b284270f7212dc5b440c7810a5aa4209800f09de001c8bf88450a521f7c3da8aa30f724dcc553838d027d026e58789fd021e29ba04bc085000e0064045826b018e04ac04e80b500de107c0708347000e02148bf80350aea026c04b88ad191d026e01a857516c2556cab98085004645fc24b8247013607c4469923f246e0c6c2b58d3f141213b2070c06f16c202d4ab98023049e2f6c4698559256e0fbc1a197290592179400b8791052216ec4fc40c7ad02194204bcbab0c321bfa00cc12b013a01bc05a8b612ab655cc01180c703e2222421b881500320384081801f0472025a070c0c7111207c421f80e08257022c0078007010a45fc28d95171a9209b413584f9034a031c0de81f11112212c070c0350ed50276045800f016a2d84aad8007010a45fc04e84c10a36545c6a4826d04d613e40d280c7037a222429d9144813b088c04280b5001e107c23f809d01162d84ab985eb015a2d8400380850046569401a88d30cca0d8c164834703f624147f68cd504024282056c5592e5212f41f7409d811602148bf80ad013a003c05a802308d211fc756850700463ac4759854716c235f400380851d22051415388df142228640db950513a1027605a802316c231cc045800f000e021404e91590012456c070846922aa483c88f834705f24a8c1238ff081c302148bf80adaa2e3524135821109f10276011809d015a00248b840ad813a2d840118e13011601bc04296a9001e13bc05a800722fe439c0a28221054e27945088a1f13a2286c0f887f1065e09ac54d8235141e27e450c82471b5e21049ad409d80fe02d40118b6118e6003c00380850afe523438b91f10776132428d845108d211fc04e91671936448c1a3824705f231947fa409d80462d84639948d0e2e01fc1bb917f01d6027470a8de5298e3eb204ec0eb00462d84639948d0e3a200438b87bd0afe001c04285471936176c218849d098a192477482a7013a091c865409d849e0d1c17c8c651fb5022e037800f016a001c042802324b602b4062808b20a239dc82d807f0afe523438b91f10776132428d846908fe415482e920f207e0d1c12382f918ca3f22045c413001e13bc05a806f0046496c5b0809d1aee375c9028dcd01161eaa04ec0b500de02b41d180c50046496c00480e11cf2419c232809c81c3))))) (q (q (q (ReplayFast.packedGroup 6 0x30fc5ca8ae681ab03f46f289068197077c573407980f201ee7008dc70b8e382203cc07900f6379c49b800101be25fc293898d02622694171892880f749a403cc0cb01f637ec4b180db02da382c23280d507aa03ec6fd89631c1605b42328e091c02483406a83b10f461c8406d84ef180635ec6e385c728a2328404f947d1b6e01ec03c817b0af215f4081873b0fb2494c4a88e030bf2347cb0280ff11221564b6d41039c12382c0b68e0101f637ec906879d0ff2036c4b184650f3203546e385c70b361a24a3e857d0af615e46bd8ca100f60ec43de84ef180604bc07f8e0315be1dd424f84d90faa1fca07fc5f902020274b0284691a7e1f5a06ace091c0237ec06a8dfe81f7036c704816d1c02371c2e383dd1af610541e88dff22f6151c1258e0a81b738247008e0701b637ec01f8dc701f6171c70180ff07a637fc26593a10452369c124877b1b6d03ee06d8dfb007e3824700816d1b8e171c07d80ffa5ae069c06f8943000207ca07dcde71c0e382407d8e0b0d5e1a2c153928b00022e4a07dd3a10cae31bc0c8944a81b738247008e0702da0e0c4b1846107d2371c2e39125049236da06ac8671b8d032e0048e04818f120c31140c59ca23a6c0a28d848187106c51340bf840a1e245cd82d116cd02d62ef85e30fd902ce22b8288815f10949de96d6814f4e5c937409d8b2e0f8a04dc0af0759025e5b0809700021a4a04bcb6100025bb4945867880ab00241a78033800200cc349401996c2026c7648055045200647258d7f1d2e0a9c04e81d10101015602a809b1d91015604b80551d862d846bf83a31d6a1564274882907dd015672e805516c235fa02ac097013a3a5c00c8e4b014e3a2402a92371d81029e1538c2480ab3a5c00c8e4b012e152c46f8649014d006604b838316c235fc76180091d9201549d680971d2e3b0c0048ec90a962d846bf803b07060084059879f10020e8c75a84e906c220a4324866519ee3a2407a8c0f051a0a5c00c40b396c2025c76180091d92152c2c18d7e814f0d840a4409d96c2027202ac45f04aa3b1402a8148813b3b0c6bf8e97028a392c04e92691d86026c6bf8e97028a392c76480df014e53d475082a5010200ec74b8ea106ba02cc04b8383288209545b340b380764aacb848154814f276404b409d812e0e0c488409b80123b0a04bcec300623aac7258ab51d563b246118d7f007e025c1c58e970c16385c22882a7028a3b1476085db01d6046c9448811105a3b1a04bc025184635fa045c5a30fe9021600b8853073d020e2098389020e26ba03bc98309e625f2032d545068d018e14882e9191901466b59545048e5d02027d28b0041011e11b8ba10f1900d60f88203064d008e00394dc801f2d840074019a4b20f8a007c0b501be001e05a800f006a18ec2ab9399001e00d432e802316c245bc00780350c7a18dc00c91d516c2556c32e86590da21b243148007010a008c209917f05aa289c456884500c62a2c0c68e33056e15442e0829b069a504c58e95c90d0e4c2a00cc00f006a197432c863d00321b44364808500462d848bf849702be06941288082806b173c0074019816a003c8bf85570ae6003c00c863d246e197431d8b612ab617c436486c1000e021401188ad0aa200d41a381fb17b6107c4874035801e1b443608b6101664dec2234019801e34cc00c8b61010a4dc4007955b2ae617c43688023006a4a743238229058647cc0289265244615d48dc96b309b500d6007802316c245bc25784ec8033003c2f880070cb21882007c0350032003c05a81e316c2143c28a8077098e167c26080651bc6001cab9955b185e013c33289b10d0615e4460831d2ac6030c397874f121a2dfc42a927d084e19a400483cd02ea13bc0428023082645fc0238a27011642b406280bf137e0a9c06d4047804620cc5b080b71c9a334487a8c73013e1ca42a387170e421e8c9069093008e3e4a045c007010a104c8bf8141108a148c3f187df0fc21cc43c087d3101e022c30493cf235a230c967408b810a001c8bf88450826148c3ef87d3144e2c74045826b062227e2045cb6b2c062d6a03bc019001e143c28a800722fe022c29080771bc613442b9826707dd01de00c800f016a078c5b08515265e556cab98c2f009e04fcab180c311ea00ec1848076811700640f18b61016a556cab98c2f009e04fc00785152ac6030c47a8007010a008c8bf86bf0dfe197c045803b18ee067478591c517b619540248e33193a018c1ae82a511d5022e5b080b52ae6001c8bf80850dfe022c16380191bc61afc36e81e32ab630bc027813f001e143c28a872f09de008c20980632c2a2a2c8b78299144e0504a098181163a0c4417a408b96c202d4aad801903c6001c8bf80850dfe197cab98c2f009e04fc39780231ffa025c003917f010a1bfc35f801903c62d8405a955b2ae630bc027800f0a2a1cbc011808381aa018a037c53b0ab652ba032c019001e02d45b085152ab655cc617803b033a04a412784430b16005200cc00f079a0062031c59f25bd00660318085000e01bc00c80e1011645fc032809b01065a0c123816c810701bc00c8085000e0384209800f09de022c031806501365aa48bf88450a521fac3ca80b5049e0c749238a8f05c622740f880c704d628244fd88d31499019604296a90826003c277800722fe211429487eb0f2a) (ReplayFast.packedGroup 6 0x5b4090861d04e101b609780bf0c2e01b44408885112216842778047024217f40b080a102764fdc16682e3104902861488113065605ec5db80a10352069437685252afe03043f187df027e54e43e487b5071a119c1f9842707624d6ca4180ff015d05863528384825f02fc0908131065628bc08140bf83ce02fc0908152817f185c0368881110a22442d086d109de011c2fe811103ae05c40bb81b306a2030460685250dda1f8c3ef95390f9e1f243e9838d08ce109c28680db2cb6058409784bb03e901b634c8836808f059c37982890c3a01b448480bf02ce011c144c6171122059c379828909de1ab430e806d110a22041348285052a0c744df42958c3a01b40c342898c3a01b430b8885110209a44488289050a0b1a144c61d0242064430e806d05120cac0c342898c3a082a13fc617110210ba0b3c61d0416187413f806d80da059a13fc6770d3618740908075051209fc149c27102d90a2603a831284ff0c7c1958a9881a70e34069826b01f2095c47488c683a711440e9427384ca293a118c017046109965f683608147028c008425d85b2309a110ce1b1fa5077e2378448839714fc16041ad8a7219120cbcb8f057d062e20d8136830b37d47088e291c6e37843b78db082bf099c1598605049503fe21480fe808b36340228ef8829f3c4c8849097054202da096c18b05d6082a08cc3bd113d03f6159825504ce025e36a82cc80ab104cb89824080a709fc18882e305a204fa018c241018e00c41c1952e802300cc2bb800d801a00440a786fb035a0a2407e815f00a6043c0eb8a2f06d60a5419986e103961404b6e878680a70034008814f035a34e40ef404786fa0122008c05500221bec109401180aa153c02380530da21554008942d114e0b5403a805b84e202da029c00d00aa098413281c9032e0c6a008d269001a09b40e381f30022014c11b8247052616ea023c00d00aa011c136801d00b60b9c16d819717d61f7408c405b80aa016c0dd809704c9016e0068055008e016c3bf8829023307240e388aa80b7015402d8261012f0034b22405b80b6199402a8047001a0c5c181825d1209016e02d80551d6e098413281c30376072435a85d880b7015400682cf0392065c1ef4055801a3792029c1c70ac5003637c8097030a014c19b865d0ace174c2cf867d16c2052c010805b04e60154006824724d216ec0f1405b8ba61b6c99687bb254e2602029c0970ba62d842b386f90232025c00685d300aa2d840c284130df20c2428e88d712124ad401083cb23fe15d42c7830b045e016c02981df0ac20b4456441198cba052c36d81190041003637c80970ba600cc19b81850ace19745b0814b00421b6c0d681f3001a00441f6812d18620b140dc8073044201940fd80068637053c11b831703e600440e38292862f09b4934824707be16ea18ac11702d90c4ea8b8ba902d9003e0078266855b0ab4102407984aa0b3415982670702092a007c00f00f101de00780768107003c0414311801e12d2043c00f010d04ce007813281f3003c07c4207801e081a048c00f0121059e007816685ff003c2fa40c9801e032217ac00f0ad10bc6007856e811b003c04642bf801e0afa174c00f08e50b8600784a085bf003c36c42dd801e1da2050c00f01410b5e0079378859f003c1aa42cd801e190a163c00f0f050b0e007941c8577003c71342b9801e449a15bc00f22d90ace00796d08557003c31a4295801e418a148c00f05b90a3e00787348513003c92a4285801e26aa13fc00f1a6d09c60078c6884df003c479401d801e0072136c00f1aa5053e007814e84d7003c4ae4269801e5bba133c00f2dad096e007965484af003c4de4255801e59a2125c00f1cc1090e0078ba68483003c4d7423f801e212211ac00f108d07a600781e88467003c4924223801e24a210dc00f12bd0856007883a8423003c41c420f801e20fa105c00f12f10816007897283fb003c4c141f9801e25d20fbc00f12e107d6007897a83cf003c48d41e3801e252a0efc00f125d074600789848397003c4a741c5801e247a0dec00f12d106de00789308367003c4ad41ab801e25ba0d4c00f12c10696007899c8343003c4964191801e24f20c6c00f1375062e00789b8830f003c4cf4181801e26520bdc00f134905de007897682e3003c4bf415f801e245a0aec00f1315055e007891882ab003c4b64153801e24ca0a6c00f12390526007892a828f003c4c84141801e272a09fc00f130d04ee0078938826f003c4a14131801e2452095c00f1269049600789c6821b003c4e44107801e25aa081c00f124103fe00789a081f7003c49f40df801e26a206dc00f12f903560078926815f003c4d1407ba84e2034a2840798c865bbc07c81171299001e03c800700f6379c0578e05174e08a465f40af9c0a01ec6e383851bce00041148079000e002432e8e0b015e031c9de96d70536377407a803b253604a4a0e851518fd031e0038424815f0e14000800702da0a9c057407b80f207cc9459269001a00446fd816d00f6174c20e92b717b6335478c80090cba382c09682011bb901ee934816d00f2001c2bb838500f600247058de7054e354c6e3407ba51615cc2ac8bda80f301ec03c8ddd1c02379c06a82290002369c15980c7070a1dfc51340c789ca0d84b278d63190642e45aa80c718fa16ea06ac0d5009e)) (q (ReplayFast.packedGroup 6 0x16e000824d0826092401b8ce5019602440608c75049a01cc1c2805b19ca0962060c51b07aa5c7409a80cd0cfa212c060854481970004126807308261abc30683d5026a0902039c00100b6093467280730242011c0658267059a273412540cb80020924978824080e7000402d8249049a339405e807325e23034138816d033e02da039c00104ce0a3c18a82cc80b70004124824d19ca016c039826880b70e142e8812d1a52016a039d2f10509019663a824d0d5e092467280bd0f660a4a02fd2930c4501461b983a31d7207b47d8404f99ca31f4027881f000233946f28c7d0012014448880010102386c03482b880a333941278c7d00120fa41f18b79001a120404a88ad0ad6386c028944d277a347c62d864e80a3386c74980ec809f00046f2803b18fa002412381f30dd60144332865d0ad633941f483e3090210d40ce804f17c6386c3d892a916bd01466728c7d103d013e2408e1b19ca53d4950402b80562d846eb4033823210f4273816f188203440e088bc8057005c015905b18fa421a015c00100be005c1c18027074e41948438081001213a40ef908f2102152c22c85db070e1e643cf80e51002379401d8361207620a47c586491492184481382a50d2a412a00bd08700023c1c5b08dd72076051401280171c2e2ad4305908108aa423c07582a71bca046c7c587270086087c1ce401780023c1c81d8b610012423c153906509d2416c6eb81451bca23dc1008c3301d6409c91b908080030004015801725c900ae0008b61009d00860fe81530d66081200bc01700a200ca00bc02b029603fc5b080170296008200bc14b0002159c32e80d706f6167c33e806519be1eec06580dd002e07fc9968c71025e146c0398854825f07fc2b3859f0cfa000432e80d706f6019466f87bb01964cb4638800901ba005c5b0800d0c921144240851503d2496c0b982b120ca42b40228547067a4a04405881101ca1e845588805203901962b3859f0cfa19741bd80d7002e1be40ff800117c6162c1f183e70772147c260851503d201940b440dd83fe2d842b386f900022504449814b025e19742cf8be3004219f42c583e708d2150c1dc80dd186104be0a580ff802e2d84000800d25bd005e2b3971b0df24adcb948565002e18ec290867d01fe2504252844d17fe11dc33340ff8aca2d841398020813b156427286d280fb0c8c102404b8c0e236459b402b8b6200ca002cdf7000a37bc0158de900fa04fc0258ded01fe02dc01480051bde00ac6f485471936001c1eb8df5186a05fc6dc827480fb0f646bc404b800a37bc01583cb1bd1001602582470009012e0158de91bee36d402580b719ca35e49458dc50432171c8ba93ad1b49012e0258df5005637a404e8ded00fa1ff438f812f07a635e2097c17f005250a203ec07d027d0276002804b08260ec412683e480fb37dc0258df518423712002c04b1bea00ac6f48df7000e1a4404e8ded000a37e42a3812f00fa02dc6da846311c223549f48ddb099237c493e846b009101f6002812f016e092403e412f8826012c04e8ce507c9027604e80b701ff00ac6f48c7d009102760158de9000a0f4c03ec0071bf20aa46fb804b1bea21746bc404b800a00ac6f491e9009602dc0158de91bee37e42a38d7900520f446f68dc50b8e45ea025c02b07ba37a2015cdf7027e012c6fa845f02ca35e4015804b1bea20143d18721070601f412380070306027a025c15119ca02746f6857f00960e0c6bc807d000a4a546fc879d0ff247b4097409d82a202742408048813b0e0c0a8804b07aa00146fc8d79252a1e7c400807d1c36376c14f812e809703fc0a8854906e611d407b81651af2012c6fc809d027601246f6857f1c3651746ed800703de177434691e3244a0fac1c883991bd5027604e8def02ca012c6fc8d7902a24a543ce83cd0ff237b42bf91ed02cd02761c18165009637e46bc815108ea104c0b09295013a1e7c6ed8801053e059e21a800682cb33940a8416182a24c4c228838302760f8a025c04b02a103fe1c180fe82770f341c1807d012a05446f7803b02c204ec07b93bb02c9058601d807d000a424407b816082cb0e846f54161812a007c971842b06bd05461c1813f02c2001c0a8824700f9058605b8de9067e35e40a8c0b71bd200146fc8465241a1e7c3ce88010ff21444126800680fb01f409fc0051bf101f66bc8db51bd253a46fa8151016e04fc6da8de91af201f465041519af236d403e8de908ca328209fc5fd08a2424470d84351bb61654003413b9af237a40158dc5027e03fc09d91251b6904fe2df8229001a0d4a09dcd791bd203fc94a879d0ff200146fc921b025f091c00340ff800a4242060c5b30b1d02fe2a282871ac502be00986f32b45028601a800c809b013402383410242003418e801302a602bcb6784ef014102be33a80db09ea028696681f8809b004c25584ef00020ae45178121008e0c7428980a109820134acb827100a602da050c267171a07e2036c11125e5011e02380130a2d011e0238121002632943578899274e00343058075150e2d8415c82e1010237240038dd91bae36341ed833f1aed011e00983091949004e379861d008e01b4004801321da1ab44cd81a30cea156400681651b5631d40a8401384fe185c32c8671110a05ac004861d05ea31d4009406d80da1a9430e812100ea) (q (ReplayFast.packedGroup 6 0x49600095368237000416141198002593a086c0010571041e000818a8203000415b40ff80020aca07ec001038d03b600092c281d700044b340dd8002318a06cc0011865035e000826e803b000400e40d1800209b2067c00104d5032e0008268818f000413340c18002095a055c00104a9029e000824a814b0004b0b40a38002090204dc0010dfd0266000822280ff00040b84063800204da02fc0010249016e000810c80ab0004083404580022d22021c0010056010c7418e7b008a2ad47428bf90f7e1eb41db83eb05e9011674080438086009401580550166016c55a804480b705fc83885470d16482c6dc9041048e3f2a02ac04320da01fc8428c75156a1144846800101d60de46f290391f120a9c5f74045816641aa021cb611baa35dc0598dcc806f4a2c016402f9abe4a6c0f483c907f61ac2016c027067a2d840138a87005a00bc02282a724f500be0008247049a37941b08e6f09d230cc1e2859f24b20f8c00083fd018d00b60008b61150e091c9ba88a300e24b7c2ac83610ae60c2475b802d102a08ca016c8ad00c6163c1fb915e804f009c5b0802d00025734856402d80022d846ec802720ba03bc114903d05322cdc1d39089010242b41b080c709d20ff4332865d05920d8c482402781de308c6ec802525160864114800f150e40f47c68e85048e051402180a71fa9003e1268003001e0924b0d802f006e08a40f940078002031a001c007005a02f4055802700be4e840078451049200dc1268ce5045a08a41478d0f070a0da498f80a30376090c05b8005004a015400191071f2e3f7c40285810f32016c8f78c0729ee0f5487b40558002339402a85b9018d001e05e802700be4e84124824d19ca08b40038099225201545064099849a33940b693a10492003c02f8027017a00b41168007045208642288099000643447d38549028a010c3cd409999ca08b40038229043211441e783db195e015456d809901363fac7d1911f2b62447204dc5490f3502660b68007004a1794858814500120a0c02d4055800215647378c7b01f9012e7ae8edf1eae56c4777402d96c202f402f824d19ca00b404c8001051e0da40dd8054805b00040b6800724c2051417f4027801e093467280bd004e0f6c1ea8001005a11fc0408a87057100b6823800101820202013c02b00be003c2288249049a3394013816d1f8e40fc2c0802d00b602940cd4027817a02ac015805f2742003c2288249006e093467280992ce6002424c819b004e012c0809237003e082434f4099870a0a3a025c02b26de012c61e405f8002003c124824d00be00ac04c848307b211ac23e80bd07a602040cd809b01830a3c1c283750481026e7e39041209a4114824854727d10266000805f07b20204007809909de02f4043409980be0f74842407380020bfa032c00105e9017e0008c232742003c1248037049a339402f848300ca4bc412080c700e61864114883480e7343ca83827b1f06080cafc929d044e4342032c05f001e120c1268065070a541ca2b836903723d2c033c243009101960008ce500e5017e00083dd00be003c01b824d19ca01941ec80ab017a019c15c809b03f9019e2358097098a21bc033409780020e14159809704a901ce13382b304aa1b5405e82cc80cb00041ee800f19ca125401b824d00ca104c12083d3226a3de415c406587ba093467280bd07b2467489d8f612336467c1548c3c80bf4e8410c800f049200dc1268ce525e2343c118822907b200d441a82970a9e098412f853b07a61b0ca94805f08fa306c17b405f800232640fd82411fde44dc89695b11f4d009e77185811df2016c0138ae080b7152490b880480972ec42ce85a9166d003e05e824d19ca0a4c025824d001e189c26f81ae801f00dc0f98001049a0924025805b008e017c67280650146003c37b8c1680cb093402580470c4617bc2f68249006e33941148a3280bf0934124804b0132016c023868500be00ac67286230bda17bc06083dd00e601941ea93c305f6081414e8ef905fa3bf2060cce50096017c04c824d008e188c2f68c75068902660258249049a026406080bd0a3652740fd83850c4d0306025824d014b002482340998096017c6728c751aba0d12032c0651f9101ce80e902108b63bca032cfcf08b63b8a02fc04b19ca00245b080710465016e023805e809702f4126824900b6012c032807303360632039c24d0492016c025806501320f6c1ea8001014a00ac04085c309de146c142949d24ea000414283eb0322061c55d8365208220847e340658002029401580990d5e4c5c27783db07aa02040c882850b8610340e181bb256649dc0c383650301012e02d824d19ca0194357931707ba4a949ba8a930002011c1ed850d07aa020493e84c3094a1024606804b17b10196672805b00ca31d4263937480cb016c124824d19ca0e1403283dd254a3314549405b849a339405e805b00e60e14048c271051e05b2039c05b19ca093412480bd2742024401b80730462343c06082710d9603845f493dc80e7000467282e9098e033a02dcce5049a092405e809100b61abc02383dd07b601ca060cd0f04c209c4101929d016d0246048804701220304687827109c202da060c001145e09a2048c00101b206440c686d5041501ce263926680b702f4000824d00e60e141248ce500b6028cb7492f10121) (ReplayFast.packedGroup 6 0x10401081751a72145404f81f90e2e1c848f887a30ffe4a540118691137d008e01590590796008c83640218082192403f8011005607f42c98019001604340a981db0a024e3417987df0fc207e43c0925d101e0e1418e8333040a0084336940111424a64014807a808301fc008802b00d601f40a980e104a201fc0fe85930022006411f810d02a6076c280938d05e6060c3ef87e103f21e0492e880f119208140109401009a17843fa40118082004412d806d03fa004406381f90152054c05c807680db004406880410016082c20b825a802328bc00840418032002c105807f0dda0434020806d02a600440b58341264601ac0af80db03ce08bc27a873d0fc61f7c39887810fa60394102866f26620c1cb01817d0b920cd414040e58016082c044c67724fd0046036815300fe07f403b88c9066600441c2815f03e201ac0f3823d036207dc1ab808880ef07f403f810d02a64e343ef87810a02006411f82350dda08140108159065235b42c088310b261704a0b802928021784a2880e90e2e0394319874080db34e403e4041821a07e4063804103fa07340a980a900f901060fc810d024205cc0a98205064255d200cc06d021601dc1ad801902a6076c03f810d109a1fac3ca95d300825af2036c07706b601b412d410b80ee0d6c036810d02160fd494e82ef0162078a085c01902a601fc036806b01c3076c045c8a9036501de0fc8077145e07f203bc06d00d600640a9807f021a4e3454a87e5040a200c4648333036613740f181e70362022c0fb406d8032054c086807703fa2a5410280b900da07e205cc10d06b60bcc0e680d1018e04fc0b740778032054c005820b021a05ac02384a703f20c7406d81d92a19006603e80a90242002c105810d017203840638515017a0064741807726ae001a070c00b10da082a05cc07d040a02e469c81f8817302a40d9812103fa01fc086830e8153002c1058d3903f2079c054820501c20bb402981e30c7a21e405c81e71a7207e407082ed00a6078c9aa800681c334e40fc812103fa0c8c086957480fb0384035810d03ce34a40fc9585063a04840af81fd046e01f2070c06b03ce34a408681f9018e2e8a045c36b0d820442026c7810dda06243369401282a505c19486b30c024a642ee808a801703840d9800b009a02a619c8180809b002c09080a900d601340fc82ad03f902a6005804d03f2042c0708451021a04840d981fd02ce00344128b8d063a0c8c054820482cf002c09081fd01c206cc085807f021a01340fc81e12e0e1fac3ca87e1101e1f7c3c0834b0dda059c18e8339248e4d3c102885b0cda17043f68169060208bc0b7d34100a505a63148277056a4cac0fb416781c206cc005812103fa042c086804d03f2057c11b82050646491c08ac03500a504461f0952502f6057a054c78d046e0b5436483e1041a02a41108199026a0362005c00b02a50386070810b89fa002c0b7815281c301fc128810d009a07e406381e10b4e4bba026c00b1a52054a005c4ff02d201ac005804d02d6038427f81db00fe0434b8387e124ba05d4228817103f9038627f816900d6002c026806d86660e12026c251021a05d40fc80c7171a0c74023828e8017076c03f810d09fe5c1c3f58795009a002c0fc81cd24821e5c020c17f03f9002e0ba845102d201ac0d98075119205ac37d804d03b601fc08684ff2e0e1f8492e87df0f020e1405b831d0222042c08a816700da21ac434815927fe05e454a8d6d04ee002c109946f00820fb2026c1b3009a061c0ed807f021a13fcb8387eb0f2a11440ba807503f207f41388053271e03840bb80d0830f01340b4806b03b601fc08684ff2e0e1f8492e817508a223241c2831d00da05c61028271114101b65b1806d143d01360b4806b0de60134009817111ae05ac0b4806b008e0c740ed807f021a13fcb8387eb0f2a1f7c3e981f9269e05cc06d81f525d608120c0c23702bd05a60c0864902ea096c517816903f9060e2d193b48303076c0c0860303f9060651781db00fe043427f97070fd61e540fc8181107a05fcb534181821a07340fe417f82e60c84102417b83e20d620b9c33b02e505de09f934082e704fc0af41718026236a0b7c12103f905ae1a0804682d3114403a864904e2074a0b3ca0f022229f20afc00f049d057608b93b280af2c6402b414b83ee05160a3815d281604aa0a0c33b0666057a06fc8af01fd03261f380c3877a001a058d35500c9021e090805b028202c469c8121010d02c609083f51a72037a043c0df05c607f2018c031114602040a591e9287600ac6e98c19074a41842ac836118be016e20d805a806305a4004804f010205ac0b3814506c215642748135006231d406c8c5f0192030c69c80870161030e06190392d360aec9cf805a82d700246ec804f1b1a0014153810d010105161d28efb028a40ba0b4c0730101059e1d38ef9028a40b20a5c07100e500c604080650296228c027808100ca00c40a5cc750c160f4404184891d6e052a018c009005a0432000c0010061057e000815e81a700040694079800201e2041c0010105021e00080868267000409940f9800203e20b2c001040d032600080c882c30004178408d800202320a8c001032d030e00080c2829700041ba413f80020b7209dc0012b9904de00082d6826b00046f2412f80020b32096c001042d)))) (q (q (ReplayFast.packedGroup 6 0xdbc00d831d048e009c9c29132804f0164005401b810a002a00bc00b002a002401f8e1700620f2c63a800700d601fc3058c23006604d49de83eb082612f432e866508a2003c9458219082e020420885a1010e0a34073801b005e00f400b802717fa0a9c77d8ed71dfa3c140f58f00807b057c18e80691a7200440258005016e0094030810f007a083c74d8c111fc9012e168807702960a9c025868b018a3d6c2ae8d9c810f20a4526952d048e021604b821c810306ec0e482c904b901fe36285f680d731d4018800707d60f2c3328e170c16003c0048015184615641fe80851302002c03580ef0042098a035c06b016e0a8484a909d1d0e02cc84c406b80420a6c6c78e411e2e1574788403198ea12f432e8665007e182c0078009026a00541f28be303e6105c456800b00620994274840301760b241b1887f00d601f619e802680d712b4035807b1e2501ae05b807d01a6004469c805f821e041a018cc23026a00fc0f9800b0cca19743058c75001e0f945f188ad0ad6105c70b8009002a00c433d80bf06c6594414b864f024a0a2ca9f8407003e01740dc952d06de01ac02cc0ab01fe046c3bb812e806331d402c815f063a199432e860b001e0f945f18e17007e002400a84170ad622b400580310b3e21fc33e805f01463c4c03ec03d2209017e362840e8063308c09a800b18ea105c02c815f063a199432e860b001e0f945f184bd1c2e00fc00a85a100be4ef4a9f80bb0a0a00c469c807d016e004416f810f020e441203ec00b00f6004401e915680f701cc168816080d7020416f812700e500c60188069801603fc06080f902361af4067405f824a1f2c02b8723068d0166332865d0c16003c1f28be3007e002409a8015048e0254047801d0a0a4f5c1e4405186c213941a4812c807b004416f8999281a0aea00ac13523d231f400a83ef023213942ab803d23aa534c165833918fd00f66b18066802b31f402c943b1d6e002c8f480e306125c34a0f803d184600049de805101ea047c07993d30c9e00541e5841103760dbc8ec805e802b072c00a4059ae1a0d8413993bd287601649548559283e021409d803d18fa002c0918d39061212c432788ad077e163c123805f80be01a202cc559283e0d84042803d2e1a09cc06694a300d63394123818f26b20162035d43b18fa0d8469c91e92e1a09cc9de86491166017c0cd80870021017e08d804880a3023455c404facfa10141ff83e2805f09149ca96a30b3e1392011d3ad19ca017c2428481009e0fa401183e700d611bc0048b610076001c06183c1077e1ccc91f94a3253600bc26280e7145e0e14324824700a20b7c8ed4051801601dc02882df21b5014614d8b850d16061485780510c3501de0a3806d85a20042035d3ad19ca017c2428481009e0fa4011841307ce34a408f812108de00ec082800707820fe49de83bf247e1ccc06f80ab0182046c115405fa75a01d4694804f007604a407894552856002c02f93bd0279019663a8137277a153c330404f809e120470d800929ea01a4005404f96c204d401d8c7d19ca013c011806507ce0efc1e0806b018613140368d39145e0b7c409406d96c204d401d8c7d19ca013c011806507ce0efc1e0806b0982114491f83fb00da05d490a805d239a091c029930280db31f4672804f00ca0f9c1df80c3005d01ae215873301ee007a02fc0cb026602aa026c33b2c35010601183e88053482428380c88047161c0034021854e288200ec5bb0015006620d805e8023006409880110206002c195801d004601cc9238b8d00a60284055401d8022040c01180190262002c12d832b00e6491a008c0230042007406a82330022068433580990dc20064098815b05221ce4005401182d60524008800a8047007406a801909ea04c2010c021011206840108451003a035433580190522026437688c902ae169c1a883330262084410a80730e7a06d43ef87e1016a1fb492e880f070a0524aed862b0c5a18042c885370f8210c40058331021100860e28019026228bc0d08073005500760398019026200840d0800b06620074014802b038a0ccc01182330a020e140a486050a0e501cb389148805756ac0054029803204c408180ab05e5008e228802103420064098800b04e201d419895ab02da0ccc0e2401d803a0684010c675003204c4039850d015e5b840a4810303ba002a00ec073003204c400e82f30042040a00ec01902620084081801d022a0732010c01902624e343f0925d0fbe1e04280829104a223240e28a951ada1acc45094012a861d5c01095ab005203a4395402181321b8400c81310a82002a00ccd29003201cc0058103024216640d04019801634a4081807302420684196801d01560454aba4011802219240108121003100866948011802204c200cc1a10206096caf740118c9200440398451022e05d403a84c71ec100460038607022e13fc91787e30f92119c213881900221144324817500ea03bc31395b503b64b84314862d004200640a64021898e3db200cc11d07fa520c5178a3880230b4c0e7400b8022002c105810d003204840a98021008e129c0b5831d01b6142c0fc4021803204840a981db002201fc035802103f2008c177929d03c602c4045402380fe01ac00880190242054c0ed86ba804328bc00cc07f002200ac0fe8593021a020400c800b0416) (q (ReplayFast.packedGroup 5 0x4a02fc251012d01761288078806b00d4009405b84a203e202cc137002501563e5801280a30944092404d84a20402025ce6f0025011637580128087094406b403fa77a004a01ec251019d00ce12880a6806320d4009402b8476004a014c2390025006600c860500b500867ed954321cd007e02f8072803703ac1924013802606a400d8021003e0e1400981a88043004c0108b3b008e00c2010c3850061006e199801a802700c402a81e10836008400997070fd61e5401e4013804213f411284f309de004c090802b067200a40de40218042004e0198013007e06ac28081b6807f00cc009805508360784b8387eb0f2a06ac01ec00b27d60042009c01302c500ce02a841b0dde086c01580470de6004c18e81b702b2002c0ae8225055e06f40df873d09ea1f7c9238781053248f2014d407017a069c23c80288057006c10d802b167600cc18f800a8067006c0158b3b01fe4d3c3c987e717ae0112015c01b0352004402a800b06324faa00dc031003605ac0d5401b803607941b7801e803706dc10d801b005500c600f81ab145e055400580550dce06a41728031036e0c64b204031803e008609081aa803f055400f81a90022194c005401f802234a40db96ab0015006e20d8054802f012401180b6802b005c09a8c75007e006c2fe848908ee003c00f88e70cbe196430c800b251622b41a18be3035a0f946dd8413002a34a4024806d0289005600b803f18ea006c23b800f003e4a2c1a1865f0cb218644568be3026a12246dd854f002a0f7c007811b20fa010c781401f801e31d400d8489002a005c01f83ef06c210cc988812101d628bc0ca84ec803731d400780150036091cb0f961b003a005c611801f070a0a3c2f28010803f4a2c00b803f07de0464017835700cd006e00a8017184600fc63a8135003611c400f800f1f02057c91c802107de155c0188071002100c6005810104860ccc5774021801615ac018802101de0a6c78a4031a46e581452683c70a09007e00b80488037005c0248015002e31d424a83dd026a00fc1e88dbb0486005400b8c75092a0f442548c23026a0c2475b858f010609843678164802f002400a801707de0464005801b003e00bc0518007029d00be2ab82bd00dd006e63a8009009a385c3059407026a00fc14b80170016003c0048015003e006c00380a307ca52fc0af83330672050407f812f0a02468a00fc01709ca04641b08e17069201441e5927280372a1c03e8333061a026c25f401798ea385c01f860b001e002409a8015184600c420983cb000e0fac9de8033002e0be40b1800b25160d8c04383fd25522244200828b251a007c02e81b92a5a) (ReplayFast.packedGroup 4 0xf402d80b71c9a43d468e8279090e428c7eb4003800a000c006801501fa03b400485450ab20c12002c0050076000c0f940058016000c00680368007000c00b80030092000c5b08005016e009400a800f0452002c004802d003e015c0098e4d21ea33441548cd50022091c089810f013e1c5c39091ef0f462014010401380aa00fc00a804b00b202b400982471a36014a00fc00900062d840028025002a003c114800b003e393487a8cd10552335400882470226043c04f87210f4620147ed82531f25007e0058015001e08a427480d90082007c1c2804700861454013401f845213a406c800b001e00542b5800316c2013c0208193003e09c41c68005097a105c013836f03aa0044087814301f604ac2518062802f041400b40038006002c69c8385045205ac1998a3f00f601dc00882d1025656ac0e84003802a00d40238051000608a401f815f005200ac00389eb2432014e03a809080a300d4005805303e208a4023800316c2057c00a863d112e0364a4a877f04fa549404981b917e20374032866700461304b64805f005900d6028803500a501465b08247049a08a40f880530c7a0364a4a85050efe2934a9281c1037204e45f8806517c611741e0805080cb0054361866502a24eaa013c251004d004e032801280c309440a0405780ae))) (q (ReplayFast.packedGroup 3 0x14003800b16c2000c1b0916f2c2a0a8c5ed4005800a0026001801a800f0024002c00b000a001c00a8b6100060d848b7819f17b5001600a800716c2000c1b080052a5d001e005800f16c2000c00a822906c2001c1f48039001a320c15282a9016d00360018361002a00b45b0803907de155c0528119048e1a8c0188061005e00640a7400780060fbc1b084e5023200540f8800502be00740178357246e0d2400384c7145204b2002c0030016005401682290232091c018800506660cec19c805c800b08a40018119048e00c420983ef06c2002c00a802d09ca2d840178d63000a34a41a082aa800b00540018033253a) (q (ReplayFast.packedGroup 2 0xd845ed916f2c362e1c6b44009800a008c001800716c2002c00a8361064a00248b78d6917b5002600183ef0232001c0af8005007600bc1ab91d4800f04d40038005004600ec0018b610016091c0048045001a005408c916f1c66018414d94d3151500365b08007000a008c00a92de800f000c1b04005802a) (ReplayFast.packedGroup 1 0x31e32000c00383ef0ab6029404e8009000a28bc00a802316c2002c00092df22de013401f4007802a002400280230076000c003800b16c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34999 : (runProg 6 (evenMask 217) (s34999,get4 s34999 0) p34999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h8 h36 h44 h48 h76 h82 h86 h88 h90 h92 h100 h102 h112 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7462,(R u1 Z3 1)⟩,⟨Z941,(R Z4959 u76 76),Z941,Z941⟩,⟨Z2013,(R Z5984 u92 92),Z2013,Z2013⟩,⟨Z2976,Z6832,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z206 1),(R Z4112 u76 76),(R (R Z7555 u88 88) u118 118),(R u1 Z206 1)⟩,⟨Z1259,(R Z5108 u90 90),Z1259,Z1259⟩,⟨Z2175,Z6254,Z2175,Z2175⟩,⟨(R u127 Z3166 127),(R (R Z6954 u44 44) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4648,(R Z7666 u92 92),(R u65 Z452 65)⟩,⟨Z1469,Z5301,Z1469,Z1469⟩,⟨(R u48 Z2364 48),(R (R Z6488 u92 92) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R Z7089 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4824 u8 8) u90 90),(R Z7787 u44 44),Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5571 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6725,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7309 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7495 u88 88),Z35⟩,⟨Z987,(R Z4980 u76 76),Z987,Z987⟩,⟨Z2066,Z6032,Z2066,Z2066⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6864 u44 44),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4232,Z7578,(R (R Z272 u22 22) u38 38)⟩,⟨Z1298,Z5137,Z1298,Z1298⟩,⟨(R (R Z2212 u44 44) u47 47),Z6326,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3216,Z6985,Z3216,Z3216⟩⟩,⟨⟨Z503,(R (R Z4740 u8 8) u76 76),Z7690,Z503⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6546,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,(R Z7110 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z719,(R Z4853 u8 8),(R Z7828 u118 118),Z719⟩,⟨(R u36 Z1819 36),Z5605,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2806,Z6747,Z2806,Z2806⟩,⟨Z3639,(R Z7342 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z3980 u8 8),(R Z7514 u88 88),Z88⟩,⟨Z1063,(R Z5011 u76 76),Z1063,Z1063⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z6888,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4404 u90 90),(R Z7613 u44 44),(R u15 Z320 15)⟩,⟨Z1382,Z5185,Z1382,Z1382⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6378 u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3249 127),Z7016,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4763 u8 8),Z7717,(R u79 Z557 79)⟩,⟨(R u86 Z1541 86),Z5491,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),(R Z6610 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,Z7128,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R Z4895 u8 8),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),Z5735,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2863,Z6789,Z2863,Z2863⟩,⟨Z3703,Z7394,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4048 u8 8),(R (R Z7534 u44 44) u88 88),(R u36 Z150 36)⟩,⟨(R Z1177 u88 88),Z5062,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,(R Z6150 u44 44),Z2154,Z2154⟩,⟨Z3109,(R Z6927 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R Z403 u88 88),Z4488,(R Z7646 u92 92),(R Z403 u88 88)⟩,⟨Z1405,(R Z5234 u90 90),Z1405,Z1405⟩,⟨Z2338,(R Z6430 u44 44),Z2338,Z2338⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4802 u8 8),Z7753,(R u79 Z645 79)⟩,⟨Z1624,(R Z5530 u90 90),Z1624,Z1624⟩,⟨(R u113 Z2634 113),(R (R Z6682 u44 44) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R Z7153 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4920 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1972 102),Z5844,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2927 49),Z6814,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3759,(R Z7428 u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,Z7467,(R u1 Z12 1)⟩,⟨Z951,(R Z4964 u76 76),Z951,Z951⟩,⟨Z2024,Z5990,Z2024,Z2024⟩,⟨Z2984,(R Z6837 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z225 65),(R Z4136 u90 90),(R (R Z7560 u44 44) u88 88),(R u65 Z225 65)⟩,⟨Z1277,(R Z5114 u90 90),Z1277,Z1277⟩,⟨Z2179,Z6278,Z2179,Z2179⟩,⟨Z3188,Z6964,Z3188,Z3188⟩⟩,⟨⟨Z465,Z4676,(R Z7672 u92 92),Z465⟩,⟨Z1478,Z5312,Z1478,Z1478⟩,⟨Z2380,Z6500,Z2380,Z2380⟩,⟨Z3325,(R Z7094 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z4832 u8 8),Z7793,Z695⟩,⟨(R u102 Z1756 102),(R Z5576 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2743 113),Z6730,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7316 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7500 u88 88),(R u1 Z40 1)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R Z4989 u76 76),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z2084,Z6050,Z2084,Z2084⟩,⟨Z3018,Z6870,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z281 86),Z4320,Z7587,(R u86 Z281 86)⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨Z2219,Z6346,Z2219,Z2219⟩,⟨(R Z3225 u118 118),Z6993,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4748 u8 8) u76 76),(R Z7695 u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6562 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3417,(R Z7114 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z723,(R Z4858 u8 8),(R Z7836 u44 44),Z723⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5656,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u63 Z2826 63),Z6769,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,Z7355,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3995 u8 8) u90 90),(R Z7518 u88 88),(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5037 u76 76),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2131,(R Z6116 u88 88),Z2131,Z2131⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z335 79),(R Z4416 u90 90),(R Z7632 u118 118),(R u79 Z335 79)⟩,⟨(R Z1392 u92 92),(R Z5208 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,(R Z6385 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3253 127),Z7021,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4769 u8 8),Z7729,(R Z587 u44 44)⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6634 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3501,(R Z7132 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),(R Z4902 u8 8),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z5742,Z1923,Z1923⟩,⟨(R Z2880 u52 52),(R Z6796 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3710,(R Z7401 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4065 u76 76) u90 90),(R Z7539 u88 88),Z173⟩,⟨Z1189,Z5072,Z1189,Z1189⟩,⟨Z2163,(R Z6164 u118 118),Z2163,Z2163⟩,⟨Z3124,Z6936,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4512,(R Z7651 u92 92),(R u1 Z414 1)⟩,⟨Z1409,Z5246,Z1409,Z1409⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7074,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4808 u8 8),(R Z7759 u44 44),(R u79 Z656 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5536 u90 90),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u116 Z2680 116),Z6698,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3555,Z7159,Z3555,Z3555⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4925 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5856,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6819 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,(R Z7433 u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R Z7479 u44 44),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),(R (R Z4968 u76 76) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2029,Z6004,Z2029,Z2029⟩,⟨Z2989,Z6844,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z233 65),Z4168,(R Z7567 u92 92),(R u65 Z233 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5124,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2183,Z6292,Z2183,Z2183⟩,⟨Z3197,(R Z6972 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z472,Z4728,(R (R Z7678 u44 44) u92 92),Z472⟩,⟨Z1491,(R Z5423 u90 90),Z1491,Z1491⟩,⟨Z2384,Z6518,Z2384,Z2384⟩,⟨Z3353,Z7099,Z3353,Z3353⟩⟩,⟨⟨Z704,(R Z4837 u8 8),(R (R Z7810 u44 44) u118 118),Z704⟩,⟨(R u36 Z1771 36),(R Z5584 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2755,(R Z6736 u92 92),Z2755,Z2755⟩,⟨Z3617,(R Z7332 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R (R Z7504 u88 88) u92 92),(R u65 Z63 65)⟩,⟨(R Z1045 u22 22),(R Z4999 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2107,Z6062,Z2107,Z2107⟩,⟨(R u63 Z3031 63),(R (R Z6876 u44 44) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4364,(R Z7595 u118 118),(R u86 Z287 86)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2235,(R (R Z6354 u88 88) u92 92),Z2235,Z2235⟩,⟨(R Z3229 u118 118),(R Z6999 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4753 u8 8),Z7701,(R u15 Z518 15)⟩,⟨Z1519,Z5456,Z1519,Z1519⟩,⟨(R u49 Z2513 49),Z6576,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3434,Z7119,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R Z4881 u8 8),(R Z7845 u44 44),(R u15 Z731 15)⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6775,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,Z7366,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4008 u8 8),(R Z7523 u88 88),(R u65 Z118 65)⟩,⟨Z1129,(R Z5044 u76 76),Z1129,Z1129⟩,⟨Z2136,(R Z6124 u92 92),Z2136,Z2136⟩,⟨(R Z3094 u44 44),Z6897,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4428,(R Z7636 u92 92),(R u79 Z344 79)⟩,⟨Z1397,(R Z5222 u90 90),Z1397,Z1397⟩,⟨Z2312,(R Z6400 u88 88),Z2312,Z2312⟩,⟨(R u127 Z3257 127),(R (R Z7029 u44 44) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4773 u8 8),Z7740,(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5514 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),Z6652,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z7137,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4907 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1955 102),Z5751,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2885 u52 52),(R Z6800 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3722,(R Z7407 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4076 u76 76),(R Z7545 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1204 u22 22),Z5094,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2167,Z6234,Z2167,Z2167⟩,⟨(R u127 Z3151 127),Z6945,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4528,(R Z7656 u92 92),(R u65 Z434 65)⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R u48 Z2349 48),(R Z6456 u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7081,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4813 u8 8) u90 90),(R Z7768 u118 118),(R u79 Z660 79)⟩,⟨Z1659,(R Z5541 u90 90),Z1659,Z1659⟩,⟨(R u116 (R Z2695 u114 114) 116),Z6713,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩,⟨Z3563,(R Z7166 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z4931 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1990,Z5956,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z6823 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3771,Z7445,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R (R Z7489 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z970,(R (R Z4974 u76 76) u90 90),Z970,Z970⟩,⟨(R u48 Z2038 48),Z6016,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2994,Z6852,Z2994,Z2994⟩⟩,⟨⟨Z247,Z4196,(R Z7572 u92 92),Z247⟩,⟨Z1291,Z5131,Z1291,Z1291⟩,⟨Z2187,(R Z6304 u92 92),Z2187,Z2187⟩,⟨Z3209,(R (R Z6977 u44 44) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z481,(R (R Z4736 u8 8) u76 76),(R Z7684 u92 92),Z481⟩,⟨Z1497,(R Z5428 u90 90),Z1497,Z1497⟩,⟨(R u102 Z2394 102),Z6534,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3373,Z7106,Z3373,Z3373⟩⟩,⟨⟨Z713,(R Z4847 u8 8),Z7819,Z713⟩,⟨(R Z1812 u100 100),Z5600,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6742,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3632,(R Z7337 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3973 u8 8) u76 76),(R (R Z7508 u88 88) u92 92),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R Z5006 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2113,(R Z6094 u118 118),Z2113,Z2113⟩,⟨(R u127 Z3049 127),(R Z6883 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4380 u90 90),(R Z7603 u118 118),(R u102 Z291 102)⟩,⟨Z1362,Z5176,Z1362,Z1362⟩,⟨Z2240,(R Z6362 u88 88),Z2240,Z2240⟩,⟨(R u63 Z3238 63),Z7005,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4757 u8 8),Z7708,(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),Z5462,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6588,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7123 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R Z4887 u8 8),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),Z5730,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6783,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,Z7387,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u8 8),(R Z7527 u88 88),(R u65 Z129 65)⟩,⟨Z1167,(R Z5055 u76 76),Z1167,Z1167⟩,⟨Z2144,Z6132,Z2144,Z2144⟩,⟨(R u116 Z3099 116),(R Z6920 u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z394,Z4460,(R Z7642 u92 92),Z394⟩,⟨Z1401,(R Z5228 u90 90),Z1401,Z1401⟩,⟨(R Z2319 u47 47),Z6408,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3261 127),(R Z7056 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4783 u8 8),(R Z7746 u118 118),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5520 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6668 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3525,Z7144,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z761 15),(R Z4914 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1963 102),Z5835,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2912,(R Z6805 u88 88),Z2912,Z2912⟩,⟨Z3741,Z7422,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4092 u76 76),(R (R Z7550 u88 88) u118 118),(R u1 Z195 1)⟩,⟨Z1236,Z5101,Z1236,Z1236⟩,⟨Z2171,(R Z6246 u92 92),Z2171,Z2171⟩,⟨(R u127 Z3162 127),(R Z6950 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4548,(R Z7661 u92 92),(R u65 Z446 65)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨Z2355,(R (R Z6474 u44 44) u92 92),Z2355,Z2355⟩,⟨(R u127 Z3295 127),(R Z7085 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z679,(R (R Z4819 u8 8) u90 90),(R Z7777 u44 44),Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5565 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6719 u92 92),Z2700,Z2700⟩,⟨Z3578,(R Z7295 u92 92),Z3578,Z3578⟩⟩,⟨⟨Z936,(R (R Z4952 u76 76) u90 90),Z936,Z936⟩,⟨Z2006,Z5972,Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R Z6828 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3813,Z7449,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R Z7463 u44 44),(R u1 Z4 1)⟩,⟨Z948,(R Z4960 u76 76),Z948,Z948⟩,⟨Z2015,Z5985,Z2015,Z2015⟩,⟨Z2977,Z6833,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z212 1),(R Z4116 u76 76),(R Z7556 u88 88),(R u1 Z212 1)⟩,⟨Z1260,(R Z5110 u90 90),Z1260,Z1260⟩,⟨Z2176,Z6256,Z2176,Z2176⟩,⟨Z3175,(R Z6955 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z455,Z4652,(R (R Z7668 u44 44) u92 92),Z455⟩,⟨Z1470,Z5305,Z1470,Z1470⟩,⟨Z2367,(R Z6490 u92 92),Z2367,Z2367⟩,⟨Z3321,(R (R Z7090 u44 44) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z691,(R (R Z4825 u8 8) u90 90),(R (R Z7789 u44 44) u118 118),Z691⟩,⟨Z1712,(R Z5572 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z6726 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7310 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R (R Z7496 u44 44) u88 88),(R u1 Z36 1)⟩,⟨(R Z995 u52 52),(R Z4984 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u102 Z2072 102),Z6038,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6865,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),Z4244,Z7579,(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1300,Z5140,Z1300,Z1300⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6330 u44 44),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3219,(R Z6987 u44 44),Z3219,Z3219⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4743 u8 8) u76 76),Z7691,(R (R Z506 u76 76) u90 90)⟩,⟨Z1504,Z5435,Z1504,Z1504⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6548,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3403,(R Z7111 u92 92),Z3403,Z3403⟩⟩,⟨⟨Z720,(R Z4854 u8 8),Z7829,Z720⟩,⟨(R u36 Z1822 36),Z5606,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2811 63),Z6766,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,Z7343,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3984 u8 8),(R Z7515 u88 88),(R u1 Z91 1)⟩,⟨Z1064,(R Z5029 u76 76),Z1064,Z1064⟩,⟨Z2125,Z6110,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z6889 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4412 u90 90),Z7617,(R u79 Z328 79)⟩,⟨(R Z1388 u92 92),Z5186,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6380 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7017 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,(R Z4765 u8 8),(R Z7723 u44 44),Z567⟩,⟨Z1542,Z5492,Z1542,Z1542⟩,⟨(R u113 Z2537 113),Z6616,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7129,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R Z4896 u8 8),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),Z5736,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2873,(R Z6793 u88 88),Z2873,Z2873⟩,⟨Z3704,(R Z7397 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4052 u76 76),(R Z7535 u88 88),(R u36 Z156 36)⟩,⟨(R Z1179 u88 88),Z5066,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,(R Z6152 u44 44),Z2155,Z2155⟩,⟨(R u116 Z3111 116),Z6928,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R Z404 u88 88),Z4492,(R (R Z7647 u44 44) u92 92),(R Z404 u88 88)⟩,⟨Z1406,Z5235,Z1406,Z1406⟩,⟨Z2340,Z6434,Z2340,Z2340⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7068 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4805 u8 8),(R Z7754 u44 44),(R u79 Z646 79)⟩,⟨Z1629,(R Z5531 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z6686 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z786 79),(R Z4922 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5846,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u49 Z2929 49),(R Z6816 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3760,(R (R Z7429 u44 44) u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R Z7469 u44 44),(R u1 Z18 1)⟩,⟨Z952,(R Z4965 u76 76),Z952,Z952⟩,⟨Z2025,Z5992,Z2025,Z2025⟩,⟨Z2986,Z6838,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z226 65),Z4140,(R (R Z7562 u88 88) u118 118),(R u65 Z226 65)⟩,⟨Z1280,Z5115,Z1280,Z1280⟩,⟨Z2180,Z6280,Z2180,Z2180⟩,⟨Z3194,Z6967,Z3194,Z3194⟩⟩,⟨⟨Z466,Z4684,(R (R Z7673 u44 44) u92 92),Z466⟩,⟨Z1479,(R Z5418 u90 90),Z1479,Z1479⟩,⟨Z2381,Z6502,Z2381,Z2381⟩,⟨Z3326,(R Z7095 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z696,(R Z4833 u8 8),Z7799,Z696⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5578 u90 90),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u113 Z2744 113),Z6732,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R (R Z7318 u88 88) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R (R Z7501 u88 88) u92 92),(R u1 Z42 1)⟩,⟨(R u116 Z1006 116),(R Z4990 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2096,(R Z6054 u92 92),Z2096,Z2096⟩,⟨(R u63 Z3023 63),(R Z6872 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4328,Z7590,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1310 u18 18),Z5145,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2223,Z6348,Z2223,Z2223⟩,⟨Z3226,Z6994,Z3226,Z3226⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4749 u8 8) u76 76),Z7696,(R Z510 u90 90)⟩,⟨Z1512,Z5442,Z1512,Z1512⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z6564 u118 118),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨Z3418,(R (R Z7116 u92 92) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R Z4876 u8 8),(R Z7838 u118 118),(R u15 Z726 15)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5662,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u127 Z2834 127),Z6770,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,(R Z7357 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3996 u8 8) u90 90),(R (R Z7520 u88 88) u118 118),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),(R Z5039 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2133,Z6118,Z2133,Z2133⟩,⟨Z3075,Z6894,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z340 79),(R Z4419 u90 90),(R Z7633 u92 92),(R u79 Z340 79)⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨Z2300,(R Z6386 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3254 127),Z7023,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4770 u8 8) u90 90),Z7733,(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5509 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6636 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3503,Z7133,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z752 79),(R Z4903 u8 8),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1951 102),Z5745,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2882 u52 52),(R Z6797 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3716,(R Z7403 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4067 u76 76) u90 90),(R (R Z7541 u44 44) u88 88),Z179⟩,⟨Z1191,(R Z5088 u90 90),Z1191,Z1191⟩,⟨Z2164,Z6165,Z2164,Z2164⟩,⟨(R u63 Z3127 63),Z6938,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4524,(R Z7652 u92 92),(R u1 Z415 1)⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨Z2345,(R Z6450 u92 92),Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R Z7077 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4810 u8 8),(R (R Z7761 u44 44) u118 118),(R u79 Z657 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5537 u90 90),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u116 Z2682 116),Z6700,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3557,Z7162,Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4926 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6820 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3764,Z7434,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R (R Z7481 u44 44) u118 118),(R u65 Z23 65)⟩,⟨(R Z966 u81 81),(R (R Z4971 u76 76) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨Z2990,(R Z6846 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z237 65),Z4180,(R Z7568 u92 92),(R u65 Z237 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5125,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2184,(R Z6294 u88 88),Z2184,Z2184⟩,⟨Z3198,(R Z6973 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z475,Z4732,(R (R (R Z7680 u44 44) u92 92) u118 118),Z475⟩,⟨Z1494,(R Z5424 u90 90),Z1494,Z1494⟩,⟨(R u102 Z2391 102),(R Z6526 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3357,Z7100,Z3357,Z3357⟩⟩,⟨⟨Z707,(R Z4838 u8 8),(R Z7813 u118 118),Z707⟩,⟨(R u36 Z1772 36),(R Z5585 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2764,Z6737,Z2764,Z2764⟩,⟨Z3618,(R Z7333 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3883,(R (R Z7505 u88 88) u92 92),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1046 u22 22),(R Z5001 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,Z6068,Z2108,Z2108⟩,⟨(R u63 Z3036 63),(R Z6877 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4368,Z7596,(R u102 Z288 102)⟩,⟨Z1343,Z5169,Z1343,Z1343⟩,⟨Z2236,(R (R Z6356 u88 88) u92 92),Z2236,Z2236⟩,⟨(R u63 Z3233 63),Z7000,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4754 u8 8) u90 90),(R Z7703 u118 118),(R u15 Z519 15)⟩,⟨(R u86 Z1528 86),Z5457,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2515 49),Z6580,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7120,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),(R Z4882 u8 8),(R Z7851 u118 118),(R u15 Z732 15)⟩,⟨Z1885,Z5707,Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z6778,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,Z7373,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4020 u8 8),(R Z7524 u88 88),(R u65 Z126 65)⟩,⟨Z1130,(R Z5046 u76 76),Z1130,Z1130⟩,⟨Z2141,Z6126,Z2141,Z2141⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6899 u118 118),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4444,(R (R Z7638 u44 44) u92 92),(R u79 Z346 79)⟩,⟨Z1398,(R Z5223 u90 90),Z1398,Z1398⟩,⟨Z2313,(R Z6402 u92 92),Z2313,Z2313⟩,⟨(R u127 Z3258 127),(R Z7032 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4776 u8 8),Z7741,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5515 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6654 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R Z7140 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),(R Z4908 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),Z5752,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 Z2891 116),(R (R Z6801 u44 44) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3733,(R (R Z7409 u88 88) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4077 u76 76),(R Z7546 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5095,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2168,(R Z6238 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3152 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R (R Z7658 u92 92) u118 118),(R u65 Z437 65)⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨(R u48 Z2351 48),(R Z6460 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3291 127),(R Z7082 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R (R Z4814 u8 8) u90 90),Z7769,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5561 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),Z6715,(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,⟨Z3566,(R Z7168 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z4934 u76 76),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z2001 u47 47),Z5960,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2953 113),(R (R Z6824 u44 44) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,Z7446,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7490 u88 88),(R u65 Z28 65)⟩,⟨Z975,(R (R Z4976 u76 76) u90 90),Z975,Z975⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6024 u118 118),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4200 u90 90),(R (R Z7573 u44 44) u92 92),(R (R Z269 u8 8) u38 38)⟩,⟨Z1292,Z5133,Z1292,Z1292⟩,⟨Z2188,Z6306,Z2188,Z2188⟩,⟨Z3210,(R Z6978 u92 92),Z3210,Z3210⟩⟩,⟨⟨Z483,(R (R (R Z4737 u8 8) u76 76) u90 90),(R (R Z7687 u92 92) u118 118),Z483⟩,⟨Z1499,(R Z5429 u90 90),Z1499,Z1499⟩,⟨(R Z2397 u112 112),Z6536,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3375,(R Z7107 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z715,(R Z4848 u8 8),(R Z7823 u44 44),Z715⟩,⟨(R Z1813 u100 100),Z5601,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6743 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3633,(R (R Z7338 u44 44) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3975 u8 8) u76 76),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 Z1053 86),(R Z5007 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2115,Z6098,Z2115,Z2115⟩,⟨(R u127 Z3050 127),Z6885,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4392 u90 90),Z7604,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1364,Z5177,Z1364,Z1364⟩,⟨Z2241,(R Z6364 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3241 63),Z7008,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4760 u8 8),(R Z7713 u44 44),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),Z5463,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),(R Z6596 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7124,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R Z4888 u8 8),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),Z5731,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),Z6785,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,(R Z7388 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u8 8),(R (R Z7529 u88 88) u118 118),(R u65 Z130 65)⟩,⟨Z1168,Z5058,Z1168,Z1168⟩,⟨Z2145,Z6136,Z2145,Z2145⟩,⟨Z3100,Z6922,Z3100,Z3100⟩⟩,⟨⟨(R Z400 u88 88),Z4464,(R Z7643 u92 92),(R Z400 u88 88)⟩,⟨Z1402,(R Z5229 u90 90),Z1402,Z1402⟩,⟨Z2326,Z6410,Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z7058,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4799 u8 8) u90 90),Z7747,(R u15 Z622 15)⟩,⟨Z1606,(R Z5521 u90 90),Z1606,Z1606⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6672,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3536,Z7148,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4916 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1965 102),Z5838,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2920 49),(R Z6806 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3747,(R Z7424 u92 92),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4096 u76 76),(R Z7551 u88 88),(R u1 Z199 1)⟩,⟨Z1238,(R Z5102 u90 90),Z1238,Z1238⟩,⟨Z2172,(R Z6248 u92 92),Z2172,Z2172⟩,⟨(R u127 Z3163 127),(R Z6951 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4552,(R (R Z7662 u44 44) u92 92),(R u65 Z447 65)⟩,⟨Z1452,Z5267,Z1452,Z1452⟩,⟨Z2358,(R (R Z6476 u44 44) u92 92),Z2358,Z2358⟩,⟨(R u127 Z3297 127),(R Z7086 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z682,(R (R Z4820 u8 8) u90 90),Z7778,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5567 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z6720,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3579,Z7299,Z3579,Z3579⟩⟩,⟨⟨Z937,(R Z4953 u76 76),Z937,Z937⟩,⟨Z2007,(R Z5974 u88 88),Z2007,Z2007⟩,⟨Z2961,Z6829,Z2961,Z2961⟩,⟨Z3814,Z7453,Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7464,(R u1 Z6 1)⟩,⟨Z949,(R Z4961 u76 76),Z949,Z949⟩,⟨Z2016,Z5986,Z2016,Z2016⟩,⟨Z2978,(R Z6834 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z213 1),(R Z4120 u76 76),(R (R Z7557 u44 44) u88 88),(R u1 Z213 1)⟩,⟨Z1273,(R Z5112 u90 90),Z1273,Z1273⟩,⟨Z2177,Z6262,Z2177,Z2177⟩,⟨Z3177,(R Z6958 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4668,(R Z7669 u92 92),Z459⟩,⟨Z1471,Z5310,Z1471,Z1471⟩,⟨(R Z2373 u38 38),(R Z6492 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3323,(R Z7091 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z692,(R Z4826 u8 8),(R Z7790 u44 44),Z692⟩,⟨(R u36 Z1728 36),(R Z5574 u90 90),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u113 Z2738 113),Z6727,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3595,(R Z7313 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7497 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z996 u18 18) u52 52),(R Z4986 u76 76),(R (R Z996 u18 18) u52 52),(R (R Z996 u18 18) u52 52)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6042,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6868,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z275,Z4248,Z7581,Z275⟩,⟨Z1301,Z5141,Z1301,Z1301⟩,⟨Z2217,Z6336,Z2217,Z2217⟩,⟨Z3222,Z6988,Z3222,Z3222⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4744 u8 8) u76 76),(R Z7692 u44 44),(R Z507 u76 76)⟩,⟨Z1506,Z5436,Z1506,Z1506⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z6552 u44 44),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨Z3412,(R Z7112 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z721,(R Z4856 u8 8),(R Z7832 u118 118),Z721⟩,⟨(R u36 Z1825 36),Z5607,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2814 63),(R Z6767 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3652,Z7344,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3992 u8 8),(R Z7516 u88 88),(R u1 Z92 1)⟩,⟨(R Z1075 u81 81),(R Z5033 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2128,Z6112,Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z6890,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4413 u90 90),(R Z7626 u44 44),(R u79 Z331 79)⟩,⟨(R Z1389 u92 92),Z5191,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6382 u44 44) u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3251 127),Z7018,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z579,(R Z4766 u8 8),(R Z7726 u44 44),Z579⟩,⟨(R u86 Z1546 86),Z5493,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6624 u118 118),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3498,Z7130,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R Z4897 u8 8),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),Z5737,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2874,(R (R Z6794 u88 88) u92 92),Z2874,Z2874⟩,⟨Z3706,(R (R Z7399 u88 88) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4056 u76 76),(R (R Z7537 u88 88) u118 118),(R u36 Z161 36)⟩,⟨(R Z1180 u88 88),Z5070,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R u116 Z3114 116),Z6931,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z405 u88 88),Z4504,(R Z7648 u92 92),(R Z405 u88 88)⟩,⟨Z1407,Z5236,Z1407,Z1407⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7070 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4806 u8 8),Z7755,(R u79 Z647 79)⟩,⟨Z1630,(R Z5534 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2636 113),(R Z6688 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3551,Z7157,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4923 u76 76) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5850,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u49 Z2930 49),Z6817,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3761,(R Z7430 u92 92),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,Z7475,(R u65 Z19 65)⟩,⟨Z960,(R (R Z4966 u76 76) u90 90),Z960,Z960⟩,⟨Z2027,Z5996,Z2027,Z2027⟩,⟨Z2987,Z6841,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z227 65),Z4144,(R Z7563 u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5116,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2181,(R Z6286 u118 118),Z2181,Z2181⟩,⟨Z3195,Z6970,Z3195,Z3195⟩⟩,⟨⟨Z470,Z4704,(R (R Z7676 u92 92) u118 118),Z470⟩,⟨Z1480,(R Z5419 u90 90),Z1480,Z1480⟩,⟨(R u102 Z2382 102),Z6510,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3327,Z7096,Z3327,Z3327⟩⟩,⟨⟨Z697,(R Z4835 u8 8),Z7804,Z697⟩,⟨Z1765,(R Z5579 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6734 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7319 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R (R Z7502 u88 88) u92 92),(R u1 Z44 1)⟩,⟨(R u116 (R u82 Z1012 82) 116),(R Z4991 u76 76),(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨Z2104,(R Z6056 u92 92),Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z6873,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z284,Z4348,(R Z7592 u44 44),Z284⟩,⟨Z1311,Z5146,Z1311,Z1311⟩,⟨Z2224,(R Z6350 u88 88),Z2224,Z2224⟩,⟨(R Z3227 u118 118),Z6995,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4750 u8 8) u76 76),Z7698,(R (R Z511 u76 76) u90 90)⟩,⟨Z1513,Z5447,Z1513,Z1513⟩,⟨(R u49 Z2510 49),Z6566,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z7117 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z727 15),(R Z4878 u8 8),Z7839,(R u15 Z727 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5692,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z2837 127),Z6772,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,Z7361,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4000 u8 8),(R Z7521 u88 88),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5040 u76 76),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2134,Z6120,Z2134,Z2134⟩,⟨(R (R Z3092 u44 44) u52 52),Z6895,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4420 u90 90),(R Z7634 u92 92),(R u79 Z341 79)⟩,⟨Z1395,Z5215,Z1395,Z1395⟩,⟨Z2303,(R (R Z6394 u88 88) u118 118),Z2303,Z2303⟩,⟨(R u127 Z3255 127),Z7026,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4771 u8 8),Z7734,(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5510 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6640,Z2594,Z2594⟩,⟨Z3505,(R Z7135 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),(R Z4904 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1952 102),Z5746,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2883,(R Z6798 u88 88),Z2883,Z2883⟩,⟨Z3718,(R Z7404 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4068 u76 76) u90 90),(R Z7542 u88 88),(R Z188 u76 76)⟩,⟨Z1200,Z5089,Z1200,Z1200⟩,⟨Z2165,Z6166,Z2165,Z2165⟩,⟨(R u63 Z3128 63),Z6940,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4525,(R Z7653 u92 92),(R u1 Z426 1)⟩,⟨Z1411,Z5256,Z1411,Z1411⟩,⟨Z2347,(R Z6452 u92 92),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7078,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4811 u8 8),(R Z7762 u44 44),(R u79 Z658 79)⟩,⟨(R Z1656 u88 88),(R Z5539 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 Z2691 116),(R Z6710 u118 118),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3560,(R Z7163 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4929 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z5868,Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R Z6821 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,Z7436,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7484 u118 118),(R u65 Z24 65)⟩,⟨(R Z967 u81 81),(R (R Z4972 u76 76) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z6010 u44 44),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2991,Z6847,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z239 65),Z4184,(R Z7570 u92 92),(R u65 Z239 65)⟩,⟨(R Z1287 u81 81),Z5126,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2185,Z6298,Z2185,Z2185⟩,⟨Z3200,(R Z6974 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z477,(R (R Z4733 u8 8) u76 76),(R (R Z7681 u44 44) u92 92),Z477⟩,⟨Z1495,(R Z5425 u90 90),Z1495,Z1495⟩,⟨(R u102 Z2392 102),Z6530,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3359,(R Z7102 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z709,(R Z4842 u8 8),Z7814,Z709⟩,⟨Z1783,(R Z5586 u90 90),Z1783,Z1783⟩,⟨(R Z2774 u38 38),Z6740,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,(R Z7335 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R Z7506 u88 88) u92 92),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),(R Z5004 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2110,(R Z6082 u44 44),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z6879 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4372 u90 90),(R Z7600 u44 44),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1345,Z5173,Z1345,Z1345⟩,⟨Z2237,(R Z6358 u88 88),Z2237,Z2237⟩,⟨(R u63 Z3234 63),Z7002,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4755 u8 8),Z7704,(R u15 Z524 15)⟩,⟨Z1529,Z5458,Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R Z6582 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z7121,Z3452,Z3452⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4884 u8 8),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1886,Z5725,Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6781 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R Z7378 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u8 8),(R Z7525 u88 88),(R u65 Z127 65)⟩,⟨Z1136,(R Z5050 u76 76),Z1136,Z1136⟩,⟨Z2142,Z6128,Z2142,Z2142⟩,⟨(R (R Z3096 u44 44) u52 52),Z6900,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z349,Z4448,(R Z7639 u92 92),Z349⟩,⟨Z1399,(R Z5224 u90 90),Z1399,Z1399⟩,⟨(R Z2316 u47 47),(R Z6404 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3259 127),Z7033,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4781 u8 8),Z7742,(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5518 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6656 u44 44),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3521,Z7141,Z3521,Z3521⟩⟩,⟨⟨Z758,(R Z4909 u76 76),Z758,Z758⟩,⟨(R u102 Z1959 102),Z5820,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u116 Z2902 116),(R Z6802 u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3735,(R Z7410 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4079 u76 76),(R (R Z7547 u44 44) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5096,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2169,Z6242,Z2169,Z2169⟩,⟨(R u127 Z3153 127),(R Z6948 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R Z7659 u92 92),(R u65 Z440 65)⟩,⟨Z1416,Z5263,Z1416,Z1416⟩,⟨(R u48 Z2352 48),(R Z6464 u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3292 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R (R Z4815 u8 8) u90 90),(R Z7771 u44 44),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z6716,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩,⟨⟨Z917,(R Z4935 u76 76),Z917,Z917⟩,⟨(R Z2002 u47 47),Z5966,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2955 113),(R Z6825 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3774,Z7447,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R Z7491 u88 88),(R u65 Z32 65)⟩,⟨Z976,(R (R Z4977 u76 76) u90 90),Z976,Z976⟩,⟨(R u102 Z2059 102),Z6028,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3003,(R Z6858 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4212,(R Z7574 u92 92),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1294,Z5135,Z1294,Z1294⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨Z3213,(R (R Z6980 u92 92) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z484,(R (R Z4738 u8 8) u76 76),Z7688,Z484⟩,⟨Z1500,(R Z5430 u90 90),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6538,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3376,(R Z7108 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z716,(R Z4851 u8 8),(R (R Z7825 u44 44) u118 118),Z716⟩,⟨(R Z1814 u100 100),Z5602,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6744,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3635,(R Z7339 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3976 u8 8) u76 76),(R (R Z7511 u88 88) u92 92),(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),(R Z5009 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2116,Z6100,Z2116,Z2116⟩,⟨(R u127 Z3051 127),Z6886,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4396 u90 90),Z7608,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1366,Z5180,Z1366,Z1366⟩,⟨Z2271,(R Z6370 u88 88),Z2271,Z2271⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7012,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4761 u8 8),Z7714,(R u79 Z555 79)⟩,⟨Z1536,Z5485,Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6600,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R Z7126 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),(R Z4891 u8 8),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),Z5732,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6787,Z2855,Z2855⟩,⟨Z3697,(R (R Z7390 u44 44) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,(R Z4044 u8 8),(R Z7530 u88 88),Z139⟩,⟨Z1171,(R Z5059 u90 90),Z1171,Z1171⟩,⟨Z2146,Z6140,Z2146,Z2146⟩,⟨(R u116 Z3105 116),Z6925,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z401,Z4468,(R Z7644 u92 92),Z401⟩,⟨Z1403,(R Z5232 u90 90),Z1403,Z1403⟩,⟨Z2327,Z6412,Z2327,Z2327⟩,⟨Z3264,Z7064,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z631 15),(R Z4800 u8 8),(R Z7749 u44 44),(R u15 Z631 15)⟩,⟨Z1617,(R Z5525 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2632 113),(R Z6674 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7150 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z764 15),(R Z4918 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1968 102),Z5840,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2921 49),Z6807,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R Z7426 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4100 u76 76),(R (R Z7552 u44 44) u88 88),(R u1 Z200 1)⟩,⟨Z1241,(R Z5103 u90 90),Z1241,Z1241⟩,⟨Z2173,Z6250,Z2173,Z2173⟩,⟨(R u127 Z3164 127),(R Z6952 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4640,(R Z7663 u92 92),(R u65 Z449 65)⟩,⟨Z1465,Z5295,Z1465,Z1465⟩,⟨(R u48 Z2360 48),(R Z6477 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3299 127),(R Z7087 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z688,(R (R Z4821 u8 8) u90 90),Z7781,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z6721,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3581,(R Z7307 u88 88),Z3581,Z3581⟩⟩,⟨⟨Z938,(R Z4955 u76 76),Z938,Z938⟩,⟨Z2009,Z5980,Z2009,Z2009⟩,⟨Z2965,Z6830,Z2965,Z2965⟩,⟨Z3816,(R Z7456 u44 44),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R Z7466 u118 118),(R u1 Z9 1)⟩,⟨Z950,(R Z4963 u76 76),Z950,Z950⟩,⟨Z2019,Z5988,Z2019,Z2019⟩,⟨Z2981,Z6835,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z221 65),Z4132,(R (R (R Z7559 u44 44) u88 88) u118 118),(R u65 Z221 65)⟩,⟨Z1274,(R Z5113 u90 90),Z1274,Z1274⟩,⟨Z2178,(R Z6274 u44 44),Z2178,Z2178⟩,⟨Z3182,(R Z6959 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z463,Z4672,(R (R Z7671 u92 92) u118 118),Z463⟩,⟨Z1473,Z5311,Z1473,Z1473⟩,⟨(R u102 Z2379 102),Z6494,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3324,(R (R Z7093 u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z694,(R Z4827 u8 8),(R Z7792 u118 118),Z694⟩,⟨(R Z1737 u38 38),(R Z5575 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6729 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3596,(R (R Z7315 u44 44) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R (R Z7499 u88 88) u118 118),(R u1 Z39 1)⟩,⟨(R u82 Z999 82),(R Z4988 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R Z6046 u88 88),Z2083,Z2083⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6869 u44 44),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4316 u90 90),(R Z7583 u44 44),(R u86 Z276 86)⟩,⟨Z1304,Z5142,Z1304,Z1304⟩,⟨Z2218,(R Z6342 u118 118),Z2218,Z2218⟩,⟨(R Z3224 u118 118),(R Z6990 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4746 u8 8) u76 76),Z7693,(R (R Z508 u76 76) u90 90)⟩,⟨Z1507,Z5437,Z1507,Z1507⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6556,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3413,(R (R Z7113 u44 44) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z722,(R Z4857 u8 8),(R Z7833 u44 44),Z722⟩,⟨(R u36 Z1831 36),Z5650,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2815 63),Z6768,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,Z7346,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3993 u8 8) u90 90),(R (R Z7517 u44 44) u88 88),(R u1 Z100 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5035 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2130,(R Z6114 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4415 u90 90),Z7629,(R u79 Z334 79)⟩,⟨(R Z1390 u92 92),Z5192,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z6384 u44 44) u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7020 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z582,(R Z4767 u8 8),(R Z7728 u118 118),Z582⟩,⟨(R Z1549 u90 90),Z5494,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2546 49),Z6628,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,Z7131,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),(R Z4901 u8 8),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1907 102),Z5741,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2875,(R Z6795 u88 88),Z2875,Z2875⟩,⟨Z3708,(R Z7400 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4064 u76 76),(R Z7538 u88 88),(R Z162 u8 8)⟩,⟨Z1187,Z5071,Z1187,Z1187⟩,⟨(R Z2159 u44 44),(R Z6162 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3120 u92 92),(R Z6934 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z406,Z4508,(R (R Z7650 u92 92) u118 118),Z406⟩,⟨Z1408,Z5245,Z1408,Z1408⟩,⟨Z2343,(R Z6442 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3269 63),Z7072,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4807 u8 8),Z7758,(R u79 Z648 79)⟩,⟨Z1631,(R Z5535 u90 90),Z1631,Z1631⟩,⟨(R u116 Z2678 116),(R Z6696 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3553,(R Z7158 u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z792 79),(R Z4924 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5851,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6818 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,(R (R Z7432 u92 92) u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,Z7478,(R u65 Z20 65)⟩,⟨Z962,(R (R Z4967 u76 76) u90 90),Z962,Z962⟩,⟨Z2028,Z6000,Z2028,Z2028⟩,⟨Z2988,(R Z6843 u44 44),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z232 65),Z4148,(R (R Z7566 u88 88) u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5120,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2182,Z6290,Z2182,Z2182⟩,⟨Z3196,(R Z6971 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z471,Z4724,(R Z7677 u92 92),Z471⟩,⟨Z1482,(R Z5420 u90 90),Z1482,Z1482⟩,⟨(R u102 Z2383 102),(R Z6514 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3352,Z7098,Z3352,Z3352⟩⟩,⟨⟨Z703,(R Z4836 u8 8),Z7807,Z703⟩,⟨(R u36 Z1770 36),(R Z5580 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2750 u118 118),Z6735,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3616,Z7331,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7503 u88 88) u92 92),(R u65 Z62 65)⟩,⟨Z1023,(R Z4995 u76 76),Z1023,Z1023⟩,⟨Z2105,Z6058,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z6874 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4360,Z7593,(R u86 Z285 86)⟩,⟨(R Z1314 u18 18),Z5147,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2229,(R Z6352 u88 88),Z2229,Z2229⟩,⟨(R Z3228 u118 118),(R Z6996 u44 44),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z512,(R Z4751 u8 8),(R Z7700 u44 44),Z512⟩,⟨Z1516,Z5453,Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6568,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,Z7118,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),(R Z4880 u8 8),(R (R Z7844 u44 44) u118 118),(R u15 Z728 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5701,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u127 Z2840 127),(R Z6774 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3666,(R Z7365 u44 44),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4004 u8 8),(R Z7522 u88 88),(R u65 Z117 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5041 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2135,(R Z6122 u92 92),Z2135,Z2135⟩,⟨(R Z3093 u52 52),(R Z6896 u44 44),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4424,(R Z7635 u92 92),(R u79 Z343 79)⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨Z2304,(R Z6398 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3256 127),(R Z7027 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4772 u8 8),(R Z7736 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5513 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6648 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3510,Z7136,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z754 79),(R Z4906 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1954 102),Z5750,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2884 u52 52),(R Z6799 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3719,(R Z7405 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4072 u76 76),(R (R Z7544 u88 88) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5091,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2166,Z6168,Z2166,Z2166⟩,⟨(R u63 Z3140 63),(R Z6941 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z429,Z4527,(R (R Z7655 u44 44) u92 92),Z429⟩,⟨Z1412,Z5260,Z1412,Z1412⟩,⟨Z2348,(R Z6454 u92 92),Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z7080 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4812 u8 8),Z7765,(R u79 Z659 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5540 u90 90),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6712 u118 118),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3561,(R (R Z7165 u44 44) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4930 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5954,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6822 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3769,Z7437,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,Z7485,(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R (R Z4973 u76 76) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z2036 36),(R Z6012 u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2992,(R Z6851 u44 44),Z2992,Z2992⟩⟩,⟨⟨Z244,Z4188,(R Z7571 u92 92),Z244⟩,⟨Z1289,Z5127,Z1289,Z1289⟩,⟨Z2186,(R Z6302 u92 92),Z2186,Z2186⟩,⟨Z3201,(R Z6975 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z478,(R (R Z4734 u8 8) u76 76),(R (R Z7683 u92 92) u118 118),Z478⟩,⟨Z1496,(R Z5426 u90 90),Z1496,Z1496⟩,⟨Z2393,Z6532,Z2393,Z2393⟩,⟨Z3372,(R Z7105 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z710,(R Z4846 u8 8),(R Z7818 u44 44),Z710⟩,⟨Z1809,Z5587,Z1809,Z1809⟩,⟨(R Z2775 u22 22),Z6741,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3620,(R Z7336 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3886,(R (R (R Z7507 u44 44) u88 88) u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 Z1051 86),(R Z5005 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2112,Z6088,Z2112,Z2112⟩,⟨(R u127 Z3045 127),Z6880,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4376 u90 90),Z7601,(R u86 Z290 86)⟩,⟨Z1349,Z5175,Z1349,Z1349⟩,⟨Z2238,(R Z6360 u88 88),Z2238,Z2238⟩,⟨(R u63 Z3237 63),(R Z7004 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4756 u8 8),Z7705,(R u15 Z531 15)⟩,⟨Z1530,Z5461,Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R Z6584 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R Z4886 u8 8),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),Z5729,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6782,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3683,Z7384,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4028 u8 8),(R (R Z7526 u44 44) u88 88),(R u65 Z128 65)⟩,⟨Z1153,(R Z5054 u76 76),Z1153,Z1153⟩,⟨Z2143,Z6130,Z2143,Z2143⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6918 u88 88),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z383,Z4452,(R (R Z7641 u92 92) u118 118),Z383⟩,⟨Z1400,(R Z5227 u90 90),Z1400,Z1400⟩,⟨(R Z2318 u47 47),Z6406,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3260 127),(R Z7054 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4782 u8 8),(R Z7743 u44 44),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5519 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6660,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3524,(R Z7143 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z759 15),(R Z4910 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1961 102),Z5831,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6804 u88 88) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3739,(R Z7411 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R Z4080 u76 76),(R Z7548 u88 88),Z194⟩,⟨Z1235,Z5099,Z1235,Z1235⟩,⟨Z2170,Z6244,Z2170,Z2170⟩,⟨(R u127 Z3154 127),(R Z6949 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4544,(R Z7660 u92 92),(R u65 Z441 65)⟩,⟨Z1418,Z5265,Z1418,Z1418⟩,⟨Z2354,(R Z6472 u92 92),Z2354,Z2354⟩,⟨(R u127 Z3294 127),(R Z7084 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z676,(R (R Z4818 u8 8) u90 90),Z7776,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),(R Z6717 u88 88),(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,⟨Z3575,(R Z7172 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z935,(R Z4936 u76 76),Z935,Z935⟩,⟨Z2004,Z5968,Z2004,Z2004⟩,⟨(R u113 Z2956 113),(R (R Z6827 u92 92) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3810,(R Z7448 u44 44),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3864,(R Z7494 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z978,(R (R Z4978 u76 76) u90 90),Z978,Z978⟩,⟨(R u102 Z2060 102),Z6030,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3012 u114 114),Z6859,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4224,(R Z7577 u92 92),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1295,Z5136,Z1295,Z1295⟩,⟨Z2205,Z6316,Z2205,Z2205⟩,⟨Z3215,(R Z6981 u92 92),Z3215,Z3215⟩⟩,⟨⟨Z492,(R (R Z4739 u8 8) u76 76),Z7689,Z492⟩,⟨Z1501,Z5431,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6544,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,(R Z7109 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z718,(R Z4852 u8 8),(R Z7826 u44 44),Z718⟩,⟨(R Z1815 u100 100),Z5603,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6746 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3637,(R (R Z7341 u92 92) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z3979 u8 8),(R Z7512 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 Z1058 86),(R Z5010 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2119,Z6106,Z2119,Z2119⟩,⟨(R u127 Z3056 127),(R Z6887 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R Z4400 u90 90),Z7611,Z300⟩,⟨Z1381,Z5184,Z1381,Z1381⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6376 u88 88),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3248 127),Z7015,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4762 u8 8),(R Z7716 u118 118),(R u79 Z556 79)⟩,⟨(R u86 Z1540 86),Z5487,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),Z6604,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,Z7127,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R Z4893 u8 8),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),Z5733,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,(R Z6788 u44 44),Z2859,Z2859⟩,⟨Z3701,(R Z7393 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,(R Z4047 u8 8),(R Z7532 u88 88),Z141⟩,⟨(R Z1176 u88 88),Z5061,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,Z6148,Z2153,Z2153⟩,⟨(R u116 Z3108 116),Z6926,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z402 u88 88),Z4472,(R Z7645 u92 92),(R Z402 u88 88)⟩,⟨Z1404,(R Z5233 u90 90),Z1404,Z1404⟩,⟨Z2331,Z6416,Z2331,Z2331⟩,⟨(R u63 Z3265 63),(R Z7066 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4801 u8 8),Z7750,(R u15 Z634 15)⟩,⟨Z1623,(R Z5529 u90 90),Z1623,Z1623⟩,⟨(R u113 Z2633 113),(R Z6676 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,Z7151,Z3546,Z3546⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4919 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5842,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u49 Z2926 49),(R Z6813 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3758,(R Z7427 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4104 u76 76),(R Z7553 u88 88),(R u1 Z201 1)⟩,⟨Z1256,(R Z5104 u90 90),Z1256,Z1256⟩,⟨Z2174,Z6252,Z2174,Z2174⟩,⟨(R u127 Z3165 127),(R Z6953 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4644,(R (R Z7665 u92 92) u118 118),(R u65 Z450 65)⟩,⟨Z1468,Z5296,Z1468,Z1468⟩,⟨(R u48 Z2361 48),(R (R Z6486 u92 92) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3316 u112 112),(R Z7088 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z689,(R (R Z4823 u8 8) u90 90),(R Z7782 u44 44),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5570 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6724,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R (R Z7308 u88 88) u92 92),Z3585,Z3585⟩⟩,⟨⟨Z940,(R Z4958 u76 76),Z940,Z940⟩,⟨Z2010,(R Z5982 u92 92),Z2010,Z2010⟩,⟨Z2971,Z6831,Z2971,Z2971⟩,⟨Z3817,Z7457,Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34999 ok34999)
