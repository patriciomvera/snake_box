import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s35490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 1098976173398786098) (lf 90117)) (node (lf 417827) (lf 1135043453861691416) (lf 417827) (lf 417827)) (node (lf 14027440272) (lf 122609640030250) (lf 14027440272) (lf 14027440272)) (node (lf 112434676557187076642734132) (lf 108858899480588) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 92368641532036) (lf 107213658423336) (lf 990906280519106630) (lf 92368641532036)) (node (lf 11215908654132681310224) (lf 7084369471799921393704) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406036) (lf 1099000917913403462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 79168327057424) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 1135009369000722484) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135028616763703452) (lf 747672311913824264) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3408145) (lf 990883184466690086) (lf 3408145) (lf 3408145))) (node (node (lf 12550643867) (lf 9298275985030361579536) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276495052932) (lf 105012487651336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 118756383490056) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 945857082320945200) (lf 3522881) (lf 3522881)))) (node (node (node (lf 873778601320824964) (lf 3506559) (lf 972888582535069752) (lf 873778601320824964)) (node (lf 819750800968704134) (lf 8043564128240474112028) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605361361107) (lf 122609640030256) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 7248609292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206973497100812292) (lf 107214597963828) (lf 1098989367538286666) (lf 1206973497100812292)) (node (lf 133053390676114) (lf 9150539916047970631720) (lf 133053390676114) (lf 133053390676114)) (node (lf 118211661586583) (lf 122610312216668) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599005) (lf 8117513229723985657876) (lf 16980599005) (lf 16980599005))) (node (node (lf 83418980732527781374738436) (lf 7822122127965194256400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 1117010363385823284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942187) (lf 945830694041813000) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 134148203610154) (lf 3473693) (lf 3473693))) (node (node (lf 10478164980977407000588) (lf 864783491727163416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4765294601) (lf 1099000913752653832) (lf 4765294601) (lf 4765294601)) (node (lf 16040943823) (lf 1098959680723648524) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 945864778902454320) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764803079) (lf 963877532305375248) (lf 1098979471933636664) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 7084387479601361141788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327135158341) (lf 105015306715186) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393785) (lf 945837291111530516) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222791) (lf 927848737836482614) (lf 115455969525842) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 9150404811357684154414) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033349713947) (lf 666607512983797768) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056439) (lf 801731996492890150) (lf 2056439) (lf 2056439))) (node (node (lf 3691192343) (lf 6862972500923845558288) (lf 3691192343) (lf 3691192343)) (node (lf 2072733) (lf 9298276005921082507318) (lf 2072733) (lf 2072733)) (node (lf 7852597349) (lf 8117396129536604045320) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 108858899480618) (lf 3244331) (lf 3244331))) (node (node (lf 1319067) (lf 102258474123288) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 122605479002132) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 7248101388) (lf 7852679219) (lf 7852679219)) (node (lf 3490139) (lf 13959528496) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1140924423) (lf 136352529055768) (lf 8117513256112264724548) (lf 1140924423)) (node (lf 91277957943850287122169870) (lf 9298275991627431346204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 1004418178778546244) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302812229816) (lf 81371108605972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87970662170760) (lf 981890277923356707) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 6567707497755597504520) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 7748515307749944885286) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598996) (lf 9150404794865009737744) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559289) (lf 9298276011418640646208) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 9002902895471056437256) (lf 16040911015) (lf 16040911015)) (node (lf 3506485) (lf 7248609322) (lf 3506485) (lf 3506485))) (node (node (lf 2214830105) (lf 1116994970222805016) (lf 2214830105) (lf 2214830105)) (node (lf 1504262753983479878) (lf 1004410480183771174) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 66528306159701) (lf 891813885987192844) (lf 66528306159701) (lf 66528306159701)) (node (lf 3244397) (lf 134148204101680) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 972885284000137272) (lf 155659)) (node (lf 15302197380) (lf 7084306414808068325404) (lf 15302197380) (lf 15302197380)) (node (lf 63228026200147) (lf 12818677802) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028069) (lf 13959495692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885804043) (lf 878307491728326696) (lf 972892981521170502) (lf 2885804043)) (node (lf 63225878454323) (lf 9297978760649094119464) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 111063493050442) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 936857584076898324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 954842291477086224) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 981890277923356724) (lf 66524279021593) (lf 66524279021593)) (node (lf 2883676) (lf 882780298319052808) (lf 2883676) (lf 2883676)) (node (lf 3178773) (lf 1098969576329019430) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 819740897712504856) (lf 12550627467) (lf 12550627467)) (node (lf 5302181895) (lf 1004410478170505224) (lf 5302181895) (lf 5302181895)) (node (lf 16040943819) (lf 9003001974662858768392) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 101162317971504) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 107215269134371) (lf 114361558171704) (lf 4630585349)) (node (lf 1035927981531652230) (lf 837755296490618908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 12818645040) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 7231871355800711905300) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 107215269134388) (lf 14497218668) (lf 1171471)) (node (lf 64324987412501) (lf 9298140890235679752232) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 14497079404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549853) (lf 118757188763668) (lf 16980549853) (lf 16980549853))) (node (node (lf 83418980840616371656237060) (lf 9297861653864642740240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16845856947) (lf 1135043453861691444) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 74774038839304) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 909828284765110314) (lf 3440927) (lf 3440927))) (node (node (lf 10805813397) (lf 1116985074618007576) (lf 10805813397) (lf 10805813397)) (node (lf 180324605132808) (lf 122607894986764) (lf 180324605132808) (lf 180324605132808)) (node (lf 16040714415) (lf 945847186716147724) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 108858899480624) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10134560903) (lf 3489947672) (lf 972886384317087812) (lf 10134560903)) (node (lf 101716168335497) (lf 7896071240443822080028) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995510293) (lf 1004411580903374904) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583224) (lf 81371108556820) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1187857) (lf 1116999922186387510) (lf 1098999269853921372) (lf 1187857)) (node (lf 101717107957927) (lf 9150422825756193669166) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 828737101985054728) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 909818389160394790) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 8043564121643404345360) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 7822347334334842257472) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 7305793433487435923464) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 13959495722) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 117653515960344) (lf 1826977) (lf 1826977)) (node (lf 14027415749) (lf 1004413777510744084) (lf 14027415749) (lf 14027415749)) (node (lf 7718199347) (lf 107756703318028) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 115455700910128) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2751537157) (lf 85766403686428) (lf 990910678431400004) (lf 2751537157)) (node (lf 130854635823270) (lf 7600842277067709333544) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510599237829) (lf 122608700686404) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 801722104512135188) (lf 2056315) (lf 2056315))) (node (node (lf 114359947894920) (lf 1135014321366990912) (lf 114359947894920) (lf 114359947894920)) (node (lf 66524279136309) (lf 864791188308672564) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 936830095480487944) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 9002893904764476096550) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 9150422809263519252496) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 9150566961834990714964) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 118761215557640) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522871) (lf 882803388063301680) (lf 3522871) (lf 3522871))) (node (node (lf 2214797329) (lf 981890277923356696) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967755) (lf 1004418176765280294) (lf 131405666967755) (lf 131405666967755)) (node (lf 64329148440629) (lf 118759604289548) (lf 64329148440629) (lf 64329148440629)) (node (lf 3285391) (lf 7305793456577180106802) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 9002893914660080746552) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 9297915703657241051164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 105015708942384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 115455969345548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 878301994572759086) (lf 1098997069622706246) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 7600923341861002149928) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1540295949585793046) (lf 13960208488) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 68727329366109) (lf 891794097328144404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004465171) (lf 1134986279256260624) (lf 29139004465171) (lf 29139004465171)) (node (lf 136901614297257) (lf 981897974504865844) (lf 136901614297257) (lf 136901614297257)) (node (lf 2883616) (lf 74773770354696) (lf 2883616) (lf 2883616)) (node (lf 3375385) (lf 108856349163562) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 122609506254856) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501029) (lf 747678904554258444) (lf 8389501029) (lf 8389501029)) (node (lf 3424585) (lf 114362363183152) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 878297594512916496) (lf 945857084065988664) (lf 10000343173)) (node (lf 57727649128487) (lf 963856087936040988) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043744303020015894674) (lf 1004403883919212594) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 747678908983590932) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 117653516083252) (lf 134154378182760) (lf 5301739535)) (node (lf 11363716797751741530132) (lf 864786790262145070) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136354006221012) (lf 122610311299164) (lf 136354006221012) (lf 136354006221012)) (node (lf 1007679) (lf 990873289130475540) (lf 1007679) (lf 1007679))) (node (node (lf 954848892909928580) (lf 6862945479326081286160) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953542813) (lf 7896071254737473241142) (lf 12953542813) (lf 12953542813)) (node (lf 1990887) (lf 936846588155150344) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 114362363183146) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 837765192095219736) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 14967046156) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944113) (lf 1098969576328445964) (lf 7449944113) (lf 7449944113)) (node (lf 3391829) (lf 990902974870536240) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 107214866432024) (lf 909834883848290372) (lf 13355835527)) (node (lf 10994520702000933650442) (lf 8043708243428550230044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12544308438262509879316) (lf 122610043519032) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775554745) (lf 882786895388868628) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175837705) (lf 963877535123947578) (lf 120953527664732) (lf 26939175837705)) (node (lf 100617327796375) (lf 7896071250339426730030) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 118756382703624) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958079) (lf 990883183661023270) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 837748699420852240) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 8043735284817523802176) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 8117450172732132589576) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 115455700910122) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 864791188308672536) (lf 1826971) (lf 1826971)) (node (lf 120960239354052) (lf 1004423673115541524) (lf 120960239354052) (lf 120960239354052)) (node (lf 16443662515) (lf 115454224236556) (lf 16443662515) (lf 16443662515)) (node (lf 3514795) (lf 14496366640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2751668233) (lf 878307490923020316) (lf 990899677141106756) (lf 2751668233)) (node (lf 3288719401) (lf 819747494782468136) (lf 3288719401) (lf 3288719401)) (node (lf 119311307415701) (lf 122609506762822) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255332443) (lf 7748461254658811691028) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 1135023667417153620) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 1116992771199516724) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853205) (lf 666607518621007880) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 114360350244902) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 7896071233846752313360) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 14967046207) (lf 1630403) (lf 1630403)) (node (lf 8121032805) (lf 1098992667415445512) (lf 8121032805) (lf 8121032805)) (node (lf 3506491) (lf 118759201587248) (lf 3506491) (lf 3506491))) (node (node (lf 270353) (lf 981901273039798296) (lf 270353) (lf 270353)) (node (lf 131405666967695) (lf 122606687420454) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306045013) (lf 891820483057057804) (lf 66528306045013) (lf 66528306045013)) (node (lf 3506545) (lf 936857586090164274) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 891813888269008952) (lf 1204359)) (node (lf 96218610196615) (lf 7084333436405832597532) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222074355730) (lf 122608834625584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982748884) (lf 14496399372) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 15944059559947) (lf 878307492130979886) (lf 1098987168515031110) (lf 15944059559947)) (node (lf 133603213598867) (lf 9150449844055423057960) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 1004423677276291154) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065690716) (lf 114359142252564) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 29138736029701) (lf 6715317483540607893520) (lf 29138736029701) (lf 29138736029701)) (node (lf 136351858475176) (lf 981901273039798324) (lf 136351858475176) (lf 136351858475176)) (node (lf 827459) (lf 882780298319101960) (lf 827459) (lf 827459)) (node (lf 3522841) (lf 14495907882) (lf 3522841) (lf 3522841))) (node (node (lf 10477894764999764770828) (lf 783718697226534936) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035941177349128326) (lf 105012488110088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909415) (lf 118757188075532) (lf 909415) (lf 909415)) (node (lf 3260747) (lf 107759119401008) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 878301992559493136) (lf 118759604715576) (lf 13221666949)) (node (lf 31339370061833) (lf 7084369465202851627036) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 1004418177570586674) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 801722100888190996) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 136347495456820) (lf 1098997070428012626) (lf 11745239183)) (node (lf 31339772796967) (lf 1116988373152989230) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 14966161512) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 1098959680724369428) (lf 2105591) (lf 2105591))) (node (node (lf 116558702747780) (lf 9150341744470226436112) (lf 116558702747780) (lf 116558702747780)) (node (lf 16980074653) (lf 7896161326730020814902) (lf 16980074653) (lf 16980074653)) (node (lf 1990851) (lf 9002812823478508863496) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 107759387836458) (lf 3326247) (lf 3326247))) (node (node (lf 221199) (lf 963865983540641816) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 14966161420) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 202317522337840) (lf 111055640805388) (lf 202317522337840) (lf 202317522337840)) (node (lf 3490135) (lf 115462680231984) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 113262784528408) (lf 114362363478084) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 9298113862040845713436) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771155) (lf 1099000916973879352) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641107641) (lf 945837291111579668) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10035244966473436872712) (lf 954868679756480547) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925158) (lf 9298086850338686091310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1098953083653816328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050817) (lf 6789203551122010554406) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143619751945) (lf 981863889644191760) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047669792) (lf 9150548936441364922432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274535) (lf 936857583271591944) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 14496399402) (lf 3326259) (lf 3326259))) (node (node (lf 1564815) (lf 1135007169977434136) (lf 1564815) (lf 1564815)) (node (lf 14765654212) (lf 122606686912550) (lf 14765654212) (lf 14765654212)) (node (lf 16846315699) (lf 7248150540) (lf 16846315699) (lf 16846315699)) (node (lf 3260771) (lf 120953527566384) (lf 3260771) (lf 3260771)))) (node (node (node (lf 756683911430455428) (lf 1135014318951071772) (lf 1098986069003403332) (lf 756683911430455428)) (node (lf 35737416572945) (lf 954855485616848936) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 108864469794886) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 7305793440084505690132) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1135043458626453624) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 954865381221548084) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 6789149491433807593480) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 990910676418134054) (lf 3260685) (lf 3260685))) (node (node (lf 6107127819) (lf 7896161305839299887120) (lf 6107127819) (lf 6107127819)) (node (lf 5704818693) (lf 1004384089891045384) (lf 5704818693) (lf 5704818693)) (node (lf 991337) (lf 945830695786921992) (lf 991337) (lf 991337)) (node (lf 3408193) (lf 882806686598234160) (lf 3408193) (lf 3408193))) (node (node (lf 12953329809) (lf 1117010363385823256) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 14965669930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187077582389332) (lf 107759387836428) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3277173) (lf 972892980178993202) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 7305793459875714990136) (lf 155653)) (node (lf 1384581) (lf 6420223628153316507676) (lf 1384581) (lf 1384581)) (node (lf 1728595) (lf 14967046186) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1098987168514752524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1138699) (lf 878301994170105896) (lf 114362497695814) (lf 1138699)) (node (lf 1466419) (lf 7822239234749645635624) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1004418179181199434) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250203) (lf 882786897804951572) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 819734300642705424) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 927847081589604404) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 747672312182259720) (lf 1827035) (lf 1827035)) (node (lf 3440913) (lf 990883184735125542) (lf 3440913) (lf 3440913))) (node (node (lf 14698127515) (lf 756690501989793816) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 860285394489851912) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1098997065461956616) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 118759604289584) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3539327) (lf 909828286778523704) (lf 1089541)) (node (lf 1035927981531660455) (lf 9150368772665060474908) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410819158163) (lf 14497079344) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 134148204068876) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206980094371930122) (lf 107214866432052) (lf 115462680412242) (lf 1206980094371930122)) (node (lf 1089973376620322962) (lf 9298113868637915480104) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571270) (lf 14496366655) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719069) (lf 945837292588253204) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371656237074) (lf 7895909104260166680592) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11585104751532957909018) (lf 1135024762163740724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876611) (lf 118756382998536) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 828760191729549354) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875768844) (lf 954855485616750616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7047012361) (lf 122606686879756) (lf 7047012361) (lf 7047012361)) (node (lf 16040943791) (lf 91262283989004) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 118760543928368) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617368583) (lf 107212852920344) (lf 1098979471933669432) (lf 2617368583)) (node (lf 10920940896786848227336) (lf 7822257242551085383708) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 46734814781461) (lf 122607492759602) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 118757188255764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 954870335600754742) (lf 1098993765584797778) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 9297978763947629002798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374922) (lf 747672307484426248) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056431) (lf 828753594659766310) (lf 2056431) (lf 2056431))) (node (node (lf 5838675991) (lf 7084333429808762830864) (lf 5838675991) (lf 5838675991)) (node (lf 138551351525532) (lf 7822284280641524072506) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258181) (lf 828737105206640648) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 990902974870536234) (lf 3260715) (lf 3260715))) (node (node (lf 1319063) (lf 105557411659800) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 1004403881905946644) (lf 14698504331) (lf 14698504331)) (node (lf 7986896947) (lf 134148203560972) (lf 7986896947) (lf 7986896947)) (node (lf 3539291) (lf 134154378182704) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1677795335) (lf 138551552344088) (lf 945863680867319876) (lf 1677795335)) (node (lf 91277957943850287122137102) (lf 783718697629237288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 122610043617348) (lf 134704470319301) (lf 134704470319301)) (node (lf 1121531563521802424) (lf 1098959680723877908) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 936836693155233928) (lf 981890277923381312) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558581) (lf 9298140893534214635566) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 7231790284410349322248) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 8117450189224807006246) (lf 3195139) (lf 3195139))) (node (node (lf 10330428896601853558792) (lf 9297978747454954586128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 7896161339924160348238) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 972888579313844232) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 134148204068906) (lf 3359031) (lf 3359031))) (node (node (lf 2214830097) (lf 927847081589604376) (lf 2214830097) (lf 2214830097)) (node (lf 1504262753983479822) (lf 1004411579695415334) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 66528306159669) (lf 909828284765110284) (lf 66528306159669) (lf 66528306159669)) (node (lf 3260781) (lf 7231952437086679138354) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 8117450199120411656248) (lf 286739)) (node (lf 1368103) (lf 7822176177757792567324) (lf 1368103) (lf 1368103)) (node (lf 50033483997203) (lf 134155384815658) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028053) (lf 13959528460) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5033287691) (lf 95661001654307) (lf 990910678565617734) (lf 5033287691)) (node (lf 32439284424723) (lf 7084387486198430908456) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426781003847) (lf 122609103339594) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 972886381095862292) (lf 2072701) (lf 2072701))) (node (node (lf 15944596496403) (lf 963849490866044944) (lf 15944596496403) (lf 15944596496403)) (node (lf 94300641436780481642561560) (lf 1116998268757737524) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 23623073824) (lf 891787497708011528) (lf 23623073824) (lf 23623073824)) (node (lf 3277077) (lf 97859890708522) (lf 3277077) (lf 3277077))) (node (node (lf 14698111115) (lf 864776894657298456) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 891817738707189768) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 74774039298056) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 1098979471933243440) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 107212047581200) (lf 114361558204472) (lf 1409392645)) (node (lf 1384489) (lf 864776894657495068) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 14966128688) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 7748380189865518874644) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 113262784528436) (lf 120960238551132) (lf 1140973579)) (node (lf 64325255864341) (lf 9298275998224501112872) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 14967046252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 118757188796436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108525670547) (lf 6420223621556246741008) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109979) (lf 7822257256844736544822) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 1098953083654111240) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 114361557778474) (lf 3490079) (lf 3490079))) (node (node (lf 14832378013) (lf 1134999473395925016) (lf 14832378013) (lf 14832378013)) (node (lf 180326886850568) (lf 122608700391436) (lf 180326886850568) (lf 180326886850568)) (node (lf 1076488969238724782) (lf 118758396182540) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3277139) (lf 1098987168514752560) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208302727) (lf 4496719896) (lf 8117459212916736180292) (lf 11208302727)) (node (lf 12416524425) (lf 8043645193033766928412) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045589) (lf 122609506648120) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693419988264484920) (lf 1098959680723828756) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 9346855575561) (lf 1135014320695902262) (lf 14496399464) (lf 9346855575561)) (node (lf 135802102669491) (lf 9297996778346138517550) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 882780298318807048) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 114360349753382) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 9150368766067990708240) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 9150512907644345892928) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 936856483759947784) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 13959528490) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 119852807651352) (lf 1269911) (lf 1269911)) (node (lf 14832771275) (lf 122609506353172) (lf 14832771275) (lf 14832771275)) (node (lf 16577896691) (lf 108856349163532) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 115455969345584) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666230281) (lf 107212853116956) (lf 118760409989188) (lf 22541666230281)) (node (lf 130854635823246) (lf 7822203205952626606120) (lf 130854635823246) (lf 130854635823246)) (node (lf 134705007239381) (lf 107764958199876) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389615731) (lf 801722104780570644) (lf 8389615731) (lf 8389615731))) (node (node (lf 1204243) (lf 963883583041880142) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 927841584031383604) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 7748299118475156291592) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 891803992664358950) (lf 3293443) (lf 3293443))) (node (node (lf 1946378259) (lf 9297996761853464100880) (lf 1946378259) (lf 1946378259)) (node (lf 614467) (lf 9298140914424935563348) (lf 614467) (lf 614467)) (node (lf 8121032807) (lf 990906276358357000) (lf 8121032807) (lf 8121032807)) (node (lf 3178809) (lf 891810587452260400) (lf 3178809) (lf 3178809))) (node (node (lf 4362346521) (lf 1116998268757737496) (lf 4362346521) (lf 4362346521)) (node (lf 114912858300559) (lf 122610043371558) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867109) (lf 990893079265738764) (lf 68727597867109) (lf 68727597867109)) (node (lf 3375473) (lf 936856486578520114) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 936857586492817464) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 783712100559470620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 107764957872176) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863572) (lf 1098993765584617484) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13624270987) (lf 878304193596047406) (lf 990900776652734534) (lf 13624270987)) (node (lf 102816619585683) (lf 7822284270745919422504) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 14966980712) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 909808495569223700) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496389) (lf 6198808649475800924176) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184553) (lf 1117005965339246644) (lf 136902151184553) (lf 136902151184553)) (node (lf 843877) (lf 74774038790152) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 111055640854570) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 981870486713761816) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486173319) (lf 1004418174752014344) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441399517284) (lf 81367081844748) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457353) (lf 945863679390810160) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122437) (lf 79168327147536) (lf 9002956965054864048184) (lf 1122437)) (node (lf 31338833174537) (lf 981870486713958428) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929188018558074372242) (lf 1004410480989077554) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 747678909252026388) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 117660831105076) (lf 134154378182764) (lf 5301985295)) (node (lf 1387172460461703188) (lf 927837185984856110) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16644776150) (lf 122610311331932) (lf 16644776150) (lf 16644776150)) (node (lf 974959) (lf 9003001981259928535060) (lf 974959) (lf 974959))) (node (node (lf 116558702747794) (lf 7084306408210998558736) (lf 116558702747794) (lf 116558702747794)) (node (lf 16980123835) (lf 8043645207327418089526) (lf 16980123835) (lf 16980123835)) (node (lf 1892547) (lf 7748434226463977652232) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 118760409694250) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 864786790262095896) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 122610311200780) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315726385) (lf 3221569548) (lf 7315726385) (lf 7315726385)) (node (lf 3424597) (lf 111057654333488) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 105557411520536) (lf 909834884116725828) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 7896161312436369653788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308438262509764628) (lf 122607895380024) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775325369) (lf 891794094777827348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10035172900632860393480) (lf 1116999922454822970) (lf 1098999263142936668) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 8043645202929371578414) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 990866690986311688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1827007) (lf 91266444820518) (lf 1827007) (lf 1827007))) (node (node (lf 963870385950048390) (lf 864770297587728400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 9150539929242110165056) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 882780300735184904) (lf 7449944167) (lf 7449944167)) (node (lf 3195187) (lf 115455969345578) (lf 3195187) (lf 3195187))) (node (node (lf 1237135) (lf 954863182198259736) (lf 1237135) (lf 1237135)) (node (lf 13960298692) (lf 122605479460884) (lf 13960298692) (lf 13960298692)) (node (lf 16577880275) (lf 14495907852) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 14496399408) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79790579942186610048679940) (lf 963877533110681628) (lf 990899677409542212) (lf 79790579942186610048679940)) (node (lf 35737416622097) (lf 837761893560385576) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771093) (lf 1004418178912763974) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255266875) (lf 828743702276407316) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 981902379597906006) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 1135007169977434164) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 666607518889443336) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178761) (lf 945847188192903206) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 8043645186436697161744) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 14966128703) (lf 1663171) (lf 1663171)) (node (lf 860261) (lf 972892977360420872) (lf 860261) (lf 860261)) (node (lf 3522875) (lf 990889780730806320) (lf 3522875) (lf 3522875))) (node (node (lf 532513) (lf 1117009263874179096) (lf 532513) (lf 532513)) (node (lf 131405532717255) (lf 105014501408806) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306044981) (lf 945863679390810124) (lf 66528306044981) (lf 66528306044981)) (node (lf 3539313) (lf 891810589734125618) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 891813888537444408) (lf 1597575)) (node (lf 127005338443943) (lf 7600842270470639566876) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953392339) (lf 122609103093808) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 120953259130892) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 963877534318641198) (lf 1098987168515063878) (lf 15944059559941)) (node (lf 102266796662930) (lf 9298023796645367906344) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311441649815) (lf 122609640210514) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037532) (lf 114359142285332) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 46732801155093) (lf 6862891436130552741904) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261800) (lf 1117009263874179124) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 891787497708060680) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 120952453464106) (lf 3375389) (lf 3375389))) (node (node (lf 85837127537679366701088780) (lf 92362466721816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 122604674154504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909391) (lf 990873288056143884) (lf 909391) (lf 909391)) (node (lf 3293515) (lf 107759387836464) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1613957) (lf 864770297587589136) (lf 990893080071340088) (lf 1613957)) (node (lf 57728186064937) (lf 7822239228152575868956) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995625029) (lf 122610043469874) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 882786895388819476) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 138551552344116) (lf 990907373722501202) (lf 13892722831)) (node (lf 65424767508531) (lf 1135002771930906670) (lf 65424767508531) (lf 65424767508531)) (node (lf 67626206978123) (lf 134153237332072) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 91262686674982) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 9297915697060171284496) (lf 1237015) (lf 1237015)) (node (lf 1581213) (lf 9150539923744552026166) (lf 1581213) (lf 1581213)) (node (lf 1089999768121016514) (lf 7231952413996934955016) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3424553) (lf 114362497417258) (lf 3424553) (lf 3424553))) (node (node (lf 516123) (lf 1116988373152940056) (lf 516123) (lf 516123)) (node (lf 14698537163) (lf 134155384815628) (lf 14698537163) (lf 14698537163)) (node (lf 202317388120112) (lf 115454224187404) (lf 202317388120112) (lf 202317388120112)) (node (lf 3359067) (lf 14497218608) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 117660831105048) (lf 114362363510852) (lf 1122313)) (node (lf 26941189349391) (lf 8043744272225569259548) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 1004411581708681284) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303956054201) (lf 118757188304916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10035244966473436856328) (lf 954868679756505152) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9076653869361651925142) (lf 7896161322331974303790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 6124985639985762959368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 972878685722312742) (lf 17249018049) (lf 17249018049))) (node (node (lf 31337759285257) (lf 1116971880478572560) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047604256) (lf 9298122889031309770816) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7986798631) (lf 972886380290555912) (lf 7986798631) (lf 7986798631)) (node (lf 3375413) (lf 134154915053610) (lf 3375413) (lf 3375413))) (node (node (lf 1826959) (lf 864793387331960856) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 105014500917286) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 134148203610124) (lf 16309182643) (lf 16309182643)) (node (lf 3309923) (lf 1098999263142838320) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79174032212100) (lf 878297596123529256) (lf 1098986069003436100) (lf 79174032212100)) (node (lf 4362477609) (lf 963862685005807656) (lf 4362477609) (lf 4362477609)) (node (lf 134704470204565) (lf 122608834904134) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 936856484565254164) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 963872580610506804) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353237) (lf 7231871349203642138632) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 118758396723238) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 8043735258429244735504) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 1004393985495842824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032745) (lf 9002956938666584981512) (lf 8121032745) (lf 8121032745)) (node (lf 3440961) (lf 891813885987192880) (lf 3440961) (lf 3440961))) (node (node (lf 105563922071696) (lf 1135024762163740696) (lf 105563922071696) (lf 105563922071696)) (node (lf 8781650092566125265038) (lf 122607894986794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187077582258228) (lf 1098986069003108364) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3309941) (lf 118759202029618) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 936856486981173304) (lf 90119)) (node (lf 1876137) (lf 756690502795198492) (lf 1876137) (lf 1876137)) (node (lf 50033618231379) (lf 12818645034) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 111057654333452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2885787659) (lf 864783491727163427) (lf 114362497728582) (lf 2885787659)) (node (lf 32439284441139) (lf 7896026211044618059816) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002017000365523092) (lf 122610043666506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250171) (lf 882786898073387028) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 837748699420622864) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 954868679756480564) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 9002758780282980319240) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 91266713714726) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 783712100156669976) (lf 12550627475) (lf 12550627475)) (node (lf 5839118407) (lf 1004400582565707784) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 990866691792273416) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 990893079265738800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 13086654499) (lf 909828287046959160) (lf 872488965)) (node (lf 1035923583082487942) (lf 9297942725255005323292) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133604958691475) (lf 14967046192) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896951) (lf 134148204101644) (lf 7986896951) (lf 7986896951))) (node (node (lf 1206980094170578948) (lf 105557411659811) (lf 115462680445010) (lf 1206980094170578948)) (node (lf 31339638579221) (lf 9150548923247225389096) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 14497079400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050869) (lf 9002956945263654748180) (lf 17249050869) (lf 17249050869))) (node (node (lf 83418980840614172431630340) (lf 8043483056850111528976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 1117012562409111604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 990866690986606600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 118759201587242) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 963862685005709336) (lf 10537361557) (lf 10537361557)) (node (lf 7046995977) (lf 14965669900) (lf 7046995977) (lf 7046995977)) (node (lf 16040911055) (lf 91262686642188) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 990900775847247920) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 107213658325016) (lf 7453376426261984362564) (lf 4765048839)) (node (lf 12416524455) (lf 7600923335263932383260) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158293) (lf 1099000916571226162) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693419988264583272) (lf 990873288056324116) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13892968591) (lf 963877534855512118) (lf 120960775422044) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 7084387489496965791790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 74769609359368) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056415) (lf 882796790993518630) (lf 2056415) (lf 2056415))) (node (node (lf 5838659603) (lf 7822203192758487072784) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 9150449853951027707962) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 828737105475076104) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 111057654333482) (lf 3309867) (lf 3309867))) (node (node (lf 1319055) (lf 113254932578328) (lf 1319055) (lf 1319055)) (node (lf 15772246155) (lf 1004410478975811604) (lf 15772246155) (lf 15772246155)) (node (lf 8255332435) (lf 97859890708492) (lf 8255332435) (lf 8255332435)) (node (lf 3318163) (lf 118761349333040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 756690503801831452) (lf 945863681135755332) (lf 13745036271621)) (node (lf 131403384938639) (lf 6862972514117985091624) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 1004423676336767044) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315055288) (lf 7305712375291212873748) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 114358941237384) (lf 981891934036115520) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772813353) (lf 9298276001523035996206) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 7305577260705321746440) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227907) (lf 882796793409601574) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450345598984) (lf 7084387473004291375120) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 909801898767892488) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 134148204101674) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 954868679756480536) (lf 4362346525) (lf 4362346525)) (node (lf 1504262753983447054) (lf 1004413778718703654) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727329415253) (lf 114361557778444) (lf 68727329415253) (lf 68727329415253)) (node (lf 3309933) (lf 828760194950823986) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 882806689014251576) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 8043537106642709839900) (lf 56628003282983) (lf 56628003282983)) (node (lf 63228026216531) (lf 105015306240048) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205973) (lf 990907372917112844) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2885902347) (lf 95662008336430) (lf 118760544206918) (lf 2885902347)) (node (lf 63225878470707) (lf 7822257249148155150376) (lf 63225878470707) (lf 63225878470707)) (node (lf 47834326425623) (lf 14967046352) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 8117459186528457113620) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29138736029715) (lf 981863889643962384) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288719529) (lf 1135012667535654964) (lf 106115288719529) (lf 106115288719529)) (node (lf 23623073824) (lf 118756382949384) (lf 23623073824) (lf 23623073824)) (node (lf 3293461) (lf 101158828245034) (lf 3293461) (lf 3293461))) (node (node (lf 14698373275) (lf 927827290380009496) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 1004411577682149384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 137454927306954) (lf 1098953083654569992) (lf 137454927306954) (lf 137454927306954)) (node (lf 3342661) (lf 891820483057057840) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 878287698908119056) (lf 8117513249515194957880) (lf 4630618117)) (node (lf 31339370061863) (lf 927827290380206108) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361344659) (lf 134153237332016) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 972868788909555732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 116553870237748) (lf 120960238583900) (lf 1140973575)) (node (lf 1387139475112869908) (lf 819750793317351470) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762043093) (lf 134155385634932) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007735) (lf 1098997066267262996) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 756683905725431824) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 9150422830154240180278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 101162049536042) (lf 3522847) (lf 3522847))) (node (node (lf 14832345237) (lf 95661001654296) (lf 14832345237) (lf 14832345237)) (node (lf 180326886834184) (lf 122608834625548) (lf 180326886834184) (lf 180326886834184)) (node (lf 7449976937) (lf 91266444738572) (lf 7449976937) (lf 7449976937)) (node (lf 3293523) (lf 945866977925742640) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 13086654488) (lf 891820485607211076) (lf 13355786375)) (node (lf 101166412513416) (lf 9150449837458353291292) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135043605) (lf 1004418177973239864) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988130267192) (lf 801722100888240148) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 26939175854093) (lf 878307492936286266) (lf 134154915053672) (lf 26939175854093)) (node (lf 101717107859607) (lf 7600923345159537033262) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 891787497707765768) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 945847186716229670) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 9297942718657935556624) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 9298086860234290741312) (lf 1581247) (lf 1581247)) (node (lf 2007269) (lf 7748515291257270468616) (lf 2007269) (lf 2007269)) (node (lf 3211569) (lf 118761349333034) (lf 3211569) (lf 3211569))) (node (node (lf 1269903) (lf 136347495333912) (lf 1269903) (lf 1269903)) (node (lf 14832722117) (lf 1004418175557320724) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 111055640854540) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 1098993765584617520) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1677860873) (lf 878301993364799516) (lf 118760410021956) (lf 1677860873)) (node (lf 1071961176664227982) (lf 9150368779262130241576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 122608700719172) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 1117005970372755534) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 954863182198259764) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 972858892499451912) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 909818391442309158) (lf 3318163) (lf 3318163))) (node (node (lf 1946378251) (lf 7600923328666862616592) (lf 1946378251) (lf 1946378251)) (node (lf 680003) (lf 9298276022413756923988) (lf 680003) (lf 680003)) (node (lf 860263) (lf 114358336946184) (lf 860263) (lf 860263)) (node (lf 3359035) (lf 114361155076144) (lf 3359035) (lf 3359035))) (node (node (lf 270361) (lf 1135012667535654936) (lf 270361) (lf 270361)) (node (lf 131405666967751) (lf 1004423674323501094) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 101162049536012) (lf 68727597867093) (lf 68727597867093)) (node (lf 3457393) (lf 882803390479368242) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 972886383511781432) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 6715398554930970476572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438002440724053245970) (lf 122608700391472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 120960775323660) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13624369291) (lf 864786790262095907) (lf 990900776921169990) (lf 13624369291)) (node (lf 133603213631667) (lf 7896071247040891846696) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415315) (lf 14966980716) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711436586065756268) (lf 9002920916466635718676) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532897448) (lf 1135020364117164084) (lf 105565532897448) (lf 105565532897448)) (node (lf 876645) (lf 801715503818473480) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 13959036970) (lf 3424537) (lf 3424537))) (node (node (lf 18143888187405) (lf 1116978477548142616) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865442498) (lf 122610043125768) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 882786895388639244) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 118760409694256) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 79169333919760) (lf 990910677626093624) (lf 13221568645)) (node (lf 57728185999399) (lf 1116978477548339228) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206032956583854226) (lf 1004411580500721714) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 9002758786880050085908) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 119859854393396) (lf 118761349513298) (lf 9731956875)) (node (lf 1387172460663054356) (lf 954858784151732270) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 16644776148) (lf 1099000919389798492) (lf 16644776148) (lf 16644776148)) (node (lf 1720442135784570942) (lf 81371109064724) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 116558232961156) (lf 7822176171160722800656) (lf 116558232961156) (lf 116558232961156)) (node (lf 1532061) (lf 9150449851752004452406) (lf 1532061) (lf 1532061)) (node (lf 1990891) (lf 801715507442368520) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 990899676335603754) (lf 3260711) (lf 3260711))) (node (node (lf 270351) (lf 927837185984806936) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 12818645004) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 202317522370664) (lf 101158828195852) (lf 202317522370664) (lf 202317522370664)) (node (lf 3359063) (lf 111057922768944) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 105557613084696) (lf 9002920942854914785348) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 8043735265026314502172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510599237843) (lf 105015709368376) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956283609) (lf 909808493555744788) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035244958226898321416) (lf 1135014320964337722) (lf 134148204101736) (lf 10035244958226898321416)) (node (lf 135801968418967) (lf 9150449847353957941294) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 74773770108936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 91266713255974) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13745439023113) (lf 954842291477315600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 882780301003620360) (lf 7986815079) (lf 7986815079)) (node (lf 3277107) (lf 120960775323690) (lf 3277107) (lf 3277107))) (node (node (lf 1564823) (lf 981884780365135896) (lf 1564823) (lf 1564823)) (node (lf 14765654218) (lf 122605479493652) (lf 14765654218) (lf 14765654218)) (node (lf 16577880243) (lf 120952453464076) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 134154915053616) (lf 3162467) (lf 3162467)))) (node (node (node (lf 92918464454791) (lf 981870486713819164) (lf 9003002007648207601732) (lf 92918464454791)) (node (lf 4362477615) (lf 864783491727261736) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206597) (lf 122610043633734) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 828743702544842772) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1117012562409111587) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 864793387331960884) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 9002677715489687502856) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178765) (lf 945847188461338662) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 9150449830861283524624) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 105012487356424) (lf 1728707) (lf 1728707)) (node (lf 7047258153) (lf 8117513223126915891208) (lf 7047258153) (lf 7047258153)) (node (lf 3350935) (lf 97863514603568) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 1135023662652096536) (lf 10805813393) (lf 10805813393)) (node (lf 131405532684431) (lf 122606687453222) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 118760409694220) (lf 66528305913909) (lf 66528305913909)) (node (lf 3178869) (lf 114361155518514) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 9002902921859335503928) (lf 1204363)) (node (lf 100616656707719) (lf 7822203199355556839452) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092925651) (lf 13960208432) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147507) (lf 120953527566348) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887580933094851559428) (lf 100059182432291) (lf 118760812642378) (lf 9887580933094851559428)) (node (lf 133053390700723) (lf 7896161319033439420456) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804250415255) (lf 122609640243282) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245789) (lf 1098992668220751892) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29139004465157) (lf 7084252365015470014480) (lf 29139004465157) (lf 29139004465157)) (node (lf 1531963) (lf 1135023662652096564) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 909801896485978120) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 6979715114) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 819747494782369816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489704943750) (lf 105012488142856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909359) (lf 81370839941132) (lf 909359) (lf 909359)) (node (lf 3342667) (lf 1098986069003108400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 864770297789153296) (lf 990893080339775544) (lf 1105927)) (node (lf 57727649128457) (lf 8043600157037493141532) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045651) (lf 1004423675128807474) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 891794094777778196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 878304194132918326) (lf 990907373990936658) (lf 11745222795)) (node (lf 65424633258023) (lf 7084369475098456277038) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 134155384815720) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 91266444771366) (lf 2105567) (lf 2105567))) (node (node (lf 1677910035) (lf 783705503489703952) (lf 1677910035) (lf 1677910035)) (node (lf 2072769) (lf 9298113876334496874550) (lf 2072769) (lf 2072769)) (node (lf 1876069) (lf 7305739390291907379208) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 990900775847247914) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 1135002771930857496) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 1004393986301149204) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 14495858700) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 120960238452784) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271623) (lf 119859854393368) (lf 1098992671441977412) (lf 13745036271623)) (node (lf 25841409253391) (lf 9150566931048665137180) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785989) (lf 1004413780731969604) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284696) (lf 990873288056373268) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 9150539919346505515054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 666607514460258312) (lf 1810525) (lf 1810525)) (node (lf 141304157634752) (lf 828753597881057318) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 84626873552489231146975240) (lf 1134986279256490000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806208975238511067168) (lf 9150566950839874437184) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6912794663) (lf 8117459179931387346952) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 120953259130922) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627507527822) (lf 954865381221548056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 1004400584578973734) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 97863514603532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342691) (lf 7248609328) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92368171745412) (lf 92362466721827) (lf 972888583474593862) (lf 92368171745412)) (node (lf 3288670225) (lf 1116985074618105896) (lf 3288670225) (lf 3288670225)) (node (lf 9003002018649834406084) (lf 108864469827654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 756683904919994384) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 981886979388424244) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832803997) (lf 7748380183268449107976) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 118758396756006) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 9298113855443775946768) (lf 10537361555) (lf 10537361555)) (node (lf 15369674949) (lf 105012487602184) (lf 15369674949) (lf 15369674949)) (node (lf 860201) (lf 990910674404868104) (lf 860201) (lf 860201)) (node (lf 3473729) (lf 909828284765110320) (lf 3473729) (lf 3473729))) (node (node (lf 319523) (lf 1117012562409111576) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 122608700391466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434528969722038816768052) (lf 118760543928332) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3342709) (lf 97863783481394) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 7748515317645549535288) (lf 155655)) (node (lf 1876101) (lf 6715371533333206204444) (lf 1876101) (lf 1876101)) (node (lf 47834460741651) (lf 14966128682) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104664576213) (lf 111057922768908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5033271307) (lf 864783491928686632) (lf 1098992671576195142) (lf 5033271307)) (node (lf 32439150206995) (lf 9150404808059149271080) (lf 32439150206995) (lf 32439150206995)) (node (lf 9003002018649834291348) (lf 1004423676739420234) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 864770297587499024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 963875879145439284) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 74770012258312) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 1098969576328986662) (lf 3522833) (lf 3522833))) (node (node (lf 14698111123) (lf 85765396856856) (lf 14698111123) (lf 14698111123)) (node (lf 6912860231) (lf 1004403881100640264) (lf 6912860231) (lf 6912860231)) (node (lf 7181262891) (lf 990866692060708872) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 101162049536048) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 107214597963811) (lf 118761215950904) (lf 1409359877)) (node (lf 1035927981128999046) (lf 819740897712701468) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361377491) (lf 6979838000) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986798647) (lf 747678905225494548) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094371930116) (lf 105557613084724) (lf 14497218664) (lf 1206980094371930116)) (node (lf 64325255864371) (lf 9150566937645734903848) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571222) (lf 14967046248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050845) (lf 990910675210174484) (lf 17249050845) (lf 17249050845))) (node (node (lf 83418980840616371454885892) (lf 9150287701274697891856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824091) (lf 1135026961187029044) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 74773770403848) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 97863514603562) (lf 3359007) (lf 3359007))) (node (node (lf 14832345243) (lf 981877083783626776) (lf 14832345243) (lf 14832345243)) (node (lf 180326886850628) (lf 122607492284428) (lf 180326886850628) (lf 180326886850628)) (node (lf 16040911023) (lf 909818389160312844) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 108858631045168) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597689991) (lf 107214061027352) (lf 936857587298123844) (lf 9597689991)) (node (lf 11342766217) (lf 7822284264148849655836) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045637) (lf 1004410481391730744) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164280) (lf 81370840121364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 981891933365026870) (lf 120960775454812) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 7822257252446690033710) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191309338) (lf 74770012012552) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056383) (lf 891803990382477350) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 7895990169053459496976) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 9298113878533520130106) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 9002839845076273135624) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 111057922768938) (lf 3326251) (lf 3326251))) (node (node (lf 1564833) (lf 116553870114840) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 1004411578487455764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 101158828245004) (lf 8255332403) (lf 8255332403)) (node (lf 3375457) (lf 990907372917112880) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1677795333) (lf 85765396914204) (lf 9002956971651933814852) (lf 1677795333)) (node (lf 104465350049934) (lf 7084333443002902364200) (lf 104465350049934) (lf 104465350049934)) (node (lf 134704470319253) (lf 107764958167108) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410180837560) (lf 936846588960456724) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 114359947894926) (lf 1116999922857476160) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339772813337) (lf 837769590141796404) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 7453151213295266594824) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 882796793678037030) (lf 3260675) (lf 3260675))) (node (node (lf 10330428900450345582600) (lf 7822257235954015617040) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 9298122900026426048596) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 9002920909869565952008) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 828760191729549360) (lf 3506487) (lf 3506487))) (node (node (lf 270365) (lf 963875879145439256) (lf 270365) (lf 270365)) (node (lf 114912858300615) (lf 122609506500646) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329415221) (lf 945857082320945164) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342701) (lf 828760195219259442) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 882806689282687032) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 9150341751067296202780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 63228026183699) (lf 122607492284464) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664461525) (lf 115455700910092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5033385995) (lf 107214061076526) (lf 118760544239686) (lf 5033385995)) (node (lf 92487031301390908245950482) (lf 9150422822457658785832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1540295949585891350) (lf 122610312151132) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 68727732084829) (lf 891794097059708948) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 46730922074131) (lf 1116971880478343184) (lf 46730922074131) (lf 46730922074131)) (node (lf 136902151184567) (lf 954876376337989684) (lf 136902151184567) (lf 136902151184567)) (node (lf 23623073824) (lf 990866690986557448) (lf 23623073824) (lf 23623073824)) (node (lf 3326229) (lf 107756703318058) (lf 3326229) (lf 3326229))) (node (node (lf 8043618171440365453450) (lf 954848888546885656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1004413776705437704) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501035) (lf 1098953083654602760) (lf 8389501035) (lf 8389501035)) (node (lf 3162439) (lf 909834881834975280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 783705504496336912) (lf 945857083797553208) (lf 4630683653)) (node (lf 26940786663433) (lf 954848888547082268) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 134155384815664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 8117315071340380995604) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 116561319460916) (lf 13959528552) (lf 3154255887)) (node (lf 1387172460663054386) (lf 837765192095268910) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14564376788) (lf 120959097700444) (lf 14564376788) (lf 14564376788)) (node (lf 1007727) (lf 990873288862040084) (lf 1007727) (lf 1007727))) (node (node (lf 85771907383428) (lf 6715371526736136437776) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581243) (lf 7822284278442500816950) (lf 1581243) (lf 1581243)) (node (lf 1925351) (lf 7305712368694143107080) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 891820483057057834) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084564) (lf 819750793317302296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 14966980620) (lf 1663051) (lf 1663051)) (node (lf 7449976881) (lf 91266713174028) (lf 7449976881) (lf 7449976881)) (node (lf 3342675) (lf 118760812396592) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208351879) (lf 107214597963800) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 32438747488267) (lf 9298023790048298139676) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544200348022960848916) (lf 118760075100216) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775554777) (lf 828743699055116308) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 26939175854089) (lf 954870335869190202) (lf 134154915053676) (lf 26939175854089)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 909801896485683208) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 118758396264486) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 819734300642934800) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 7896161332227578953792) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 972885280778911752) (lf 1876165) (lf 1876165)) (node (lf 3244337) (lf 990907372917112874) (lf 3244337) (lf 3244337))) (node (node (lf 1564827) (lf 138546787024920) (lf 1564827) (lf 1564827)) (node (lf 14832771269) (lf 122610043224084) (lf 14832771269) (lf 14832771269)) (node (lf 16443662547) (lf 13959036940) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 120960775323696) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2751602697) (lf 878304192388087836) (lf 1098997069488488516) (lf 2751602697)) (node (lf 26941189333009) (lf 9297942731852075089960) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771141) (lf 1099000917779185732) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 1117009268907638868) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 981884780365135924) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 8117233999950018412552) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 114360350212134) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 7822284257551779889168) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 9298276025712291807322) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 114358336978952) (lf 8121032807) (lf 8121032807)) (node (lf 3391803) (lf 945853783786012720) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 954876376337989656) (lf 4362346513) (lf 4362346513)) (node (lf 114912858267791) (lf 105014501376038) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 101162317971468) (lf 68727597867061) (lf 68727597867061)) (node (lf 3482023) (lf 882803390747803698) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 8117459206319666413624) (lf 1138823)) (node (lf 100617059377319) (lf 6862972507520915324956) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 108864469516336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980628) (lf 14496366604) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 111061010333835) (lf 864786790463569966) (lf 108858899759174) (lf 111061010333835)) (node (lf 133602945163411) (lf 8043645199630836695080) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748119) (lf 122610043732050) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756252) (lf 118761215655956) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 46731190542357) (lf 702640710196887568) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 963886874261880884) (lf 136352328261814) (lf 136352328261814)) (node (lf 942181) (lf 828737101985349640) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 115454224236586) (lf 3490073) (lf 3490073))) (node (node (lf 51129237020685) (lf 1134992876326060056) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583311200390) (lf 1004423672310235144) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 909419) (lf 945837291111350284) (lf 909419) (lf 909419)) (node (lf 3244363) (lf 990899676335603760) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1220741) (lf 107212047810576) (lf 118759604682808) (lf 1220741)) (node (lf 57727112241161) (lf 1134992876326256668) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 1004413779524010034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 81367082024980) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 136347495333923) (lf 118761349546066) (lf 9731956871)) (node (lf 1499191) (lf 981880382318608430) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 12818677864) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1098959680724336660) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 7895963147455695224848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2072763) (lf 9298023804341949300790) (lf 2072763) (lf 2072763)) (node (lf 1925315) (lf 801715507710803976) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 107759119401002) (lf 3309863) (lf 3309863))) (node (node (lf 221207) (lf 954858784151683096) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 14966128652) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317522370608) (lf 108856349114380) (lf 202317522370608) (lf 202317522370608)) (node (lf 3424599) (lf 1098989367538040880) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 107215269134360) (lf 118761216049220) (lf 13356032135)) (node (lf 1433647) (lf 9150539909450900865052) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 122607895412792) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956283577) (lf 114359141793812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10035244966473436872716) (lf 927848738507571264) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7010591510958326464662) (lf 9298023799943902789678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 74774038544392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 1098969576328527910) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759301653) (lf 963849490866274320) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953509409) (lf 8043744292016778559552) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274567) (lf 9002893888271801679880) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 14496366634) (lf 3309875) (lf 3309875))) (node (node (lf 1826967) (lf 1116992771199516696) (lf 1826967) (lf 1826967)) (node (lf 14765605060) (lf 1099000914557960212) (lf 14765605060) (lf 14765605060)) (node (lf 16846315731) (lf 6979715084) (lf 16846315731) (lf 16846315731)) (node (lf 3228003) (lf 120953259130928) (lf 3228003) (lf 3228003)))) (node (node (node (lf 92918464454789) (lf 1116999920441557020) (lf 107759388131396) (lf 92918464454789)) (node (lf 3288719377) (lf 927833887449972776) (lf 3288719377) (lf 3288719377)) (node (lf 121510330671253) (lf 1004423676470984774) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 9002839851673342902292) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1117012567442522202) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 927843783054671924) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 747672308155727880) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 9002956955159259398182) (lf 3244301) (lf 3244301))) (node (node (lf 3959644171) (lf 9298023783451228373008) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 122604673400840) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 945830695518486536) (lf 8121032805) (lf 8121032805)) (node (lf 3375425) (lf 1098976173398310960) (lf 3375425) (lf 3375425))) (node (node (lf 12953329821) (lf 981902372551442456) (lf 12953329821) (lf 12953329821)) (node (lf 8191291231262545068174) (lf 1099000915765919782) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 107759119400972) (lf 68727329169461) (lf 68727329169461)) (node (lf 3228021) (lf 1098992670234017842) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 7748542339243313807416) (lf 1597587)) (node (lf 127005875314855) (lf 7895990175650529263644) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211795902611) (lf 14966980656) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147495) (lf 1098999263142838284) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887580933094851559428) (lf 100060054863924) (lf 118760812675146) (lf 9887580933094851559428)) (node (lf 133053122240658) (lf 8043735271623384268840) (lf 133053122240658) (lf 133053122240658)) (node (lf 135804116164807) (lf 1099000918718709842) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599029) (lf 972892978165727252) (lf 16980599029) (lf 16980599029))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584834533905444192282) (lf 981902372551442484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843843) (lf 114358336487432) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 7248150570) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 837761893560287256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7047012421) (lf 122604674187272) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 81371108376588) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 114362497417264) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 878307490117713936) (lf 101162318364728) (lf 2617319431)) (node (lf 57728185999369) (lf 9150404801462079504412) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995624981) (lf 122607492726834) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 909808493555695636) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 9003002015344788996178) (lf 13892706443)) (node (lf 65424633258007) (lf 7822239238048180518958) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 134155384815724) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105535) (lf 91266713206822) (lf 2105535) (lf 2105535))) (node (node (lf 1677910023) (lf 6715398548333900709904) (lf 1677910023) (lf 1677910023)) (node (lf 16980123805) (lf 9150548930943806783542) (lf 16980123805) (lf 16980123805)) (node (lf 7315726437) (lf 936849886690082824) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 108858631045162) (lf 3195179) (lf 3195179))) (node (node (lf 10551816850932691550222) (lf 100059182432280) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13893197963) (lf 105013292957716) (lf 13893197963) (lf 13893197963)) (node (lf 7852679251) (lf 6979665932) (lf 7852679251) (lf 7852679251)) (node (lf 3440987) (lf 13959495728) (lf 3440987) (lf 3440987)))) (node (node (node (lf 22541129293831) (lf 136347495456792) (lf 972892981386952772) (lf 22541129293831)) (node (lf 61026049810471) (lf 9298140883638609985564) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 122609506746436) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284664) (lf 81370840170516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114909770817673) (lf 963877535526600768) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653868811560468630) (lf 9298113871936450363438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 666607514862911496) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7305793449980110340134) (lf 3162371) (lf 3162371))) (node (node (lf 10330320810210796666888) (lf 7084369458605781860368) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526433) (lf 9298140903429819285568) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 891787500258377736) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 120953527566378) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 981886979388424216) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 1004403883113906214) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 882806686598234124) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 134148204068912) (lf 3178861) (lf 3178861)))) (node (node (node (lf 92368641532038) (lf 92363473453096) (lf 118761216065606) (lf 92368641532038)) (node (lf 4362477585) (lf 1134999473396023336) (lf 4362477585) (lf 4362477585)) (node (lf 8117540287063797563540) (lf 122608834936902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315739) (lf 972885281584218132) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 783705503086870544) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 1116994970222805044) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 972868788104249352) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 1098997067475222566) (lf 3375377) (lf 3375377))) (node (node (lf 10537361547) (lf 9298140877041540218896) (lf 10537361547) (lf 10537361547)) (node (lf 14295801989) (lf 122604673646600) (lf 14295801989) (lf 14295801989)) (node (lf 8121032745) (lf 118756383457288) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 114361557778480) (lf 3506497) (lf 3506497))) (node (node (lf 352291) (lf 1135026961187029016) (lf 352291) (lf 352291)) (node (lf 14027448465) (lf 122608834625578) (lf 14027448465) (lf 14027448465)) (node (lf 112434676543674628493180980) (lf 108858631045132) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3252619) (lf 1098976173398753330) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p35490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb761a882dc85bf0d4416f442f86ea10ba196c34f065910de1ba843688630dd4218439b86e20e6a255c505095512a628284a8894f141425342d786a20b5a16dc35105b50e761b8839c87330dc41cc439586e20e521cbc371072d10d61ba84348947141425144a58a0a129226dc50309b5135e28184d689ab140c26a44d98a06136282fc37120bd473e1ba91cea42315348bc512b8a0a44aa89cc3512271483e1978afea41b0584905c7cb0e2b201c38a520981f604da903c267018202e403c470d8f8a1c3409252058a62184239dc8070e751ee63b387d10f711d964038764a40708841119201801e149c1044e358f161fea714ce291c6947fe8c987faa3fb159432f42658daa09940ee505f80ae159c1ce40bd818202f40104ee189d6045c8f2916923f538ae7158445088239fa715ce9f089a417a219c375086538a67148e2b089a3b82714c445088238a28fdc1e523f305bc0ce5061888a41828fbc44d088a418a8fac4eb23ca47ce0f387d3033a1c963c18724a3e307cc8ef51ef82f619d48f6c40509890e0601a8380a3d714348f4c64523cf1f2c402c807100947960f384eb0a19476e8ed91e513420bbc4ce51e5860e0bd454051db86120bcc18289d0a17f3acc83a8443217d3bde35c86c10d5510ce2ed84329dd305fc0ee4b35966a476a71ace351dee110c77451e397ae327c2218c6ea3c33e7473184431f9910ce0828432a3bf14348aa835aa3bb1614042852504a61f743a3c7750e8d2cd659a830305da2a1a59aca9905e22cd28edc9d713520bac4f551d981f610d28ebd1cd23a1475600c8078a3a7141425851d18096089a8e7c5030a0a10ba8e6c5650ac21b52147c201051d472e13b8ad4a3930dd407d8432a38f0dd421951c5806201f28e1c2dd029a01f22adc0af04c50af62ad85c3057a149410a86f10fb947062f78696a37f07d4073426d86a609b28dbd1b1236d09460ff808504a146f62c2858720a546ee13491b98b4e168c29d51b783fe021412a5049a36e41ac1d19048a36f0e941d0908ca36b091416d8228a3670f1c1f483d8a3631eac37a51afa1de46bc8d88ae9060e2bc28d8c2ed05ea2c2a8d7d0ef139a26fc17789c2a35b00dc09751ab8d8246a635b8664a34f08f41178daca34b340c69482311b15468e76282371f3146861a785cd0ba20cb2884c36b0b0e44248ce519f805a46628cec1ff012209528cdc6130b9e11fa8ccc54706f51cf62a3858506ce07fc042802d04aa1cf41bd478b8f8a1e2a8cbc54f007608228cac54d0c21464e3e2870ca3230c242fe518f8d5211ac309518d86ce065c898913523171e34387c7750e1d35d66ba8d89088235428c4d189089610fc6bd51899aea11146c451878a5e14c434451858a5214ac34450f18ace43c28c1c11f033946062ce834b04ee02bc130517f8172039a8bed1650dae1b528bdc3710a0e14141ce47518122094a074c80d0ea1039607481c501c945e601b8208a2ef09c413d8942a2eb02ec0715173820a10da161c349058545c61b88051018a0e728b7c2c921e10a5e01090f5052e0b6a8b6c50521ee00840be81dc8e93206c3a4516b838e0764071419b8a1e066c8b4c7c922cf204c38e51658cf219dc29d51638b1216aa1b1c34d0db60c3c1b15161869a0d8a8afc1f901d145760b884c6a2b7167413885b887f3141c06283f8a2b319fc21084d6a2af02e4072515383e6454c28791558efe1f3e3e887cea2a707cc1ae51518cea05ec191514f841200ec01b8486a29b176c082829ea29702e48a4c1f901c1450e29291430b2544d6154844d01de049a333d135206d198e33386b90cc5451e3da881b0e2145163488592a2871f7c40687d4a2831a4422585fea27f032403d5135a26a40e289ec03300f540261cf9008a2771e1c3f0c7ff0fc144de0c881308e7b44dc39e51398c76054416d47958f2a44de4068784a26b16cc7c15133802e004403d51318a9200bc226837aa25f176434382a0a25b11140788126a25718ec0a884a6a253079c0df850d0e4e206c3e3512781b2204440987008e171fa438551258f2a203437a5123832e029a890c64b223f1c5c3e88808a23b11cc0404139838a070c13686c905b904ce33d84d6810304e4009813280ff0204007807e859b0b3488dc053044d4466889812ea22f160c2c951158a7616ac2e686d4a22703dc07a81dca2231d4440687f487f316a41fc426b86a609aa887c5070b520ff239cc50707f11bc637887388fd71ad42dc881910361faa886c7f50f1f20343ca46e18dc21e3a3d5c80d0e791ba637487aa8eab1ba43aa510b8f2e1ffc3d45109876e441e3768744a20b164c3cdc795101a1f7a398c80f0e61099e1a982668ddb1bb43cd51038e62203c39f510188e243fa397c80d0e5d43fe1b783808e831ffc3a050fd81b643ee3e687058fde1c1287cc1f5035d43de0a5814f004143d60a68149004143ce057827301b143c602b822686b70d141ad461980ea01dc01046138c3214ac30950efa1de43c418082e913a143c68778b3505ce27aa877c2fb05c60be44eb4deb9bd603446a050ed81f243ae2e8829ea1d3150432185f8a1cf006c29982289ab70e7c1d28d5aa1cb14c414a8228a1c720c441f82771131438613a90df84fe250286ec2f905f62182418c27504fe20c286dc04f00a6077286cc27504fe252a86bc1f306b1) (ReplayFast.packedGroup 6 0x5bc1a3835509da079c076822b117222dc28787c70f921f4c3b691670ff20c94191819d033e1a6434b90f3010a161414185c1005603bc589895b24ca499c3b587850fea44c42fe8117061649a406685af0dde1f6409d82bf0c360b6c57852699f0a0f3c7bc526781d21f5414786270b321f62932c1e7117222dc18689cd15e2045c0a085fd0e521fd405686de962722e445b80c907fe028458986f50b3603a43ea87d924c7189c14752438b36490a14cc681030a0a641964817878e0f4a392c725102d49860bd84c6a4bf02e48df525d8096089253ec3bb09a903b60768a7d24ba0d0436e525d867629f292bc18309b129f653e8a3503ce495c585827b04f2496e3bf92598f9e144292bca3503ce03b435d8a7d0db22ca4276857d0a1e1f3438287ed22b62ae413580a90172256c13e806f01b149560e680e2a4a705c4273866d098d1dd63ba8814a4a30eec26c4b2583ce2c9291bd23707c5493e1df809687f30eec1fc524d8776492e0c6868709b1492608b819ca48f079c287427983ca0d6a076c0ed068209e2922c0b904d548f60198208a46f0ebc1eb5235832e397a592d213163745a40cf4279946a03b453e89cd246a256c0358279246e13ac2718b1b164a01fc91e524381620f8a91ec4dd1a4612cc663841b032e04cc66f8187235948de53e80ed246a256c13c89cd00d628d491b807f1a4948de91e9212a46b28d40f380ed14fa48d426e9237232e0f6291bc3ff162615f491b859b248348cc2dc523581da49048f89234a48348dc53e523f8fda16e291ec1e70f921f4c8b38781241e2c2c1998aff02de067408b84fb163548ee2cd838507c948e63c087f284f309e491a523784f648d619e8b0aa4671fc428840ed81da29f44e681ed0a221f4c3c0920f06762c2a917c1670e2a1f2c288522b8e2e1dfa914c3850755483e1818782a3db05c433691eca333143c3f8c7cf0fe145de8cc80d881db03b451a8b29241e13b48bb46ff8f3e1bfa907ca7d139a01c451a81e116160c0c1ac877b0e7609ec1218d17232e00cc7bc807d073e01347bd517794fa27340388a3503c203b48bb850d0f9a1c148b081c503f2256c06c80b1015e2c4c55c8b218b5209aa076c31b05c228d459484ed01d919ae06c91990b7103b68cb8a7d139a01c451a81e1165214343e587c70f921c543b687bb22ce1fe40b28167036e050c076813f0212044c08b819f16422c6c914920f090a19ac915520f8bbe48bc34b466b8cd61a5c2e08323241d1c863828720a46300cc03e522f8cde483a916c6e90f1148ae58d84ed117222dc2788b250cda457434b90f3010e17f43f486e6a453100c20d8b25244f19b426252258a1a488e34c92218ff21f2290fd213243b43ec06c521b8f161caa3a3c7470e5947767c48f0d1ef21cf46e351db88da02028e1c6ef0f8d46ee0fb9160a36b011c02481dca3671bac39550fda1fa484a0dfc1bf0fb9466638387f2a31b005c03c5177a2c207e413e895aa2a702c406c514589da14328a0c4411ca144d63b987d2a24704142ed82a0a213003c00c8136a1e71a5c2a2869884cb0d4c13250d783fe477259ac3732365208e8da8224852f0d4414b482186a2470a15ec1fd0579207e1a991ba8337079c0cd481d9c5641ba40dc02b2245204e2a29140902315148a2480f868a454a406c0912211156e1a5855a900f476c59a47ff84fa45da3f7c36723311f46017918c8ea3161c3a84139838e04e23e2c02f22690d761a2835c84c30d2c130425583fe0952129c1ff04a51f060f790f2858b0d24162421583fa0852108c1fd0421084e0fe8212841f07f410742638696098a1dbc36b076d0b1e1a482c685830d241604321868e0c82148c20105211e0e1a290d686b30d141ac437b86ce0dea20ac36d08290e361b4838c88230db4208441986da1062209c36d08251ca63c187288f031e0c3c047738f061dca3b4c7830ed11c663c187188e0f1e0c38341bf8fa206fa391c7d10e451e963e887a48eeb1f443e047178fa21c5a006c77500191bf63ba86fc8eb31dd43ac46eb8f8a1baa37dc7c50df51eb63e287ac8fdb1fbc3f647a38fde1e8a3c9c7ef0f251ece40387b28ebf201c3af47b7900e1eda3c8c8070f211fe640988108f7b204c3de47b190261ec23b7c8130edd1d76409875c8fb3206c3ec46ef90361bba3ddc81b0f751ed640d87b48f3f206c3cf476d90361db23b1c81b0ec51fa63f487f88f2f1ffc3cb474f8ffe1d3a37bc7ff0ded1d36407874c8fab20343ea46df901a1b7a3d3c80d0f4d1ad641186b49033207435a47dd90421ad23edc81f0d691f6640c86b48a4b1f6429247d78fae14923eac7d50a491cb63ee85248e571f6c29241bf8e5606fa394c72d037d1c9e39481be8ddf1c9c0df400d8dde0032375c6eb00191b9e373800c8dcb1b9400646e38dc6003236fc6df00191c760f3850f0f92204c38e816f033a204433786970f8e206c3b682a9064548661e3921787ce0f6218fc347063d0c8e1a38322864b0d1c19243b986d60ee21dac36b0769105e1b68416a42b07cc286438186de0e02099c503026547661ba91d8a2df159c8b7521383e2143a8cec587233945fe0fc917ea2e7176c8b9513186ce44c28a8c34722a14566281915884d30d4c13443fd8a0e0ff2269c50309a50f1e1b983c687ef141c1fb43fb8a0e0fea16cc35105b1)) (q (ReplayFast.packedGroup 6 0x17f29b6d36d14e14eb632180eca757185c30884730cc94ea629a861097172e641cf8b8aa74f003c00c8134a74b0a7414d85312747006411453a1810a02829cfc5850fa94e762c383b6a4b309148bc4767a4b21d9a9cdc35106a64e662b3805704514e5e026839aa72b02442c383b8a727021c0525391892612ba9c7c03b271b153c87f51918b8203bc9c6828f0eae03a48c987f5232204929c6c2f105e64e2e09291ff0bf94e262e8829ca70f2bd413a8aaea70b204494080a4a7072c3413a8aba97e702140524bef803a04d25edcbf317b616cc5f7529b80724a6a9c0c659062d4dfe2e480f308294df6233937b81f604d29bcc9cb09c2273a9bbc54b08de0e0294dc54b25354dd6345819106854dce01c90fea6e3152c1c0536f8b8217f29b6d36d05d60bc44e1536d93360bb453a536b86a20d3418a53698d7e0d44366834d062a197a9b3c03326cb15341045363869e0d4414e829b26c314ac9afc01304114d761a883530096088297cc59d25f14d6e1a3866f0fb14d663b18776a6af14c41cc842b885612aa93dc5d924f51a663378698a6ab02f413553538c0e183c8dc53518c42191293ec0b324f94d3e270866d269b079c96e9144a697024c1e952ed83e202c49768510a693063434384d6a68f07b4036922ea68b02d405b8020a68705bc9a0c66f06454cfe31c82dea67b1384287533b83c61f1c3e686ef0e0a064c069529383e24a4a99cc1f10a214cde0fc933586264caa999c4ed033d4cc60a18621091d4cbe7d383a11f314cb62768aa28d37488434d532b8db64582994c7cb0f9a20143f6864b0d6616d2993c45909554c960f3817109c62c6e58d850ca6470bd4081532185ea050431182c4a63f0544255531d89c2265a98dc1ed02c94c663108648820705048ef40ff820603fc0ee53178afa0eaa98ac41b09454c4e008801700f9477e0f691dea62307ac17c835883030d3c0c081dca61f060c1e084d8a51301b494449fd940213844fe530d89fa45fc0be8020a61716a406283fa9c6b38d42fc524f817e493a968c14725a14c260d49112a60f07cc1ad52618cea4982982c5d10c294c0e1e383d6a60343ec06b428985120a1c37386e9082d470e0f88b2501b11c9e20d84a68e3f050c8e185108e3705bc1a381e30e36066406680d10e4e1c540ae471b8e3e1c6c38a86ef019e0572979d2f3030e0a6a97fc03f04294b562d492d4a5fb01b40b252f3a29a4bcc14e52fb822a07840ce52f984ee16da97bc27714454bd638b8766a58b4b140ce52f38bb2135a970c4e925c14bc6018807aa5df052416b52ed87c61e8e3d187cc82fb05f409581aea5d70a148a852e989d207b496f46b5828e1ad2973c75d0e254b9607c829aa5c7054425452e18d2e488490952df8a1a4b7691086968d6b0d1c314828505861da435a52db886e121296cc0bd04d94b3e967841b0d82135a96bc37506e6135296ac0c504d94b4e0b281bd01b14b4631482c2a59f106c26a84a7078643da954c14125514b361e1818b09b14b2e018807b25930064097495b92b61e8237fc6ff01b11c8606c872103394ae618691610d721aec95c52c789e24932962c7230ee14b0e38a8726a583089416e52bf807e15648d9471d89da1c7295ec3470eda1bbc191813b05060b6a95bc21704d2099c36492b6a5770f2c26d52b9842e09b495bc1d305b94ad62b3805707354ace0628b20a5630284957c6fd0f19090e2be8242a55b095401f92ab8dd61d12578c11115e14aa61739264a54f1e5c37252a580b6082c12652a3817646fa950c031236a008294fd2210a194a7638a877b06b94a160f38117250a479294dc47b21fd4a6607c8134a52f14a429a86148f7b1ef43e452958e461dfa949c0b101ad4a463da87c70a214a3e0be817f0c314a3609f813d051e1d54373528b82fa05fc010528982820592943c20b05b919ae2be806f0cd54a169058166a507164c940c6fd0fcd49fe31986d4a4fb167c1f1527b8baa1b5293cc59f04c149de92d835ca4eb48641eb5273805a0292938c04d00f549be2e58614a4db1f343f687050f8e1d2413e80af0b3a456c2ad823701b149ae0f184ed061549a60b7866f064949462a590fe96171fe43bc4ab98f261f323edc7db12b71edc24848b780da036215fc18324a103b64ad82bf161607cc92d8b0b01da0d6c1ac8275116e2ae2933d2330b6d256e4ad81f1057e2c2c13f8b12857f0cec15f526583e201b48efc511241605928bfc12d035d1c0e38a8702a2bf01b406d8b25a1f61442589d25b06b528d61ac922b02c91dae87a82dc857f2c9451a82bf067a2c2c0f280ed162609d455c80b90a221f4c3c0876b0f052ca605983e4964b28d415f833d1616256c13f8b1384f21dfc3e781e50a212bfe34384da95e305ac0ce48b98c52051c24842bf946a2ca427681e7057e2c2c185895b01da143c8ef87d304ea1e0455c8359116f02e43b5c267042e46ba185c27f23bd0afe27681e701da0cbc57f834702de19bc15f830b12b607e4073917f22be02a40e98ab90a1e16744e687c70fb21bbc12582470c36050416e8af086170cbc57f82bf0cde05bc1a3835509da079c076822b117222dc59292130132026c3e387c90fa61db48b387f9040608141928323033a1a6434b90f30b0a1704077926724ca1dac3c287f5226217f421c8117061643fc80242bf8cde) (q (ReplayFast.packedGroup 6 0xe02245d3df0f1910162818a5909c62daa1eec6a90a010ac62e882a0832b0ac426e8405194e508c21c846d08d21154235899317a631a464d8cbd01e216fc89887850f4e105c33683dd22ba1eec5db87c7032a14321eec2b1194e508c4c98455193611ac65e85bf08da2f4c078843908d231a489887850f4e105c0b884050cda1e3c01783670de22dcc2828507176e32e40ca808727da0f7463d905f17e20e5c0fe803d0dbd0f76246848b07be0f740df51ff8a0a12ba8c5d40b193538d6282850322e6118461f82a917a5264e21c846d08d211542358bd318d2326c65e802f226203c48c544058562264c2028bd31972324c1e583cf19162edc634802b0a8e506c1bd87870fc2445a615c3cf18d1264e1588993132f11ac6534993856213ec27e899703ce140c4ff8439080a2f4c65c86f10d7a1b2c65e8545185618fc32e846908aa264c6348c9b023a1fbc2068e3498570ac426e86f114021884653850d13261f2c15589f7900a192a202c2b1080a11b465344058de2140ca058c9b13ee27fc20289f493ef0ac427f8080932710e4234845518d2326c017854901e216fc8ff42b193ee0ac44c98cb10a0627fc26f89f5285e30aa4fbc9931962140ca16931c856332c42818993263a07240e881af197232c42818993263a0ceca1589f718564de42ef82e102122edc27084e90f0627c43bd846708f61d7c64d8c6905624f442a393db805a4f6aa17c473194d50ae28184e113d12c2e5858694985732c465e8c2b27571a4465c4c2b9962140c4c9931d0d9e076c615833b04d627b413a89bca6f3140c9bc49938d8a1af4355942f17a632c428281c903a2140c5db81af032e264c26f93ab0a0650aaa1ac5050a065022a19c5050a06141ca18c395072e14bc00b83c6a85f27dc1a080810d8a075c35e86cb235a1aac07c854d0c160cf492c942985be0c5aa12c03908e204d28ffc12518a747fc2ff49f793ee314ca128cbc98a71af436589f70cbe32f4658850313fa314c27085ef1395314e62986bd0392273c17d916113d927de4fb9428a63b4c7427184ed13fd50ae4f884e3131d50a665885050a06272c27084df139e271c9d5c60b13f712cc65349f7996227dc4fd81d70d7a1b2c2a6942d28520b6c2e893aaa85300dc2a689fb18a61b4c36781db03ae1af436585030a0e43b461f833b04d646bc33284732816185c09a8c9b0a6214d400e801910460f1c5f88c8b057212e44ea49fb98a61af40e486cb0a064c745db819717a644748d680370cca007400f8019232a0a5c4fcd16121dd27de658834118a61af40e48503176e27dc5e981971326137c4c7860b132a0bec8b0898a93ef075c35e86cb223a46b433280f9067a0b6c8d746f18a0a140c3788c53284627dca148cb109c613844c889fb2856182c4fc542d839207440d7542b8d7a1414365865f13f327e419f89c905f6279aa14d4230de21af428286cb194e11aca13c65f096549e60599278a84b1b1435e85df0d55508e28284af194d50860708400a83f505c287518ba3160482a0ec0f10b7e46caa0dc44d088632f4a068c9a8efb1df41ae5419a426505e3f885b8a47f1fbc95793f0934b1bdc372490b83661442378c5050de226943678c2b04fa09c4485924513711df691f877c8de330ac1258b9b176e076c28281c900b60384068890a8aef14142818507194e2e542b78577074a0e8c6468c6318ea417c1cb839517d600f400b80190a5e14c40fe83c7086e321464b83cf06d632846558bb10972160c012808707721e7437686f1001a1cac9f280f101e616fc15b8bcf187643b46565415809601f2a09c2590425504607d8436a8171414281940aa81f03e48d6540d8b9e473aa05c0fb086150261ba9172a80f18fc2594bad975a417c5d15405809a0e5aa01ca592803138452a45c78b8e19bc14853ffa3ce14329fec4e90bda14348f38648a63b4c744c953fb88c60e0292ac1c124a94fe629084168b8b17142e483228e171c2c37c53f781e2065c25c8bf3082e1e9c37a47e3888a16fc078819710221f7c3f287e30f4e464c3f484150242050c22285bf01e2065c40981210556477a9fac7ad0ead4fce33d84d2a7e3021c05053ef896a18bc25753ed810e4fae2c183b6a7d30e8c84753e78592089a9f2c55925fd4f8e39886e2a7c30b2414f53df8e1e04929eec63b263d44160438583220a0eda3a7c74f0e654f6e916837aa7b34f2c32453d784b226ba9eac659231d4f4e15c8c54a7a303cc2e48416a79f16142c953cd8cb218529e5c78110154f263f487e2a78f049c044c70b0f120dea021c1fd0112010c00653c58972105a9e1c6df0e114f060178126997732ec3f28592a77716f414e539b88820dea65dc78b226132be1a783512711324622085fc9913190c2fe4c7d8b0a204263cc08709720ee260bc39f182d2f6e22c86649733021c1db4b8b97b62e2c63c8bb5277600945cc4b8b97162f6c9dd8c7918ce2e646148cb7176a00ec2a780d119220f3c1e48caf1912160c04380a10dfa1f9c4088cbb21fe11bc6524c7997b64eec63c8bdb273631f41d18b9c98f32f6c9dd939b0b66305c1d18b8097172f6c9dd8bdb273631e45c553bf84ee09fc4d94c7997b64e6c1d283a118f14ef62398134a777091c9ae53b9835a04c29dbc0f30dbd4ed60a193192767447c0b053b184fe09dc56753af8fd2) (ReplayFast.packedGroup 6 0x1cf4622831d0b8d2f562a6847317aa185a369c08b0da61b3c0ed81d70d96140c28385510ab2155c5db854d08e62f5430b85350ba20f1c00b917b17c609ac4114cb1805a0d9c2c281ff0fae1f548a186f70f0a2fcc277919e994f07fc01b808b0a06141c5288cb50a9a11cc5ea86170b7a14d43eb83c70dee007489b8bf2993716140ff853f19360d9c6498a51193211042df921b233d326e2c281ff0a7e31842a98c6506da1a442df914299270d9c2238c7d2276467a645c08b079216cc60f4bd5868202023edc08b0fb612ea5e3c22b232d1f6e5ea943318fe0e7c65587db18d92ef65de839f178d31c63c686fd274131a62d98c6c90eb064405244c181f204ba25dc4bb10ea1304045802d004631a4638802d183531c623b8023271931a663684772719130625d8875098232ac629c46d23fd30ae13b8ac491eb0dec95780a4898321d425d808b098223d423c8b738b6630ba47ac5b323fe3092390c5b31841130604584bb10ea1304390808b0a7e2f2447a8b7300724e325b9c5df011614fc5b98c1b8b66305247ac583010e140c3c687870dfa30aa260c4bb10ea11b426085831909130604584c10e4316cc60d44c18d96177c35e84bb10ea11b432e847701162f2426e81db0392141c63184c10b66016ca108c1e8983021c2ef853f11ea1e143c685b30f1e1bf461093ed07724fc405284c10162078c3904c3f8f1e4fb2615c7e1014a164c0c8868b0a012f5e2ac803f046e084a1eec1ad0a0611e41ee4bd1874a0e7c6388c7b17212f26230940a96e71af428286cb11ea12bc32e48f586f610e48e98c63195a4e6c64b4875897623d443a8bc5073e022a207c6df081e1f5247ac4bb01162f1c63d8b7910ea0e945e24875879e2f2a25dc08b10ea12ec5e88bc911ea2f145b98bc7177b31ec1d28b7896e70e7c5e24b718a0a141c2ac8557177a417c5e34b6996e22da247acbd7011623d45e74b7189c6295a47ac5410de22f342df843d16e22f1c2ab88f496e3141428383950aa223d62aa858317a91bc6282850308ae506a25dc87516e60f5c6158c3f0fb61bc404586bd0d9619742818b71195a325c25c88f518d212ea61fcb7310ea0f5c61586f1011630fc6298cad0a82325c2df8439011615bc2aa8c698b0632aa629ccad0d8a1af42818c97087a12e4355942b195530fe31f847123a530ae64287db88e247fa347c0b12385155625c836b18f21e6437686e90e56002c20b45538a0a141c2ac8557097b2f8482f8c5a897710f425c85bf0a820dac63c87990dda1fa4374872b0bf2104420b85530aaa155c34781450fb506fe25e84bb037d301e282850717d6417c63a4bb78a0a141c5fb905f19012e6e282850328212dce43a8b73011632d45db8b9b18ca150421c837b0f1a1bf464380870a0e0f4420080c901412f4e28284b2978331ec63b4bb7805a31945cdc4711941294628285070ab2155c4cbcbed20be31da43ac875132e29441eb4b73a3fe328252dd1ff18c529462a59372932f47fc5e7487590ea265c5ea49fb89724f424cbc08b0b662f0243ac47b07ad1f162e885c781f20a82045d4230116265c2e38c69176e0d9ca1184390f8a467c65c47c590ea32c45e9878d0dfa1f146034875a84650bc04547e3849648f23e2cbb70b8e31a4016819717e51efe5f992af0fdd171ea11808b08de329a0cac5bf18a644b2045c08b18d232f40ca8ca70b8e2eda373c4b914a20e1452d45c78a0a12bc2388bd308ae326c2348cb100b600ac6038cb90b0a1f8a0cac08b18d2065464583c9192506565db8b9b004a022c63485c7197a06540e481d10a060dac0438c930f7e32c465391ff08ae11c464d8bd3035e16fc25c80f1032e21d420b80630dd21b9a3dfc08b18551dce372879727d9171e21c9422811732f404584392315022e045802d176d022e65e8549032a0dec3c487e91c6a171c2df877301e21efc2fc85fd055604540458cbd275632c2045c37b0f0a1e9c20a878d09ba19b43e28bb7032a050c37e8b7301151f160bd8c0719721cf45db408b83da14343e587c70e2a1eec3778165098e022c065809e8f87479c32547738ee61efe31f850513f51dce5e98cbd0b8e16fc2a4837b0f121fa42fc93ab196206b48ed8ca68b8f38d465e854906f61e243f4878501d21e340ca8b730a0a140c64d837522e630fc2e38bd32876329a2e3c5c10e1e15241b382a90f8a03bc2ff85fd03c205c42e38291051e139c26281410f7e1f0c3b287730e524c8402192689c6b32f42a4837b0f121fa43c6870f0a0a140ca038c9b06ea45cc61f85c11c6a32c4653943b17a60aa43e284ed0bfd50ee22d940a9c6b32f43c487e90f1a1c3c2a48e350d1650ec22a8ca6a8771414281837522e630fca05850117a606443e24e35997a1414281837522e630fc2e085ff0bf238d431f84b1194d501e65e854906f61e143d385bf0822105c0788bd3280e32c4a1d86bd0d960b8432f8ca708da474aa1dc195028607b4a1cd20d0a19501e65e854906f61e243f484030b7e32e426e854906ee1b1435e85050a061a443558b6b0bf2501c23e5437809a45eaa16c5510fa9462e226844123162f4aa15c69116d50ed62c184b90769506e21891cf27bf004c29590fea6f3118ca064c7b8a0a141ca024a55839207442818109032e06bc25c843f14a9264e32f91d28de31194a05448d88ae)))) (q (q (ReplayFast.packedGroup 6 0x2e925f8c43117e150f67a482591ddd50ee0e081cd01cd50be042858504a54ee601b93b8a85700c409a52e38c764b8aa0dc4f528350b0e31182c2a847143c3d183e4a837106ca055411a13a431425c90b4a817060c26b540780aa0e5a9fcc1cb038606ba9abc01902964d5a9e6c589078d4f1627e84f908694eb62af8398a7571b443648505029e12a49cfc05103b9411e10e82dc9a9707d405b81dc9a9335246a59083074641626a5cd591a9535268238d48a737092c03f4d499ab23522823d083208d4e36843839f21614d862ac8212a1070e941d090829ab335b41cf8d589dd70e941d08eeaa66307440e7931fa4f60a82980c50701760772948c1eb02c148ae1b8856722c9486e98f815108b212a242dc85b0a75474e8e9921b160a04544f2521b823e045c4e151d3931628ac08d8a46a3a3168429d518b84ee02bc9809212a2f702c42cd83e4a2eb4fb41ed8400a2e71aec36186aaa2771b5c32e513782de079c271850d0f961f1c3e488050eda459c32691510552067287ec3ff197b02ec65cc1f901cd322e0fa9174980f166ca0c4bf582e22eda5f5c7bd0a152fa60f3819c976f079c0cf46e78b820a3a2a9c1ed25224cc21eec4bd039207445db855326f22ec464b83dd02122fa40d783dd1942065c28285030a0e32341e486e719092fa61e78c8c97cf03c49e24be58a0a140c5f1c5cf086d2f7e13e80d897b317443084bb79746154e2a98431097a327c1d18b88974711bc8ff4b71a6321ed44004a5b8a9a09141044431974a12f42188a5a8de312e49fc8c7888631bc45f4843117d602245b8846f08d22fdc5f685410b7e2f9c5d183c917ca2fd45d6c5830aa92dc68ff8bea8de32fac25e86f114b70e7c5f049cd849601f22a9c39f097910c64e68a5b16e210e408485050a06154c5d6844d23c610c45fb4bad887214142818be118c210c6122843126c2473a5bdc52b0411154e21c8b7b0aa6318a5bdc439089a154c6564b7194b6273421c84bd281a0e7c6304a5b939a10e42218a5a94a315349e649cd8a9e10e41c084bd08720e8c8ff8b94932710fc64b45538d7a1414365865f096112f62a98b7b174a009c2828507197a10e425e836f21fa2edc5b88c0708d2115c4c989cd02b62f7c645905f17da50cc5f28bad27ee2f624e6ccbd097a301c22b899308d20dbc87e8bb716e210e42a98b7b174a009c35e86cb232e29441228bdf0cbe190c15589cc94a329445f18bed197250cc3848be50f4e4f1287ec4bd197a11bc6034cb994a232e40904e35803a0f1a25ec55316f60e9425e4cbd8a0a12bc60344bd8a0a141c25e4ca7872e003c87f4a5181e203bc65389930bb629422a9cc7b0aa5329e282850301d603c421b899296e3141428185bf0b82264c8b98a508aa72f8c2a98527048e48f22a9c6bd0d9650dc5f1855314a22dc45ef8ba5193e2edc32f8c5385564eb261ac4450bf9154ea1b8be30096075c36582830aa60b6c12382268aa750dc61a40898aa215642ab855316f650dc5d285590aae154c5bd80890aa22f8c123923d193e14ac5db82ab05522f7c6298a50993f091c9b34c9b80320a7a629c6cf03b62f8c164829f003209ac1144a518a0a141c52845538aae15646038c53074a154a629c5570ab214146298bdf19362edc23784ae993702241558ba498a7154460185570ab2322a044c5590aae022462985530aa2300c645cbe318d309148cb4c538aae156404485510a0a141c1d2839516f630d65f18bdd849600cca0a4b7198f62f8c124804b27cd294661a905f17b9022664f85590aae2f7c2828c69286a02245bd8ba5004e264c0788c8a932714142838be920be31ca044c6bd0a0a1b2ca138c6918a62dc44c98553286a155c63d8c73194e326c07885590aae1414257846b14a202240938cb9832e2eb2044c5130111264e23786bd0d964dc44c94ca78aae156421c8443088a154c9b88bb6993715642ab8ba500562eb2634c5590aae15440eb86cb05b6314c5b88c6917c6326c0138ca71719326e2ac855718d22f8c0eb86cb05b6154464d8ca7848e474264dcc5316e2155c2ac8bdf18d230d4077850516f6322e257815b0aae1564289851d08720e940928553232611bc3fd8c89176d31a62a88c0296f714142838b8d20be2dea629c50518a611cc2574c538d7a1414365942698071414283839497bf14142838c4920be2f7a5d6c5050a0e2eb2600c2c905392ffe0458bcb873e318a5d2c3dd17492f260d68080977b07c487e4bb983fe14fc9cf42118ab2096415c8210974b022c5dc85b317491f6e14f832c8da7050c17c84bb82c248ac1ac43dd81160f7425d8bbd178a0f245e545f988be50321eec08b0fb612ec64586d3179217e41ee8c53192d0f762df83dd18a632b22fcc5f90796317a2fccbff180617e4236863f23a52ffe1b38bc90a7e07fc2c28c53192e0f746568441233e1e1464f87d48bf314fc601846d0bf20f7460545f9979230041b385030882467c3c487e90bf21a2c0d685008da7322c3698bfd01160e7ca198bfe97371a442fc46d39916022c3698c690b7a2e6c64d8cad18c616f45cd8c970b9230ec3e28ca108760c7439e4c698da6322c0458c6318d2327e2ac8557180d31a629f8cb119411b4e645808b0da62f566348c148da7022c645943b19361b4c2c2853f06ce00b46538cb10b7a2f5464f843b0b92) (ReplayFast.packedGroup 6 0x4f6618393110bde4f62aabc41d094d555608a93468e4b13bc392555383ce5522aa8c5370b55553e1cc93dca30705bc8c1543983da046c2749438aa9b07d405d83ff01cd4bd608a828502c24bd4161442188420eec269554b83da4ff28f3d1e70c9952e60f0850d0f961f2438a916729720582aa4c4ed2a3f17bca8f850caa8f07b408a819d036e50e2962d34302de4b12aa2c5791d6d54f62f684e92a7a193435685b30d25550e2bc864caa830c34a33553f8af2029a8e8c5a523a154f62f68648aa7713ac08b850b2417482c0af553985f212eaa9bce750b6639caa9aceab0b663aa2a71c42128151ed63da94e2897707ac25d5533823617d49d95479828207b41739478aa630be4076552f842e0c44a6644bb822a12eaa96c21706220932a95c4a70946053c1cc552986ea0dc4251552786ea176c29d52b986ee0f4a09cc30d2572085c09c520d8ece4a9499151e583da045c90691e48f6b18843da88010c95549620e84b4900743dc254475d8bda1a5a323c2850c460abc3ae88030c8d548e2fb811f08a106ce31180a7050a1f0c40081b30ec60b0aa90c5f50bde2a8aa8fc7cb0f9220143fc86490d5a4702a8ed0a720ae0e7c83f551b8236282aa8cc11b022e284aa8bc1ed028250e2a8ad16717d1256e059814712b51c9634b87250339544e2fb80ecaa2317bc2f68a78864319bc190529fa53e1a62a75c8050ff253aaa3fc30728fd53ae2f794ea92b70e14314895aaa1312cca8484b4aa1f3bac772550da052404c1cf9004aa17115c25540a383ce028aa84c41b27b9541e2a7854d20f554160f693fd0bda1ab49745503934a02929d9d3b30c91540608a82aca96b0454a5a42c18ec60b02a7fc7cb0f661142a7ed4b107ad53ee00e8019018d0b063b682c104b20c82942c0d1250953e60a882dea9ef0454a2084ed0f961f2438a916702be06dc5f446b58cde1ad2a7ac147091d1a6e276869b288153ce0f685110f92459c08a9477245e06dc0688198a3e747cc2874a858282050c54254f1861e197aa77ca27022e2bb2a76c08727c553ae34a86ad0c9153a608a8160a9cf1aec36483130cbd4e36274850c92b7256c1f2514783ea4c020b2d14702c93cee27694689d1739fc745839f1d513cc679d839f1e6141769c6905ca9c7050ca71419b836e066aa72c1410585538e1c290498c4212423b3c1ed0ecd16d62bc85b48ecf1d9c9904d4fa092353aa70d11302a5537e2bc8b58a9bb188c17a864a8b6b16d428854db9afe16cc6c052c3a5860582a6cc10103b9535e34687d8a9ab12d420d84b2a9a706340c28434a9a3059488f8648a99f096477854cd82a20b726dbccc51b6e0e8c6df54cb88da2f227a0cf611e720e7c7a054bf9c4252fc6fc54c99c42335c1d18e00a98f362c83b83a1212d531668983a51e71530e0f88511293743ec06952378f9e1e94284851109ba06d491b41b18202526a0d1c1e506b1068674883a31d69059e0d081b10345058e0b381b302c553069e683d6a97f0e7c70054bd82de52ee08f91f4a97306dc0ce54b782da1baaa30d4611d6952d6276944122d2068a8b8d05f22e2099aa59c3990182099aa25d49d00ae512aa58c4b50966115425554af830a1862a56d4ad295e24041748902a95f0bd4180894ea95b258407682e7121d52ae6648ded074a377aa54d02b0b6640a267cd4a91a8608c467c54a9847a08bc76e5465a8ca40fa51ac1eb1469529e0a191dea94b448c16f54a3809212aaa50c4f70d55527e0c6832ca93b015c11251218c4644848eb535983d64d626adcd83219a0e948374d4f9afe356c6a74d619ac236341cf8d56a9370c9c150549983da188c0a085110f96525e38a8765100a0b0c0b082a90c9152562d9905aa9273a6c2d98e98a92310046a4548f8bde1922a46c04b00920b7aa45c1ed0a21522688182128e9f1d3c140548784b2435aa42c2df0629520e1f6805707314d66990935906b1520625984b508ae4f7255ccab90a2151fe0f5925aa8fb433475482a91ff551ee0f387c2a8f30454a3bd20d0a2151d61c28490a8e7046c0b054719c4636741548ddca8df07cc92d545ba8b651b60e980e0a8d70e8c1d2904ca8d348548aa8782a4b7496c3c1546783f24582a32d00f074a3512a31c643219d518667983a51d09469611e91a48f871f0c288545f842e0b72a2ec6fb27e1516e29485270da2513c0709301017216aaa2cc6f70e6527de32c84b48147028c28840a78c46192a051c7cb0c4627da000c0a70002028a91fc02d247d515e8f38510a8ab3c1c1178d8ca8a702e413345b58f9a1fb42da54518af203b29e1d3c3024d513e0e081cd01c151360268398a89716a49d6544987da4eb2a23c1f501c11b9e07786e699370b2464d93e6a6bb41741d28d70832b11140ca519185564642999d1b904d548be0f6922e8e3f07b438f515f83d2457a59ac58916690a5e29c8296991315046444211846208425cdc545173532c62a38cb094ab137452a528983ce4cca8ebc1e92511420e9ae91d69ab3420c6ac533182024cc28c5c1f123152fd62718bf497cf10fc5f35445805a0deaa21c547222d45fe27e917e861707c418551ed89ca47b2823c14d208d486e31d921a99170ffc64553e5846e4f929fdc54b27f510ae319842aa61f13e4987544183ce451215fc4f9057d467e1b3919e8ea307fc3a8543f8212)) (q (ReplayFast.packedGroup 6 0x44dcaa8815900ea4eb412d81f500ee1b443679229049654dca1480dd1dd25302914c15900b6567289bd54d04b52cfe0c494ae863f092caa0425ba8220564364913705c246bc59f92292a4a26cc4c582af0af20d2c28887cb0f8e1f4c402876d29be0cdc4ed816f063e096caa38728863f0c9418f86ad054e1912a6fc2af131627b42f784ed0c8a1ab496f522982b244dc59f91af05c250441808ab1055e14443e5879128a2016c3648247299a50f458383ff24522c0a89bd41129be549415785790a221f2c3e988050f0219342ef85f52b1a45cc19b95831316276c4f2913709e627a2ac6c2af06b25632acec13b23bd537e0ac94df2a6f092ca5454df82b2504403b86c901ba037ca6f824b048e50a4a9b84b3299a51fcad3949928b55046a0882af02b256dc02d86c9245e0b848d785110f961c540af95478276550612382dca9a312d4333548395720eaaa3ac1ed29a1516e57481151471504607695b7022a56929d5cd6d0b6635ba1fbc0bb07ed3fee2718b5c9eab05bc4ed4ca3a81e0cd42e34b61804a009c6cc4b3fab3a56ea3dac41f094d0af6180955282b3056407242af83e6079c0f6898a82b351b4a279475055e2d8411586d10d861aec2ca86c91eaa0cec0fc94672a820cbc070945b26020b8405480b72ace4eb4ac9829d0c220f3c1e48203095213640ac90fe837f3bf412c8f5882b310e4ad9931d02b2042423281bf01da15e4a0887b4837f06fc0f68b3f28ed06fe2bc90cb213a43348468e171df642d42c185e30be615742aa4159a75603b4a6d95350af2018c0ac81551946432c84e90cd1df63fec3da836b0b06151415e81bea75751f4a6d85b327d13d561ff946d289e51d41b78377055e2d8436886c30d9e568c1e783c909b2080c87f8f5503ea511c6a580b526193d56ab395a30c221b0c3648f5509520d0c196940f281212027aac5950706157c1cc9483072a09349d582e103be551cad4931c9df33d5412c8ef8a9bf1b443679118a8eb0ffc5b0947507ae458c2af8d4ea8eb2d846a7946d289e0abc5b086d10d9e16541c1855f07da0e64a4183951a9609349d582e103be07e426e9546855f0abc072507f9ad2429c1d1907ea0af35a482b83a5214d3a5e0ad8e96855f0ffc19e8b610d861aec2ca86c92ace568ca3a86ab066e0d042ef86152b5a51b4231847b094e0abca6d953502b656dcace95b0855f0abc1229429a06e16cc81c42af8b2a1b24a14828328de0abca6d953502b256c2157d46f0a221f2c3af8805055e537c07655bf8abe0e52ad6c6c907ae458cac8946d2b5a503c891847ea8db070ca3655bd816e053402c5475879e51d2addc0ed05f256daad1c5272b4551d65b0956728ea4eb46a75475867a51d41e78d4ea8eb015419b9474a85350a412655b996a609d456e55a5ab4a2932adbc9eb04ea26eaa92d525138556d613a8984ab3b0c1c17d952584ea26b2993c6c9264d51d636493ad00ae006412682a12b592d862598203040a51d4aa8952501c2511c0fc8b60aa4b02dc05a93ad298151d607286c901760fb407081c3264f12aca92837523a12d8610184b509661b0c2ca86c92aa251d4a6080b501c2077c0e194b1264e12ac8b992cd08ae0f5c8b1959105c251bcac68b610a221f2c402959d0b6a15e432686912b57293c2718b5ea98312d425986c921ee52c4255845708365302a3ad44f096a12cc36185950706157c9d680572b2e124c8b18017049a038426d947505c2077caa384dd263a0f5c1bb95a9a8de2d8428887cb0af21e441d35547a8de563428587c70f921e7c8b395a92a8e56aaad9d08b218a0e8c6be55b19366278c4c589e703ce55aa14bd047052d200ea948802a1bb56c486e80ed060e2132ad8c8a911ce0c0442b55af822a4b12ac6d58d13d512ee0a184ba96c303b4526955f16c156b6ab28316ab5728645948a44ab532c0c5948ab0ab4303e4ad055a795d228ac051c5790145569613a8a22a9bf193498c94deab4714a42d555a1ab424d12ac1d4690f0613743bd9173100a560aad0c539053d55462999550ab271b4436186cf0d76564aacfc32d068556762bc8d852b37424c1d09070aa8b17d408f9544a8eb1b0c27d917308b211bc26b8b3507ad1e8631087a0921717448ca47a1870a0f943d0879f0f6e1f1c4859474ab330404193829aab2f01441cc52d1850a4b42acac7f10a11564e8e68228ab231584126558f89c22b4a4dcc385137156364e189ed2aa6262aac5c47f090e173c308558988fa03ec0975327a64e12ca59fc14302822cfaac3c30114e956161d28cd08f6b2c443da8b1eab07177c326555b8386556aac0c11503c217bc9d9557f870612aaabed12305b51d6e3ad82aeaaf7138c0b89128aaf313c49a4557785ea2ab2a80c2832a0154ce0a18621060254caabac115023628eaab9c11714f155c60f3816f0a2244d418f5525aa4a12aa8fad1e5036e47d2a71c4f529c547d608b91f4a92f05043119496aadf55bc9ee8371237155be1ba91b8aadb157ca41556b870a55ac288551589d6045c0f4806d0a1654ec3e481b72a2955ae3d18b28aad3045407655678a6214d42d55565848a0b7a9d9c1410c464ecaab1c3a50c99558616d82d9029a0892aafc11509da52e2aaec4fd01ca039ca1d817d035e00c49a2555b83a6039aaacc6c308364f74269855f0776458aa92d5250951) (q (ReplayFast.packedGroup 6 0x46662b082229663050c59847478b0e1d1c3a845b7a33216daae9c9a104ea2662761cd171f0e08dc76155d18a824a0aae7c5830b0a3ca2ae6c55f07da16aaae5cf871ef20e9468b4ccd999a0e7c66a55b1874a0e8484c539d81224e728d9c447087635ea819ce5f1eea1f447eb4e77808a46ca738ca6b04ea2a4a737ce6f1cee11047385007a00e11342219032a00f404422290069a6716fc2e08d32ab5f56bc6718ceb088233d2ad7d5af089a110c6bd55af9aae11146a655a99faa113472d55a5a3c211142268f92ab1f3e8c69183a31fa155666918fd1046e3b3a58dc1e71635222613889b290f721ec13d8271113121ee43d8275111155469ee84b2a65f347c7df83a51f21346e9978d271a360e7c68c532fa65e0e8c1d28f8ca00b401469f83a5205155362c18f12aa930fcc8b154dfaace4eb4a6f8019086954fe2ed95a4a50716140429283014154f67bc8f7b0742345aa8fcf911f3e0e7c7df550b8f4649f296fc4b52a1612ca914d2df060e48a2a82c5110af2505aa79c5790b71537e364855f2a5656fa750cea108823a02a5bcfa31fa20e7c7ca548182e2138c5f45141a28239623f8c7f10b7550467c18fd10c863f529ecc3a11bfd4f2e0f98b12a6b345549835239a4720d6a98cc1c303a6038a97bc4b5083e12ca97ac66d02e2139c26252df947e0bb44ca52c581f6177289ad441226a49a2924c79f24f947d6a2b931885870b0c0db8322a38309fcaa844f389e61aaa721c6490c4624fa4b0c5ed09d24b7a3b7c5ef0ede4c4240cd22123811dbe9e5864c82c307b40b04553a2464f7212dc04504290586a5a80d129ed05660b0834102b2058419d93bf04b643640f4833b0d8609fc13b95510a221f2c3e488050ff254dc18085ef291e54f498c864d0d5a4ec4a4085b30d26506cac7425b82c20d040ac81610676563486c833b1eb6530c9df86c303da5414a8f95c509ba138412d941b2816251c201855284b725cc13a894882c3056436186bb0d92058412d830d22c20cbc19e81df0382070c16d82832246258440c876f25ee09dc5098a250602547c26e84e109ae28823b7ce4304ee1dbc55d8c2b155d390e076827715921c74572496192c2537c47d8901120a24442f7866f09da4b7a4b0c961124e245c49483012a3e137427084d7124925864b08e4306020454a5c84dd09ae557c8a2c4e312fd390e4a8895d18574d0c89a914492c303b44b48981282256ba12dc159277e096ca9b827f2aea43643b7c30129e51c46277924884b705640b08711298656349df95c704b604543b790d90d861aec8fa94b912de137427189732ab21aac4a385df27691dbe0ac93bf28fe4362388c159277e43647ad94c3057a096ead3891c82c305640b0832f067a096c388876f103356c4ad6476f8ede09dc50a8aad057a2b0a400c4ed22511dbe17a9499296d1c46a6f95a901da09dc0a082e71592288c08a871a84b71654388825b120623ec480890512220d2431182850cde4d0c3b7881884b71c44a56825b123255244a7425b82821c4431194ad1002245448b89291236523c142825a90032584ac0893d12a25534400953e92c307840a0895d25ea25aa388d4df01da258449389691302078408a828528224b120b0c15921b24efc49f93d92a6e4d6419b81e902820bd47219575022a0584388876329ca0a146155359a7b254dc0ac93bf21b224fc9ac8e432aa155363b1876d2642096493453d982b24efc49f90d929864f6419b95c702820bd4721891d25ea25929ecc93f29863d6c31182f527b2560448e53598c460bd49ec95812ae9390e0a082f5146a4d6402d820b2b9524feaa6893e9c5b38b412c8e42ab970c5c12655c9aace568c30a55c783d6078448e5015822a4052ae2c96f04ea2512ae1c4e1149557060f985109eb73d6c4bb54b783e214443e588050eca1f1c13b888d1116284c556834902824c8c3b394e5014e51dc067805d00ca2f5c07786ef296e1cdaaa4c1ed2a9252644b155bb8ff21a4aaa6c27f2a9956de08d85f708a1526ea4d850eab6309dc4c289b10e3a26f2ad6c277135956a613b8ac0ab4f09d448a55a5820a10d26a3cd47074240423d0c0b30f415636ac695a512ea0c0448355a585f20bec487558d81da254c1838900a3970c048e55583ab2e12aa346c7d90d1a1912abac2771431554613b8ad6927f24fc4af554d84ee2af2aa3c1f10f8524fe13a893ea987530c49e554187220162a9bc27f04ee2ac2a61c27512a5472e0369265037a530a7adc27512993bfe7ad82591dfd251ea4091cb128d520613b9480aa4b07b4a77c6210f85520613f8ad0a39709d44b850d9a90243648e554df937609dc48753bfa77e241c13a88fea983160c8a154af89e210dc2415481a1b225d26decdab01a2343412c8cfe9b5736ac12c8dbca85337f41d18e16a04f55d4a774e97a2c2070c16e4d699ad23a5c8135411930213b4493529f8966353a914c98b05de262280ac2852589402680a9009206d44de1708ee9a8ce46ba368c4ed253d096e33782c1100105660ac86bb04b6092ca33425b84b6056403b86d1235e0b8486e928f1dd2074caad90f5029244dc1f48096a26f1b24ab3824705b20cd41504ee98d920c7a368c25b02b201d42ca9137275a559cad186d12a4a56dc2bc834128de18444f189ed0bde193482090cd10120c5ca4092368da3) (ReplayFast.packedGroup 6 0x20293fc259285d43be23a938e93fb111ca22485f84b22f5a19fc85f067e4b324f0c50524fd217e42f89eb067e09fc487433f867e491242fc33f10be4914487485f940207c419789e10cde217c3e387c90eda459c3fc833b132a13b40b79343033a1a5c15480ec90bf280419d94411329189620d9578867f0cfc5008625279627ac197833b13c2189c4ca433f90be2654312833f279627aa42fc1e70c4a538428787d30f020cf41ad89ea8c4b189450094e121dd18964fe89950c4a243c13f89eb065e217a312c9fd132a18944d494d910bf2784313c71d01d918964fe899528a651043e987810f921fe48b387c703ce165412b885f042e275c31289e1065e505c4f546258eda13b4337816f24d24d6c34c90f32512189431390d693fb0cec4f581f304f627f428789a928d21f4c1708781256e505a877d0ef06822652877c1e70a1e1f4c3c090eea59b243c13f833d13d543be19e89eb01da09ec1ac90ef13520b8495b49fd84fe243c13d89a90d86514c10c89fd29c228024fec4dd10c21a2c27684e913fa26544f992cd030607d498654e189ba21848b99353068227cc2758994a9b30cbc13d89eaa82f0d548d78358a7c7054431d913905be085c18d538b8b7e03c49c54327830e108c26a41b5a22604d206dc3270545035606a81b501b54cc6b0b864aa00f09ecafb49dd8692050439445eb8bd6164434944538a1a114c3d8c7b10f911bfe0f7827f01621bfc8bd47bd8a1e1ef4263498f8676263c19e89f5065e271c38e89dc9cef23c49714e6f9a563f7c1d28f9c996b149c29886168fe31fc49094cb3861e18c43324ca184ee167464cd4172671323e8038e6e990f544453f4c77aa7e4f72635c0f32c55319ea7081dc98cb151c2a1854921a905261a8814929b230f631882da84274f8c1094c1381a202825f6cc6b182616cc6334bc1803a00440974b979d5641b422190b686570cac998495b8b3e256a006cc8f001a3194045964917822e5a5d9c1ff010a1b7a396c2e7127d00360458cb30792321c2c18bb3010e0dac044853f174a53ac015800d172e31ec63b872d196a591c4cb8bed048e465a385c70b0249265e0fe8e768e5b4ddc650400d97662e9401594eb196614fc04483c9190e160c043836b0a0a140c2838997074631dc25e81fd072a0e5c371800d0a620064398872d086e4f9464c82b70b920a7c61e4bc1873e2f024cbc5050a0e00fc0208996ac930e9404554eb81e203bca7556478b8216fca75cc3d286a32623bcc2fb06b21deca758778ac8b182c89d54898b7e105a3b1d48904a50b0e17482850cde17bc3ad87630eda0b0ab21d49d018a23c29a6c4ed2699455699c91552c3d5906036815eac7f070c8b0563d8c5e128ab1dc60d0c0a14eab1bc3530b4e1b520c5c18b2c6d2756b1d830705de2752b1dc9e905ea2ccab1cc439096958d61b99634ac6f061c010552b884e18cca95512185ea448294ad29506b158d61de853a95ff063457f563389ee134a341c67f0d0614ea1fdc0bb07f549c601a9270ac63095c9cc562f848e01f24e6c033139958b61558c8884ab18bc32e408d8f56023412a81730dbd58ae2e4828e8773160c1dc525da47a149c92e474783fe1d1ab14c6030c124742b13c3510c621b52478c05711e1436e317865e9e5f436c1144d099e5e3cdc1d18d089bfb37d46fe839f1c2d06560cb819491e3159c1cc48ef8c6e12a2457d27b053917d645788f111f217d445d48afaa2623bc2f788aeaa2717b4a8945d78bae174c36a56258b9a172c36a52dd8a9a185a210c67f0841314627485f70cde4b742844c4f98a2313c0ee529d8c5a18ac29d51d783de0bb494e91d6ac4718bc256865cac434fc489293ecac3f09fc1ae504982864122b0ec6db28cd48ce919915aa5fb07a497e561b8dae1aaab0cd3390f961f3440287ed0c8a585e35985b8ac2b18bc25456138b3a02bc33555c59a463f441d28f94a7634ec4ae2560b872a56fca9bc5630da95486a90960a8aab16fc2aa4d479a8e4072a61d53729855846b08827f04ea24aab08ca6704ee24cab07d2b504da16a4adf560d8876111c861404b804202f4025826cac1703b455085f71555582654c827f1271581e1b9836f07ad2f8e2438be308fd58160f7835aabe757cc74c5603a0e210fc83156018a621852affcf911f7a112472b51e1a3c241e2ad4d5a91f2957f62989596abab57547cb8fdb089a3972afdcf97074a349260bcc13182e30a2afcc245063557de0f9927682530f7404541238252000c091541f83ce507aafaca0304ea2822848d0cd0746424291ad2351bad57ce73d839f1d1157861b895e0abe313ac26f8a4aabdf3f5c7d2839f1f2d57b62be85baab8f07a4ae355578c66555aa97c6312a5d539617a94e49653167c59453578c664d5aa71c67f29c5533631d94cca93b159ca4e442b829610aa987c683261d103e1b6840e85130db414452cfa5ae4b3a946c141251957ae7c395e99ef20e7c7bd54a3809a528aa25c5612895579e02680492bcb12ac25955e38a7e4a0aaf0c55f0a75577e116823b1df5482e0f6920aabbb004c00c807cabb7132c0c7424184821cec3bd55d9809a4eb2aebca4709c62d42ad2c55f07e651326f9c4451be5478686184431d6d4506ad2914123c15756aea8e63088e3942aeac44b08923e7281bc0b901c13b6e81b82311db5))))) (q (q (q (ReplayFast.packedGroup 6 0x21c427181e70a161f1c3cf86ef07ca0e1442888de86730dbc27f83d882f704c4474963311ca05c40bd887106722332207c83f044e2264b0384dd231604c4474840f09ee2392207c83f044e438c0f888990b3a13742db840f242604c4a0c853f220a1f1c3a4855b0ab246042c287bb11d220a41b284ff228621c4338915c881f20fc0f882271132167487180af09ba484ca0c94230f9a1c141d180d88263581c349840f026221c427e88a911b91a4e098887109ba1384b56440fac0e1c4c41f81f10a1e1f343f687050f8e1d241138899015e21bc349813110e21a2c414853906de0dd4871859d0b22163c8c591810b7203642ad80850ab2009401f84f9074a2fcc47292dd20ce103c37a47138e26089c44c836f06e616741e983ff11ae48dc40a869690df04c4438885789fa581a349c36f06e61a4c098887110f2137443784fd06e20fdc46b8227113216741ba955b10ae07b4ab5951d2d56237a349c87909ba21bc11388990b3a04c4438871306de0ffc27e88d711ba48dc40a8693115317dc4544879826221c496b88e509c21c4c911850890df089c44c859d107e438c0f885b690a34f7445f814110ad1c4e1b983750cde5a8a098c3df0262239cb57822711320d2c1b9837503ce13b428687c70f9e1f749ad96a287bf089c2ce8898826317d409883df11ca54a446f822711320d2cabd814310ad17d6113889906e20dcc05780b3107e235c203c3ff07ed0f7e1b9837515fe233438e88a88263079c1b9837511ba04c457f88cd02de19bc39288a88263237427681e703221a2c00f836f002a0dc41ba88e50a020f7c46f93dd117e215c0988141022e3a3474083a12a750f7e27681e717d647b2113c4072c5e5a9411388a9080e58bcb52822710e20dd41b983df15fe23940b888e903ce139c8f9811510ad0f7e203962f2d4a089c46688e90e3a21c2113c1f9003614cc1ef933506c6089ca2943df802a007c0978539065e0a84b50852d06de0dc41ba86110e2603b4476887711f2234c430834702de078408a96b511920a1480a82e70282399426e84850a7214b430883730bea3a541ef92c28e2714b400a801f025e0cbcb5f871310a2560443748518bea14e42968611065e0dc41ba8879119e214408f830103c24ed446a93dd11a121e629c801f065e0a84b5a88792526218a43cc16f03c2045473682851186232c33787248e275afc19787131086218c428866f0bde4d32389c5390a5a184400a801f025e0dbc1ba848509ba5afc197801b0602452c02d807d027221bc08a88d502c605bc389916725f521be4378879058621b2b5fc84d003600548a5805b00fa04e499188a0ad4b0cf4b5256bd895e5aae9f784aaad4b58bc43881e706de0dcc19b88cd07ae1374b5584fb0f9223748b39183115158beb1786c9080e0cecb0384dd2d4a239419a88cd03ea40dc02d837106ea13f446e85090f961f1c38a87bb23de237c9ee84ab10ae22fc09d931b05ce22a2b17c407017207d481b801b002a58bc13656bb86de0dcc27f83d6ad7308acb584bdf83d201ac5ef42cf859e089ab5bc1f726695ad609c96b0ad67217457f8850908320e49ee8840ab0304e410452938586213a87dd0fb252554a62569528a65707dc99548d5917a214446988a32b022352439c86d27ba21cab58c52d002a082270fce1f1b1203447ed55298c5e54a2b57c37106ea188c31088bf27ba237ab56d2d711c95aae26e850a8e4b047c2fb8724880f101c247c36f06e60f4a203d6a1080105160a28407091d5aa638296a78f9a4ce2b19c37306ea19ecb1956a589f24b5ab50c5a92d415a8e466866d15fe2392b50c37106e603141fe569fa176110c757569d887e10ec67152d783064b5ab4dd0711aa2412e1d1904aa21f031488756998562448c0808132ad2f0c3c31882db03860d8ab4ac5ed2765590eb21826aad27195436e569189f61212b47c6d5099e5a2ab46c1f906c55a2e2eb8434ad130beca37568785ba5a162b1863b272d5a0e0c48096ad0315e4a41567f83ce138c8f9457f8afe520ab3ec6d70cbe199430584aeacf70ffca2656798ac618bc9cb5231809a48c2b3ad67514e959de17c8a8185ce2a02b3ac27514c54b3e27892ceace7050417a931aaccb599413e827b120d59c62e78616acdf29e413e8954acdb59b44a9827d14e959b613d827f125959ae13d896eacd31b5c33244c9899214029d4c5292751599ea7c81052255599647e827f1341598e0a59650acc3173c21a47b58c5e1ed2b2fc6c90d761992b2ec6030c1214eaa4ad49520b1518ea3190ca99671b6c6594ac185ce2b02b04d60904fa09ec4ba565b84fa09fc549565994da09dc49c53619d561134867400584b216149b0800504a5595e1259366acab09646df52b1a33e00b4958472d8e5a4efab29c4fb090d594631784a6ac9f09ec1388aceac9b14d440f54afa95e121a4f2c98f13c94126891913882cb050c0b29048ac9702e4136564784fa50623d1c0b124761e8c99c562b83ce585e271850ea62f14443e58791262d48ce2be9232a9f318eca7c41b38af206caabcc685065954461f39406a9d70f9c47854e184b2084aa6cc21704d9067e0b7819e8aa7154c89c54178a5214d430b52cd84fe2552654cca9127609fc54d519ba18a16cc8634ca984f609f44bb4ca5a3361842611cca9184616cc652528988f6) (ReplayFast.packedGroup 6 0x7140fb83fd00f61b24a9e84ab0a6e09dc414883f1122051c9324537905620e4a3c882c8a670f8c2968131266e5ac2296c01f28dd0d5e418801f2bed0a8ea878eeb07463b7a137d003201a0e8c69d424f9a7a0e7c6a1417987420e9480c40b3865e05e200fc0b3003e4f2a0bac4eb230502ce09882e107c61b6ca3388d7003f007c17083e300360054059822702621b6ca33882b00f6211c1378845065e09340bc90e681670d54059887b06ae007c29c852d0a6e14cc1b88375108a216411d823905d6520c427838502e902ce00f80b304ea211a0bad3dd10b502ce00f82e1109a0b8c95b884e803f05d405982e107c614e400f85330542093c31882a3044e04c499b956085470b8429c80b3003e0a841f1824f0b6e07ac18182f91102085c44782751625093e0ba83e3049e4cdc15144078c620c7a151c8d30261093e127888105ce220a127c2fd05e222820bcc3e30a72007c150969682eb5ac405982e107c614e400f8179044e0bb40ba824f10b905d611396a10036005403d837106ea0a8c420840710f24f740588174880f0f8ca9688c48547089cb5082a3118220e41c286fe85470f8c29c801f049f085c1274289854e17d20bcc28902f2006c00a807b06de0dc468d80b307c614e400f82a105465a5c139813085130a240bc4365a6b24ce2144c0b307c614e400f82a10512223a1a2c3a51e7d0a8e05983e30a72007c150883705135a5c17c8130849f0a842db417981660b840bc8131049e0b9c41b82e1016605e4098824f05ce223c17080b302f204c412782e702820f8c36d880905c246ec05788a310d60cf40b788011175093e00d85330452007c29c82a3002a01ec45e885d107222441b283450e02459c436816f03d2209c00f836f002a0dc41b98375114204bc08a8cdd25f6336c6738ceb19ca33840cc824f2d3a12e4022809b05110d9699583e2868b228405781e9003e0054436812f022a337466d825901b105e6176885d10722244b5487c082eb20e40f5827f26721f34382885d01b102ce45482ed119e22a417c830305c202cc41b8881080e4adc455837106ea4f7445981eb1186223a059c8a905f20c0c05980c900360054440807b2a5a0f8a059c8d5016622a417c888f06ea0dcc57f837127ba09cc4598143116a0d140ba817906ca49e43a587cf26710d9618e96a70b3e20941b2870525da46743e0874500ba0194375434583d60d1437787c72671235645482f911aa223c13980c911af006c1b7801506e201ec68d48d5ad4222aa059c0b31152234e17688cf85f22282059c8a906060be405982e1256e2202059c0b3015e223a059c837111e02cc20388aa919718c416e48a9865e04c2449c6231125226634c92212429224e17a954a90ef19bc0f9896090e715e48904871860e07acb0f46718d9212aa1f1c671096a0f8a431c4412149215e6a88d5d073e3612338c67110ae0d5486e946e90c30454a40485d80da20e242bc33d0261210e0f6947690130d1c1a588928db31b64a3347fd83ea40da389c39f1ca119c633888f907c622ec43184b306020dc41ba93dd2932232a338c6710e261ff443088cf291e20243e79553108622a442e84e10a111ff633887130a7214b4308836f06ea1ff442b85ef03da21cc45484fd090a042443884e10a1a41d43e58715100a558c0b14873803e0dbc00a8375025e21cc242948f09ba4ffa42bc85710ed1ff6338955f0e270dcc1ba90dd0e26218419d887703da13b408a850d0f92459ca4091f90ff91c4e2f783010676210c9a6866f0cda2262338c84d11a6089c447884d01da19c4389837306ea23542ce87d926b619b44518aff116923563e3948a8ce30dc41ba86210c4619c2469c0ed060e07ac46987d30f020d62469d21509c23cec45a88a910d523460a19290919f14e429685370a660dc41ba86210c46216c9ee884e919b0bf418480ec919302e4a6c48c78b3a5412461c59f2ad522fe2be915a90f75a8443d466b84fa19aa454c4f525ad226e1cf9094880f0dc41b9840691330dcc1ba96b290f30dc41ba88c127ba23aa420c37106ea2102439c37106ea1884311887290e30dc41ba93b5276623cc9ee88c690df56ec3e4485184ea16e241fc27f04ee089c423482984fe09dc113889a902b18c433047fd91a62bfc47b479583ca05c40ce47538cda1a5a389c3450696089c447469383a21b52338c8a127ba22ca2fac5490b8231ac3ac87fd192116de31882d8881f0ae463587530e62096a205c40b20d50f8e1f1836f20d63e54205c5b320d90f8e1b8837307c641f41cf909c87c70f8c2a3854321950f8e1f1801b06de00541b885b72d62091ca5b913f0b06103c043802d06ca0dc41ba80a12c421bd437e878f0f1a0ee4a2285b3216a423477d840908160e1c4cb45b786e2423c1cf90ca89ff1e549f644bfa1f64ce2207c36f06e237f21fbc6f50f1e31e21f2d12f09a50f8e1b783711a9d0f7e24186a908fd0ce623c83d684b7157412d417b9d5a110c85c4131844e0d941b7837106ea20a444c834b026223a4207833907ca21c40f385f507be0ffcb19817b11ae23942718511284655ac89492370f8e0e1c46f813b0f3e12ac1f1861b0c5e0ec43ee88e70ce212fc2da857920c6151c8a143e582625aec474433986e2103c1b983f711ae089c44c80b30b3e04c4474834b06ea58cc0bd833911ca)) (q (ReplayFast.packedGroup 6 0x4941d2919318c61fec9bc8cad0b8232225eec405179e5924630846f192d269e0e4805b0aee042404584dd0a0a0744365850308062f3c0948237134e12e45ee8c372cfa06bc98e4c37811614142599433074631d25eec4052c9231742378e94934f15dc094820b0a0609344d34bcf8aee101426e86bd0a0a1b2c32f84b309012f363c787a70de12f2e27684e114652f16898878501d203bc2e086e70a9244c4245878905ea4eba5bccbc5005e00a45bc4bc5978a009c5c44b9f8a0e100460f499383b6075c0e481d113252e3e018812e8aef15dc5cf8c69171e101426e943f090d2e7e5e58576971f15dc5ee85770416022c25e8bcb080a2f3422b83a30112101421c8ba1172615042df8b7717220f245cf8bad171d2f362bb820b011612f41d1839f17112f2e1058128941b13845064baf8f1627c21dcc3b9001252225d1c58522852da62828503186e502464149238a0a140c62194091939247e4918b9e8aef15dc5d2824b287e076c367826d123d248e1d28c6c923f022c0ed81c90a0e247ca108b90923f13740ed85050392074428381af01c210045d78c1f032e034448f8923122a256c2bc82751232249c187891c96cf24a4270892494ab0e5c1b94577880a13740eb85050d96140c2bb943f14aa15348cb820900262f8c18a865905be242c19b82b094ab15dc36581d7287e2954a424b658af215f45074a55880a137428285032812465c24249f18a8600bc1bd448ba26200bc2454577a87e101426e85050a06465c2bb848717c615349af4577a87e101426e91970aee1214282850313e248f4aee852b086d27c604581db0a0e452420086d398be0e945c84577a32e137428185070a9a1964104833d00224ea49814405a3fe29543698405025227c42bb808b046e2e524f8c08b13e22f2c63d8c7494ab101435e86cb0cca595c04589f113ff318c4fac3a51729264e6278b9502b62f3a369c9930da6140c5b449f1a3fe2e944f883c9080a503464b8c8514aa2ec24f8d1ff1919264e4c9843f1749264e202940d0da6264c630844901022f324c9c405281a152c4c993731799264e202940d1746264a202c6bd0d8a137435586d313ea27c420249f589be140c27584e914bd27c6369850309da5002468c5bd0b7e17048e78c388da71b4c28184e909be27c4468834106762d7a4f8c341164d23461a086d309be13a4281946f05f227fa369c4dd0392074428188d1067606bc58c8b510212140c0f9850516ca1b4c4f848d189ba07240e884e106820cec0d78b1d16aa234417c89f491a32d542828b6702121e0c3bd871511a227d274acc850972325a3dcc7b925a13a360a188429d03310c1548cbe9cdb3184a1a8c329ccb13ec3058ef69c5717dc27786968edf0c043b746298c5253d2714c011231937f6155815b271535ee07884430829357633d94a09aa31bd45f94d3d8c5e1982400c171100106ce17481b281af07c406b4d3b8746301a3cdd3cf0f364e5233fc67f085a502a69cc055273d22ae45581ae9a6707d427e8ce791ca06ba670c0c3004125860f8896099230bbc1ac47258cde1c92615c17103ce1ef25f5c1f1243d105e0788416967f1eb43f24b138282210a4fecab116062ba44ad8b06932f286451c8a4512b6292249ac55311e2533247cc6c90d76197a47bc1e900da45dca7948f3807203ec232813491db157ca9b4015802a5972475c01525b123a600a964c91cf0054b1d4683802a1a0a0c5c0150315012e00a804a91cb005494548df802a4a723b5c0150ed5237600a962891af005459f48d5802a4a3a469c01523a1233e00a955c918b00549a948c1802a4d5245ec015268922ee00a9332916b005498648b3802a46e2455c0152541207e00a881e915300548be48a3802a45b2450c01522c9224600a9114911f005487a4883802a43da30cc0150c31008600a80208a77005429d48818af24d42408c81b0d221be437e87e90fce17fc290c521102121ee2df887998fa4f245cd486d866a04ba435c133068521762fb84e90d2d202640483d28d27073c34946d183ce1b420bac1e702e921462ce885090b707b491948598a6254aa279c67b09e5213e0f99154905310744144537830a14da3dac4ad0f69036e08080da909b15244fe41ef83de587a423c24724b910862788420817b005405e4845887e4fda420c1e723e520fe0f8949a90730784a9d483785d2525a418c1e729ed191e1748646905b0804946482b86aa48a225dc30709751c460f08710852f18d414b48298a62553a413c1e1296920969599170903b0c04a4c480987b213e41e3480189ce4bea392c16f0e491ffe2bd85b88f83099c35d81c522c11e5627191f08efb13b48f8470189ce1e5237fc2d905ae1ae4b1f45f583d201ac0ae459f8c620c5229cc1e1185514de149832c8a67124c95a452d805e15248c8448f83e6166c3be43e38c9e195436a43758d921aec32e43738c5a15a20bdce2b02f620721b8c2371c510dbe6998d390b9235ea1abc55d132d089e3ff9610828f054431d94b125c504c6b2d966b126902ce0ad8d22803f0054302860d26650056b5c8014803715f465040158a6614b411381310036005400f83e306de0dc441b8881111e328418995e88037005441b8277111d0056247853308025ac4b5083570262007c1f1801b06de00541b8837306ea0c4c05993350386) (q (ReplayFast.packedGroup 6 0x58b42458d7b225a05942fe44bd83a20ddc283850503b650145ff8c7487bb172414843cd82e259fa1abc5c105721b9c888962c83b707440458b7317a105960f0816483a307440ed8121001a0f3c60f41db8116048400685b3079e32520ebc36b03fa0244a7041d197aa022a0e4c5bf177104a619d831a8113022461280890d7a022a044c4bd01120e0c63d83dc81130d5c09486cf03b6075c36580890a560724125833b066a09ac18a884705be577415041c9897a2dcc369808a811304a43f184bd0116247c1ab8089024213f4006408982521b3c04584bd0bd20f341ab8ba5132207443658335011216f40e485691802234462240898a0602245dc85b317f10726090800d06ae1b3c0ed826b06760f344c886c5039216f429d91cf0b1a0f2c07393b1185e16fc61045e986ce0da462d45038f0a27c460d44bd82420034202c469271d0f360948ba503a204840068439080a264c1e6854f18d2022c1c08bf1011212f40fe84450a8217dc2f4872086af04a45d281d10242003436786c50d96140c1ab84390a021a2c2028993079a153c634856901160e045f880890b1a07f429d85bd097a11142a0872192462da41b594c0897b022c4c88ba107463202202d43f132207442828503080a3114a0491e2880b2e940e88445089a39b21abc357134e1b3c0ed826b06ae048400681c90a0603841ee84691326140460c833d27610f76045891f287e2de425e8ba503a210145c48c151cda2eac5fe836d01e20f72202c4bd0392076c0708b9f06ce14fc044899103a20e945d08a3d16ee2dfc2df948686af022c1ab81db0392039c20283a31721101609485030a0e092c019923d232e01e42948017102d0d5e202854106ad10164c8840486af0d5c0e889230242003428284af08aa1c825b9c1db0392141ca104a3d8a0a140c5c2940917250d5e1cf85bf174a03c4044836902522e940e88121001a0f3c1e58c33175631b462e802b010e160c1ab8be1048a0b24901825721ae2ff24fac469095d264e090800d0a0a141c60184690a4e329a4c8c121001a43bc090800d02524f54631965713ea022a35ec5b3195517e69f2836d01e253b2202cb73197d0f7604281ff007e2642094c4050a0614140e88c31281231340948c5901162e942228ba917f6315c202812918b20224281850503a230c4a048c4d0b7e0db4090800d17721e148cf8c4b079e311a094c40503a230c436581d70252082c16e90ed1786022c090800d0d7a1aa41ee8665121507465d28993011610141548c5903b6075c0e481d1189e0f761ee8405175200ac090800d0bf23134354850308d614040c88a3d26ee311c62b84430f7e2fea51ec20b080a2e1c1d28c4713ff09348cb4993974a022c04482a901de080436781db1326092cb2b9197247a09ac6058c6f0a4e2eec6178847010a0d9c017943717ee320412c8231008a084a4c9cba5024200344c993d5011627fc09090ef001927e69df811b2761264e04582a9050630bc2d98e8093234aac93f498d801e4b222bbc90305c6241a202c6cf03b6022c5d282ab080a04a45f884bd04d60e8c4238ba0880b15dc36582e10d7a197c0eb820b05ba10122bbc2e10d96075c10582dd174a0a9435e81c90aee19944fc4577811615dc60785b3188515de090800d08d6174435492dc886311b4a154405839227e2090d43f0242022c2bb8405087213745d2898d13222f3ca1a8a3d090e32b44c98c3b06fe0aac07785c12c5a1fd4074828f057210c41239414947b1b2c2bb86bd1322197c5e94991824226345c68129057210144c8846f0aee1b2c0eb820b05ba022c5d2815b0a0a141c5ca8b89170a174414f8019073e28f25cac121131a2e3417382ed13221414259854d080a0724281860b247a4cd458484e116192e36202899108de04a44c6808b046a04845d2815b08722e344f88bd4971b04a404580890a0a141c3c2872f04b6085401e89a7147b0e5c5c649a7811631ec60c85b318fd26464c6808b025208d45d281210aee101421c85050a0e264c4c88c6317ba27c415c87850e5e096ca028c74932315dc36581d70252082c16e9379191a15dc35e86cb0cca2e94090898d09ba07240e88503079206bc5d88e95032e297417a8a3c931b15dc4c68c4701160e945c3839f186d26362bb84050d7a1414365898d0aee076c0eb81c903a2313a090c9a70aee101435e85050d962e9c0908b89172a26362379426824330e4094808b0aee2e9ca1f8ba51892065c26e81d1039206bc4c68c47046a101421c86cb03ae082c16e802b02421c243978c7b17ca316c5ed8c32931b14142838c7b26ee26444c6838518e9312661c8c4926ee2ec2624cba7175530e626e81d1287e07240d786bd0d8a140c355931c974f2e9c0178ba4974f10141bb857709ba1af428286cb287e2e9c0948c38974f50fc20283770aee137435e85050d96082c5d38c398cbe12cc2434ba78aee1b2c0eb82dd174a022c2a1840508720dec3c6870f134e04840c8819717ca2e9c0778125073e0a945c38c3798f631225f2c5770d96075c16e85030ba20a7419b931c8243048407580ef01e22f948758c3897bb101426e847f286a30ea5edc2b904b5269e5d28577080a1af43658109134e2f7461b8bdb0cbd30de08489a717ba50d40e481d70aee009c04584050872076c28281d1096630ec62780ef054a) (ReplayFast.packedGroup 6 0x3e92885c8cd22160bdc17f89eaa217442c07646378c6e15a2885c309060a270a216c42d026544061a7812094bf137c52f4147828e12ca842c46f0c2513361e384cd07b1416e04a818b078d37f6842905b073e42ba61ccc3921fd29ee0138dfc94ef29ec5388a6312b629da601c00d1806048287dc8f1072a501c99f4e779cee53e287bc99b13420bec4d450f594fe26ac1808aaa9fef0e946944dcb9bae37241cf8dca8e27397c3898e5291df23bc1144e9d8a8614fc7cd4e679d3a0a9c1558e669d3b3a741528ff6a1cf01b448950e388ae4e3a775c63505bd329e8f4933897cb1b4c6534ac197ca3bac1808ac09dd73bac4dd4c97aa32261408f89ac8d030cb43408c96a1bb120c0bd898ea173293451582e91471428636985d70905420e05a88b4a0fb1b2435d8660a0eb45cc245505f8d020cb2824d11110253b7e3608edea02b403c6a283a12035404e7b1939d2141400e46f865c9f4713b4ae14f3193a2279c4d9895b13c53cbe8fe865f0c6208a2775c2e9135d3b7e2c68634974b03f45d24eb38d0e527a756c075139933962598ce5096906160c2812101fa0cb2624c01718913a9689c92b49d43175c8e34e95877e1ce273cce79174907660e381d901c13a3e824912a9d0f0c4c6104e818da6465248fc6db123d39f602982209cf30b4c165824c9cdb1b0419482de9ccb00dcad04c6f8d4231ba709c63502c937d6360832905b5358e7329644999b358c66683a527b137c600683969b2f0e6c6a74d95807244026bdc4932b7d358e6f88df70746332a6afc4491325352e4c9844d217d34fe083802093c3278431b853a9a732bcc17a89ce9a17006489e4d0992a62404176894e99cb12542424cd1896a436c257496183e2258435693fc999350a46684cbf81da273c9908af2995b137c2748b5e995707b44834ca78bae121264ed2450d76519a64bc6850a753256916937e983330646c04c8d8dae3572642c45914a1320e25786d721b53206221844d1c2531fe07f91c698f736546d084411b2d31d68cd9535032e31cea6485b31c2d31be353816496db13ec1eb44c989920f4a52bcb6d09da295a636c4e914c1319e226844b20d1318e457839898bf317c7418cf107423a3a62fcc5f074a0e7c6724c61a972291a62fcce3074639e262ecd3f20520e8c80946358c7218d429d4c5b8d06062c26c4c598b4e168c473837498af162c0b24c4fa416522a626d36120d9312e328865702c92ec6b258bb0989300740a94c47820e02f224ec49d096531164c0955f124d141e28381a9034a302a621c6530cb6059261dccc91bbe0e846f04c3988d20f5261bc619117a025a619c3a51a1930c67988f48985f531ca358d55073e357a1a2cd09185e0d146854c2f873e0e846884c25a5ee5792610c8df0cbd307e70b95851be9306e2b488a0859f15941674c1982b63aaa60ad043207a112c73a4c13895a4ad2607c6c10d6e197a605c1530241300e24d83969803004c5d24bff88e6184a5fec0f900412fee2a584632ce12fe65fc8bfb1202047c47d4bfb822e046c48b4bf99212255408a892097ef533c7e04bf1a36e4e825f2c0ed2aee26b25f0c88309552f7604a812097b7062c26b4bd5839e071c0d740e7838e07640734bd38092556c03d4bd1831e04825e7c76b235d2f0e81681971bcd2eee01580870b064e1228ad10d18f1104625c85150a2e31e48858410976301ec00c88ea97573f3c3488fd48faf3e8c767855d0fad2ea613d827115ad2e9e9d08bb30de92e962f4829e9743170443c46938b160f1a268c4d10d25211634184d88e1300ac422412781e2065c0158bcd0e12049a5cfc5bf17cd1f5e7e98fc51f5e3b3c7e78fd503fa0ee2292d123249650221dcc5450b060dac25c85bf0fae14943cb86e907711c2e015870b27e12e560c583c3012d2e4e0b286ab069e0d0a5c8c189030a00825c6cd63074641f25c4c02518252e1ea8f95d9265d1ebea8594408eb30c4495b45c5817e02d420040438cea079c28687c70f7645741b58171098a1f248b3876d0f961d941a38bf517d20c9419185c525f6021c089810b105a4dfc89487af00861d649908c6a8ebb13bc3ae4b8587ce417a029c053009e04825bfc1050bb64f825bcc5bf1af52dde015819722592dce237938e8dcf0aa43734b69a896590ca4e4a3d894e052c09a49f18062076a4d3c2e30f05264e4c989a71d4a111c73e49a7887610f474349939d423aca4c8d49d27320c4489c4923a9ba447cb39491f8c6253c2476c66f269919ae058859b0cd5234609088e503b5233e7ee8f9b074a0e7c69495d91f5100360068d38915f003447648ab801a22aa1f1c00d07c522a600688ae91230034b474817801a5a2a390c00d18cd06d600681b48e1f0034b1b4149801a052236ac00d263d175e00685d68da70034b1246cf801a582a365c00d1e5d1b1600696268d7b00346a545e9801a49ea283c00d26110606006818081ff003407f4505801a46d2132c00d04c9140e00691cc897b0034841448b801a22a20eec00d1121076e006911883a300348894165801a1b52090c00d03b9022e0fa88ce8113079494a91fa8013003469c83988007002400180a0801b12f428284af03a2022c283850503b650141cf8543174a00bc25e805b01120484006843908d611544f88c8118e61e143c687890b7e03c43d3870f0fd2)))) (q (q (ReplayFast.packedGroup 6 0x44e4478925527b90cae1a88079150212bc0a891e30c62196c1958ec1a91a2732195c35124aa528c9ee94490656318a540c079150239dea0294b6902f040c57644d189a2205a5e2c303138d2a061a88151225639dc92a91e289974d9c03c84cb2bba14b4256843900fe0ffca028033247a01f4a0a852b0092422c14f84c92c3a23e402595eb178a3b049b6921515023cc2264c079006601f40249415247a0ffcaee84ad01be0374329865b062a0d3419d8c0b0992514c27895a323e5422e06f80dd06a218c488f81b123c540ce72f8fdf05523dd2786d24b2245132e9b384ca98e30be48ef44cbabba14b403c807f01be121c241866326d648f44e6852b009a01242829615099514b68cb852d096a4d9c990807f019256a47e88dd31f2a3a741bd8c711e3114b69b3852c950f43ac2e88101820203f4880829c8a5b465c03c807f01be2a1c18c852d00663b6c87b93609db70d34a33833b065e1ae476d452d8632120ca08914d01da13dc019870f282a14b44d44a8780f201fc5438033247a01f4294804d1c530ffc0a3950926052f468198fde950f0d4403c807f01be0374243848301fe00cc91e807d0a56013428292e30997132c21b49d787ae315c1e342e585ca275a387c8cd05ce2a1a27bce4f1f160aa47b344c9869a0d7c1978bd087f71efc78642cda8160d0a073c2fd05ee0b944e84079a32e01fc8e2870f27ee48c4019923d0a52153403c82e121ee547447c908b07f646fc98984c880f348f4294803327ee48c4387807901ce50ecaad93af07b2137498982cd00fa1af415784c926164c3428595f30fa61e0427b9675022a574a27bc4cd022a068c44444cd84f609c455844c987b20f1c94684f727de132203cd23d0a5200cc9fb8e29044e509c03c835310121334a0054358dae197a9fbc03327ee01f2a06c34d171e07dca0651bfa37e02d4404543391ce00542805429a47a15343315427a4624c2c11354238c2e5086ab386d298af162462b540d834a22aaa00c1fb0a094ffe34993cd0d89058e08a8162a7ef0134a8f4811889620429fac5890b16310a990d321005e00b46c953d99b923e6c78793b38b0a2fc28e2d5dd00664d42885c8e711f10b36aee82cd00fd1c3e8cb83d2859b471435e8b8e84cb1c3c1668264a1ef442c87b93b3276b0c1ca9853b3ab0e2a629d7d2312a394e7e9cf892d04ee298a9cfc27d04e224f274bc6db0c623a5a9cac2f705fa2792179c2f3137d4e2e522927d14314e16545827514c94de636b8c209c270d44709530da61a09ecafa4bc59f323f7c72f8bc51ee914b67608f991fbe397c2968f748993556c1ec928d09914d8691895ea9d8308d47608ec51c4e14b476b44c9895e13242554e71ac9e39c29acc4392baa450425793590a014d7e72b844b1f854d6624b84cb23c54d5636086b70cb94d4e311814128e94d4645e8cb88bbb1b2436185dd11a5488e1ec928d0991475654d827514dd2cc6a378b308def1bdc3fb5115a22a488c59782f113c9123e2be848ea11738a48ea804b044d41a68629069073e422a761d5df1d854cce9999658a68b09c413e894ca66709c413e894aa65b22cc13653219b9200ac728531f8d8615a298cc57d0af22a62986d5f504e22862984d1870a054bdea7c84b0a5b300b46384821a82a208296bc6350ed5475600991d4904b52742b38824a24310e489052c9a19608c477e52c38ea2441c9ca52a197e602948e7c0871e253a5e1878e9686af0aac1ab4bc585522f1253dc44514f530ae2718c2a89df13bca914ba583da51ca0eac1d5174914b6226852c91d314a447447bf805a1efa5bdc03716f517662ec91ce8f6b052c3da45038416140a109c1fd04254a7617a9694a52b11149c5408d83fe02323a3c36b0e8d4a4e13e9612a5230c244ba528f84b20da42ae85c121ad41be834906f089639fa266c4cd07a54a361e983c7251713c41ec51d18ba2474288fd48d223d49ee0b792faa4f34f449fa8c6aa4bb223c16d50679d660d0a5bdcb7b0b8d357e21f8d5f20cd49562ed94d3224520a6259882909690f7e19b912307bd48de1808b52a4670bec17c89f2a45b402c80b83a11a8148a60808120a22b44544d1522386060bac4e9521f9306281417c8a089803300410447db803a06243ed4edba626577403e84b30a0a528ca6a818e9d873b6c7c14cf999f23b0a20ec41d2945485617182f91339482e1898342a3ff0a8c67d51fd85364d5c14e51fba3424b72585cb0b06b147ce2688484a17f220c253506180ee186444180ff0955352e85f8d4b20c2264a5f1c47f01fe2f8a40bc0ff102d21be437850e96633cc48ef8103166147b63179668a3d30a5c29d404389c6010a8f1c0df01ba04824f0c9e102c947462e78106a39f0ca414e51cd80a608928dcc4b3096a116c9ee51b786521b528dac2f7060a03b28c8c3c50a754636259863b25bd140e5c58502a2e3501c8b8517da7f204b48975177a9f252749ee5171a93a4cfc1ca516d9e1e0e94683516b852a0c528b2d623095a118cb28515d831613528aad5f12bad049e21f8126a27f4cb4505512f8396025c447512d9d661402894c01d012a302a890c43302f5447e1a8888f0042048408082dea2330504a1c40e383ea45ac98c925501c6420e35e9082a22344447eb511595260bb45414c0b8a0a302a889c4eb09d22842888cd250746) (ReplayFast.packedGroup 6 0x321c0764b3b9be6352c17d82e3167531ee6408c7a9be7352c59782e916a532066408df31bf538a64bb84ed1239357e06896208f5f2c345158b030f5e2ac2322d4570c89352e0768b0505de2bb24f9c00d0242002405f802092f7004c15046018c86150453d457793e6279417d89c684df15dc684424f924225ec273897c82f309bc0bc824e85d70bac3004891892a2242681c4af18c612aa063c019018e01e247ec62d11f92dee03681f1243a522a0a7c14f16f5318603689a097cb12b45f292da9867375c1d28cc69837330c12c8cc4971f340c12c8d1296f7030caa0482b905642e25b2c2a91fc5281e0e9912e85cb283c17a8a0683ab07c40f388fa82d305a417281d4941b13b450640598396073402c4b398c0e183c29d4b319eae30cc799442f8b6e039a182c5d7085d0bae175830325210bae4838305121d05a617581d481cf039c0b4936c933b140c8e6493991e224e219cc47b067102ce7c180b31cb524e6a668395280e158c16e48fd8c5e0e6a40bd0cb27d23602300c8fd12720c1c49945fb8c6a0b6228bc6010a2e17ea2f3c5e70fa91c3e270933d17d61f1c0dc87bb244d0bae17589a905d22672175c3010e1d05a640b816881cf039c59889c305d626fa598c30305e22ba22b2d12b21e2128c252856522352a062ce926694bf01e415049cd874642d2172c8cd05fe0b924c9c4eb09d2297a447c9e523a63182444c0ef01e23fe2410ce7f1d3e10ec75342cda6920b32401cff11fd60e7c7fa41ab83560e6a36ac4fb07b118ae40492228a7b050459c4505ac3613468b98c1a899744b41a144bdad0600820d5d187115d069e0d581a702410cae1a8807925dd0bce3648ede84ab149c90241d581da0bcc0768a7105ea266a0c0c2a12ace1b5206dc46b0c2901f606d95d280f303f4914404b80f2012c98995dd150101e6025803103aa060403c807f009600c4aee807d171e012412a942908e64da40d291e284ab39dc0c041d5abba04d20c0d0f7063601e403f80df01ba012c018825524625774a0a807d171e01240c0923d24222dec29e911e8097465c025418f9a96264c2258d5e81b709ec444404ba6ce012c06d8079096a4fbc257807f031e0d34b0e86db07fe13420c7c04b01b601e425a95dd26264fbc257807f246200cc91e888f110614ac18a84ab0cbe422c21a86d723c6060ca69834281b74d9c265818f009601e403f80df01ba095402d866326aa0dd41708315069a1b6c32e84bd0c5618bc63f817b21ba0cac06d947d067607545419479141507562d992c881b7075406d91e2899701fc0c7968d0096095491892e30c62198c1ba8ec105924484b258e70831f012c03f84cb0632063c2828612831f132c18c804b00fe0954918805b031e1b64a3386b92626577419d832f053600cc91e9415100614ac3338ec3238e43d485090dd10622d94a3e44cba6ce132a282c6d92201132e03f818f0996519c35c80331041132e0c7833d00f2012c12a923125c6063c17084cb06a201fc06f8033247a2734a0a84c90a561414a9081b1259216cca3e44cb81da5144754906b219a11344c79525162d132686685b3219d063e18d910080974d9c0254169933a0b8c4d0404b80f238a426495dd2626132c12a807f2c3a037c06e923100b6198c47c84ad009648f4295908b181605a436b833709e60d040c7416982d20a7c2668edb066a3acc157930d086e144424287c909ba0f2c8b383fd25f62cc4ae982f71e61422e36686bf0cbd012e71484c92bba23e4989803300953b6e1a181a703064b6a265c07f111e38a2264ce2900fe132c32c93131db65a342644edb9c5239de03f8315111f4c4c03c8033247a50544474847939e261c89a89c0899738a442386db2bba0d3473b936706ea132a73bc6db26ce588a62cce771305211e714807f00f20c5498995dd18b200cc91e8847111f223c295908a98b3316401988c0899b1334b3a4e29a22a38a403c807f01be46fc0198edaa143428407642f386120bca8dfd115096657747148255246243dc019923d26ce505429e852b299a0a7c88fd46f263237b480c8edd1e5a3f94820928f207d4456aee93131c5201e403f80df1846445487b803326ce01f419d832f0906121caed8504a22b48c48045101a46243dc8044e2980f201fc918831922024c4c91e85291c51440618d834d063201e403f80df01ba48c4971923d2cae14ac241848701fe13c421b50a193364c8c5384e779336267c38e89aa902f0bf4b3b44cba14252ba12ad31304aa57745c7807900fe037c018807d099604d4540881708e64da429644cb84aa00c403e804d2bba132c5408817284a43dcaf54a81971e06b4a064817899650a426590f71f05132e12a95dd171e01e403f80df006201f4265834d0a5b069428244cb84aa57745c7807900fe037406f803100fa01240c0831b062a18c45bd948c84ab465c12a432b902e263a12ad367099614b403f80792bba0ffc195825527de12bc540961d1cee4504aea923d0cbe14ac35f86d7278a4d6273bc489264244547c48e4f1f163de43f787850f4e2de47c084932bd52a06265807f00f214b41ff8255095e4fbc195865b062a0d34268c07901be0374019923d139a5054a518505240e568c2684255865656a412a961d222a3e0a12ac32b062a1b6c12a8e76865701e41a88a81095e05448f1832b299a)) (q (ReplayFast.packedGroup 6 0xd84197930107e202dc45e8d4f18c60e6408393e70852461a216c24528a6081426580e5271e51b4a2782e1062e38bc64382df07ae41d42198105224654fc971842d066e0f048f995cd13c141d6435818f222a57148cd95b92d12575a717c31701ca4e3c12284cb28a60814a36949907fe0f2c17982df1c5e0d0c71dc32902b25712717cd5d18de537ca3b463d893e158c2e9863c990f1b041658ef72b3d132e25a86530622091417084af266e4e3ca36944f040a514c2658c87092621ac0c7946f23a62b3caeb8e2f1c8a096472e4c87895645344478c7b8686567c98f8680911f45cc1b9907489970394257944f09ba132c249888f290a0d0a447c68b111e032463d95af190e00941d29415294a51849418e3a899751b4255914d28ea1a2c26554a5a8d2474a64acc952889528e9fb907aa93f198cb348616a0c714bc831549b915e0e6a99fd4f9267e0e72553caa7141d526635391f2a92f3e5ca47d0710b6641caa46c69d07b10a2615c8288a913416c1eb50919cbe424466f5201872e48041ca5487abee4c62a42d2bb0a0132ee2c28cbaa8ef14043459475819251d28f0d1e1160951d662f8ccd00564db2a39ce311de6110c7724c7798ee44e2a35d1f114e9515e84a83a321a1512e632853f0a8a41e2a24c3cb0b1950fe2a28a7aa86f149cb0052bb8d0e4aec9a454299be612aaa13cc65282b505483c854520ed505629f854120f550362d98e82a80f3f746c5822f1e09500e72f83a519bd500669583a51fbd4fde2d990789977151465d53e9a892346a9f3c1d9289e37c29e2cccd18be4ebe01593aea6db30bc341854526d94ebe1a28ccd276630ba9b6cc2f199a4a0c1a25017a07639cc0cb8dec90d74d244354d41a07635041d190169cfb0d34a27914b1cf920462a288109ff73fec526536b8b5a535a655c1f319554da60e9810719c14d9e532827712614d8e11b8fdea6c325cc27089769f473e8cad5535f9e7202146fc535d803a107c85f5359842e4b526e2cd931bb60aa46e241df83be06bc1574cab83e232aa7b9ce5d1ee60aa47ed5345888e10ec7e65313834a04ba1b8d5af06e2321a985c2371d99468666382371b4941161b3836920893856596871d168134fe8d08342858f050416340d383d2034a472c8e51a7d35f66be8fce884f109c26d4d7d9afa034470a5255a4aa03b2977c13526f64bba8dbcfc708823f6a799cd4d225e0e949854edf9e663b7a7a1c085010e3d0a840d0811ad60e8c855400584620012216c6b7236d061e0c3842c8c6f169431b4e798d7239e28bec1d322f930de03b8c3698034d8c6004e878db63a1a1dcc43d077146de36191b6a6173ccc7eb49939326500a5b7c5970b321f52553c4e3154d29863f4851694bb2dbc53084e114b90b961728982a09f072c0e9904e817b04142ed80bca36302145f991b104a54c26096812b00412dbe27684e316dd4bbe07a84aaa5b72b0413b94aca59b281c16d41d583da075205ec0bd11754b2613b8964a4cf499c0764df38d7237ca962c1f112a535d628182dc9a9b35346ba5291843e0b72947d0d906024efa933cd61060e26b292aca2b060e261a91ec079053505fe0bf8096a4630f6c78d880d1f6148a613f9574a12308dc713404fa1e2443c0274b71a6be3ef2310ccdf1cbe0e8c72944918c42050c5b884909edf16fc2e08f6e824f38dc7898db31e2e049c78d4d83a122360a319c6331479489e7e18fbd087a3ee2911c01327c214c49f3521588b65542296c1a90a590ca6165832902c9481e0c584daa40b555c1cd4e958042338474a4df1a60237c2619cc331b9147dea078484a3e70d8436e51e184ea2ad28e4c90327314716ad689009a5f0e7c69751c1a68a29bc13b893aa2e353e48b84f5ba3823d6a481d2b312050306b0780c1018a0e5a14cc81f05324662850d0a1096939ee73d8e99074a33a2880d5fb1fad240e88088f10a4e52ca40ec81d120546fea528484a27f10946234903924e260438e8968903b240c40e8919057a258a889d113227d109640f8425233146ce5138767130d10ae40f842b233302f41334c45988a243a682c231047a34126cdc1e70a2131b66cd8e5c94af295c2758c6ca2b72b9c3b389c09207240c4878905058624426cdccef01a2366a484c90904fe279223ec48708fa03ec8d6512f9f263e7421e8f96a25b4b34582511f8d86491288dd2b522564e62447d46f111d4456a378b04a2034acc478881f2bfa099a876c037253143761dd9186a173503c8d680f505bd08a6114831104493bae9d48eeb062d311e13381cd03a6311a110c269103e099c36486c3017a03e4962404fa93a08848cc804f07f9428e876914d08fd4286259845b072212aa3eec59d0fb9416682c816499c302fc670506ba6ba42c231bc38f0c6d29a62ce859b14d1418e6f984a697df00445f750598a0616aa827c09711053fe682c90a3088242c27f8c49306093f8e984822487e30a6c454829d00f20fc4ab34f838bae4722799d60d20c610f483c4edfa1a641c422090ba9a9b46cc6a6843d1aad3a7e35c8e9e9db715ec2dd4ec38af6456a760c18309a93a7e36086c913c139de14e9567115137ce36086c90d9a2782080c101053d35865588ad5060226ca151c2a31a01352e1558682990f47848fb8ea308823a0a341cd612b62413c1d1907889b71a0c26d4c81aa42) (q (ReplayFast.packedGroup 6 0x567a0ebc63f0a9e10e41708457095a196c1ff83c903ae0e541cb86cf0aa200f42ec82150e620dbc2898cd5199e335c6628c1b0a7e1d1a10ac51d19ca08546d181fd0a3e36ec6e183b91b71147ea0987370b661eb46ee8e0f13f6381210accd7042a41d228ec9970192147428f8525032e38e47208e4b1c7e08041dc451fa7421bd43d5927f0b6638c40cb8f008a3b14749d086f50e5e1e3c3d394131e061f9c70e41d785c2194c31f888f06860c7463d85d91886559c14f80eb03ae1cc428994c90b663352289c02b19de337467a8ceb10f633ca0ebc9970192075c289851f27663cf40cb8e3c8a3f42540cb8e9083af147c6db94c903ae36b41d18cc283af01142ae81d70b66381228fc9970192147c9d989970a4a065c66e83a31c8d14964cb89fd1e62391228fc3690a3a2fc45d38587008a3bb228ecf5f032e3922289cdff0b663802208d08f0b664232194c259008a1d8a107c5570aba3bea048cd0d07463d5a005cefb074633fa003c36904b201141094003848a1094a29842928da513c07280c9062e0ffc1e783c9190e0b7c00184810a4a448c971831d066e39b436e88af172616ac0ac85811e32374c81b8bf08007513c212831701ca0f3c64383c907fe0adc1228377085210e4a36822b0192115c96f84b309120ca436e868b00061e6c81b86e31b62146428d85130b264a0c3f2945d1e25000e1c1800b000e000c28e8731005633bc66e8cf519e233cc2b7887880170e0c005851b0aa214742898399007a02442c987df0e5e1e9c67284110ab2595410744119b4e36a45f38d90812336bc2ac8e20801703240488d0f001608542d98e231c1e0ee470242159c2203c46cf40038706032420880070a36154428e8513073200f410a859325061f7c3f287a70df6000c40d84151c81085628f821527422e9c37a87e70e5e096410742159d7e15647b040078192024400380030dea1cbc10a87e70b6638c40788ef28fcf38cc0788ef48823275c7a1851b0a26028437e87e70b263c0c2ac90d08653039421284b3091251b4a278317079e321c96f83830852115c12282df07920ffc15b94530a9e0ddc21c822b0192228418e832902b257342c0879b206e10423cdcdd91bb637546e68db31ba22ae4348855589721e6a208cbf11e263aec78d8f171e3a3c8420885590aa92286a2980c90686060434586ab01d622842a880911b6240dc6c98027198d40de012802b19bd36c63718db11bb2376c6d28dcd1ba207f41dc4db18a322ae49418f131e2e3c842c185549573151429f8fde8a333f2c78f8e611fc214647da46e39fae37547ec95e31e35024615780c901221b8c398c025004e36742d98d9e8123343c04886e395720ea228cc5bf0e11024681b90751b4607f401f92ff0e661cc43f085190b661b8c6df80911c09146629185190b25368e6d38da31b5236c40ff83b8a0eb381c6d78dc1007e075a81bd03701424e840008087032e38fa81bc6f50dfa1cbc3c787a70fce4bfc70e85b31e0e31f475e4e1d9dda1bc477a4d0f93ae343c669802b19dd343e0128ce493af275c6c48cd31b0e343cae88d8493af275c6728f430141339670d85b31c39275e37a872f25fe3c042d98f0289a31aac77b84d0884b10a4212836113ae07e424380e1016e513ca36930109f613c46a78c6307320cbc8c349d7884a07e41b0830d266a10a481b848501c202d4a27946d2602535467289d6a06f07e4070944f28da452c22a8e3aa00734641d18f8c9c7707e49808203065e22f473b810696f31a4c5b6442588522de4241944f084a0c449aa914d2ca6567a212c42916f2120c243946d289e091418b94992ca60d0c10282031cda109471d832c96f310a4a36944f048a400c1a1820516f2121481b9075096643162498d1aa06f12141229453040a0d0c81b9075895a0c448a6959f2af23acc340905f0d8610dc1b9801d24e940de1a183170dba05646728e6d17252de6122900328a60d0c18e84290872039417080c916f212b4188865b206e4c841e58c3327b231941bd878d0dfa02849d091cea06f13741a1831d206e0ffc36785d9132e27f4798946113c216cca38873d1c8d27f6a3489fc9e6304547984997a8de265a798d4691e6140de18e903696f310a422a82452006514c1a1831d040a10e4a3680c9062e47cc2598e6d028e122424c94f9115e059414a853b02b216049909075280231941bd8c330f0a2fc43d38e3716f23c5a83acf0f17e2372281bc0c92789400e2148245040a400c329865b09e613ecb0d9173111e19e45f2801d24322db2801c337085251b4a278245062e400c64391bea00713ec2144b318b0a55324f0d40d1d0910a6214833b085207d481b9447271e091419a8203117a2784188900301d657140648c1f1662102c016836729b62e9c1d2803f1df5400ea27946d03ea4c040c8865b1cee041c25784931a36400c8f08ccd068a30bc3418c5f0b661efc1548feca00703246668345185e1a0c62f8001089a1bd43d585b31c5f49fc77249e1a71e51b41228317096a599c9f38d4e89970e5c6a74429899610a41889337040a4d54072938f28da513c06489e10686567c18e914d2ca24aec28083ff07ae50c49e249e186ea4d5436b961b2892400a349cd5d0d261aaa216d0c5218e16cc7e74429899603949c7946d289e09141019453085a07e419e830d2292) (ReplayFast.packedGroup 6 0x173c10a4e41910650a271fc6c328164f322eec5dd07f923be10093b685af4e64477414d829a0b5a71ecc251a9d0a5e14b82a09c7748a448e4ce58d721b043648ce49c7311c49c74e1d869e0d4c1a690df158938461b9853a9c0311c40404dff961a0d0451548f5805a23d26e1c02f278d36ee72d84491f9d36e67b48e5105523e726dbc0f726252756001831a905720ac27189d49b675624b294db1831610d25eec46b0c2d21b607c886d25c912f603c8bdd097a297a5eec07905a22f740104c35986a546c5024c35822a55ca1aec5bf1869090603881eb0afa09041ae4da99d3e128a530d131055629843c44da7940e0bcc16e4da39e8e3d142d98f1285b30bcc16c4da188de27da6c8c03908e24a626b0d68505b1353631894349a6f11dc9c74d319ffe40042d98f769a1f092c0254d0d8496000a682cd0528a933d689193dd23f933b6017802d1b4133960b283e324dd333e01b937a998b021ca21928124e532c69338d6105f60be44dd45778aee32c49199236996303b41838b049937479ca454c959aaa08bc7734c8b8dc20e32643c215024131ee8979345236d0fee7c48dc707f63de2639cc0f0d55319649c93dc98372fcc94093ce974b33845d2876a97c323540254ba58d925a141fe4ba18a56149c64d4b93a29a4d2497941c986da07223e8cf851c9e371c7bc8f670fa23e2a5c6d265037a470a52ac14105ce2e921aec27b06060d724fec14325f9275e0258d2291ef02bc2ce827711ed130622d937a885b275c260830f05c227f4256842c93fb042419e833b065e316454288428983012c4eb8037096612d418c921522965274a7c84c1009600dc0fc812b117a03824ebc9d7006e0cec1a681f903b602ec4c6804b0412149c4fdc3991a9d275e216803706fa0822450c1d126261c82447c2d90ba214ea217c42f21ed21ee17e931a8fcf2d3c4618b488faf09d491c88508f3718bc5f040458aba011428c43298aba0ca23b1c3af24851cb639694c28e63536c69146938bda479c9c645ab82ca0b2c45441538936054a292d2d508010b3e0e6936880a7014c16744d78d22145c9e49116883f4694a034413940e1492005d49d22e1000e00580030b5606b46458191062218fc11582e1288e0d0419a946d0abe02d405b92e5048a00dc9c7802126f60f5c0758693091218bcb31935725de196c68193f507321a242a884b7082630cc799910109ae1d3c398916c8827032420f8ce50826000476f8d4d0dea0e943d590731dc649fc79a441f883e3b7c6a683a5294610f42d99064883f0324a37841e8d270e5c2578d4e8b57002c001808101ca0ffc5e085ab09f61b5c34986e31ac516ae00593370006020407283ff289e26341a18245040a46b4a07959f0f6a1a043618a548abf51b4a2781f52106511a005c0030b56002c216c33b0101002e00185ab289e51b42af81f901c246b4102830d1cca00dc122833d087208ac1b0800b085a571461991db2202135c8b6874f0af21cc23a7cff71f351cc639883a5192634aa398cf6917423e7226bcfdf1e3a3f746498f98885b08ac00185ab03f20c3419e944f28da157c0708245006e08148d6836100160cbc07d8e65087210b43988d4e885b000c07d80eb0b5607e407080bb016e51b4a2783550456476c259848909ae565c6318551230e12dc064842d08273394209948e8e8f16cc838441398ca00b41bd87850f1a1e9c37e841327423d3a216c0c9083f10b42b985b3298a1d1c1d28cd727b6107a3a3cee70e9e3552216c76328961d1c3cd87d7250600b421647d79e4e3cdc64a8f508f3736b466a874f1b7d1d8e7b08d8b1e0a1d3e01f85188e8f1a4483c8e2321863ffc7b185c91961135e61286c109ae03246668c2f068a1d1cb4d92d9233d1d1e1a28683185e33340648a5d0d22324c9b68579085b00946a9400b81f610e407280e1016e0f3c1e4847122ba1cc42168a5d00161f5a398c0e1017651b49f390632b2d002e98e80eb29b615e4033800b1c2d1b8e236847107ad16ae00180e528da0ffc1228037062e16ac25a938f274e4a6499f8d4e8b57000c18b824528da513c2af940f21721b04acf84fb190d157e35e9447016a4c222abd0b9062d149617982de8a3f2e3484e451d9a623fd41d28fea8a33504c12c874e8a271acc3e1445da392346a214c55f2a9110966b890b10746421a0a9c05502a5108e7d083a31f91107e6bc93d11a6d10467fe937f21810ee6317913a86df12041e78482842b125c63f420f9df23f3a0ebc57914b906ae5e59382824f500c72840038852513c00184fd21f1024604380851e8d000e214946d289e091411580c9084a00eca29800303f20c341b0833d22920cbc9808e3b117a39dc22e8457083e108c0488dd31ee23f3c7ea8e5b1fa60aa44084091816e02440d58c72812300ec45e80eb016e06ac0058731005633b2005c411041e002c0488085000d000e122842528a610a4a2780e50456000c18881d706de085422b83c90f360394a27821507920ffc32d84ad08ae10e4064903707720e5436785510bb236c43458343063a144c9d981271c6e3c841548f0a8a2714647ec43b9a06e514c2a784390192115c329888f07fe0f241a18c7b063a176488886211886146440d956727661bd414f8f131e2e1e3c3d380eb0de10dbe07283cf0849075e1e781d7042b12049aa914d2c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c1568c2c86a7343c0d1825317da07661d28b80834707641298351069a0f848d785b3211632bc5c5835106a60d3460481a304b212e655e8aad05f226ba1f0c1d904a616cc62a42ada116314a143c2b9155907661298bed1a1e07641d28b7c83b3343c1298b8b04b215645f6854306ce0d3c1a88353069a0764a618e1d127e0a141438b75173a2e0c9dd90d6850f094c1d28bec84a72fb45da802d18522e2c1a7834d196e30142a3927f0e8a1eac37d87df17e64dd49e74237889a0d5a0d1cb8b27a63102048c1a30122181c9c742139e4243e2048c1a3012218149c74091842643bc048834304a6153c63493f91d41084e21e81a30b9e17448cb8c6900760d34189825306c2311c74081591fa5068e15682870a9e08dc1098611232e0c4c30b847b034643bc048834317aa312c4698400855b153c11b82130c2202448cb831127120c4c30b847b034643bc3f1944f21f2567a143d0a9046f11bc5284213a71e084c2ef854f18d20b84231860b103e0cf41a08236849f0cf48958316846f3f4c86c82af0a2247d43e58947100a44ac7214213867a153c3f18c6901ca4e3c94d83c908c611bc3058317056e432c6c08efd216e3aac70c8b61213e07f401f85f883471a7c8778bfb087a153c30b861108f6084c048919706220c4c33485df0fc631a41708237103e093c344858b07aa10041ed81a319563d6c49f93bf161621bc0a0926526c1093e76083c9215108de8cb80912415084e8cb86c70122153c3f1855f2415068e6ec8f1f1f6a40dc40640a589fa4e3a048c34f063a465c115854f0fc631a401d82e105320cbc19a8337014a000c072946d17f63a849c783110cae196423d847522ca360470c80911fba398478f82131f95024601280911d623c0c85e8f5f21a200fc1b680f104b202147b8409187fe0f240488b890dea1cbc0d18eb51c92217c71941a3832e265a052c3350a9e0c743f180a51dea34dc0d18d871a26335c6bc82371aca0f246b741a3814a34dc19b8335065e31a401d854f05320b840d18fdd1bb23c7c76a802503fe0214127873727ca0adc6db886d01020c5c196847108f64d52129c47b0c25093e77a8fcb06da31a476a803f0dd603ac8d642378b0e46748838c7883470c740d18daf1d7e009414341a382120c7411b8e211b82217c12c873303461d0428d919d0792381a11bcef52692042406881a304b23d7c5b384dd269213b41278471037d068e48a8943127a25340d1877b0efe1d7c39182ad05063acc3808948814b0cd4634803b0a9e0a6418e87e3046e02946798e491cc238cc6cf825910be440c12840a598d2153c18e87e304a6344c6948b8f19ae0944042802b0e8a1bec6b783cf014a0ac60cb8d8684a7094c7ac82531b823c7c158833507c110f632c908487c33d4c068840526923d7c7a581970792249425c8f468563438c7ac425398d20c741298dd904263f2c8718fd2842731a476a803f0ab202140ff8027232e08ac1b680f104261b943a0919d1f6a0f245fb4253804e094c6d7828781a22fc4778858707923bb2129c25910be1ccc3a08251233a381c1e48e0a846f3ad46c58fdd1e0a3d847108027007e03440fe8259010a245449e882f04a20444955409da6ca004c1584073930e28140358916808301046878d5480830104773824500b62da461740419bf24d7c02082e11f3641dc11b8559007e082c012805b1e72034412c885f00e6146439981e106b252542d887410efe1ddc12882530ea21e943b68c2f074605bc3398523237a0f84191890307ce084c1438ab2808337e40208f9b049635541228ee720ee00940688f3926be217ca2c809c808341dc6fc8c951d0a00dc8bc804b1f36541c79c935f1aaa0344012809d0dea1cbc3d3885f1dce2e847f7906d299613048399065087a1b349bf8041091220948264c958096355464a8fef01de37e401590771e724d7c7cd80d1013a1bd4397885f1dce3ddc12b949d185d3dde83b8f9b1e721cbc42f8ee70f5600ac1298523237a52545d9804129d6413264acdf91f363ce49af804b005641dc6aa80d1013a1bd4397885f1dce45bc61746f386da03c49e1451b81a2382a039cee7192a00fc12c80730de61eac39782530a36504a7b8c5590425332e2d9905098cf00ac63344d78a8a135a633c027005e332a29ec1430a7925fe8378c6708924322272c54711e9093e127892909ca25fa7b3c459096939de14d95991cee03f49804f4fa35a503c07a8c3c9e8b0c442ec8c429e8710e49c8914091df012c66f46cd86da23ba0c2c34f0309014e36680529e7b004c9ae4f0b89d23c2a0c4c18906593bae1b590449a074fbc6814ea197b23baa5f2cbe5090d39e63648e78912322447504b95802e2e52261c66d09c2130a00ac0152c35098e3e387490fa60d2c394826302764a1a799c60b2c353cc649c92e29e432354a2746458c961914155819c9e1707b42864ef5807211949044ceb887a33aa771c00306293b7ea438f869d73439429d821f053d37ce6f988df09653ade05c932c90eb02e445d44a5894e12942b18398901b021c9ce880d0f3a0c7437e887524152c960f88b2501ad3a7e8d5965f0b193a461f3944c9cdb095c88d4e639cc63adc2d98eb89ccb091c0254d738796443a4e6d089139a35ca1c7c38f2c79392e33684e12449391e0e681c5035d391623989f6842b) (ReplayFast.packedGroup 6 0xd8c535864706660d541228b430e6602e410288bb0ba217345f0d44f2b3d2d0e47c924494d7514c1b1473d840a22ea323c33306aa15dca374363866626dc0f58ab505f2496a199c33316860d8c2bc8adc86672d0c1b18add156a1cf45358be10db22efc18683330bbe2afc3238ac697c329ac5a18ab513ca0d8c56e83010c262b7c5df8be094d72d0c55a836315ba1cf4535804b232e0834a4e833d0c262b7c2f7868286c71cf499b804b16861cf499b8a6b03f20d8c73e820c96871cf45a1914a96a712d485f4b438e7a343c64e473d93ca2b3c5a1857716a61cf4523808123a6078425a95350a251cf65a18b530aee02e4582944700961cf41a085790c262d545f0c5ef20812d0e05c8b0513ca522c3e487f91816291ca2381f5066a016c025807500ee2f845a18341036a339c0908b5509ba04ec33791df0d2e0aac6274c0b93ca522c3e5871528f22cbc0b187591525058e03882fd02c530265058a931e762a8a158ccf30562335a602c16f0645300e5828955138e475c5764bfba312398c6758cee8347068c7714bf783463d125f6c1a31ced08560d1821497cb068c6724be38346451a5eac1a3225112f60d184bc93ab068c4ea452d834614b25dfc1a31a1922860d188a09773068c6d440038346000a2d5c1a30b552ed60d1949a8abf068c2af4ba9834648f25cec1a323992e3e0d18df09717068c7c14b83834641625c0c1a31fe10fc60d183f09123068c448430583460c125bec1a317c92dd60d18d0293e7068c4f9499d8346267252fc1a314bd01e60d18078834f068c0d34b6b834631fa0c0c1a303012da60d18c5696c3068ca104b0b83462f8a559c1a320c129460d191e293e3068c60549978346300a4c9c1a318dd263e0d18e80924b068c73c45078346141a468c1a318c522de0d18c4a915f068c62148ab83462342454c1a313e100260d18008801b068c00648a3834622ba436c1a311550f8e0d183e290bf068c454472183461c820dac1a303691b4e0d186d28d9f068c36746cb83461b2a417c1a326011af60d186bc8bd3068c2f440ff834603fa411c1a31045122e0d1848a904b068c45141dd834607720edc1a303b507460d181d082cb068c0b241218346048240fc27f06c920360d18c868fd7264c27184eb09da2daa3eec4ed03ce51048b4819e8f4b0a94698458b8892162a2ebc1a32ace175a0c3c01d252e18540c383c68eff11bc92840c78346060400e80c68eef074cac1477383d222da3a8c3bb221d1d065d491d48a2754142bc85128e4f0044393473d8172092ca234307860e0d6214cc245040a080c14c47338c12180c43a4727803a4662380c8f11a911b96256862f0e4d1b1e03688308d2b15e464d4673976635422fcc1432a711106009829324b9107e0d1942284bf488434a423d8a06093211dc24d0cb20d32119c3bb07f908c61e583fc845b0adc8a6420d8456012c0f1c1e30466078c1188d01045a083412f841f233e1e143d5927f1a2108c6116825f041a078c11e822f01a200b4782919f0f1a1bf49d08ebc845b097c0f1822b045a08e411e822f19f208c47188037242234142208efb09823bca118c37702121134a398d05046a3bea116c25f03c608c4680822d19f208ec678844d088634146bf82351aed08ee1158037242234142208d7f098235da118c25f03c608ac11d823119f217e466d8037242234142208cff098233f22fcc44d0886341467f823519f9097e0f1822b04be08f411791971dc9097e0f1822b04be08c48cb8cfa84bf08ac8cb8d52841b08340f18cd50462330a119c5b3083d08368d381e38bf2375c2fc8ed303c608ac8cb91a304663f748cf87870fc21e143d58547007e07f4613802906ce3c7439e8585285e4f3c5d9831d0cde097c10680eb0fd61f542e185bd05423dd22fcc1e30456465c1d291a2846b173c64242338872078c1198cf90ce6424422684430bf2556436382348ce7078c1158037242217e42209559098208d2119c23f04663b4a11ad30b1f91078e1158cf71a4e08d467c91971a3219cc69592112122078c21c84431a463484363c5cf14a1078e6948d27045619cc69593652342008c9089091232e34642a1919f0f0a1e343c387ab0dfa1f8468387bf0e7a50bc9d093cf03c6065c3378697015e449a339c5df0ce64244663822b19ee349c69491971a3211341b38559233e1e143638bb91a0d1b1e1158d29232e34648cf87850dca34842e08d1522460c7439e8d068ce708ac69391971a3217e401b86731a5246848cf87850dca348426086c68dcb349c67b85590392341a363c22b0d7f465cae246739a32110469184c11a4117e669593631dad16c61228ba1041100163d5872f0009162e2238e628a471dfc3e795c087c30d2c3ee4353843246621a8cfbf1efe3f0c6298e56869f34a47ee8fe11f961804730434d8346343412640d784ee02bc06b42ad931e047e4c1811f1335094e3218e6283b3021c2c192be8247056c0cb8122839f0dac0438772838f0f241fe41a383b2068c36386bf038e073c9c78c2308de11c435581af069e0d341a141d983b2068c2348c2283b34e3c0d1c25303462fb40ec81a3055a2efc0d18c1d182e013461192f106a630441a8834d235e422c88e8473068232d4b3d42ad86a2068c1a98c11055a32bc60682a5069a2e2c15c93cb15d10ab60d183531822)) (q (ReplayFast.packedGroup 6 0x92c7bf810906a20a3caff93771f750a3e1258f7f1f7e091c7658f6d06a215347de82b9054a223c14785b715da2bcc2708aef1f764ddc945428f9d963dfc7b682b901de0a949d486110bf616f42e78fbb15e60a3c7dc93770eae49e47c8919309ce4f02447cecb1efe3db415c82a5067a2dc47dd93771f22223c22c8fb918d62ebc3ab488fa86e2cec94b8be5111d2dc62db860b15d90d460848fc316e20d5a06dc24b1efe0d441258f7f01b63eea1a8c24b06a233942e88fbd0212031c96e84391b9e302c7e08f150f7e3e442378fba86a304241a8869d818e242a06dc10904961a741a8854d0ba2036a34ecfbf16ee33942a685d117ba1a741f188dd170d33967df8fbb16ee3e442a182471d9618fc1258fc3055608dc2268f6d19ca3ef46758fb906ba2ebc3fd4ceb88aa10ca672c44d14c232263488fc096ef00cc87184050efe489c7dc8fbd1f8616fc1558c890ff6464c5bb8dce98f710e4aea91d918f5336e48b895d12a2544c4764be98102474c2814157836e055c5f44cd78c26544c73142bb85761f62661c647121247841738b2e996f118c9c74909921209d44f2490984822422657c751080132565fc827f23a506960d281a90241302e6058dce990f01b44e14a7b94f63f1a642c6d709e52ad61f78ab498ff395c7bf8fbf1a3e3f0c3008fb898ef43dc6a680e698df196c8f94bcd8032471a5ddc3a31d312eb62ac8bac96cf07d46734b3fa05640a42d98f7e806b00d42818b3f18c60f3c3bf937127f610e41e48de900562eec01a877f2042140c9fd8b6717992f0e2d9903a96cf00ac0cb8bc301e22d9a5e1cf810b6640ba5ddcdef204a40c481e80f118dd2cfe2ef83c918c62eec1e78b3f21c640e25ddc3cf18c6140c59f8bbb21c640d25ddcbbb21c640825ddc6910a8a445c3f286fb1776065c01593929777438c6f44b3f8a062cfc6f39031205a2f0c5dd901e967f140c0788445167e40f46f7902518e700ac637c19716cd2cfe2818b3f179b40ec2d98f84967f15142df8691179a378c88b8b3f17cd2f363488545088a03c40158197183631bc5e68f2898df1bd49c98f7d0b66408a631d043208216cc7c546f181e21bc2281ce731cea16cc72742238bee398a0cdc11709d6066a04ec22b0446247cb4b832f0139088e631822b041a013c111833d0db6140c19790dc844708ac1068c632566088a636d161038a099a631c22b18c60834025831511e2465ca484315861e0c52631c22b0db6315c8cb822b00961c041064c57a8ce10025e7c2e10406091c5e74b4b96060c045a5425f84be144262ac8e71839053610e814c83c3078418094e8886710cca66914c989715ec621c04b1a4d04de01b92dd068204da620c7c70f9a1db4382832503720362616cd73080130a6aca85b8984f474c3238275192d308e06489b7014130762e892dc981b36ec7ca4bd9808e0ff25e2cdeb1c3e0aac6364b8d818e2f6228dc51b1f812d9e5e686f527251f166b886911add14b65b384ed22890f7e7e380d11c190c2601892f10a5a04ba16ac4ab07de1dda150d2292b4d06c613e806b06122e320c3ca5101ba037c46b8a5e818f1aa434f80c71e664e3c30485d10d4a303436288d3066e061c1eb40c7981a15343e28adf05a60b5416582a10ba206c41ef80c713fe294460b43df8ba20f7a3e2c5d1178a031c2a683df8c2a0a8419b87c507bd2f1615085d10d16153430a88b3178a05640648ca31ba63f4c7e88f191cb600acaf14bc5854248448cb83de970712cc79984ae85432dcc1508c0d0d521a9434f85d107b20ffc1eb8bc50c1218c436286592cfa55bc5b48b8329992f163528c0d0ba212cc25a863b2436183c56f8b692bc10a862a68bc4830f1aa435285d105425a640c34bc5818e1aa41ec83d70d4a1a7c2e88c0d178a1002606c337271118d617983c9182d031e2e88337053a303456f80c70a9618d41794c17a14e42a42d98fba818f174419b829d181a2b7c169854b0d4a1a7c709834111d2031c19e81fa981b174419b82a1003a1aa4b4c8c0c982326544c582fb130d30362a588d3279a10041ea4c0b832e395a0c3c01d078e4ffc2948186978b234c1de8e128c6b0ef431a4b43a1ee3b7a56fc6a50d3e059256ed16307ad2b6e5fe925c959f1b5c6394ac7874a34524bfd1232281162e837897f0b163a9a0cdc19b23c92afe70485b31c152ad6252839694d7093450ecea5239127be2e788d293a703ec9dc49c79272353a381c06d0ee61c0c0af49b7810a021c6d149a389fa13e463b84ae928b58740b44315a406452c18a473b801a0e5a098ce710262078e12b81e28487090c12093b1048609044a289b70676287455a833d02c22b7a121c9b70e76090c56782f91569090e19e82430db61cec17091bb143a2b7c4db84ed28821f248b38ab5065e49ec563473b848225144db848fa6720d8e03681e90f961f3438a870525a50cce2f781151cc5090e56e8241128a07c44db84b500da5a041c1824310e62b6c9718abe848709044a2857903e253bc1808ab484830ccc1aa83631346078c4db8e710485078e1b1804b13460ccc8ab83ff0e76078c12089ef04f6123a120c20b04f609024d1c3630666268ca3782f914f11cee17b8bc48487483c181877b0e7601c412146479686274c17189c686c70d8c5358647048e1ff25a1c2f905da2bb2323ca6b048e) (q (ReplayFast.packedGroup 6 0x12c1258e650066433c10290431fc23c2425994cd1eca09645608903085503fe09080ff1b6101f603e930d022a133231ac0e70ccd047e61a811e893b06944c643e1872a0e5c2988bcc829b0534333435b9dee11bc1f0835b07b10f86360849917050d6e1a0814d1dee11bc23986350d1605e4259863b093a012c52888d72bd60d6ca378dff148229340d98a3886b7140c80b835b2016065c6ef435b873e16cc80d414d829a1ae4259863b1dd105360a68635066e46bc36490f7119232c42ce86b90c360d0415785110f9e0f843e491670f96201477b84f309ba0d6c13a86390af219d41808645131519d65848675270d19161808f550c8918e60768b45149a49ec4f5435b8a221f4c3c087cd0fda4904a798fd506b6314c52683cd16b918d635c8b3a829b1ae459d8813068246bc87b84fb0c721ae4360860f16722e340a68bb5172a18d4a8e80dd01be0f5c45483c116152e5683f8d4f04060f2414448138d7218ec89b47fb9c2e00ec3bf840521c6388c70d8e0f1c4215143488dbf0aaa38141e48e088703385c3fd8cd50a9e4ddc1c0848d1c4610142388e0f172a386c6ce85bf1c42204c3fa8e090f4e0f245f38e048ff700ec9c78e1708e21dfc8718d9d1c46383c013815b055616fc07887fa972b0aac1538d9d1b2237723fdd38f080a10e470d812523261fec4098e208b6316c40079222970f07b4286916924f52dde0de921c96e333c40688d9c96cb18bca0d84ad23512c6658c8a2f163a19b4615466591be1992156cc3505592d3e64b8242918b231456f4aab86020222130c55b255a0982553c839037a2faa552d4eb19992a864c384ed139d2a661af81da951f530c0184a6d8d221092437d51309d24ff4356886e91d70f9c1eb41238ff6464c09141958d22065210cc021043223aa132cf991ca23e7476283571ed1014e029826494c30bd49a94a0f8d0a16324e9c0251abd0d4e0078352935300445ca482b8c163212230c46113a5110600e8440860f07ac183421588b2085206dc46701b512f627d8db2820312f408045059dee14123b8c63f105506360c692ba800f1574003473983f239f2132c2651339189e0498bd48bf31134530442f85c210ba10ac1d3042910ee2fc8eaf1d0610ec75145f9ac061124b4f441b8e721b0c92b408994da283c0448aab0836189c547441b94da02241978b6481130cdc0448aa1151e29b4507833d13523b8454c4089951e022419e8a98809f013c96a408994da283c4d4835509f603b487b831b169e17e40448503154a2a9c4c6841b0cf600dc5ed42cb85961dc2536c33b15324f2c19d8a992c1209d4536804b0ff92d965078a99155626a49da8f3a969f26a4ab48a0e9677002ca334aefa2d6417a544cbbb1d1106fe0df8fd2950b265417c8a4c950710040184a77a7d24cba447d2b51a9d220e9cc8d4e90cb09fc5a747d99a5e34d23c5c4ad1a791c3e4a98b090e1e2c32338cb09161a4bd451544ff89fe467a2ebc5270a6218b4a4f41c7838e1002273d34b012a048221ec6310ed510b6259866687cb1f643e3439196ca4042191c36b01f50c56005961c85971f3c99e42a38c1613ec56741818cde0a1419140239106008467083910ce20ff2005d0fd0862513c8a59149087a465c05b946d03f2032419783610046002c1f282cb03020c3c00982090a4e002471e4023a32e14bc2948225001208240118d1b199a0d1461793a10b661bd43d5927f0545002e19d8361065e465c2189149016e452ca36833d05c2002c187831509ce1964106842d18b2175c61a8c672c46480453b8a8523be33341a2810d022a018c43286728baf398c62f8397095a444ca8b8a71151217dc54144e786c20cbc19e84e70c5e5854b28839911a2175c32e8cb50dca1a22273d1970862112e9008d4e8017465c21883190016112c7f195091a9d112ea7c929e887b0cf41898bbf232a0d845b044319d5a012a1f2cbed01722ea21a8c5ef2a850c9e8d7866685130bcc9664247acbe0dca11bc69108962c720eec04d17b1071e67081c683b30c9c1f241378ba2031c30b40fb804a14fc0ec403180623eea07cc47726e5036e07d85cf026d00c601890e301b500c601880f903ba3f0c237932e83bb00c4997803101f211c423485df18fe3ef472b8c0b087903e61a8837701b74cbc018cd0f01b63dfc0188e5716ee3efa06dcf7f0062395c7c88fbf01b63db407c8fc3046e399476540f99efe00c472b80db0a9a00cc1048c9f048d036e01880db1cad00c62188fbf03ba3f0c018845b08e23ee47c88d0f1efe190c7328ecb0512139a018c43103ba3f0c7df938f0096092c7bf86431f223994765803101f24dec7b682891f710776239854d01022f941a0925f254612d4a0b8cb50caa0772218c031086201ea273c0f91ed910c69d3804d08e2547a07cc0db1cae03e42188439285510c67c880db1cae03e40198f7f1f7613042188fb91f7a16fc64490e90ff61e2c4268dce81b7036c0254247848e3b2a21ec43d1f7a3f0c6e7802b1912139a21ecdcf00564f541ec843d0d16139e7df8fc10a7e306c78a4351a71e3e42147c4892569091e7df82e1041609347b682471f86314c11b866316ee3e42123cfbb05c2082c126828f048e3db415c82a526ee11ac7c8839f1f3e3584576428f88723eec9bb8f9108863ee49c8951e848f3db41238ecb1f7e) (ReplayFast.packedGroup 6 0x39946d38ac1041e4c7452e8a610e7d03f6025933700ee01d406f8ce7079203741a188d72d06294401080fd0fc6012c99b834311ae46acacf456387fe50142b181cb0bee4ddc9fd84a68bef158c1ff94050396012c790804d00ee062c2fb852f291117de280845f08d6129a09ac439006e020409a9299068203d47ad85f70f36251c0a1943905c230f4396479b8bee10e404083411eb600dc6678bef25321e6c4c894f9127e1cb488c45f7995610e404083411eb6436401b929902364a74a99893f128e44e4afc94f8887710ec7ad8341054213ac08d84539d6216cc757443b823617dc655882709d2114c2018377087616cc758482789d217dca7f8f0a902743849648ac48447046c111469d81021a723e0c7c104d11f160188d69277d0b8e1718a2b130e0bb451342e38f8a262c17189888f8b0be41738a38834b49546088301150901560d2805526111ec65b483d68e7f0c04194471b8bf646ba363c3ff078d17d65b986668a7b03c463943ab84ea2d3a1d4d0f70859098e46e8ade83334acc54140cb8f8a0d544f2833b04c6032c5178a5302864ce43e587150752066450543a980d621ea0ccd3390f8e1d24517835513ca0ea49548a3a81970d544f287c500da0cec1aa89e503aa1f1413180810196045458b93390f8e1d240cc83a9204e0d240a1933b015e02c412192b3161d0ea609c8e970486082c2ce82770ab5066619d835513ca07543e282630102032c08a9339186a59bc035926d0d1e090c95987b081970ea41aa89e526721f2c3e487cd0e2a459c38280cb17be29e454e814302be066406883aa8333209c19e8aa2819706e40de815f019606621d4c35513ca0ea412181390a7a4ce43e587c90e2a459c0af83ab01a206640b7832f0be90eae2578e5a87530d544f28277015e0ea429e8702875312bc65942638f8a0cec0ea832f01020d544f28263145e290c19e8a5900da4ce495487cb0f8e1f3451d87910eda1c14187855322720e0c14183ab07524d042b981b902ee23d406942638c5e0d544f286db0d8e1c6c1878553227224e414193390f8e1db439f816f180a19a435781650b52090c13b80af04c51c6e1aa89e50d8e1c6c39fc33d168d1c6e1aa89e502de200c08a8841079a137438d833d16791c6e1aa89e5022a0b9c0a082850a061c6c189873f1c9a2e4c54f4803867a2c72363c63f09da51043e587c70f921f4c38a876d22ce1fe436385f502de19bc38e91f9226a1f749a190f30d2e22b4576811302164dbc4ee87f5015a2eca2facaf91656045417381410bea140c1898a8c8d8f51043e3876d061e44e414193430d8e2be23e2c35513ca0cec490833d12fa13b44aa8b87065e259a3d8cb630f622c3a39fc73f0f891f661de83d68f8b01ac47747b1a72a529a324c62305ea19223b5c1f129162ddc627474d8d5e16e239fc09d0261030e4818286817f030c72380bf26111bfe872905e8d3b32041568e62899f22442678e348ceb1a2c66b423fa4261f34382827d03e2454c11f8c068ccb1f146b543f58db619921d0c7d907420e947f9439da8a61492006c00d07ea0e7231cc5f70cde4ba22d3d4410f6213ba2d1c5a320fa169c47341e5a2d20792218c1f5039a02d405b9309035d07960f2961686a74eac0688abe85430a8471d4287886235241a9951f27360a1c21894c31a9244cca86928f0e5a18c40198e650ed50d4e37f84311a92342c1a9913c852f166c97642878862352403f8297050e5adc33a4297867610c46a492cb2be60a1c31c950d05560a9482e869d10050a1ea8f8d49086200cc03d91331a1601fc687950d1cca37f41a994c3065e0a5c14d85b3100650f41438eee8ceb3524218807f2a3a4b2caf98d0f040a54341ec82ab054a417440186a90ba22f72273c2751559078e0f191e08863352421886752c3a547ca4a83d901925474a659493005e139c15184fd06860c746fe8c3127662afa273cd49086219d4b0e955b1cca232ca8f950d07b25474a65949328a652541e98c2719860d040fa84f92546113427383c7282e417237fc04b1a9119d6a8e955b2a1a0f640a394b10d7244da31ccd0f1a910c26685830889071b6c86d42818096092c1028e6506aa12e4140848311f2303cb0e8e870b1a16cc1de8a82890712e41aa8e6500960a04197833d067608142d9824b1cca00cc7c58ed70cea07e4a29803101ba22a473186390dfe53346d3912309660f242414639975218e233aced71f1601ec8998d0b131a0a5c731829b0c7334c415c82a506532bcc51388ed15cd0a5e14b86fe850308347ef8f071c463d8c12c927f010a161439f83290e9a4264140804d019244f22c0cfd50b664332241d1210906090c77f8fd484bb00ac8cf87bf0f0a1e340cb87ab0dfa50bc9d0825d17d5077603d81dd080112e6025824b1cca08347f08f09006618e447c8bb10972587419d86db1d2e01ec685832f235a217c0268e251eca398c698909b010a00ac0778006897318e4025824b1cca435401984b9087a53344659133140e556c1e4951120f60e7c84d44b99fc239947848f6504b2012c12590430e5a42cc06e80df0b020cd45d48d31057212e22c0cf651fc2012c125863920861cb48598e25010a037c06e80751cca3c2412c8c0f040a083486788a91cc62d3c256864506862b3c3539379176a1604194909a8c8b235c0c289f08c73)))) (q (q (ReplayFast.packedGroup 6 0x28e02281ab065e0cec1ff82b3085a061c8fe800501da261c05189be800b037406f804b00ee0cec0ed80350a06001c1c884f71cca0a0489882a90f0a3f947f38f23000a3b62159c0dd01be012c0d58077008a0cec0ed832f193a1b641ff8007056612cc0c391fd15820d2c2ce82d905020a9c1558e4d1cd616cc73442d981da273c4c389c1137e366c337862307c90ace06e80df009606ac03b80450676076c1978c9d0db2001c732828104220aac6298847135a3f4412c8efa842354d472d41ab808a012c0d58211235e4adc658825d84ea4f2a108d46f035701141ff804b03564adc0c3842d1962167410781ed1696230c5ac8301160d083e4f589e30f42279a0c3c939009601d4971913902a220a40c341aba35e06ac4e189eb13a215e431181b30f86276c19a82ae835746bc02d959d235e012c022807500ee037406f805b14a222ac79085030206516a07eca07063d025602580dd01be235c0c28c36808b012c0038bbe805f477c4844015a35e0c5c33340079cca0374025807704ce01d400a8095232a173c00385cd17b615342e5824b12164ea42fd86130872095407e822b01be0324017848903562ffc5b3811d06aa083c72080830422097452e931d03ae0acc16c80451e5a3cfc7a88f270602103a16ccee5256236b2022c0c9008a096456090188567425c7a080451e09097604a8015000e184c21c80fd04ba41cc84a839f21a1097606482150b66386a10ad2b10e8d084604a8015000e184c21c80fd00b608541088fd8842b001c00a80fd0192012c03a809504aa46542e780770b9a2f6c5b3820f1216184c21c81d71b963e6491a8410842339746ea8f971da2097478d420f9d220f5a0d5c4a3094e3a44827402f896622846524007802a025430984392752095407e804b0456037402d847908be11ac1ff83cb289a3994125854d12162ee42fd8267085a2b040df802f2a6a2224003402f9f2a396c6e98ecf04ba3c62003c40b2a6a16cc6d5802f211a3d5c77d89b7000d04761a188d72b3d025604a81ab023a12bc00a94170096037406f8cb50c9e083c10a8ab28357012c03b80dd01be04740da807516ce005499b834311ae47ea08ec04b01ba007c00a80fd012a11ac1eb83ff00ee01d432a864f16d2416c528813b11ce0ebc107933708e62d9c15784590bbe016c73283730d862f6c108811d0a221f1c3e4879f0ff206ac9c595b5146a0be49c18753146506ae98e81ab18e23e8a08ec04b266e025432c801501fa11ac1eb83ff00ee01d432a864f16d2416c52884ad11ce083c1b984590d862f6c59a8c490b6e0a0c041813b075e11cc5b382af0bbe08ac02d811d263a06ac08a82b325ce057a08ec453023a4e0c3d782b924a61dd43a942b984ea2ada08ec111023a525c15c90931eba001c78042b98b66226a108c01500964cdc04a847300ea01dc2358b6707fe03f41eb84590d862f6c1a1831d166a020c1078439264203243898dcb119e57bc9d981971e1e3c742b988f4812b005404a8cb507fe5134108801501fa52dc025807701ba037c0da92dd1d16102c2e78443172e16cc85a4215879626a40bf94328423025400a8cb5009603f410883ff289a092c8044211812a012c99b824104ae005465a80fd07fe5134a5b8909198609d40f692e30fcd0256025801501fa037406f805b019210e4306860510ea085424487b50c5e186404182d9012a0f1452888e70276054454383ab0322092c732965f0ad212841e5847f0212199c62782110572150c47a8dd30b66386215cc0c908220ae46eb4411800223d437a85470f4e104215ccddd1b5a36fc15c93d6842308442fbcdc91bee16cc6fc421180021bd43d5872f0f4e08447b4937f1f25084610890771c5e3cda108c5b31dce3ce41088fee8757012c99b80150c0a0d0c3ed824b23550b66025801501fa01dc82784a708be0f5a10ac04b00ea037406f821511aa0b6404b88b485b3012c46a8a5100ea01dc06e80df2a220b6447382470e4234ca123c311043e091a16cc3c50096235403a80df11690856302860d00964cdc00a807500ee037406f821506220524318965f235618641a188d703125a0c52881012a2215a48c842158096092c0259337002a037406f91ab0c8a0d0a00ac04b00ee0b6430592510c06182436b833d01ba037c1a088a900ea092c7328eb70d3e1aa406385b7002a14bc10a83ab07ae3a445b4864f2012330c6138820842b180c30580ff16d608548f643ab81ba037c454804b00ea0ffc4688562802b0b64732804b0496031c2db8609066e1aa41a080770c1649443018eb70d3e1b5c19e807511be005456f966911462374a4480dd01be22a4025807500ee016c528880d02762f6c2b185f70756474a2fbc50305c6330c27583cd108220e40b789de8ac71c4c195d3cb23a50b6668780df01ba012c2b1860f171a0cf473285f7235e0cac2fd82d9078a18622fbc3ff009601d42b184fb0c0e183c06e88bb01be1a9434f88d108720d0445480350a0617dc0ac8adf06b640222fbcdc71f0a065c1fd4563867a12d40259297040a4c1412582051cca1c6c333420f87fe012c03a80dd01be0e642b1899681fb152c3f1804b00ee4a6c01a854b21fe037407e92b7003e32748d740fd8a96012c03b8075079e037c94d8ce727f60f248ae803507fe4ddc2ef80fd0c222d8436e832f00b6) (ReplayFast.packedGroup 6 0x141e4809f031631a48cb834d253608dc231820f28da59441e7831107fe0324015821321d600641cb95b32b1e27342d982112139084e00283c9013e062c6349197069a4a6c11b802b08c6083ca36944f0abe358c1bf8107117a0324905831d2d0626dc61193b300421bd47a68f25007a1b32108c58307ee4fc2107c18b00160c6c002818b041e000c2ef929b0abe00140c5800b079e513c0ef821322560b8412d82110429096ea3789e723ea27aa123d46f138508de75485b31cb5084610881150d2a03b210ad46f0d2a2932109c00b062d083e005800508c627520c5c18b0ccd06ae2d19244831706ac0c583cf07fe001412688f1271e157c107961d0cc60b8c94d8c750425083e0c591af035600141ff824d11e2062c107944f013e0f3c06481f90db21b2c12a85810e62563c66495b30a8a1a4401285b325063d5a107c0052296062c8d780b90cc6007c9c741ab8316251407341a190a226e44da418b831618c41ff8f31127259f48cb9047048e198c94d965f2c3a0f249c7803b1a66239c507834283170ffc79883cf079200140c581f918ae1b64a27946d01c21ae435b80b5016e0b6c26c9409271e00ec4858adb06dd062e87b83ff12723cc404f83cf079200140c5944f049a087c10b938f0a9e21142af95b3196206942d985af04ea138c846820f16960e145ab418b87fe24e4002958e813f0ffc002809f05c2062c0d081ab235e24e440b4213849a23c4ac741ab8342062c04f82e107fe00140fc8c57229651b407086b9016e06ac254893905c20b5c126816883570014a27946d03f206845c78816834306840c58bc7013e0b841ff8005096612d422b8c6528da46bc62b914b0d724b7c478824d14d2022417281e70b6906869c780050abd062e002818b013e0b84331929b183246ac1e783c9289e136487c90c7263a358c9c7418b8342153c0c541a1813e0b841e78b73159d062e04f82e1079e0f241ff8005289e51b40c586bb0d8623e426c877f08de003c009966116e9062e6ca809f05c20f3c1e483ff000a58740d083cf000a513c87c8bc7013e0b841ff921f031624e407341a19b2a0b84b0e824d11e22dcc60782e1049a513c87c83432b3e49142c6818b05c6087429b8eb8831753241589457032e068204fd197013e02442fa409f879e0f2400280c9000635148128def004a199c71c8087207a140c60a8197013e1bd43c787a721c61bc4818418783ea511c0e681ae830b15e42be808882a7353c8d586ce829700640a584a482a301b43b5414981e60f7209dc0dd1c72305a08ec07913fd03fe5e380dc81fb198c22d88f921b62e2a06fc085255650ba06ed4950061028e630893280f3153c3f18c171cca028c01d8bd31196012c03c88f9176210146ca80dd0676084c19a8d0b151e0a6c73380de81bb153c60b803b1b2a101405180790fc623e47328bd31196012c5678c39176203f47439337065e0ef41e08d0b05362a0c06f80dd1cce14b45e58277157503f660b854f1b2a101405187e31cca00ec5e988cb006252a4171949301ba065c55f40a38a9e305c0518e650fc612cca6691af01bf153c3f18b3e8147305c732854f1b2a12343f1803b0146556ca1d935121fa12cc083832f299a47f2051c54f182e00ec0518c3881bb42b42d990aa8147305c899803b0a9e1f8c73287c1091a12cc93894cd1c820ef454192db295102567ef82ab1cbd01e69bb8c16808b16cc018402f815e09dc5f5400789ee0aac1538e4c800b012c0038bbf000e001433180dd01be00bc0e89425284e012c03b81b5095a01d445588a92612312415b817f2a22020c2368191027610e408493370c7e08ac02d80c9066a39942db8a5f0b7a0ffc0228079012a23d4a5f80a317361a443fb87e1279e16cc6df40a39c060e7c71140958bee000437a86f90e5e1fa404a8b9b27ed0256773825b209901e603c821511ea41ca03cce1b0b6652fa022d3cb1b96313c47a89e313ce0e147c6402f800a001c025807500ee037c01783cf19ce2b3c1e48094805f012c03a8077005e34cc002802f0546001c33184ad181e012c99b80dd01be028c03c8619012a189c1e58485008a448a04ac0df01ba012c99b8007181e028c03c8095186e2ea40e58406805f00140038c0f0cc6012c99b807500ee037406f8cd10dae00bc07e85010796028c0c58079186d03f6257804b00ea01dc06e80df11aa20941e58096805f0014003866319a21b5c2578c0f00964cdc03a807701ba037c67380a301fa063c01740fd892e176c07f40a3823a012a017c04b00ee01d406f8ce7000a001c3318cd10dae4cdc06e88f904d6303c02d834311ae06140228a5102a604ec2b18cc3005d011602580df01ba052430c8007181e23e446b832d012a294414a82d1078a0544a8882051c210016003804b00ee037406f805b07fe01140d586d91676327419d832f0d72076c051800501da0acc49c80fd030e0f241e5842d09660814a31958b1d1641a411b828085670acc28180c90206477c573889f144e2bcc09e813f226a1f740898ba6856703b45608d3905ea522c2ce8ae706521f1c320935a800b028c0d580df008a0cbc19d86d901ba0acc5d4800505ce0c0451f8b2d168213b45c342b38146037406f804b035601dc022833b03b62cec35c86d907fe24e407e818707920f2c21684b3040a562c834830114ad)) (q (ReplayFast.packedGroup 6 0x18c005800315de0d0a009c005289e018c005809f0a5e14a429a801305c203845b486dd0cae196c43a8003229e08248bc800f21f2162c114814d841a3022070c09f07ad004e04f83d70a6a004c18e8685000a513cabc83351946018c0058b690dba16241d7853500c6027c1ff83c1029a054c63d91dd01c21fac58c81a19fb60aac72e4153a82e0f8c23f90a31e6250220a6c063013e00140a6941707c6271c851414d813e031c070c48703421212063c00b013e54fc0c7824104ea474c52383cd16a1004e29a8529002621d42978005289e51b4031800b068607d4a2381af0d7a10c42e392dd10460d32009c52922f214a4031800b000a061c10483430026003c29a85290a5e0014a27946d2af221d4960829e80c7018c07080c70cb2027c002814d1a9e054c214821482a7018c07080c70d3e22da0a6c0e10e66031e005806306360c5c07080c7000a0534a369564829b002c03180e1062e031c04f80050c7612cc6a783ff21f5018e1a081530016018c87b82950562084c27d814c852b084c0a9800b00c643dc1a08295056605361ad814c85670d040318153001643dc27d82948427054c005806321ee027c00295cb0426054c005806321ee0d0407088c50563002c0408be90262140c13d811e842703841098ade852b002cafb8be88427018c0a9834101c2084c14a800b21ee01f428184730ccd0a5607080630426027c0028b6d0852346a109c3ff2b91018e0a9800b06820384304860b0c06020410986c911660a54281807d00c50a5607086030c12084c45981530016031c07386c92ac215842174063abee018a109c0e102a6002c10986310c9e18d2109cadf01c1054e00280e104261ccc0a9809f07fe2b7cac89163042b1aa41eb421382a60014070809f049a15340ef821329d623c41f6922b02ca1a8c1eb4213842608447b384aa84270014a364211800a51b425441df8966223a0a9c6b901c2027c00283ff03be193c317815283bf0ffc00280e10b96027c12688f10a9a185427d835b1a9d038600281df0016038487b82e1042a51b41088341013e13ec1098ef7090a0cdcabe40e184220d0407042158422077c1a0800b01c246ba108c1df06820204170800b013e001419b8211235e15dca3682151dee55f40c7421583be002c10891af05c243dc95b8cb1000a51b42bb83370682020404f82150c7612c4ad48c4d04ea16cc8e98ea8842b264c16d815912fd084610881df05c223e44c993ef0cc508460ef82e1159d077e1ff868b0016027c00280c9042a0d040ef80e113aa0844a37931883bf0d0410a800b010251bc8e982951526077c4f2429580160d04002825b13aa1b5c6ae946f22aa474c0d1863101020cdc10a809f052a264c1ba8c5f11e235ec1b88a8b14ea28245c389a0852b1b5c8b983d72c36063c2c58b69099d085610a800500060d04005809f16da0f5c5f4828189ba51a210ac3cb066e00140018acf0682002c216893523fa085412dd46f17d108560028003159e10b41a0868b013e0324109847d0a065a442498c671876351c80a922d0a8a4a0c40882a91e45084e002946d09f63bdc04f8b6d01c200dc09784bd184a53ac1264211a84e350c6f6903f004a4a0c79641df9cc60014345809f019201c46608cf319c600b42a2928319b9038641586d7013e0ffc27d8b7922e600745e08b7c80c750d4305834117d1002e005832f0422018ca3386b903f20014070946d062a027c0bc8d4f096630942a988bd04062512031c33b0db207e4002946d289e20bc07081df062a0d54064838311e224e4acb824d128a15440448c5903da5a040c280631e5a146476e4211801607e4002946d289e20bc04f821111e224e412689452b950846002809f1a35077e106822b03f200140058b3b0d7251b4a27914b0e720b6c5ce85270a620cbc4bd8208834312b4a04418b8b3630a204bc5c5012d027e0c5809f00721304002946d03160f2404f86e3095e4fbc6ca852707fe5af43bb8399288e442204fc18b07fe00145b98213013e315cb0e946d0d724b7c478834d232d027e109818b16e6438c04f83cf079203240d0850318c608442a2825b17861a2c10a41a183be0f3c002944f0316438c1e484d5271e157c1098b73013e0a048d7863f03420ac414a41a183be46bc0c595c10f9a1fb43e587910502084c5b9938f013e0ffc1bb84ad11f20acc92285b303420e9a159c18b16e6084c47c828103be491417682f909cd0a060ef818b21c60f3c1e48005289e13549c7855f042610e45b980c905021dc49e582b19f462b3c7fd42819baa34947d88e5d1fb63f1c0ad82ab01e21c2a0efc18b21c60f3c1e48005289e13549c7855f28da084c5b9809f07fe24e48c6863f1a9a096c0ef8ab927963e8c6928e5d14f63f6a0efc213000a0ffc49c818b28da46345b98d4d04b60f3ca2781df0a221f2c3c8863f21c60f2426a938f0abe027c14a82811f450a562d990d31b0a3abca1f90ba8503062c87183cf07920014a2784d5271e157c21c8b73013e0ddc98e85b305f20eb40ad8e6309ae3a4a12dc18b21c60f3c1e48005289e13549c7855f0426027c0648211178608dea378fa28423140c7c08dc71efa3e140158210842b573c2c987e50df6206c6da8de70aaa378a109d197031600146d08002841f12dc50684e31421062e9c7809f03161fec2d98dd28317) (q (ReplayFast.packedGroup 6 0x10cc14990471d7102e618e809f000a095c12889030689023e17080630a02272c58882b924764ed458f84ad0355019e0058041055e004426e806709e2143c3e49167011e28aca408b08811f002c157801109ba018c28787c922ce010403384f1011e2d7ca408a4e811f00440098041013e002c03384f1055e137428787c70f7610e406480b902a6292c20184550cda13142618d991d5639fc04792b082a7002c157801109ba143c3e3879f0026010404f83ff000a51b405c8a4502a628640adc90318bd054e4618b292afe292205cc0110026010404f80b900160abc26e850f0f92459c03384f107fe0014a3c88012abe2ccc170811e80cf002c157801109ba018c28787c922ce1f1c3cf8083008202e41ff815303c609045238b4911b623645aa8b291082059c5788831071205b403389a51711054e00880130106010405c800b055e1374031850f0f8e1e7c3e587b30a020d0c0c6840307fe11442ef8153161a2c0c33a815b099a4914759945316fe23e20adc00b013e001400188f9248a2ac4594838318bd054e00582af00c6143c3e587b30e2a2954adb8a4f02c6018c005809f000a169c2288a9b166e177c001811f9272317a05cc00b055e137403189c313da262c28783cd06861f2c4f487b309e22bfc4f2840309dd0106041800b013e001402080b900fa240c6a740c79412045453a40b98172047c00580c7013e001463382af0022137428787c70f921e7c3dd87f9029a054c4c5800b10aa018c4f6885309ba0ffc27889e313d249f4594866d25ea4d3c1d983b107120e1c879941c82a7002c157801109ba018c28787c70f76031c020800528da0ffc2788153022a19c458184031186129c583415380160abc00884dd0a1e1f1c3cf8a4511862ca452483830421053655889b3022a286208fc04107fe027c0028d4f11e209341708281002102e60638041000a51b405c82051176555c06080e1813e353a063c04101060044002944f00c6002c04f850123a60ffc13d8275169e090405c811f040a22ec298885909b60f846a7404181060044002944f00c6002c02084af0a02474c13d8275169e090405c811f040a22ec29884268083031c0208439029a240c070414d8016004421c83ff08d6031c0208083000a01f407088f10699038604f8005019230bc4db92b0818f020c1ff8011029a11ac002800b01c201f404f80c706990386002809f01c10536005809f000a474c1ff8275169e0386a2980c791e23332020c09f0bee020c020809f1996414a020c0110016027c00280c7008241ec8c7846b13ee0ffc617900f127223c411d80e68083031c002809f1aaa020c00582af002213740318041201e056c11c82ab1336270c4e78203040a226413a8e4b138226b44e58eb3017a2bfa063c0830b66027c0028c670192160c031800b06860c745f88f368107004c031800b013e032499080831f1e37247cd858306860c745f88f0e8107004c06380e1013e0014064814d010610e422184af218a34820a6c01109ba004c04f9321000a03241d28fb318663f740c5962081c3027c0028126818f004c04f93210022137400280c91f5e374c7e98f951a4658841d2818a8107331c694923f1a39004e0088081006e04bc8ed8f3d131a001404f83ff0995004604f83d700260014a27946d00c6002c00881f5288e1ff45f181af0d7a02d421883c7006e2ff40108ccf0cfe4b74166808313aa12d456d83268107018c96e800b000a4d5460784af0346000c8bb401180260014a27946d00c6002c00885270a56020c102834301c2053447c8c0f248a0cb4a0781530d8e2e4c06382dc82a7005c96087da829b001400980110a4e020c10280e10016018c1a1820703460ffc0a680170732054c1648225223e06220a9cbc10e4e054a0a6c00b000a068c03183430a4e513ca36809f078e3acc435940f020a2e8401095bd072a124cae286e50b1604c2070c0050016275404f90f700c60d0c29383a929a20ffc31283c7002e0e640bc40c7a93a054a041c54d0023031c298800528da018c00588750686004434393491d662e4c65183ff01c2020c0a6893902a7002c04f800518be01f468d414d8412003c6518013000a018c005809f13aa053445795cd14ee01f462f414d820a4f84170914f0b160532070c3ff018e14c4005806306860044759934917260014a36809f0c2e184422c86e508960c44948408380064a42008c0c700261b1c0088209010600140018bc1003a002c03183430a6251b404f83ff01c2054c2428437095a124c36e823d1bea06868d7817882a7007421a84af096a319460787da81c30014001800b013e11f42c586630aee096a041c0130d8e00441048bc1003a020c005806306860c74063853110ea027c00280c90c2e184421c80e108b210dc10894eb049a0b84ae28c1f02a62784958946082a7001404f8c1f00c6002c0648c6701421bf43c68237218e1fbc9d98f3481c310e4005806306860014a36809f08fe5a4c32c80e11bea35d2070c00b00c60d0c18e809f000a0324070824d2732317c9d78aa481c3002c0318343063a027c073850300fa4772063c013000a513c031800b0a7634fc0098005289e018c005809f018e0d0c340952723ed031e00980810a760ebc002944f00c6002c04f80e106861a04a93818d031e1fac58c80c703423e12070c005289e) (ReplayFast.packedGroup 6 0x3a1c2b484b3096a107429d413d800a4e6c019807b0092399409e94cd119612ca09ec005277e016c3968103127d04ceaea82651b962f441cf8ec71ca63eac1ab8f6a82633f440eb8fce823f0014938411d809a001497840fd8c861a442fc40e787423fb47f483a31a59039640c850e81c73f747ef86911fad038632389e5165e0b9c58240dd83fa0c8a064c43f0a7902ee0028400810f021c07892a718f102e61b7938e816b03b41778ae680f3069c1eb4035806a01e2050c54b1719027e12285b0808b38240228e0a811f13e4050930f013e0f0c05a940b0d6e1b040478e3f07b20df41bf8e410966538c23780b78a76465c2b48245184102d60c184f9013e0f0c05a81f501c605f443640b589f20cec6558183014204cc04f83c3011e23c471f83af07b211bc23892711c8e09b408e82e115064efc7ad946f0cca144403687c712da49244a140a189f2115c1ec409f89f23b0422b83d0811f13e41dd8ec108360f442328e468117060c37292cf038645fa041c66f0eb901f62cc90d680ef4b54541407590ae566c1d2904a80cf356409d8a8919d1018e89992d6803300643da839a8017143c3e491670f961c5403681570016057c066933a80a73994380404180f20a1a009cbcf0859004609e813f0dd5002e41f81b9176d000e00191748013264c0d38500800b000c0728003000a01e406e4005800a0ddc001804b00ee2f4ca1d8009197232f40fc8b3b062a0cf49a880b50d72002cacb873b0a5e18ac9468b528017309460b400980060ddc14380050096092c001803100ee2f4c73280111196002c009837707a656945d88cc30daa022c0018031157e00b41a1831d0082150c2d9837b255e0022020c00301923d249d990ae8027000ca5440118006002c0258e65049601dc5e9837701920044b4391af1bca40a4016854306f61e3437e93a11e55004600182868017012c001807717a60ddc0059639050e3994025824b2d0e0c9a005c00306ee0a1c00183770016240c21483d28017000c025807700ea2f4ca1d824b040a10e40058377002212bc249837700063fe401885b30006218c25c4011800619541f186d3291a4b72005d6790cc6175cb2f949f289a4e5c74a91d10b9e18ca004c0030192382c9d08f4a800b0394001c00b000a002400180110d82018c5f040038006002436486b900c6004c4c7854d0c623002009c011281e000c00486c90016027c00280130c62068c0738503248a01f4ae540138022000c00486c900160c6c87b8503248a01f45a140118006002436486c10d72002c00281f50ffa004c008833500822fb2008c0030012002c00280110b3e2752009c005288e02dc05a944f03ea002403185cb116a4b72008c1f5000600143fe80090d721b04a27899d001610bca2380bb016e02d4a3681910022027c0098037191e0fec45a8130802708244728529035a502c981400380121b0435c809f000a004c001834d047a014c0fa94470ffa513c05b86cb1e5e019a029c053000a002436086b90026000c11e834d040a1754169892510ea4e8a029c0090d82018c005800517c1004e10280090d921b0435c8063013e00142e5898f002621d431883e311060932020c5ab0c6218ec1d4401180121b249228009013e0014008849f092a353a008c04100a6002c008800513aa0ea2029c011000a002c02089d50012027c126805300cf18ec0ef40538016027c002863d034101060088005289e51b400486c10d72018c005863103464534020824d1e5e1af4acf40418022002c00280090c62068c33186b901fa453431780e70082115425740418a06002c04f8005030e01f43e840138ca24652008c00500c600242e992dd08b21b0435c809f1a9e0ffc24f86ce80130014a27946d00261af45f187fd03ea0044031800b013e13f427c80090d761b0cab395a3275a185c020800300a6068c4ea82df0cba54fcb5e404199a2353a004c013002213e427e80630016010403386dd010654fc009801103ea001427e944f28da1af45f180630016023c4788009267e32d40d185d6811f0014070408380260014a27946d0d7a511c04f8ab51a9d019e020801302ca0cd40098011000a13e4a27946d0d7a2f8c031809f230e27ea020c0130022001427c84fd289e51b435e8be30ffa018c00584b5095e01040b28335230a461c20f83990cbe068c67a822905bd01060098011035a0044009800509fa12d432d86550016027c0208d1b024e39bcae58f4305564f2c58240418026004400284fd095e513ca368be3096a196c19a893523fa19543fe806300160104478820d047613349c2813118a21d02020c09f284e00441e5801309fa0014a27946d0d7a1ff40c880630016032477581790d06317c6668c2f0556039c661844d00024e0c12685b31fda1bd42c785e510460804a16401380220f2c00980410016004426e808300ce023c05082af0a1e1f4c3c0809f07fe0014a3489a705c20be413a811f135d028604f800502b5023e00582af0022137428787d30f02019c041800528da51a404782e10016261c171920f04ea0b7490f82171425023e033801109ba018ca3482e10026010400582af0a1e1f248b387c70f3e1f2c3d9834301060ffc06483cd1082059c0dc816d011e13c457f81e30806114422785df06f2028437a87ab017213349c1867511f2283c7598205229a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac3b785b30ef1094e129850284230d2c057872882fb05f43e9948b035507862cb914282fb05b43c0817d00fe0c1c0d5417d835605b438c876902fa0504a728211010e078412d42118662096c1428210866721dc13240c385660a841ad82d306660ac2019d2b30176030a002c005006501de002807681470014051426f800a09ba09ac00502690f0600288128767001421d43b1800a1f120ccc0050331032e00280ca8613001418443ab800a2a0a1d4c00521cd0e9e002870e838f00140e343a1800a53ea1cfc00519b50e660028c94872b00146164391800a32ba1c6c005180501ce0028072854300141504389800a32a21c3c0050e590e16002936087030014655437f800a4d9a1bec00525890de600292da86e700146224371800a342a1b4c005251d0d6e0028f5a86af00148e24351800a20721a6c00523810cb6002912c83ab00140ea4329800a38a2175c00505d50c9e002939e86470014999431f800a342218ac00517f10bb600289f885cb0014b0442df800a599216ec0052cd9089e002822685b7001449f42d9800a571a16bc00527610b4e00294c2859b0014ac642b9800a251a159c005277d0ac600290d8853f001441a4295800a20ca0fdc00503f50a4e00289408503001441e427b800a20ea13ac00512a90996002895084b700144ae4251800a254a125c005129d09060028956847b0014480423b800a24da11cc005125508de002892c846300144974229800a244a112c005126508560028968842700144b24211800a25aa107c0051261081e002890483f300144a441f5800a24520f1c0051279077e002894c83bb00144a141af800a25b20d5c0051221069e002896e834700144bc41a1800a23fa0c6c0051295062e0028916831300144874187800a24ea0bec00512c505b6002898082cf00144af4165800a24720b1c0051235056e00288fa827f001448c413d800a249a099c005120d04c6002897081fb00144ba4087800a24a203fc00512ed01ee002895880c70014486404d800a25ca024c5c120921b9a023d36f0dee4e82020c20f141a2aa201ec2e104fa09fc5049229006a29342bc93390f864ca43e586230f22201451c835126b2262c522806d23960a5c66283ac806b0c4451c92a9131500cea37891c8027011c002939b00264a6c01a93fb16e601041e483cf271e00f42a68063006601ec0268d0b2266399454181c7174a1aec361965f11a6134c8d786071f9e46ec0eb4047802615340208063000a4e6c019807b009a012468591331cca52dc0238459150601fc259813d0c0a0dccb1a81dc80ff008c1de9428808f0014031803300f60134a5b80492d7a00140098d0b0b9e5984009854d0082018c00280331506234c1dd81dc807b004c2a6804100c60014019807b009a012401e94b7008e1004235815313de5af2023c00500c600cc685801300f6013401e94b7277a3f5c7cc8dcb1fba397c91a84490f7e3c7201ec033000a01ec02680631f4e0da47328ed303fa4e6c7c38013008200f41e783c925364fec1c08fdd1fae3ecc72f8fc90056160c0434013808e00cc002807b009a018c0098fa71cca3b4c2ae8fdf026200f454184b3096a0f6c244838d0dc21e1407e8f99226201fc72f846d1fad03f6023813100820014019807b009a342c2a78133038d01fe4268dd6808f00cc002807b009a018c0098fdf00824e6c685863f11f2056c0a995ef1f3215242238dcb1fba51143c487870fd21f842908b9a802701040318005273600cc03d804d1a16004c7d5804711f2056c0a995ef000a018c019807b009a3e346e58fa919263c42023c0630066001403d804d00263eac9cd8f7b02620104024807f1a16011c0a98fa51506071c0ee8f8d077a3ea407e8713214208146f940478066001403d804d2736018c0098f7b1f5604c40248e650d920b7402391ae8267018c002803300f601340248a83264e12ca023c6bb0d9200cc002807b009a4e6c0318f7b0082012462b90a118a6394a009c1310082018c002803300f601340248013150604cc02386c907d24b7ca7e4047802604cc002939b073e0104031803300f6011c02680491a16071c09f4133800a4e6c0318a8302620104019807b009a01fc68594e702b61b6cb5b815303ba33448d683bb16f9004e0208063000a4e6c019807b009a342c8998e65002610f447c81530266056e47c81c682670e7c023804d00923de424e81332baa453424280e082a70104002803300f6011c02682310801004e1cf8063000a4e6c019807b008e01340248013027f3de47ce8c53093a1c4a098c04100c600149cd803300f6013468594b70cc6153c9c7813100270104002939b00fe153c031803300f601340248d0b22662a0c0e386c9264e004a098c3cf0cc62a0c0e386bb11a645cc8dd8421026104f62d085a522150106002803300f6013402040638066001403d804d008200147328525000a4e6c019807f2266399409e820500c610f4b2f813f07ea10041de81dc827f1cb43334063800a01fc0ac8e65006601ec685939b027a08140268401038e077480483bd00c64b6a09ec00500fe08140028401006601ec026804900fe399409e813f03ba0ef46f985690a7617342e783e32bcd04fe46981590b9e1814b5e413d827a001403f813f29ce056209fc005080200cc03d804d00fe39940ee83bd1be6) (ReplayFast.packedGroup 6 0x33458141038af2040c3f9880b2661040e38387190ee606f497e40cd81da15e412889c311ee21cc0368ab115d24d6416e8c42814b094403680a4818f094464382d3018e029612883db0176029414b83af07a60ddc09d804304e5029612883db01760a5c1d783d5014a0f4a021ca2b055e010c0dc811f0205010e1288043161a0334276802f0299010e4e182af066e2bd4021948a819b270c8e982af161a13b42878043019a2bd208fc2510162031e9598b0280871f3438287c70f3e1f4c1a3816f0206095c12889c323a610e438f89dd17be2c1c57480c72a5e085c07693e325aa010c1418b032ae24b0c921410384a2270c0a682d3015e470c0aa851104221f4a066c251161a13b490987c922ce1f1c3cf80cd17ea040c58440cd84a22c3427692130f8e1e7c066810384a213c4926924b0ec62c0a066cb0d04a2064c27692130f8e1eec3e982af1612494c1d7810305ba03344ee820504060a6457482f3140e517a081c25124261f3438287c70f3e4acc581915301a334ec8bd40b789da484c3e487f922ce1f1c3b687d3068e1a649a1816f033e19bc89a80990d2e1704416821101a21bba01ec00f0dae5282002c3410206020405b803d05c2001400786d71aba047c00786d722760ee41ba8ef7060a13740bd89e51212203a08fd38f020702dc6b140d1815a037a05bc005016e00f4170946e807b0a8c01e800f064d00f60078662806b1d6404e4005806a207c0024035806a05c49e580d100da275c9e580d100da040c0078152806b4f2c1a08a2b2796034403689d7279603441a0800f0dae4ce41b18035102a0b8a002c34105b2003c36b811f1456001401e92a90cc218c451c411f813a01b4007811f0076040c0a9c2e10cc5040e333831102062ba208fc06d06820b6408a9347001e0b8456784dd0a161f2c3e4871522ce055c0af40d1816e00140b8803a816f00141a082af007602dc0a9811f066e003c02589a113ca276c037882b02de27a4271850b0f8e1f243b6916722a2067427d82a91b1102de002803b01a202dc4f440d1a6721f1c3b68337001e0f3499289db01a24544154837d002616cc6c64153800a0d04157803b09d6142c3e491672306054a0b8c11502a1047e01d800f0dae4ce43e3876d023e1aac567867d0cf60c444f489d125d6276a08fc11f02a70cdc4ed411f89ba4ce43e49167000a0d04157816f02a502de0078c8c800b0d04157803b001e1a2c19b800502ca290405b93390f9a1c1408f8a09006a2b3c26e817100da262a0b8c165055e00bc8a98a192566291208fc7cd0fda1c143e5879100de15f4af680d5075a1d342a3802d1836310205bc341000a0594157803b054200f404e816513164aa495b8a38800b00ec40f834102b60be4002403b80760cf41a082af066e0274007868b023e02dcb0d84dd23e22bd4285816f0f92459c0a9c19d09f60caa05bc2af0cd219ec05b84e302e251ac8f888a704a2229457a806f0a162c6c62087c70f921f3404c809b0eda1eec8b38705180a131c0ce80d922a603bc2c383b7015a4a9a08fcdff06ca062a05bc07b06ca2c2201dc00f02a62b3c18886d70d5619ec77b803b067a0d0405b82050916047c268821b04920b4c68d411f85c2091c157811f095a0304288946f05a60d8c128411f865a02045c0818e816f003c0a98acf067a0b8412383410dae380405b811f03a6030424982092c464452104cbfb00da51bc12841d385c2091c16981d2816f003c0a986d70d5619e433b8ef70076081405b415380760cf436b86a1132622bc317832302a64ad41ca89f5050d054e45783230d8a0b4c202815308b900ee0079173067a0d0427d94cb007602ec1e785a907da0b4c138871281c3045c8fc403b810200c41cc8272801f182c9c7860b06820204304800f0d3e082419e80130d520384301803b15be098c45983b30cb2564456e403b8d9218bc32788df0ca2163412683d9170a353a007c013001e00ec1f1862d0c5e193c6cb43e384c600ec35483e181760f621d9cc0d06630b4c1d982b281c31a7c36b83e10c16032c36280e10d3e0f8445b833087c31824301860b019622cc16b93cb0c16180c30480cb11660b5c1a081a723a605444f24005868200121d3c38301820b6c1e082b90f7222e20e9c2e12796123c128404985520122045c4ad0115073621c8674801b0734006405183a60142172c09d05c90df625c8d8e82b305640d041fd86fa0e9a07dc1fd01f507a60f4870280a3014455a42d583a60b521eec27d1db50f4605d83c91c8e0ff21e1c2d306b617bc158438d855639ea196c32d071904860fd812086ff004c6a7434d89fa1202193cc8309690c7e2d49592803b005c00e8eb884df0c7c13782f905ce059a191c013049909cea49803084e30c548e98b4f04e64f2a0eccf0d03b108c601981a0845f15ec491822f0ecd089e19d8a0483430c9c118822706760cf41a6827d034209c40fa41a1813a0c8c13882bd034108c611883c3044d08c61bf8226813b08c4113809d064e0f441bfc33d069a0cbc38e837e87a308c4113809d07870cec501827704510cc61f18666860f0cd4504423b8792443c05d4231a32e00ca0f5ca7314fe1f7450240a385be0b741138089063643dc051827f03d60e241a08229022a54e425d8503028208eca0793e30461028e87b831b00964c640518d4283d7)) (q (ReplayFast.packedGroup 6 0xcb2156c33d02d1066e942819a82d3079c275850b0fa61e041ac8042814f079c275850b0f9620140c8832b02d215e405382e1066105a619581e709d6142c3e58805032210e431182b70c7e02040b483190c96140c2bd82ac866318fc21c833d241a0cb630981cd139d0cae0f384eb0a161f4c3c08c9100850c9e0078d5c860b2dec4e742f3848a4b52171c16f0e2109c61a0825a839b10e4040863f039a0c54a89868b28a25864138827d0d3909c621c80810c7e073427481d5062a544c8f58ca10c462d3c09c827085b3012c0398d2a852f270408b8a2884e3409c4df426386620b5a0e8c0370b5203140e888c084c3167413b84ed283109561bc833f05ce385451f424fab3e2e441a1421b85624adc8d741fd86f2199a0e4c337065e0f0a0dac25706f106a674d90a5215e35bc300902a8347096c25f8b14832b0c4c12640dd9a3200c476283cb01ba3e3a097c3bb017504b69ac83aa81f7082c19140f1998e101471c8c6916e634941288cdf1a56038e0cb812281b72dcc04a40b3880a2dcc049c0e30165005e53a877d1409003600b8d0f001a3914040847b1a9d005e00b921101b600dc0068e45251202044c6812f08f203d4078809304aa0c4c0fd88ab072e0fbc1ec40f1aaae598c8ca4093801a020401b898d025e03d400b8e45003248148ca4017802e024c23c847b01e1024e006898d001e036c722824f072d005e040800d801a0ce407d92110a9a00340968a5b08ce11e423d8e45032a195c328860506222da429d801726120e4c1f04017802e024c283838f07c1065623c847b068246549d494e324321c9c19d84290dba263a07dc00d1a1e11ec7228d4e81e3485c19c400d83520d0430980f10ca2195c65a8e45006e343c96e80fb036a1b4c006958e81f700dc06d8a3c81e30d0430986511c8a0424170809d006e5adc9be8a3d035a03ec0784135826a0aca07dc2e101f6466ca3784e913d903ee1708e8d233651bc2748b5a81e304244848e8d10ca068a064c091019237546e680f116e6376c5cf87a90f2e0ed41ed83aa81e3374c064c195004e024407880c901f62dcc0e440fb832e3edc2a2869118363c4a078c19501e20db40488fb11f9e2dcc7ed85bf1fae025407d8c691da107260648fae832b004c6928cc701923472091c013206e02cc2a080911836341c71b8123006206547ea4123804a02440918f1b1da24a0c9e785590fbe35f40e490e307bd048e0128197183600c478c83c91e26438c0648f168167024455c8dd71a4e00940598e5f02463f5c0cb8c1b1e39048e1e78fbe8167153c6ca8fd0812b00c404a801301222ae49c7843904c202cc71c84570246376c6638dd10c02364a091c0131c720f3c0fe83c9012206543218122832b38e410d8e62824740dc34881231caa39642c185bf18f2443487441238d220aac0ca8517024634820fecfdb1a4a39743008fc68167198ca0880131ba63f549c78091079e09247e78bab08ca07f40598e5b0682065c4ca4261879e4e3c7c286671c720f2422b85031b8e3df40648f8084a334ac3488d24812b3e1c7e8938f01222ae40098d271fbe11c423484571cbe02547eb8fc9004e06543fd42499f9e1a447e285bf087200c41e482491f5e43a42c1851484931514333938f1f9e3f141e48c69087216fc7d78bad1d9d091e8cb809e845b2f048d681fb078e0fac0e8412787ce02ea088c3ed0175027e1048013024e4cbc15595cb0122509c9908c33048e027c1248d191e1e3e64762803f03fe08b437a87df18fa44041d583db0796024495081550222073a116c5590e5e07249f2822d1f250926619836722621e143c686fd0492349c7698f1d007e2fcc0888bb2849344c43c2836701220e948b68cf703fe32ec2c285590bcd091e1048127055240cc5638db8841308247318ddb1faa00c410dc3cf0792438c7ed8fb701923f32108c11504e508260098e6e83fb02cca0886631401076e0098cde83a70a8416b82b12a8a0b4a0dec1fb03b506761f583a083272aec13b825a812302440098d28812302440c98f9b1c723f4a0c9c3a51fb902467ee809100261d3a048c1931fba004c6948e6118d23b547e9803f004e438c7e5836d01e237640488ba71e3d064e7e980131f12064c8718b73069d064e009874f1fb9024628d8dd903260f247da83cf1fb2016c8cb824d01223f840ce87a7271e3f4c22b86e31f962e7c730419d804a1bd49c981971fa638e4730419380b61d3a0c7c25b031644d4132417ba07e0e8c80d4171844a01c4099416b815a03620afc9030341055e4e7825b00d629fa0aacf8f074a34720a9cc551215047e2b7861f28f5033610085c90e55031e6a28d170b66350a046c04b1a490176012805d2a0501962ce80af069607c428891c31502328459287c70fa6017403287492302156c2c28085002202340528d508023277437793e500221cda052c0af02de05ac130404393860294066811f0afa29d412889c300da001445280c7267205448af91c3091e1f2c0848043005602b405780ab05c21edc0c88ab102a62c1437981fd16ca13d458393f90c522ba410b88ca82a70944063806d238602ac056815122be00ac45288a7021f043ca81411f84a2270c0368005161a2294453811f0f261fb4063815122be470c2dd83ad008600b405680ab0b220644a81810f11e9047eb538250819b) (q (ReplayFast.packedGroup 6 0x26c077942f051a1d143a191930fd204942fe808381061d9a05ad2130f921fe48b387cb0eca1f1c0f88017016a035c07686db266a032c18981c5003e038430d865e81c30cbc0f892130f8e1f2c3b287c922ce1fe405a80d701da0cf419d801701960c4c99a81c50db6007c3c580e1058e08040898b2314622bec458828b021d044e90987cb0eca02d419781f10f8e1f248b387f901ae03b419e833b002e032c1899335038a1b6c00f878b01c2050416282c706921edc3148113146e002c0cc411381e6484c3e487f90f961e443e38017022628a434c935b00da313c2c885ad1b860eb2089c0f30b920db410081f1002e043c0a48757001605443d680910076105a087d2130f92459c0f880b7022647e2070d2130f921fe48b387cb0f6e07c44e089cf130e272434c819f0cde47e4314859101364a549a640d78c461d9c425833b0c7e0cbc8ad8257236601f419e8cbe80fb1db40cf866f26861a649ad91350bd61a5c2e0807c816b082c05a86db062631b205ac20b24261f1c12b801701da188c04192d5065e27044e2859b26b60cf44e740838c460d2490987c90ff21f2c40287650e2a1f1c17a94e52ce6545c32494dd0b8203bc2b88bd70e6a1fa43aa85ff05224dac34c405ba68647e4077819f005602da01dc58f0b22484c3e487f922ce1f1c3dd879f29022fd433692f524a600ac08580990d2e0d742df87f50f1e1e9c3ea86df27d610541c5917a802f016c01d8083008607cc28587d30f02035c00b81e3196207ba00bc017066a005c1a080d701da020c02180b50666096a05ac01701c20d0406b80ed00b6020c02181f30a161f4c3c0827f03de0bbc0968af310ee02d2070c0d70106010c02d82dd21ee203a06bc0830086016c06b809d23e1035e06b803b03c6016c041804328d2037e17092b704dd035e02d8083010b0c2c021401780b6020c02180170616062a041c05b002e0cec0c592130f9a1c140f8886910ce10e40408987010603b40428a05013a01cc025805f17be035447780ab206e043a042c33b002e00ec509832f1452020c076833d146e19bc4c3805b0316484c3e587b70e2a07c409c8313144e4b840a085df2c82111431484831461020e00b833b130e062c01d8a130362281409c8a2711260cf451b405b802e13a402d833d0105016e26f84e9002e010c02d818b146e28cc427867b007a069202dc0430682207c12d403b80b60cf402d803b09d2005c041c33b146d016e01d84e904ae005c02182d300b602bc0f9859d2b82470c64c8a81164a1f1c012853f0e92306c8c0405b84e2062a01dc257010600ec07685090f9a1fb476187c70e92005c19d818b140a09dc05382e1067a258451b403b802e00ec19d818a807716740f8921304ee00bc93687c700b61d242ad820b06760654502401789d600ec06f833d007613ac0c9802f002e079c285859d0f9a1fb413b85b9074a05a407684eb005e079c28587cd0e0a035c04d87ed25f21f1c3a491810b0a02140ff926d04ee16743e587b30322038408b8c5904ee482c053419382d213ac0f3850b0f92459c0c88439039905a6275803b065e037a070c4eb1082113c1b680a481bf095c041c04305a647c201dc1e709d6142c3e987810076020c3c18042810700ec00b80ed03ce13ac28587cd0e0a1f1c3b6833d065e020c1878313013a024406f81172971037e0f389cf138208f44258849137e266c0b7934124d21f7402f828b0136037a041c1910872005c076808301020cbc19e86db0076079c275850b0f921fe48b391610a06071414b80e10cde1a5c2ef88f904d5020e19e8082807705a401d804303ce13ac28587d30f020c2c02182e104de09e495b82dc80770b8401d81e709d6142c3e49167032210e419780e103260736132831523f1038658080e1139d064e0c98139065e079c275850b0f8e1db49599515137e27044e2834902de19bc9a0859b0575064e170832f0076064c0e68a7e8327005c076809d2566064a0e6c1e709d6142c3e49167032231641718a72832713ac11f89c502d701ac553403b802e03b436b803b001e0c9c69e833d03ce13ac28587c70f76010c185833700f609048f7826482d3079c275850b0fa61e04041833d00860b4c98340839576079c275850b03c610e43e4916724d6020c021405f80be05aa041c191065e2d3c8fc8aae802f079c275850b0fa61e040c98017260e010a00bc0830326005c0b482e10c7e079c275850b0f8e1d240c88439067a078430980a7039a2aea053c59d005e4a942ad4083802e029c0f384eb0a161f243fc824b00860cf4041424b814e005c0c9812d103e092a0c9c1690c7e06440c982cd03c318fc21c833d0c26073412d4193802e029c31f81e709d6142c3e487f9032210e413f8043067a184c04181cd0325020e09c832f15e6020c57340178c7e079c275850b0f921fe40c8801705ba0cf4197839f04fa29fc0418a72802f05a431f8017046e233411e401789d6066c00b81e10ae217c4b0c419b8ad61664a0f401783ce13ac285816903361f243fc81910106005c1978a7283c3079c275850b02d2066c43f887d0c7e0784a28961883c313ac2f086430fe20784a0f419b8c7e1f343f688cd0af60f743ff96190b32165c2f685e10be2212c424914282d3079c28981690c7e079c156819b04b61a4c2d9886e833706440cd863f0872) (ReplayFast.packedGroup 6 0x1d43418c2f01ce012462f403d8022233455540359a96317a017c1a92165007e01e8133005e007ca3491f104de00d4159402f807a011a00fc02f00c6007c271815a807b0cbc103801f02b60cf403281aa805f007c0ad803d035600bc0278065065e081a032c71d0021013e00f815b02660acc3be402f805e06ac01ec67b007a0cf4023c1890266010eb448010805f007c0ad80430efa00bc0994043803e056c017813305be037c79d402f803e056ca2087c922ce1f1c3b684ed03aa095c19782070fba1b4489a91f9268650bc3a2802f0e3a00ac077870c805f007c0ad87250021007e19d801f279604ca00fc011067604ccb44818905be0acca37875904dd005e17d884e802300bc00b801104ea007c1a0818b008e20ac19e807b0f2a010a023c011003e0d040c581e7005e03b40238043009e46d48d78237025a0232027c01101da00bc00f83410316079c2894047867a007e017801f06764f2c021401f803e18fc01780910022096c2c88065002e062c0f384ed28821df43e387c900861db48b387f9065e09940c7866f268647e434b802b008d007e008802f012203b400f818b0132095c008825b0b2200bc032829f0316079c27694410efa066c3e387c900861db48b387f9065e09940c7934300fa170c86b402f802200bc12d807305a6010c0278083031500be039802f05c2005c008827505460b32017c02f00e70cf419d832f0022096c0c594410f8e1db42768065053e0a54132818f02de1b442c288410b2216bc9ad802b2686170c9d080ef0dea03a493187d480cb01cc042801100ca062c04dc1e724b501ce042835500e60044166409983ce023646381e2810b00440218085067a096a042c01100ca062c3ee832f04c901ce0088065031601cc12d87dd04ca020c1978042810700441aa877d1e760b7406f82d280e70044032818b002e09d419e882b008601ec0f28bf480cb019419d804280cb0044027825d03c5013e008833b008608f402782e1060609bc95b8236809f0cec017d46f0085007e0768011047a0ceca3f80428023021419e8011003e02bc13b8304803f004400f833d1575004600f804f034207c4048858f00ca0d2c2ce80af067601cc276944104c2462c01787c70fa649b404d80990e9221fc43e80a50ab600444cd407380ca013c0f892931409019600f80650676284a032c04f09da51043e68705003e298c0d08031012207c400b804b135a01ac5de808d22a60f2c1e78d1d09fe3462027c01f06760cbc027888b111a26b45098aaf09da05bc02dc10f02162102027c04f01da0c4c19d868b00b61f3c909948b1541016e13b859d0e9603ec2ad404f803e07c419d807329161f1c3e4876d22ce013c13b888b111a284c276832f00b62aba027c07329161f243fc91670f8e1d24032833b003e07c402784ed014e2234041807d065e2aba041c1f10d665412039c06506761a2c00f89ad06ae2a8490987c70e92029a032c68b061a01944df862300e61f1c909833b154101ce00f89ad0b3a4d6c19789c080cb019419d804e80cb13b447b801f002e020c556404f803e21a44338a1304ee019200fc04f010a0cec19e801f016a13b403981390626289c0768873154101ce0278085067602d45e584ed003e0b840f8822704fa024434880730a2603b2039c22705c20cf405b830f154201cc16c94a70ca21964518820d21e24c5205ac085003e0b8419e804f0676032c53f827d0169032e027808506760cf451b832f160205bc1a3801f05c207c409c831315e603b4550814129161d9c99188430f8e082c0cb86ef25aa033c0d1401f810a0cf402784dd067602dc00f8a3709c62c9c06b813901962bcc076920d139d035e042833d003e013c19d8a7f04fa035c07681b1139d035e0188a7f146e138c59380b709ba1b6c0258aa102ae458468b81c305e22bcc61e812f03b1007e042804f09ba0cec05b84ed01ae089c13e809101c203b436d804b00e6458412881c5003d0386027808509da035c113833d067606c455040d7809e1374042833b179613b419e80b70272289c06580ed241a2a82065d335038207148ac873c816f005c51784ed100502d62478aa0810b207c021404f810a013c05a809d033102d619780cb009e02d44cd833b14fe29cc43e887f24261f248b381f103d6281404d91f9021602da05ac0ed065e032c90987cd0fda1f243fc91670f8e095c0f8827d03621ffc35989cf1096270403e833b130d013e0278139008609fc096404f809e02d457980cb867a021205ad213009e227c3e987810f921fe48b387c704ae07c44df80b501da21c4021832f15ce19bc2f5833b144e01f40cf8699226a187c30e90d6816b484c02780b50fa61e040658a272d6e010c13f96048197484c027889f113a1f248b381f124d6010c1978ae723f2042c08740b58f9a1c140f88a7104fa26fc0358bdf22a602a45908aea809f021405a80cb067a484c3e6870503e229fc13e804f162a055c8a9404f865e2c0490987c70f76013c1d7926107762c9a065c0b506760cbc90987c70f761f340f880cb1452035c516804f075e0eec9308a3281af281413e870500e6454a065c0b5065e484c3e687050f8e1eec12b8017019629cc06b8af701622f7c4e040d7809e0ebc1dd925315f9032e90987c90ff2459c3e3876d03e219bc0cf869923f244d49a190f30d2e)))) (q (q (ReplayFast.packedGroup 6 0x214094824511824b543938e3e810b02ec179809c810311c423683d900fa0b8408481a10102196cb11831305723a341594081867646e418b407180d611b423883d707b200dc8d6898d01ee03d4038819d02420d7c455407180d611b423883d707b202ec09781d1077a0d7c116406b80d601c4040833b005201de1068323013a028a038c06b21da0044014808117de01c425a831300be4e3c1ce92d511d22022038c09d25ee0c62035c02900d60204122809d025101be80e83a3208101ae876801100a6004c71c8a1d0105014e0098e452422093402984730969014e71c8473001e195496e86d300d60a1c1e983f300a501ae05d83e917920f5a034c31f0da5018600683411dee0cf4afc85568053004c0148e390036346a014c03108da43b40098091079e30cc68d83ab07960f6c03580691a4e3e647ba8fc91f6600a410080f32c4201840e74069802611b41e78d1b075601ac1ed83cb186643b40488e9d02aa01a41b5858327da0e94376856d1a42033468a406b88da4e42034c3ab07b63a7423690ed002602447c78d191b923da480193ed220a00943ce87990d161bf437493930322140425b806908c23e4a034c0130b9203cc06e828f0831017e09a82d6808f388c66c83a51bf501160378071003d00ee17091af042e0932016c09f002100ae00081f321ee496a00dc07d07b10006000804706820abc00d81650a220cdc3e480110426459c0ba81a710560134430801e8037011c0028001805601dc01680450002292c5af89e900d620c40084001807610e4022802d055e01dc7d1850d0f9a1fb438287c70f761f2c3c88047013a00ac00d866b014e57b42be806f075a467c0008785187e494a00dc045005a0abc01580690056006c0168a4f055e01dc7d1850d0f9a011c04e80450fda19ac1c18b4d221e0ebc615857d0e9900ee022802d00ee3e8c023802b0076293c5aa805f13d900ee0168077055e3e8c28687cd0056011c04e87ed0f921fe401d8a4b16a215f43a680a480d301bc98b403b808a00b403b8fa3008e0274015803b055e14343e687050132029a01dc02d055e01dc7d1850d0f8e1eec929836b008a1f248b380470c7e01a44f288d9100200ec7254069805a0abc03b8fa30a1a1f1c3dd9253075e01143cf8047013a00ac02f926d00d2278c4d9910f0706021498b406981a21a3a02fc09d02d501160168165055e01dc7d1850d0f8e1eec026807f24a60ebc3e687ed0f92459c023809d005601141ed88bf2bda07748878383262e01a4b108bf4808b02ec03b804d005a05941578fa30a1a1f1c3dd807f24a60ebc01592b901fd00b60c88077008e0274015802d070a32b499c857d00de1f2c3e691c30f221c143f680ab075a029c27295ec805b064403b8047013a00ac28487cb0f9a1e443db87050fda01145af804d11c2238c2be808d03e201bc335805f014e49048e19317075a1acc2cc80ab005a23d493995030dea05146454045870214243e687ed0e0a0644023809d0056000405388bf03ba0214022802b262e0e0c1ca804b19a5029e03780d4800314243e687ed0f8e1eec023809d005615f445f95ed2482166c04c828104f601fc00081dd035e023437a878f16de4fb42618403081a102409881a725aa12b42b240998afa49042cb859b0a121f343f6874d0f961e4403791c3075a06e405587bd24e644945cc408d8aea16442dd4077810a01da00dc07f00362b5a03bc0a7008e0274056868f03e2026401585110f9a1c1406c80a900ee291498b85a9011901de023809d014e060c03b83ab006213e41c88a7d0a66275a053c0ad03e20264023809d005602d41d58511057e1f34361870501b202a40538232816b286405791c2815b00ac05681dd10b6007a056c047013a00ac2be8381290649041c180ac8133011c04e802b0322079c04c807f065251043e687ed0afa520c45f941f07060774056c59b07220fe40d74099808e027434781e7005614443e6870501b202bc04c8b4d15ae0eec88780a787064c5a04cc02b0afa13b4023809d03ce14443e6870501b202a40158099290602361c1808c814b38ac00840998b2a591a046c047013a08cc1d540478702012c98c802b011a0b940d0827d05be0834042857f05d6326c117922f018e35b439883830bbe059c08482c9028e08ec023408d8702023407e89eb0a2243dc1b1408d8022012c01582ff0636031c042c02b00de05c2015c02b0c7e089498c808515364ce43e587c7100a1db40468a950682282404c8ca72a861ab4170880722720a0c6028337151502660428a9b044a00ac31f93190132551c3569339265200441a08a09023e178c2f987c70eda22144438337151605bc5d18324813300ac31f90f6811b021454d834114120044015863f263208946508a670f462a442d480c526721f2c402888103e253bc24487c922ce0aaca40826d152e4ad43a84085810a00ac31f80a2810b00ac31f9319044a586402dc5ef002100ae02d819113420b944428887044a05445bd915f005602b40559503021a004202ec1b902e605dc592805d2385016e1128887110a26840428a8b011a2a6c504816f09da1c7402d408d811200141124085844a2684172815100220454183408382f21a0c15380e680fb23ac05d407b85561e92039c38d20d5018e01a8178809f317c0bc82a501cd012674f88e6808f) (q (ReplayFast.packedGroup 6 0x12066c25706d1032e4818004818b095c1ad40c18856001205fc221000902de12b83f0816b1d6400240b184ae0bb2057c257274902b6060800481574b5400240a984ae0b6a053c25702b1029612b82d68147095c15c409b84ae0aca04bc2570561023695980048117099c002408984d20012042c26b000900e65f793a726e600e447988fd0a4e42fc1cd4065868606649a48005055e075c3eb8fa280bb353c03e9056808b00a4ae24043a02e065c1d18de080830f2409580bb012e005c05f8054807b4534905834d05364f7c14e402b9992205c9f6851e802f00e41bb81c702750006106802b00960004021803d03da0114197801700da0ea40c38065041d005e04e8185011206849d5801707065a0200bc3910082005a022c045007a2dec057805b83320012022c0010056010c0c3822900ca0cbc107402b86760006000809d00550006000805d0079010e01e8011067a011418d8042808b000417c81ed013a49da021c03d00220cf400082f90682010c08a884f0451010e19e803d0022000417c8082807b00f4021833b1305010e01e832f133e019419e89aa807b000440f801e802f35b41ca8d84801705f409e813f0586058a002c017008601140ee81f11366001456b803d066a28640a684ed108206e40db81bb24ca002c5bd40058086011400281dc808b0cbc02d4043808a005e0218016808b01141a083350079017602e95f6808b021419b808b008a13842718a24808b021419b808b011a026c5128a2109d2090c9638625008a1e8c50f409b810a0cdc045808d24d613ac5718243258e189402287a315c102360ef84ed03e9022e0f9850b0fa61e0418580112622007a042c355014600f436b800f000a07d40b780112976090c27981f9079a58ac27187c728d21db4152915080bb0be40084045943649ac56c403d80b600f456b835b279500f601e805b0146011440f806514310116051806503e900f602d803d03ba007c0088523262100f601e824309d2484c3e487f9014619bc42e8010807b07c400b805b0146011401e93390f961f1c3b2876d0f76207c27e801100ba022c042808d15a613848a8926105060ebc8be8c3c811b4c3ca718323043e081429d40858022016c051808d157a0e1c042408b80b6028c022803d05c20c440468abd010b022c9688ad080bb004402d80a3103e225c44a93390f8e1db40c88045007a02141888abd136601740c04085802213f402d80a3103e225c44a93390f8e1db40f881910cde011401e89b300ba06049a08abd050618c482392bd187a02c40e581c322fa2b341df88b480b7028c02d809a802f005c042409b867a26f419d80651309016e02d833d0136011401e81df267201b419d93350f9228940e1801122ce218408a951515c6313c12186e502862b8204dc09b0086021202dc0a503ee011401e933500b50296051866f03aa02940fa805b002218e412193390f961f1c3e687150eda1c1405384ad143e01b44fe8143189e0a94155811906424d0412f8585037246c406940a78022011401e805b0626199c1738cb31429029603280a381462b2414981f101362b141e0801105f6144a051c0a51596028c00840a5867a001414940a38526028c40f8ac48147011401e831301464cac50b40a3852613b492387c922ce26c497d8115037206dc0b081e8811b2af45628ad305964baa042c05b15c9010e021833d1961010e021808d010a026c4d98341029a4d1a042c08513760044aaa808c8087010c1aa82b113760234658848e802f026c046805b15ae005c008409b80b60cf44de808d00b60cf40f88045007a522c3e5809b061a004441b8ac28137016c19e833b144a004404cc1150602020a046c05b03be0cf40c6801103ba0bec046809b03e9023602d834103bd016e02d818d011a0774a3f801e811b007c19d81f5057a004202dc05b067602344dd8ad5276a213a046c099011a07c4658851281330cec02d408da6721f2c402857900b61a2c19d83c3067632c4326405b811a288c2bc805b130a326c1808010811b023404c926b15aa13b40f8801101ca1abca82408d80221c74046832f1591023615e832f0119026600884ed24261f2c3e387c9100a1fe4051869b0d2e16bc2d986ad0d621a3404c40a38bde02660b089ba810b0d04511404584560214022803c811b1c744d84085810a00f419e832f06760044046809905fa26f44c2806513610266042804b007a031c18792030419023601e81a11896288c564806515c9021601e800100220bdc80340838cce00a4281403d933208e40d08083011200f4081408381060cf45378085140601941978a64810b08e40d0932b13320b84247408383424f2c00040819f8a032472d406b80d6004203bc01f263a2f12038c2cf0bb9001e003820880d70acc1ad83872abe0a82029c01106b60ae41e083870d6a0b6a014c06b08e211b41ec807d005201c400880530026020201dc011002601dc17f82e90602007c01d90f513b24adc13b89bc8077004419e8c7700760da203bc077067a086c63b4077802205b4500827705ce00f457292b7168100a603b802900d611b423883d707b20cec095834100a600dc05d8083077e0fa41ad8219071101de0148071067601da041c01329d630bc341869100e90206a07808280e300a4035846d08e20f5c1ec845b00a600dc038812b0102) (ReplayFast.packedGroup 6 0x4c07890e3080a00040c8817f0966008c07580091b2639743488122801303240138dd11f5a3b3478b836b007e19ca002c337066a030a001c0050006036c00980110032003c19a8337065e002200cc0050022004c00c80cb18ba109415580668033000c1028203000a30e406d8013049a080c1028001096600648e481b518b9006610f8935077a0efc8f4400f8196317421282ab04e5001600180db000a0cbc19b83350012023405d40098002030a002c0030792438c06d8405002609341018205000a287403880ba800b4e3c009801100020a0c0ec800906760cf405d808d00ee003c0028503018e045403680870bde0dca007c0011cc6318c08a830104ee04f2004c011000200241a080bb011a03b40668c628013004400080bb011a025c06a80990135000e0088013000601cc8024003802609340088203040a00b4031805729d614cc2b392070026018ca7583d7000223c41ed92b5093614cc2b3849905aa55b44c980790012287406584390506030c1978003001e001480685b328c9003e0238d5720f6274c82a40038026018c0658003000a031ca5583a52046274c81f4005800200ec2f78277042a007c29c813c8007509c0238ced06f61e143c79013074a359c001837c80030064002809d0026465c68d95c5001e19640004019800a027400c802900961afa00cc011000a0274123401787de06f2007c655001e196495a805711e2304c60e92dd227201a2002c01d00320034084800506260c44170837500360dfc00b958f20fe0dfc01580e8802f0dc400b401b803a0064006800506ea00dc084831306220b8400d803908ca0914010802b015602b40a580de8057026c58980a88043119401b803100a206f423b80371b6e010200dc005003a006408e95c500220c4c18880cb00be358c0104019800a007418983110036004c00c907f04064e3c1228d6307920f3c0198651196e128cad98cc920fe563c06c80a90146256c6de8e2d0056449440d4033a71e41fc9aa837506de453401983cf07a1006600d8005003a00441898311040a4e3c01a8cb708ea006401ec0310792020201ac005003600741708311062600441228049006a032c122947d0b6606fa01ac01d06260b841888011000a006c122804901964e3c6b18035007901269c78d63012200c410480b9079e45347b98dc50d22048c0c8819720ce076c03d931c803700141bf8005003a004418983110026571410282450036006600785df05c2032c04d80a9018a050400c8049066a039c337828505821d6a024c0c501360abc06a9067022a0ad43b0875f0e461c5c3bd880102ba0d64036804c8043571402e84fd01f9006632b90eb026e176445180188037571402c84870196594c0104005803a0c4c1889381005200140098205271e091420284ad00361414021824501fa0cd4723808b0b3a014a021d0e3080a00a404880310c4203c41e480c90845006e002801d06260044188938f095a0b84056801b074e0cdc01ac33500d5006e002801d271e10e48718405075600c41ed83e707da004418883132702024455c8029041218fc5fb8f731b8a3dbc3488879220a3c4a002c01d0052004418883132702027c00982450036317c6178ccd068a001404d825902360454017c7bf23fd006e065801300520074008831106264e0404f8653003602c407d80f31cf604444c9401b80220c4c18882e1095a0e9c00d84fb066a03f2010c4fd00d5007600e80210212020a010c01d0cce00740008013004200bc9c78c1301d23172017c01d0026032c0bc4021803a140c0008013018e080c010938f080a1dfc06d8c130546350447c817b18ba01bc348804307a209dc043402180020044009801d2b9605e46099631004202c200ec01d266a07140178203010a539cb2f877f000900be102801d00260cbc00080212c6202bc01783f51a9e41fc1e48e9e805f080c0099335038607040088029009e2dcc87194e71cce041c0e340218406081436d833d2d2e247c3188cb3043e17440a9877f17ba1ec200ec013003a02d413780cb000a016c0748352803b080c0098001003a0cd41a08021271e00bc3318cb7006a39b4069958e806b198c10f8e8f00924ad41e4907e805f4e3c27e80130052036c3bf90e31826031447c83d1210229b40174021803a0cd400980110002038410f80211d1e223a010c341005200842579139183a03ec04f402180520d04009800118260a1c0278035134602ec3ec8152803b004c000807f271e0a8c1a1801d01a6472406d958e803b080c10280130c623d3c10f821d08822e440108681249e007405d83c51872039203fc1fb04060814009800101c201fc1a1800f1a990386069845c80ff18c4220821f043a00845c8868101c20b4408089f30b8a0a1a03dc06d2bee01fa003c351000e01ec12a825316e103fe13b83508017045413b800a81fb0d0c03580dc81f7029404d8223018901661ba8089016238b2019c0132b3e0164127400186460002002c033000901ae12b806a80a7095c029405f84ae017a07bc25703f903d612b81c881e7095c13140ef84ae074a00ec257003903b612b83c28187095c06140e984760012073c2570781039612b83b081c3095c37f40df9182001206ec299000903661ce800481af095c75c40d584ae0a82069c257070d02f605e800481a3311c00240cfa27e))) (q (ReplayFast.packedGroup 5 0x29c005401b800608140008009000a001c1018019002641fc1e480a1051203dc07440078012000400180a100324e3c23180050026032c53580a71cda002c19e8006803300249c7800308c611d4002803c801300140018205002600045c680091a9e032c0538a6b00ba1aa4005d1f3131d002600280132b8900160018009046a09145b98203040a004c0008b8d231e034400c83d9001630bc002834518be333403a843904b2065c0174019800600565b980130062346c005c001231e2dcc03e40098006004c1268b73002208140008b8d143a013a002c0010969000e0018005182d001e1a084fb01aa36ac77c81971c590016005938f000e091400480030406081400883c906de0364002830d065e0062002c001000a025c89180e7082606cc054400b800e091400480030022004c0008d4f1ab6032c07a8015067a0c3419d800b1c5900566ad800101da0d04b2980ee800f002400182030026000400d938f049a001c83f8057256a23c48e480cb0c763cf40538e94800f006c9c78013049a000c00480110406081400083c906de0074144801506760cf419780070ccd007610182050002453405e9123020a08740538a0f01ad005600082890029006e0048003001f004c000824d1a9e356c95a91c9019603d474740098022000c0048245005a00c41e780910412396c6e98bab01c63f3a004c095013d000e001800900620914101820500220004007830d0036032c06084b280370cbc19d833d0002002c139400f8006002401880010036004c0018009006209140088203040a003c9c78405187200741a0917301120354108809a803b00c417080010686391c04783170116029c04b80ed013610941c1849101461264a7c8c6f16d217a434485aa801f00041ec82871cf641ac06582a9014e03b428e86a70d4216aa004c00300020024007832f0037001406e400f8012000c1228011001e0c3400c400b801609dc00f401986760cf400080bb06a209dc055400f8012000c1228011000202ec055800f068203546cd87cb0ebe0b840008317013612cca8094f8801f0b8404b80ed0d2a026a004c01100120c741978337066a027c20290e30792000405d8065246100260088003048a080c1028013005a101405983c900120cf4186836106760d7c00080bb00b612cc05b8637029e3dcc62d81d6801302ec1ed8011012200b41e48b310026000c078840515720824122820300860fbc00483430d16164c3ef87e50e5e1e3c37d800f1b8a3dcc01292a11732065c72a400f81760fbc009809101e20f2405990e3080a0914000831703f60adc52f93e50b7a36947138ebb1d923b343848ed08013) (q (ReplayFast.packedGroup 4 0x241bf8007061241fc1e78060800f000c002802900120dfc00888f3000e0cf41a080010026081483f80f9079203a4ad993f3012e03542719689013227a2004c007000a0cdc19e80110682000c014800100120c2410280cb01aa039ca5e80a5001603e4030400ba0ae049c5b64009800a0cdc001802906464ad474791c8800f000c01480070612563a003c00507560cf41a08003006e005c0184005800600a40028009000e004c1028d4f01f256cc94d8d8324b2000433388170d2200ea004c0110012001c0018037040a02fc0098005005200041918d8301da03d4186833b01fd0026001800d0645001e0018013000a00a4ac74005800600a400380050012081492c800f019623cc7364009800600a4009800900ba0ddc09d8003000200a400380050026032c004805d11e64e3c1918037079201440058a9901da1322005c17f00a900260008323019608140098007000a000c0148037035a118407c90571ab6014454c80ec800f000c0148001001a184c19184671cda032a002c003005202440098005000e4e3c47980931faa09246e94007808a000a002c2050026000c01480f92b89000e004938f0006118c0028203040a004c00080a1000e41fc1e4800b0c0e02ec46982cf07f9002e00480010006028400c938f0406081400d8245019e) (ReplayFast.packedGroup 1 0x8003232e08c2001c001232e000c00980152b89000e0008013232e000c0148d4f02be5712001c001232e0044118809e8003001400180290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35490 : (runProg 6 (evenMask 217) (s35490,get4 s35490 0) p35490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h56 h76 h82 h86 h88 h90 h94 h100 h102 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u56 (R u48 (R u36 Z2047 36) 48) 56)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7632 u118 118),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5056 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6328 u85 85),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2991,(R (R Z7007 u70 70) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4200 u90 90),(R Z7778 u40 40),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1203 u22 22),Z5236,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2185,Z6600,Z2185,Z2185⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4737 u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R Z5531 u90 90),Z1410,Z1410⟩,⟨(R Z2397 u112 112),(R Z6776 u116 116),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3393,(R Z7392 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z647 79),Z4903,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u100 100),(R Z5974 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,(R (R Z6876 u44 44) u118 118),Z2700,Z2700⟩,⟨Z3619,(R Z7506 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3885,(R Z7662 u44 44),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z964 u81 81),Z5097,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2115,(R Z6380 u88 88),Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4372 u90 90),(R Z7816 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5296,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2230,(R Z6676 u44 44),Z2230,Z2230⟩,⟨(R u94 Z3213 94),Z7159,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z481,Z4761,Z481,Z481⟩,⟨(R Z1469 u30 30),(R Z5575 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2518 49),(R Z6800 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R (R Z7410 u85 85) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z696 u30 30),(R Z4926 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u36 Z1822 36),Z6028,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2846 127),(R Z6900 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7533 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R Z7686 u116 116),(R u1 Z92 1)⟩,⟨Z995,Z5127,Z995,Z995⟩,⟨Z2144,(R Z6442 u118 118),Z2144,Z2144⟩,⟨Z3075,(R Z7076 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z343 79),Z4440,(R (R Z7840 u116 116) u118 118),(R u79 Z343 79)⟩,⟨Z1362,Z5441,Z1362,Z1362⟩,⟨Z2313,(R Z6713 u70 70),Z2313,Z2313⟩,⟨(R u127 Z3253 127),(R Z7307 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4801,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5652,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2543 49),Z6825,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R (R Z7459 u85 85) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4967 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),(R Z6116 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3739,(R (R (R Z7550 u40 40) u88 88) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4116 u76 76),Z7755,(R u36 Z148 36)⟩,⟨Z1153,Z5192,Z1153,Z1153⟩,⟨Z2169,Z6548,Z2169,Z2169⟩,⟨Z3120,(R (R Z7093 u88 88) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4533,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1394,Z5498,Z1394,Z1394⟩,⟨(R u48 Z2351 48),Z6735,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,Z7356,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u44 44),Z4836,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1645 94),Z5752,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),Z6855,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3569,(R (R (R Z7486 u85 85) u116 116) u118 118),Z3569,Z3569⟩⟩,⟨⟨(R u15 Z759 15),(R Z5000 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6256,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2968,(R Z6973 u70 70),Z2968,Z2968⟩,⟨Z3813,(R (R Z7566 u88 88) u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7647 u44 44),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5062,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2089,(R (R Z6342 u85 85) u118 118),Z2089,Z2089⟩,⟨Z3002,(R (R (R Z7019 u40 40) u70 70) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z206 1),Z4212,(R Z7782 u44 44),(R u1 Z206 1)⟩,⟨Z1242,Z5246,Z1242,Z1242⟩,⟨Z2189,(R Z6618 u116 116),Z2189,Z2189⟩,⟨Z3175,(R Z7138 u40 40),Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z4744 u76 76),Z459,Z459⟩,⟨Z1414,(R Z5537 u90 90),Z1414,Z1414⟩,⟨(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64),(R Z6783 u85 85),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64)⟩,⟨Z3412,(R Z7397 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R Z4908 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1772 36),Z5992,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2738 113),Z6880,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R (R Z7510 u88 88) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R (R Z7670 u40 40) u116 116),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),(R Z5103 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2122,(R (R Z6390 u88 88) u116 116),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z7058,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4380 u90 90),(R (R (R Z7825 u40 40) u44 44) u118 118),Z300⟩,⟨Z1298,Z5306,Z1298,Z1298⟩,⟨Z2240,(R (R Z6682 u44 44) u118 118),Z2240,Z2240⟩,⟨(R u94 Z3222 94),(R (R Z7164 u44 44) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z485,Z4767,Z485,Z485⟩,⟨(R u94 Z1480 94),(R Z5586 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R Z7426 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z709 94),(R Z4935 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6056 u70 70),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6926 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R (R Z7537 u88 88) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4065 u76 76) u90 90),(R Z7736 u44 44),(R u65 Z116 65)⟩,⟨Z1004,Z5142,Z1004,Z1004⟩,⟨Z2154,Z6460,Z2154,Z2154⟩,⟨(R (R Z3094 u44 44) u64 64),(R (R Z7080 u85 85) u118 118),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨Z353,Z4464,(R Z7845 u44 44),Z353⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨Z2326,(R Z6719 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3257 127),(R Z7312 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4808,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5725,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6839,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R (R (R Z7471 u40 40) u85 85) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4973 u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1951 102),Z6140,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2932 49),(R (R Z6949 u70 70) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,(R (R Z7554 u88 88) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4135 u90 90),(R Z7759 u44 44),(R u36 Z157 36)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5214,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2173,(R Z6560 u116 116),Z2173,Z2173⟩,⟨Z3124,(R Z7104 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4552,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1398,(R Z5510 u90 90),Z1398,Z1398⟩,⟨(R u48 Z2360 48),(R Z6741 u40 40),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,Z7361,Z3324,Z3324⟩⟩,⟨⟨Z618,Z4847,Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5845,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),(R (R Z6864 u40 40) u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3579,(R Z7491 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z763 15),(R Z5007 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2006,Z6272,Z2006,Z2006⟩,⟨Z2975,(R (R Z6977 u44 44) u70 70),Z2975,Z2975⟩,⟨Z3823,Z7588,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7651,(R u65 Z20 65)⟩,⟨Z939,Z5072,Z939,Z939⟩,⟨Z2104,(R Z6354 u88 88),Z2104,Z2104⟩,⟨(R Z3013 u90 90),(R (R Z7025 u70 70) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),Z4320,(R Z7790 u44 44),(R u1 Z213 1)⟩,⟨Z1260,Z5260,Z1260,Z1260⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6642 u40 40) u116 116),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3194,(R Z7143 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z465,(R Z4750 u76 76),Z465,Z465⟩,⟨Z1429,(R Z5561 u90 90),Z1429,Z1429⟩,⟨(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64),(R (R Z6790 u85 85) u116 116),(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64)⟩,⟨Z3432,(R (R Z7402 u85 85) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z671,(R Z4915 u76 76),Z671,Z671⟩,⟨Z1809,(R Z6004 u40 40),Z1809,Z1809⟩,⟨(R u56 Z2764 56),(R Z6885 u70 70),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3654,(R (R Z7524 u40 40) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R Z7676 u118 118),(R u65 Z63 65)⟩,⟨Z977,(R Z5109 u90 90),Z977,Z977⟩,⟨Z2131,Z6404,Z2131,Z2131⟩,⟨(R u127 Z3051 127),(R Z7065 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4399 u90 90),(R (R Z7831 u40 40) u116 116),(R u15 Z309 15)⟩,⟨(R Z1311 u30 30),(R Z5420 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6692 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u63 Z3240 63),(R Z7168 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4772,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u94 Z1529 94),Z5602,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2531 113),(R Z6811 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R (R Z7446 u40 40) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R Z4954 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,(R (R Z6084 u44 44) u70 70),Z1885,Z1885⟩,⟨(R u56 Z2866 56),(R Z6931 u70 70),(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3708,(R Z7542 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4076 u76 76),(R Z7745 u116 116),(R u65 Z127 65)⟩,⟨(R Z1044 u22 22),Z5167,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2159 u44 44),(R Z6476 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3101,(R Z7085 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z365,Z4492,(R (R Z7849 u116 116) u118 118),Z365⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨Z2340,(R (R Z6726 u44 44) u70 70),Z2340,Z2340⟩,⟨(R u127 Z3261 127),(R Z7316 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4814 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5733,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6844,Z2594,Z2594⟩,⟨Z3553,(R (R Z7476 u85 85) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),(R Z4980 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),Z6156,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u113 Z2947 113),(R (R Z6953 u70 70) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3763,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4148,(R Z7763 u116 116),(R u36 Z161 36)⟩,⟨(R u56 Z1189 56),(R Z5222 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2177,(R Z6576 u40 40),Z2177,Z2177⟩,⟨(R u63 Z3136 63),Z7112,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4672,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z5519 u90 90),Z1402,Z1402⟩,⟨(R u102 Z2379 102),(R Z6745 u116 116),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3328,(R (R Z7381 u40 40) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),Z4853,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5934 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2658 56),(R Z6868 u40 40),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3595,(R (R Z7496 u44 44) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5037 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2013,(R Z6284 u116 116),Z2013,Z2013⟩,⟨Z2979,(R Z6992 u70 70),Z2979,Z2979⟩,⟨Z3831,(R Z7598 u40 40),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7657 u116 116),(R u65 Z25 65)⟩,⟨Z949,Z5091,Z949,Z949⟩,⟨Z2109,(R Z6368 u88 88),Z2109,Z2109⟩,⟨(R Z3017 u90 90),(R (R (R Z7029 u44 44) u70 70) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z249,Z4328,(R Z7795 u116 116),Z249⟩,⟨Z1280,Z5266,Z1280,Z1280⟩,⟨Z2223,Z6660,Z2223,Z2223⟩,⟨(R (R Z3201 u30 30) u64 64),(R (R Z7155 u40 40) u116 116),(R (R Z3201 u30 30) u64 64),(R (R Z3201 u30 30) u64 64)⟩⟩,⟨⟨Z473,Z4755,Z473,Z473⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5567 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2512 49),(R Z6796 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3439,(R (R (R Z7406 u44 44) u85 85) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z692 u30 30),(R Z4922 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1814 u100 100),(R Z6018 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z6896 u44 44) u70 70),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3666,(R (R Z7528 u88 88) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R (R Z7680 u44 44) u118 118),(R u65 Z70 65)⟩,⟨Z987,Z5116,Z987,Z987⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨(R u127 Z3062 127),(R Z7069 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4415 u90 90),(R Z7836 u44 44),(R u79 Z334 79)⟩,⟨Z1343,(R Z5429 u90 90),Z1343,Z1343⟩,⟨Z2300,(R (R Z6704 u116 116) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z7172 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4782,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u94 Z1536 94),Z5632,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2537 113),Z6817,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,(R (R Z7451 u85 85) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z732 15),(R Z4960 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z6096 u70 70) u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R u56 (R Z2884 u40 40) 56) u64 64),(R (R Z6938 u70 70) u85 85),(R (R u56 (R Z2884 u40 40) 56) u64 64),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨Z3722,(R (R Z7546 u40 40) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,(R Z4092 u76 76),(R (R Z7751 u40 40) u116 116),Z139⟩,⟨Z1130,Z5177,Z1130,Z1130⟩,⟨Z2165,Z6492,Z2165,Z2165⟩,⟨Z3113,(R Z7089 u88 88),Z3113,Z3113⟩⟩,⟨⟨(R Z378 u40 40),Z4525,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1389,Z5487,Z1389,Z1389⟩,⟨Z2345,(R Z6730 u70 70),Z2345,Z2345⟩,⟨(R u127 Z3294 127),Z7320,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z576,(R Z4821 u90 90),Z576,Z576⟩,⟨(R (R Z1629 u30 30) u64 64),Z5741,(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨(R u49 Z2598 49),(R Z6849 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R (R (R Z7481 u44 44) u85 85) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z754 79),(R Z4990 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z6236 u85 85),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u113 Z2956 113),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3771,(R (R Z7562 u88 88) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4188,(R Z7767 u116 116),(R Z188 u76 76)⟩,⟨Z1199,(R Z5228 u90 90),Z1199,Z1199⟩,⟨Z2181,(R Z6590 u116 116),Z2181,Z2181⟩,⟨(R u127 Z3152 127),Z7128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R Z5525 u90 90),Z1406,Z1406⟩,⟨(R u102 Z2383 102),Z6767,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3376,(R Z7388 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z633 15),Z4883,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z1727 36),Z5960,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z6872 u118 118),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,⟨Z3615,(R Z7502 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z792 79),(R Z5045 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2027,(R (R Z6296 u85 85) u88 88),Z2027,Z2027⟩,⟨Z2986,(R (R Z6999 u70 70) u118 118),Z2986,Z2986⟩,⟨Z3847,(R Z7618 u44 44),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,Z7643,(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5058,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2083,(R (R Z6332 u44 44) u85 85),Z2083,Z2083⟩,⟨Z2992,(R Z7008 u70 70),Z2992,Z2992⟩⟩,⟨⟨Z194,Z4204,(R (R Z7779 u40 40) u116 116),Z194⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨Z2186,Z6608,Z2186,Z2186⟩,⟨(R u127 Z3164 127),(R Z7134 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4738 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,(R Z5534 u90 90),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6777 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3394,(R Z7393 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z648 79),(R Z4904 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6877 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R (R Z7507 u44 44) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7664 u116 116),Z35⟩,⟨(R Z965 u81 81),Z5100,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2116,(R (R Z6382 u44 44) u88 88),Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R (R Z7035 u70 70) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4376 u90 90),(R (R Z7820 u40 40) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),Z5297,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2236,(R (R Z6677 u44 44) u116 116),Z2236,Z2236⟩,⟨Z3215,(R Z7160 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z482,Z4762,Z482,Z482⟩,⟨(R Z1470 u30 30),(R Z5576 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2519 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3456,(R Z7411 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R Z697 u30 30),(R Z4930 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u36 Z1828 36),(R Z6040 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2847 127),(R (R Z6917 u70 70) u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R (R Z7534 u44 44) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u76 76),(R Z7687 u118 118),(R u1 Z100 1)⟩,⟨(R Z996 u18 18),Z5131,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2145,(R Z6444 u118 118),Z2145,Z2145⟩,⟨Z3086,(R (R Z7077 u44 44) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4444,(R Z7841 u116 116),(R u79 Z344 79)⟩,⟨Z1364,Z5442,Z1364,Z1364⟩,⟨(R Z2316 u47 47),(R Z6715 u70 70),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3254 127),(R Z7308 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4802,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5656,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2544 49),(R Z6826 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3522,(R Z7464 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4968 u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),Z6124,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2927 49),(R (R Z6945 u70 70) u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3741,(R (R Z7551 u40 40) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4120 u76 76),(R Z7756 u116 116),(R u36 Z150 36)⟩,⟨Z1154,(R Z5208 u90 90),Z1154,Z1154⟩,⟨Z2170,(R Z6552 u44 44),Z2170,Z2170⟩,⟨(R Z3121 u116 116),(R Z7094 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z401 u70 70),Z4535,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1395,Z5502,Z1395,Z1395⟩,⟨(R u48 Z2352 48),Z6738,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,Z7358,Z3319,Z3319⟩⟩,⟨⟨(R Z589 u44 44),Z4837,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1657 u88 88),Z5817,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6858 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z7487 u85 85) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z760 15),(R Z5004 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6260,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2969,(R Z6974 u70 70),Z2969,Z2969⟩,⟨Z3814,Z7568,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,Z7648,(R u1 Z15 1)⟩,⟨Z917,Z5066,Z917,Z917⟩,⟨Z2090,(R Z6348 u85 85),Z2090,Z2090⟩,⟨Z3003,(R (R (R Z7020 u40 40) u70 70) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z207 1),(R Z4313 u90 90),(R Z7787 u44 44),(R u1 Z207 1)⟩,⟨Z1247,Z5247,Z1247,Z1247⟩,⟨Z2203,(R Z6620 u116 116),Z2203,Z2203⟩,⟨Z3177,(R Z7140 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z460,(R Z4745 u76 76),Z460,Z460⟩,⟨Z1420,(R Z5540 u90 90),Z1420,Z1420⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6784 u85 85),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3417,(R (R Z7398 u85 85) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z659 79),(R Z4910 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,Z5994,Z1785,Z1785⟩,⟨(R u113 Z2743 113),(R (R Z6881 u116 116) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7511 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u76 76),(R (R Z7671 u40 40) u118 118),(R u1 Z40 1)⟩,⟨Z970,(R Z5104 u90 90),Z970,Z970⟩,⟨Z2125,(R (R Z6392 u88 88) u116 116),Z2125,Z2125⟩,⟨(R u127 Z3045 127),Z7062,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4392 u90 90),(R (R Z7827 u40 40) u116 116),(R u15 Z302 15)⟩,⟨Z1304,Z5312,Z1304,Z1304⟩,⟨Z2241,(R (R Z6684 u44 44) u118 118),Z2241,Z2241⟩,⟨(R Z3224 u118 118),(R (R Z7165 u44 44) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z492,Z4769,Z492,Z492⟩,⟨Z1492,Z5591,Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z6805 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R (R Z7427 u40 40) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z713 94),(R Z4936 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6064 u70 70),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2855 u120 120),(R (R Z6927 u44 44) u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3703,(R Z7538 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4067 u76 76) u90 90),Z7737,(R u65 Z117 65)⟩,⟨(R u82 Z1010 82),Z5143,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2155,(R Z6468 u40 40),Z2155,Z2155⟩,⟨(R (R Z3096 u44 44) u64 64),(R Z7081 u85 85),(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨Z354,Z4468,(R (R (R Z7846 u44 44) u116 116) u118 118),Z354⟩,⟨Z1371,Z5453,Z1371,Z1371⟩,⟨Z2328,(R Z6721 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3258 127),(R (R Z7313 u40 40) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4811,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5730,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6841 u40 40),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R (R (R Z7472 u40 40) u85 85) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4974 u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1952 102),(R Z6144 u40 40),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2940 113),(R (R Z6950 u70 70) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,(R (R Z7555 u88 88) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z158,(R Z4136 u90 90),(R (R Z7760 u44 44) u116 116),Z158⟩,⟨(R (R Z1179 u85 85) u88 88),Z5215,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2174,(R Z6562 u118 118),Z2174,Z2174⟩,⟨(R u63 Z3125 63),(R Z7105 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1399,(R Z5513 u90 90),Z1399,Z1399⟩,⟨(R u48 Z2361 48),Z6742,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z7367 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z619 15),Z4848,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5846,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2652 56),(R Z6865 u40 40),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3581,(R Z7492 u88 88),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z764 15),(R Z5010 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2007,(R Z6276 u44 44),Z2007,Z2007⟩,⟨Z2976,(R Z6978 u70 70),Z2976,Z2976⟩,⟨Z3826,(R Z7590 u40 40),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R Z7653 u40 40),(R u65 Z21 65)⟩,⟨Z940,(R Z5088 u90 90),Z940,Z940⟩,⟨Z2105,(R Z6362 u88 88),Z2105,Z2105⟩,⟨(R Z3014 u90 90),(R Z7026 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z233 65),Z4324,(R Z7791 u116 116),(R u65 Z233 65)⟩,⟨Z1273,Z5261,Z1273,Z1273⟩,⟨Z2217,(R (R Z6644 u40 40) u116 116),Z2217,Z2217⟩,⟨(R Z3198 u64 64),(R Z7149 u116 116),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z470,Z4751,Z470,Z470⟩,⟨Z1438,(R Z5564 u90 90),Z1438,Z1438⟩,⟨(R u49 Z2509 49),(R (R Z6791 u85 85) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R (R Z7403 u85 85) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z676,(R Z4916 u76 76),Z676,Z676⟩,⟨Z1810,Z6008,Z1810,Z1810⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6887 u70 70) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3656,(R Z7525 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z3993 u90 90),Z7677,(R u82 (R u65 Z64 65) 82)⟩,⟨Z978,(R Z5110 u90 90),Z978,Z978⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z7066 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4400 u90 90),(R (R Z7832 u40 40) u118 118),(R u15 Z320 15)⟩,⟨(R (R Z1313 u18 18) u30 30),(R Z5423 u90 90),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6696 u118 118),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3241 63),Z7169,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4773,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 Z1530 94),Z5603,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2532 113),Z6812,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3501,(R (R Z7448 u44 44) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),(R Z4955 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z6088 u70 70),Z1886,Z1886⟩,⟨(R u56 Z2872 56),(R (R (R Z6932 u70 70) u85 85) u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3710,(R (R Z7543 u88 88) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4077 u76 76),(R Z7746 u118 118),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z5172,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2162 u44 44),(R Z6484 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3107,(R Z7086 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R Z375 u40 40),Z4508,(R Z7850 u116 116),(R Z375 u40 40)⟩,⟨Z1382,Z5459,Z1382,Z1382⟩,⟨Z2342,(R Z6727 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3262 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4815 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5736,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6845 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3555,(R (R Z7477 u85 85) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z751 79),(R Z4984 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z6160 u116 116),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u113 Z2952 113),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3764,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z162,Z4168,(R Z7764 u118 118),Z162⟩,⟨Z1190,(R Z5223 u90 90),Z1190,Z1190⟩,⟨Z2178,Z6580,Z2178,Z2178⟩,⟨(R u63 Z3139 63),(R Z7115 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4676,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R Z5520 u90 90),Z1403,Z1403⟩,⟨Z2380,(R Z6746 u118 118),Z2380,Z2380⟩,⟨Z3351,(R Z7385 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z630 15),Z4854,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5942 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 (R u36 Z2659 36) 56),(R Z6869 u44 44),(R u56 (R u36 Z2659 36) 56),(R u56 (R u36 Z2659 36) 56)⟩,⟨Z3596,(R Z7497 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5040 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2015,(R Z6286 u118 118),Z2015,Z2015⟩,⟨Z2980,(R Z6995 u70 70),Z2980,Z2980⟩,⟨Z3832,(R Z7602 u116 116),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7658 u118 118),(R u65 Z27 65)⟩,⟨Z950,Z5094,Z950,Z950⟩,⟨Z2110,(R Z6372 u88 88),Z2110,Z2110⟩,⟨Z3018,(R (R Z7031 u70 70) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z258,Z4348,(R Z7796 u118 118),Z258⟩,⟨(R (R Z1282 u81 81) u90 90),Z5267,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2224,(R Z6664 u116 116),Z2224,Z2224⟩,⟨(R (R Z3203 u30 30) u64 64),(R (R Z7156 u40 40) u118 118),(R (R Z3203 u30 30) u64 64),(R (R Z3203 u30 30) u64 64)⟩⟩,⟨⟨Z475,Z4756,Z475,Z475⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5570 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6797 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z7407 u85 85) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z693,(R (R Z4923 u76 76) u90 90),Z693,Z693⟩,⟨(R Z1815 u100 100),(R Z6020 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6897 u70 70),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3668,(R (R Z7529 u88 88) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4005,(R Z7682 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨Z988,Z5120,Z988,Z988⟩,⟨Z2141,(R Z6432 u44 44),Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z7072 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4420 u90 90),(R Z7837 u116 116),(R u79 Z335 79)⟩,⟨Z1345,(R Z5430 u90 90),Z1345,Z1345⟩,⟨Z2303,(R Z6706 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R (R Z7293 u85 85) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5636,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6819,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3510,(R (R Z7454 u40 40) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z733 15),(R Z4964 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u102 Z1899 102),(R Z6100 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R u56 (R Z2885 u40 40) 56) u64 64),(R (R Z6940 u70 70) u85 85),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨Z3733,(R (R (R Z7547 u40 40) u44 44) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4100 u76 76),(R (R Z7752 u40 40) u118 118),Z141⟩,⟨Z1132,Z5178,Z1132,Z1132⟩,⟨Z2166,Z6536,Z2166,Z2166⟩,⟨Z3116,(R (R Z7090 u44 44) u88 88),Z3116,Z3116⟩⟩,⟨⟨(R Z379 u40 40),Z4527,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨Z2347,Z6732,Z2347,Z2347⟩,⟨(R u127 Z3297 127),(R Z7338 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z579,(R Z4824 u90 90),Z579,Z579⟩,⟨(R (R Z1630 u30 30) u64 64),Z5742,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u49 Z2609 49),(R Z6851 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3563,(R (R Z7482 u44 44) u85 85),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z755 79),(R Z4991 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R Z6238 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R (R Z6958 u70 70) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3773,(R Z7563 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4196,(R Z7768 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R u56 Z1200 56),(R Z5229 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2182,(R Z6592 u116 116),Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z7130 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z5526 u90 90),Z1407,Z1407⟩,⟨(R u102 Z2391 102),Z6769,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3378,(R (R Z7389 u44 44) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),Z4884,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),Z5968,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2665 56),Z6873,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3616,(R Z7503 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5046 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2028,(R Z6304 u85 85),Z2028,Z2028⟩,⟨Z2988,(R Z7000 u70 70),Z2988,Z2988⟩,⟨Z3848,(R (R Z7624 u44 44) u116 116),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R Z7645 u40 40),(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5059 u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2084,(R (R Z6338 u85 85) u116 116),Z2084,Z2084⟩,⟨Z2994,(R (R Z7013 u70 70) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z200 1),Z4209,(R (R Z7780 u40 40) u118 118),(R u1 Z200 1)⟩,⟨Z1236,Z5241,Z1236,Z1236⟩,⟨Z2187,(R Z6612 u44 44),Z2187,Z2187⟩,⟨(R u127 Z3165 127),(R Z7135 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4739 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5535 u90 90),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6778,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,(R (R Z7395 u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R Z4906 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1770 36),Z5980,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),(R Z6878 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7508 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3918 u90 90),(R Z7665 u118 118),(R u1 Z36 1)⟩,⟨(R Z966 u81 81),Z5101,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2119,(R (R Z6384 u44 44) u88 88),Z2119,Z2119⟩,⟨(R u63 Z3031 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4377 u90 90),(R (R Z7821 u40 40) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1291,Z5301,Z1291,Z1291⟩,⟨Z2237,(R (R Z6678 u44 44) u116 116),Z2237,Z2237⟩,⟨(R u94 Z3216 94),Z7162,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z483,Z4763,Z483,Z483⟩,⟨(R Z1471 u30 30),(R Z5579 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),(R Z6802 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z7418 u44 44) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z703 94),(R Z4931 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u36 Z1834 36),(R (R Z6048 u70 70) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2849 127),(R (R Z6918 u70 70) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R Z7535 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4056 u76 76),Z7733,(R u1 Z104 1)⟩,⟨(R u82 Z998 82),Z5140,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2146,Z6448,Z2146,Z2146⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7078 u85 85),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u79 Z346 79),Z4448,(R (R Z7843 u44 44) u116 116),(R u79 Z346 79)⟩,⟨Z1366,Z5443,Z1366,Z1366⟩,⟨(R Z2318 u47 47),(R (R Z6716 u70 70) u85 85),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3255 127),(R Z7310 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4806,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5661,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6827 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,(R (R Z7465 u85 85) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4971 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1907 102),Z6132,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2929 49),(R (R Z6946 u70 70) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3756,(R (R Z7552 u44 44) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z152,Z4123,(R Z7757 u118 118),Z152⟩,⟨Z1174,Z5210,Z1174,Z1174⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨(R Z3122 u116 116),Z7098,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4536,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1396,Z5508,Z1396,Z1396⟩,⟨Z2355,Z6739,Z2355,Z2355⟩,⟨Z3321,(R Z7359 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z590 u44 44),Z4838,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,Z5838,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6861 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R (R Z7488 u85 85) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),(R Z5005 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6264,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2971,(R (R Z6975 u40 40) u70 70),Z2971,Z2971⟩,⟨Z3816,(R Z7575 u116 116),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7649 u116 116),(R u1 Z18 1)⟩,⟨Z924,Z5068,Z924,Z924⟩,⟨Z2095,(R Z6350 u88 88),Z2095,Z2095⟩,⟨Z3005,(R Z7023 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z211 1),(R Z4315 u90 90),(R (R Z7788 u44 44) u116 116),(R u1 Z211 1)⟩,⟨Z1248,Z5251,Z1248,Z1248⟩,⟨Z2204,(R (R Z6636 u40 40) u44 44),Z2204,Z2204⟩,⟨Z3182,Z7141,Z3182,Z3182⟩⟩,⟨⟨Z462,(R Z4746 u76 76),Z462,Z462⟩,⟨Z1425,(R Z5541 u90 90),Z1425,Z1425⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R Z6788 u44 44) u85 85),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,⟨Z3418,(R (R Z7399 u85 85) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z660 79),(R Z4913 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6882 u116 116),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3641,(R Z7522 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,Z7674,(R u1 Z42 1)⟩,⟨Z975,(R Z5107 u90 90),Z975,Z975⟩,⟨Z2128,(R Z6398 u88 88),Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R Z7063 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4395 u90 90),(R (R Z7828 u40 40) u118 118),(R u15 Z305 15)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5418 u90 90),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2271,(R Z6688 u44 44),Z2271,Z2271⟩,⟨(R u63 Z3237 63),(R Z7166 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z503,(R Z4770 u90 90),Z503,Z503⟩,⟨(R Z1499 u85 85),Z5596,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R (R Z7431 u85 85) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4952 u76 76) u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6068 u70 70),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u56 Z2860 56),(R (R Z6929 u70 70) u116 116),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3704,(R Z7540 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4068 u76 76) u90 90),(R Z7739 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5146,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2156,Z6472,Z2156,Z2156⟩,⟨(R (R Z3097 u44 44) u64 64),(R Z7082 u88 88),(R (R Z3097 u44 44) u64 64),(R (R Z3097 u44 44) u64 64)⟩⟩,⟨⟨Z356,Z4472,(R (R Z7847 u44 44) u116 116),Z356⟩,⟨Z1375,Z5456,Z1375,Z1375⟩,⟨Z2330,(R Z6722 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R Z7314 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4812,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5731,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6842,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3546,(R (R Z7474 u44 44) u85 85),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4977 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1955 102),Z6148,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),(R (R Z6951 u70 70) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R Z7556 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4140,(R (R Z7761 u44 44) u118 118),(R u36 Z159 36)⟩,⟨(R Z1180 u88 88),Z5220,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2175,(R Z6564 u118 118),Z2175,Z2175⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4644,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5514 u90 90),Z1400,Z1400⟩,⟨(R u48 Z2364 48),(R Z6743 u44 44),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z7375 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z620 15),Z4851,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5852,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 (R u36 Z2653 36) 56),(R (R Z6866 u40 40) u116 116),(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩,⟨Z3589,(R (R Z7494 u40 40) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5011 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2009,Z6280,Z2009,Z2009⟩,⟨Z2977,(R (R Z6979 u70 70) u116 116),Z2977,Z2977⟩,⟨Z3829,(R Z7594 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7655 u44 44),(R u65 Z23 65)⟩,⟨Z941,Z5089,Z941,Z941⟩,⟨Z2107,(R Z6364 u88 88),Z2107,Z2107⟩,⟨(R Z3015 u90 90),(R (R Z7027 u44 44) u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z238 65),Z4325,(R Z7792 u118 118),(R u65 Z238 65)⟩,⟨Z1274,Z5262,Z1274,Z1274⟩,⟨Z2218,(R (R Z6648 u40 40) u118 118),Z2218,Z2218⟩,⟨(R (R Z3199 u30 30) u64 64),Z7151,(R (R Z3199 u30 30) u64 64),(R (R Z3199 u30 30) u64 64)⟩⟩,⟨⟨Z471,Z4753,Z471,Z471⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5565 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6793 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R (R (R Z7404 u40 40) u85 85) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z682,(R Z4919 u76 76),Z682,Z682⟩,⟨(R Z1812 u100 100),(R Z6012 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6891 u70 70),Z2806,Z2806⟩,⟨Z3661,(R (R Z7526 u44 44) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3995 u90 90),(R Z7678 u44 44),(R u65 Z65 65)⟩,⟨Z979,(R Z5113 u90 90),Z979,Z979⟩,⟨Z2134,Z6416,Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z7067,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4404 u90 90),(R (R Z7834 u44 44) u116 116),(R u79 Z328 79)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5424 u90 90),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6700,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R Z7170 u116 116) u118 118),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R u63 (R Z3247 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4777,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5606,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2534 113),(R Z6815 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3503,(R Z7449 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z728 15),(R Z4958 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R (R Z6090 u70 70) u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R Z6934 u70 70) u85 85),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨Z3716,(R (R Z7544 u88 88) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4079 u76 76),Z7747,(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),Z5173,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2163,(R Z6486 u118 118),Z2163,Z2163⟩,⟨Z3109,(R Z7087 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R Z376 u40 40),Z4512,(R (R Z7852 u116 116) u118 118),(R Z376 u40 40)⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨Z2343,(R (R Z6728 u70 70) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z567,(R Z4819 u90 90),Z567,Z567⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z6846 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3559,(R (R Z7479 u44 44) u85 85),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z752 79),(R Z4986 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z6164 u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u113 Z2953 113),(R (R Z6955 u70 70) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R (R Z7560 u44 44) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z173,Z4169,Z7765,Z173⟩,⟨(R u56 Z1191 56),(R Z5224 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2179,(R Z6584 u44 44),Z2179,Z2179⟩,⟨(R u63 Z3140 63),(R Z7116 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4701,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5521 u90 90),Z1404,Z1404⟩,⟨Z2381,Z6747,Z2381,Z2381⟩,⟨Z3372,(R Z7386 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z631 15),Z4857,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5954 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2660 56),Z6870,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3613,(R (R Z7498 u88 88) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z786 79),(R Z5041 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2022,(R Z6288 u118 118),Z2022,Z2022⟩,⟨Z2981,(R (R Z6996 u44 44) u70 70),Z2981,Z2981⟩,⟨Z3842,(R (R Z7615 u40 40) u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,Z7659,(R u65 Z28 65)⟩,⟨Z951,Z5095,Z951,Z951⟩,⟨Z2112,(R (R Z6374 u40 40) u88 88),Z2112,Z2112⟩,⟨(R u63 Z3019 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4369 u90 90),(R (R Z7809 u44 44) u116 116),(R Z268 u22 22)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5292,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2225,(R Z6668 u118 118),Z2225,Z2225⟩,⟨Z3209,(R Z7157 u40 40),Z3209,Z3209⟩⟩,⟨⟨Z476,Z4757,Z476,Z476⟩,⟨Z1447,(R Z5571 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6798 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R (R Z7408 u85 85) u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z694 u30 30),(R Z4924 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1817,(R Z6022 u118 118),Z1817,Z1817⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z6898 u70 70) u116 116),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3670,(R Z7530 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4007,(R Z7683 u118 118),Z88⟩,⟨Z989,Z5122,Z989,Z989⟩,⟨Z2142,Z6436,Z2142,Z2142⟩,⟨Z3068,(R Z7073 u85 85),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4424,(R Z7838 u118 118),(R u79 Z340 79)⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨Z2304,(R Z6708 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3251 127),(R (R Z7304 u85 85) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4799 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5637,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2541,Z6820,Z2541,Z2541⟩,⟨Z3517,(R Z7457 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),(R Z4965 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),Z6108,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,(R (R (R Z6941 u44 44) u70 70) u85 85),Z2912,Z2912⟩,⟨Z3735,(R (R Z7548 u40 40) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z146,(R Z4104 u76 76),(R Z7753 u40 40),Z146⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨Z2167,Z6540,Z2167,Z2167⟩,⟨(R Z3118 u116 116),(R Z7091 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2348,(R Z6733 u85 85),Z2348,Z2348⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7340 u116 116),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z586,(R Z4825 u90 90),Z586,Z586⟩,⟨(R Z1631 u64 64),Z5745,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2610 49),Z6852,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R (R Z7483 u85 85) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z757 79),(R Z4995 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,Z6244,Z1989,Z1989⟩,⟨Z2961,(R (R Z6968 u70 70) u116 116),Z2961,Z2961⟩,⟨Z3774,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4197 u90 90),(R Z7771 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨(R u56 Z1201 56),(R Z5233 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2183,(R Z6594 u118 118),Z2183,Z2183⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5527 u90 90),Z1408,Z1408⟩,⟨(R u102 Z2392 102),Z6773,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3380,(R (R Z7390 u44 44) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),Z4888,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1755 102),(R Z5970 u85 85),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u56 (R u36 Z2666 36) 56),(R Z6874 u44 44),(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,⟨Z3617,(R Z7504 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5049 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z6312 u85 85),Z2029,Z2029⟩,⟨Z2989,(R (R Z7004 u44 44) u70 70),Z2989,Z2989⟩,⟨Z3849,(R (R Z7630 u116 116) u118 118),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,Z7646,(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5060,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2087,(R (R Z6340 u85 85) u116 116),Z2087,Z2087⟩,⟨Z2997,(R (R Z7014 u70 70) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z201 1),Z4211,(R Z7781 u40 40),(R u1 Z201 1)⟩,⟨Z1241,Z5245,Z1241,Z1241⟩,⟨Z2188,Z6616,Z2188,Z2188⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z4740 u76 76),Z455,Z455⟩,⟨Z1413,(R Z5536 u90 90),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6779 u85 85) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R Z7396 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4907 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1771 36),Z5984,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2719 49),(R Z6879 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R (R Z7509 u88 88) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,(R (R Z7668 u40 40) u44 44),(R u1 Z37 1)⟩,⟨(R Z967 u81 81),(R Z5102 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2121,(R (R Z6389 u88 88) u116 116),Z2121,Z2121⟩,⟨(R u63 Z3036 63),(R Z7054 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4379 u90 90),(R (R (R Z7824 u40 40) u44 44) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1292,Z5305,Z1292,Z1292⟩,⟨Z2238,(R (R Z6680 u44 44) u116 116),Z2238,Z2238⟩,⟨(R u94 Z3219 94),(R Z7163 u44 44),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z484,Z4766,Z484,Z484⟩,⟨(R u94 Z1479 94),(R Z5580 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R (R Z7420 u85 85) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z707 94),(R Z4932 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z6052 u70 70),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z6924 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R (R Z7536 u88 88) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4064 u76 76),(R Z7734 u40 40),(R u65 Z115 65)⟩,⟨(R u82 Z999 82),Z5141,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2153,Z6456,Z2153,Z2153⟩,⟨(R Z3093 u64 64),(R (R Z7079 u85 85) u116 116),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z349,Z4452,(R (R Z7844 u44 44) u118 118),Z349⟩,⟨Z1367,Z5447,Z1367,Z1367⟩,⟨(R Z2319 u47 47),(R (R Z6717 u70 70) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3256 127),(R Z7311 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4807,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5692,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6828,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,(R (R Z7466 u85 85) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4972 u76 76) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6136,Z1923,Z1923⟩,⟨(R u49 Z2930 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3758,(R Z7553 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4133 u90 90),Z7758,(R u36 Z156 36)⟩,⟨(R (R Z1176 u85 85) u88 88),Z5211,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2172,(R Z6558 u116 116),Z2172,Z2172⟩,⟨(R Z3123 u116 116),(R Z7100 u40 40),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4548,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1397,(R Z5509 u90 90),Z1397,Z1397⟩,⟨Z2358,Z6740,Z2358,Z2358⟩,⟨Z3323,(R Z7360 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u44 44),Z4842,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6862,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7489 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5006 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2004,(R Z6268 u40 40),Z2004,Z2004⟩,⟨Z2972,(R Z6976 u70 70),Z2972,Z2972⟩,⟨Z3817,(R Z7576 u118 118),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7650 u118 118),(R u65 Z19 65)⟩,⟨Z938,Z5071,Z938,Z938⟩,⟨Z2102,(R Z6352 u88 88),Z2102,Z2102⟩,⟨Z3008,(R (R Z7024 u70 70) u116 116),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z212 1),(R Z4316 u90 90),(R (R Z7789 u44 44) u118 118),(R u1 Z212 1)⟩,⟨Z1259,Z5256,Z1259,Z1259⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6640 u40 40),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3183,(R Z7142 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z463,(R Z4749 u76 76),Z463,Z463⟩,⟨Z1427,(R Z5559 u90 90),Z1427,Z1427⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R Z6789 u85 85),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3420,(R (R Z7401 u85 85) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z669,(R Z4914 u76 76),Z669,Z669⟩,⟨Z1808,Z6000,Z1808,Z1808⟩,⟨(R u56 Z2755 56),(R Z6883 u118 118),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3642,(R Z7523 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R Z7675 u116 116),(R u1 Z44 1)⟩,⟨Z976,(R Z5108 u90 90),Z976,Z976⟩,⟨Z2130,(R Z6400 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z7064,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4396 u90 90),(R (R (R Z7830 u40 40) u116 116) u118 118),(R u15 Z308 15)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5419 u90 90),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6690 u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7167 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4771,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5601,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2530 113),Z6809,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R Z7444 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R Z719 u70 70),(R Z4953 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1871,(R (R Z6076 u40 40) u70 70),Z1871,Z1871⟩,⟨(R u56 Z2863 56),(R (R Z6930 u70 70) u118 118),(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3706,(R (R Z7541 u44 44) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4072 u76 76),Z7740,(R u65 Z126 65)⟩,⟨Z1037,Z5147,Z1037,Z1037⟩,⟨(R Z2158 u44 44),(R Z6474 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3100,(R Z7083 u88 88),Z3100,Z3100⟩⟩,⟨⟨Z359,Z4488,(R (R Z7848 u44 44) u118 118),Z359⟩,⟨Z1376,Z5457,Z1376,Z1376⟩,⟨Z2338,(R Z6723 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R (R Z7315 u44 44) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4813 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5732,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6843 u44 44),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3547,(R Z7475 u85 85),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4978 u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1961 102),(R Z6152 u44 44),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2946 113),(R (R (R Z6952 u40 40) u70 70) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,(R (R Z7557 u44 44) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4144,(R Z7762 u44 44),(R u36 Z160 36)⟩,⟨Z1188,Z5221,Z1188,Z1188⟩,⟨Z2176,Z6568,Z2176,Z2176⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4668,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5516 u90 90),Z1401,Z1401⟩,⟨Z2367,Z6744,Z2367,Z2367⟩,⟨Z3327,(R (R Z7380 u40 40) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z621 15),Z4852,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5868,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2655 36),(R (R Z6867 u40 40) u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3591,(R Z7495 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),(R Z5029 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2010,(R Z6282 u116 116),Z2010,Z2010⟩,⟨Z2978,(R (R Z6980 u70 70) u118 118),Z2978,Z2978⟩,⟨Z3830,(R Z7595 u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z7656,(R u65 Z24 65)⟩,⟨Z948,Z5090,Z948,Z948⟩,⟨Z2108,(R Z6366 u88 88),Z2108,Z2108⟩,⟨(R Z3016 u90 90),(R (R (R Z7028 u44 44) u70 70) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4327,(R (R Z7794 u116 116) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1277,Z5263,Z1277,Z1277⟩,⟨Z2219,(R Z6656 u44 44),Z2219,Z2219⟩,⟨(R (R Z3200 u30 30) u64 64),(R (R Z7153 u40 40) u44 44),(R (R Z3200 u30 30) u64 64),(R (R Z3200 u30 30) u64 64)⟩⟩,⟨⟨Z472,(R Z4754 u90 90),Z472,Z472⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5566 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R Z6794 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,(R (R Z7405 u85 85) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z689,(R Z4920 u76 76),Z689,Z689⟩,⟨(R Z1813 u100 100),Z6016,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6895 u70 70),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3665,(R Z7527 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z3996 u90 90),(R (R Z7679 u44 44) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z980,(R Z5114 u90 90),Z980,Z980⟩,⟨Z2135,Z6420,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R (R Z7068 u85 85) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4413 u90 90),(R (R Z7835 u44 44) u118 118),(R u79 Z331 79)⟩,⟨Z1341,(R Z5426 u90 90),Z1341,Z1341⟩,⟨Z2295,(R (R Z6702 u116 116) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z7171 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4778,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5607,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2535 113),(R Z6816 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R (R Z7450 u85 85) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z731 15),(R Z4959 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R (R Z6092 u70 70) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R Z6937 u70 70) u85 85),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨Z3719,(R Z7545 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4080 u76 76),(R (R Z7749 u40 40) u44 44),(R u65 Z130 65)⟩,⟨Z1129,Z5176,Z1129,Z1129⟩,⟨Z2164,(R Z6488 u118 118),Z2164,Z2164⟩,⟨Z3110,(R (R Z7088 u40 40) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z377 u40 40),Z4524,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1388,Z5463,Z1388,Z1388⟩,⟨Z2344,(R (R Z6729 u70 70) u118 118),Z2344,Z2344⟩,⟨(R u127 Z3291 127),(R Z7319 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z568,(R Z4820 u90 90),Z568,Z568⟩,⟨Z1623,Z5738,Z1623,Z1623⟩,⟨(R u49 Z2597 49),Z6847,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R (R (R Z7480 u44 44) u85 85) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z753 79),(R Z4989 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6168,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2955 113),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3769,(R (R Z7561 u88 88) u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z179,Z4184,(R (R Z7766 u116 116) u118 118),Z179⟩,⟨(R u56 Z1192 56),(R Z5227 u90 90),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2180,Z6588,Z2180,Z2180⟩,⟨(R u127 Z3151 127),Z7117,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1405,(R Z5524 u90 90),Z1405,Z1405⟩,⟨(R u102 Z2382 102),(R Z6765 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3375,Z7387,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z632 15),Z4858,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1712,(R Z5956 u70 70),Z1712,Z1712⟩,⟨(R u36 Z2661 36),(R Z6871 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3614,(R Z7500 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z787 79),(R Z5042 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2025,Z6292,Z2025,Z2025⟩,⟨Z2984,(R (R Z6998 u70 70) u116 116),Z2984,Z2984⟩,⟨Z3845,(R Z7617 u40 40),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,Z7661,(R u65 Z32 65)⟩,⟨Z952,Z5096,Z952,Z952⟩,⟨Z2113,(R (R Z6376 u40 40) u88 88),Z2113,Z2113⟩,⟨(R u63 Z3023 63),(R Z7033 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4371 u90 90),(R (R Z7810 u44 44) u118 118),(R Z269 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5293,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2229,Z6672,Z2229,Z2229⟩,⟨(R u94 Z3210 94),(R Z7158 u44 44),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z478,Z4760,Z478,Z478⟩,⟨(R Z1468 u30 30),(R Z5572 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2516 49),(R (R Z6799 u40 40) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3454,(R (R (R Z7409 u85 85) u88 88) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R Z695 u30 30),(R Z4925 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1821 36),(R Z6024 u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),(R (R Z6899 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R (R Z7532 u40 40) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R (R Z7685 u116 116) u118 118),(R u1 Z91 1)⟩,⟨Z990,Z5125,Z990,Z990⟩,⟨Z2143,(R Z6440 u116 116),Z2143,Z2143⟩,⟨Z3071,(R Z7074 u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4428,Z7839,(R u79 Z341 79)⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨Z2312,(R Z6712 u118 118),Z2312,Z2312⟩,⟨(R u127 Z3252 127),(R (R Z7305 u85 85) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4800,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1542 94),Z5641,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2542 49),(R Z6822 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R (R Z7458 u85 85) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4966 u76 76) u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1901 102),(R Z6114 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z6943 u70 70) u85 85) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3737,(R (R (R Z7549 u40 40) u88 88) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z147,(R Z4115 u76 76),(R Z7754 u44 44),Z147⟩,⟨Z1142,Z5186,Z1142,Z1142⟩,⟨Z2168,(R Z6544 u40 40),Z2168,Z2168⟩,⟨(R Z3119 u116 116),(R (R Z7092 u88 88) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z397,Z4532,Z397,Z397⟩,⟨Z1393,Z5493,Z1393,Z1393⟩,⟨(R u48 Z2349 48),(R Z6734 u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,Z7353,Z3317,Z3317⟩⟩,⟨⟨(R Z587 u44 44),Z4827,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1644 94),Z5746,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2632 113),(R Z6854 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R (R Z7484 u85 85) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z4997 u76 76),Z758,Z758⟩,⟨Z1990,Z6248,Z1990,Z1990⟩,⟨Z2965,(R Z6972 u70 70),Z2965,Z2965⟩,⟨Z3810,(R (R Z7565 u88 88) u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4199 u90 90),(R (R Z7777 u40 40) u44 44),(R (R Z192 u76 76) u100 100)⟩,⟨(R u56 Z1202 56),(R Z5234 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2184,(R Z6596 u118 118),Z2184,Z2184⟩,⟨(R u127 Z3162 127),(R Z7132 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4736 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5530 u90 90),Z1409,Z1409⟩,⟨(R u102 Z2394 102),(R Z6774 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3392,(R Z7391 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z646 79),Z4897,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1756 102),(R Z5972 u85 85),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2667 36),(R (R Z6875 u44 44) u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3618,(R (R Z7505 u40 40) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z2060 102),(R Z6316 u85 85),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2990,(R (R Z7006 u70 70) u116 116),Z2990,Z2990⟩,⟨Z3854,(R Z7631 u116 116),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35490 ok35490)
