import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s21352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449552) (lf 57349) (lf 57349)) (node (lf 8633913991695749628042) (lf 1004417077119418404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 8117333094534983532580) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 11611119755) (lf 116559507521576) (lf 11611119755) (lf 11611119755)) (node (lf 9076653869361651925142) (lf 891820484734795844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890978005) (lf 936839989206581286) (lf 123709890978005) (lf 123709890978005)) (lf 3457297)) (node (node (lf 101165808402580) (lf 8855419035764380090414) (lf 101165808402580) (lf 101165808402580)) (node (lf 1630279) (lf 7248609375) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 990893079266000952) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 1351717) (lf 9150548947436481200212) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 936823496532164616) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 108858631192646) (lf 16846315731) (lf 16846315731)) (lf 15033983072))) (node (node (node (lf 1204363) (lf 1008926169741606928) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 105014501408806) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 9002857874867945439268) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606779068)) (node (node (lf 5435957257) (lf 95669054717996) (lf 5435957257) (lf 5435957257)) (node (lf 11584825526706189451290) (lf 909835989198389318) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 778327) (lf 9002857878166480322602) (lf 778327) (lf 778327)) (lf 3211559)) (node (node (lf 1286173) (lf 138550948364346) (lf 1286173) (lf 1286173)) (node (lf 7047012421) (lf 6936714436824497684488) (lf 7047012421) (lf 7047012421)) (node (lf 7315742795) (lf 891816087292264508) (lf 7315742795) (lf 7315742795)) (lf 3244397)) (node (node (lf 127005338443943) (lf 9150593986731289870426) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 747678908983590932) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 7248609368) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008923977362178134))) (node (node (node (lf 1220741) (lf 8855220867485170778140) (lf 1220741) (lf 1220741)) (node (lf 7583686697) (lf 1004410480989077554) (lf 7583686697) (lf 7583686697)) (node (lf 6510288983) (lf 936838889694953508) (lf 6510288983) (lf 6510288983)) (lf 2056415)) (node (node (lf 7748434236364146507923) (lf 9297996777246626889772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 111063493050442) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 846774593460338738) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 10551960966120767406094) (lf 136354475212896) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7047094281) (lf 7231889363602151653384) (lf 7047094281) (lf 7047094281)) (node (lf 7449927759) (lf 9003002003250161090620) (lf 7449927759) (lf 7449927759)) (lf 3219847)) (node (node (lf 7046766631) (lf 891787499385962504) (lf 7046766631) (lf 7046766631)) (node (lf 102158438020456222074355730) (lf 882786896731209748) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577781975) (lf 774711497837576208))) (node (node (node (lf 13355901063) (lf 8043744272225569259548) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 105015709204536) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 828753596807315494) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056881)) (node (node (lf 1499287) (lf 100067235512366) (lf 1499287) (lf 1499287)) (node (lf 499769) (lf 122609640210514) (lf 499769) (lf 499769)) (node (lf 8929278100447367282850) (lf 7305793459875714990136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260747)) (node (node (lf 270365) (lf 9298113889528636407886) (lf 270365) (lf 270365)) (node (lf 1712331) (lf 846751503716155400) (lf 1712331) (lf 1712331)) (node (lf 140753663541456) (lf 945863681135755332) (lf 140753663541456) (lf 140753663541456)) (lf 131952334995472)) (node (node (lf 92919873962120) (lf 81370236518420) (lf 92919873962120) (lf 92919873962120)) (node (lf 48933972369477) (lf 9003001981259928535060) (lf 48933972369477) (lf 48933972369477)) (lf 1153058410315284664) (lf 1135001672419213328)))) (node (node (node (node (lf 548869) (lf 963883575726948368) (lf 548869) (lf 548869)) (node (lf 7315234859) (lf 90166933577764) (lf 7315234859) (lf 7315234859)) (node (lf 134705007206611) (lf 801730900873592868) (lf 134705007206611) (lf 134705007206611)) (lf 68727329366077)) (node (node (lf 1417373) (lf 8265069178910537269288) (lf 1417373) (lf 1417373)) (node (lf 3825655849) (lf 945863680263340100) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 91266445148198) (lf 139103053766869) (lf 139103053766869)) (lf 3375389)) (node (node (lf 3959660571) (lf 9150666020136072118318) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 134155384815720) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 101162318364728) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 9298140914424935563348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 74773770731528) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1098987168515031110) (lf 2007157) (lf 2007157)) (lf 1008919577168183374))) (node (node (node (lf 7158066364012550996100) (lf 1117015860944044048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 882810541734133802) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 882795692824231972) (lf 48934106587207) (lf 48934106587207)) (lf 1056879)) (node (node (lf 5570207763) (lf 9150368781461153497132) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 1004418178912763974) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 882798992701292586) (lf 1827031) (lf 1827031)) (lf 3195179)) (node (node (lf 121506572230805) (lf 119860995244116) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436399625) (lf 738665111585325064) (lf 5436399625) (lf 5436399625)) (node (lf 16846250187) (lf 9002920938456868274236) (lf 16846250187) (lf 16846250187)) (lf 3482023)) (node (node (lf 100617059360903) (lf 9298276025712291807322) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 828743701202665492) (lf 62128917192721) (lf 62128917192721)) (lf 1135043461982748884) (lf 1080983768276009050))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (node (lf 368657) (lf 936853737799548978) (lf 368657) (lf 368657)) (node (lf 66526963769429) (lf 90166933520420) (lf 66526963769429) (lf 66526963769429)) (lf 2023615)) (node (node (lf 1243039678521843730) (lf 9150539918246993887276) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 139100906021037) (lf 945870283775557712) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 9002947954557074407474) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 1826977) (lf 138555109113976) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 765686710691774472) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194287) (lf 7674737355146901635140) (lf 16175194287) (lf 16175194287)) (lf 3506557)) (node (node (lf 7046766629) (lf 105012487979016) (lf 7046766629) (lf 7046766629)) (node (lf 133605361361107) (lf 9002893894868871446548) (lf 133605361361107) (lf 133605361361107)) (lf 2039929) (lf 954855485616750608))) (node (node (node (lf 11342520455) (lf 9150593952646429409308) (lf 11342520455) (lf 11342520455)) (node (lf 1089973376418857106) (lf 101162049855544) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 846767995316830246) (lf 1810525) (lf 1810525)) (lf 17249050849)) (node (node (lf 12282159239) (lf 123156980039726) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 120952655151192) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 882806689014251576) (lf 7047258181) (lf 7047258181)) (lf 3490127)) (node (node (lf 794657) (lf 9150548944137946316878) (lf 794657) (lf 794657)) (node (lf 14832771269) (lf 7674728314962298044424) (lf 14832771269) (lf 14832771269)) (node (lf 140753663541456) (lf 107759388000324) (lf 140753663541456) (lf 140753663541456)) (lf 1116999920441557020)) (node (node (lf 90068884478223274941366282) (lf 81370840555540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 7231871364596804927524) (lf 64327672045651) (lf 64327672045651)) (lf 8389615707) (lf 1008901980485435408)))) (node (node (node (node (lf 1106053) (lf 981901273039798288) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 1004406082137194534) (lf 7315234853) (lf 7315234853)) (node (lf 134704470319253) (lf 7231970443788607258660) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672121417788)) (node (node (lf 5301739535) (lf 8855392010868080934952) (lf 5301739535) (lf 5301739535)) (node (lf 12416639145) (lf 990899676537126980) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 7453313361573549899818) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 10537361547) (lf 123157516910646) (lf 10537361547) (lf 10537361547)) (node (lf 127008023044231) (lf 6936642379230459625480) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 882808886963765308) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 8412490009117514285188) (lf 9298239993616737894484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092566125265038) (lf 9003001974662858768392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028083) (lf 1098992666073170000) (lf 139104933028083) (lf 139104933028083)) (lf 981901277938794580))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 1004423674591936554) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211661586583) (lf 891802892078989348) (lf 118211661586583) (lf 118211661586583)) (lf 14093889000144529899614)) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 108864469794886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 936842188229836842) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162419)) (node (node (lf 12684894365) (lf 123159664394326) (lf 12684894365) (lf 12684894365)) (node (lf 5973352517) (lf 6272640657369000624136) (lf 5973352517) (lf 5973352517)) (node (lf 110016824881924623630630956) (lf 9002947960054632546364) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342709)) (node (node (lf 8486322021408760414342) (lf 9298276037806919712880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131956429430990) (lf 7674692292762348781588) (lf 131956429430990) (lf 131956429430990)) (lf 8121147447) (lf 1117015865977405536))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (node (lf 7583637521) (lf 122607492726834) (lf 7583637521) (lf 7583637521)) (node (lf 67626206978123) (lf 990882085223497764) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 14295408787) (lf 9150548925446248644652) (lf 14295408787) (lf 14295408787)) (node (lf 138551150198956) (lf 114362027933776) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876131) (lf 1098976173398622258) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 1826971) (lf 9150593966940080570422) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 828737104132898824) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 9002902928456405270596) (lf 16040911023) (lf 16040911023)) (lf 3506559)) (node (node (lf 3825541129) (lf 105012488110088) (lf 3825541129) (lf 3825541129)) (node (lf 133605361344659) (lf 945837291514511380) (lf 133605361344659) (lf 133605361344659)) (lf 66527500640313) (lf 1134999473395925008))) (node (node (node (lf 5033517067) (lf 6420241649148895789096) (lf 5033517067) (lf 5033517067)) (node (lf 11437512781245968695318) (lf 1004417078730031164) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718605909) (lf 7305793449980110340134) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 12416376981) (lf 8043618181331607306286) (lf 12416376981) (lf 12416376981)) (node (lf 1630403) (lf 7248535640) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 891813888269008952) (lf 7315693605) (lf 7315693605)) (lf 3359063)) (node (node (lf 303139) (lf 9298140911126400680014) (lf 303139) (lf 303139)) (node (lf 120960239354052) (lf 882780301003620360) (lf 120960239354052) (lf 120960239354052)) (node (lf 7852679219) (lf 107759388131396) (lf 7852679219) (lf 7852679219)) (lf 1080958476085461027)) (node (node (lf 129204361732267) (lf 1099000914557960212) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 8117315080136474017828) (lf 64327135158293) (lf 64327135158293)) (lf 16980599019) (lf 12482723856)))) (node (node (node (node (lf 1597573) (lf 981902372551442448) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 1004418176765280294) (lf 11611234469) (lf 11611234469)) (node (lf 134704470204565) (lf 846766895805202468) (lf 134704470204565) (lf 134704470204565)) (lf 141304224719037)) (node (node (lf 11745222791) (lf 9150593959243499175976) (lf 11745222791) (lf 11745222791)) (node (lf 136351858475176) (lf 122608700686404) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 7674692304856976687146) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3260709)) (node (node (lf 14698111123) (lf 117660227125306) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 666607518621007880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 9002893916859104002108) (lf 66528037642281) (lf 66528037642281)) (lf 3342691)) (node (node (lf 88859811084653856798556166) (lf 9298140915524447191126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 7231862348601457147924) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 1098993765584666706) (lf 139104933028053) (lf 139104933028053)) (lf 1080980466318344227))) (node (node (node (lf 1122437) (lf 8043555121041219354652) (lf 1122437) (lf 1122437)) (node (lf 385069) (lf 122606955888682) (lf 385069) (lf 385069)) (node (lf 1108007568553853078) (lf 8117477209723059650596) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105567)) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 122608834936902) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976714698912) (lf 93465736970282) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408183)) (node (node (lf 14832607389) (lf 123159932829786) (lf 14832607389) (lf 14832607389)) (node (lf 5973254153) (lf 747672311913824264) (lf 5973254153) (lf 5973254153)) (node (lf 13429788193594314358828) (lf 103361073053756) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3449251)) (node (node (lf 22542605918217) (lf 882810539452432392) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026216531) (lf 9002857866071852417044) (lf 63228026216531) (lf 63228026216531)) (lf 16712130775) (lf 981870486713761808))) (node (node (node (lf 13355786375) (lf 8265096193911231774748) (lf 13355786375) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 1004410481391730744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439179) (lf 765703203097755686) (lf 121510733439179) (lf 121510733439179)) (lf 8658034801)) (node (node (lf 954848892909928580) (lf 9150593961442522431532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150084252) (lf 1099000918584492112) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892515) (lf 846777890921480248) (lf 1892515) (lf 1892515)) (lf 3260741)) (node (node (lf 1564815) (lf 8043735292514105196622) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 7453331357280361742344) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695761) (lf 936856481880997956) (lf 62129722695761) (lf 62129722695761)) (lf 1597456)) (node (node (lf 92919941079177) (lf 1004406080929234964) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929206032956583854226) (lf 990873288056700948) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905775554745) (lf 981879282806915088))) (node (node (node (lf 1663115) (lf 7822203205952626606120) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 103361073111100) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 891803991590617126) (lf 53332555767837) (lf 53332555767837)) (lf 3285391)) (node (node (lf 12416360585) (lf 8265105211006091182126) (lf 12416360585) (lf 12416360585)) (node (lf 11953940565910645915652) (lf 122610311299164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 936849884811231288) (lf 16443547845) (lf 16443547845)) (lf 3539287)) (node (node (lf 1351843) (lf 9150666037728258162766) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 891787499989942280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 936857581124190278) (lf 16443662547) (lf 16443662547)) (lf 1080971124630487086)) (node (node (lf 6862972516324592599178) (lf 1004410480049553444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610181) (lf 7231889378995314442276) (lf 64327403610181) (lf 64327403610181)) (lf 16846315707) (lf 14630469648))))) (node (node (node (node (node (lf 90117) (lf 954863182198259728) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 1004418176631062564) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 765702103586127908) (lf 64327672045589) (lf 64327672045589)) (lf 68727732019293)) (node (node (lf 1286283) (lf 131952670539816) (lf 1286283) (lf 1286283)) (node (lf 9076653869361651826838) (lf 1004411581708681284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 9002947947960004640806) (lf 15101305051) (lf 15101305051)) (lf 3277077)) (node (node (lf 101165137297544) (lf 9298140893534214635566) (lf 101165137297544) (lf 101165137297544)) (node (lf 5839118407) (lf 14966161512) (lf 5839118407) (lf 5839118407)) (node (lf 7047274567) (lf 101162049798200) (lf 7047274567) (lf 7047274567)) (lf 3244381)) (node (node (lf 10773096719422698307588) (lf 8265123246295321624660) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 131405666967695) (lf 9002947931467330224136) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 108858899628102) (lf 16846315699) (lf 16846315699)) (lf 16107044931))) (node (node (node (lf 1597579) (lf 1117012562409111568) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 122606687453222) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 7305793448880598712356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548161054572732)) (node (node (lf 10035389081661512728584) (lf 8043564137036567134252) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11585104750433446281242) (lf 1004413780866187334) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778319) (lf 7305793452179133595690) (lf 778319) (lf 778319)) (lf 3227943)) (node (node (lf 51131384569877) (lf 131955220676686) (lf 51131384569877) (lf 51131384569877)) (node (lf 4765294601) (lf 7231862342004387381256) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 891816087560699964) (lf 7315742763) (lf 7315742763)) (lf 3309933)) (node (node (lf 100616656707719) (lf 9298167939321234718810) (lf 100616656707719) (lf 100616656707719)) (node (lf 7584096337) (lf 7231952420594004721684) (lf 7584096337) (lf 7584096337)) (node (lf 1135043461982863572) (lf 134148204068952) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1080981569252753494))) (node (node (node (lf 1351813) (lf 100066027552796) (lf 1351813) (lf 1351813)) (node (lf 385041) (lf 891817741525762098) (lf 385041) (lf 385041)) (node (lf 66526963769431) (lf 945846087607533604) (lf 66526963769431) (lf 66526963769431)) (lf 2056383)) (node (node (lf 1220629) (lf 8855364991469339918380) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 111057654505546) (lf 8389107757) (lf 8389107757)) (node (lf 876645) (lf 882803389405626418) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 1319067) (lf 138553498501216) (lf 1319067) (lf 1319067)) (node (lf 7047159817) (lf 7305676339897124077576) (lf 7047159817) (lf 7047159817)) (node (lf 16175194347) (lf 103361341620284) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 57727112241161) (lf 1004411577682149384) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 8117450179329202356244) (lf 120410953392339) (lf 120410953392339)) (lf 16577781943) (lf 783718697226534928))) (node (node (node (lf 13356032135) (lf 8265123215508996046876) (lf 13356032135) (lf 13356032135)) (node (lf 837769598262853778) (lf 101161445818424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 828753597881057318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056865)) (node (node (lf 1761431) (lf 102266258800686) (lf 1761431) (lf 1761431)) (node (lf 1441222253529727008) (lf 115461539594322) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1876069) (lf 7674728341350577111096) (lf 1876069) (lf 1876069)) (lf 3359055)) (node (node (lf 6509830173) (lf 8043744299713359953998) (lf 6509830173) (lf 6509830173)) (node (lf 14832722117) (lf 846751503984590856) (lf 14832722117) (lf 14832722117)) (node (lf 17181843694) (lf 9002956971651933814852) (lf 17181843694) (lf 17181843694)) (lf 131954482479120)) (node (node (lf 101166412513416) (lf 122605479329812) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327403610195) (lf 1098959680724336660) (lf 64327403610195) (lf 64327403610195)) (lf 136905708437688) (lf 11677319184)))) (node (node (node (node (lf 90119) (lf 1008919572671741968) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 105014367191076) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785941) (lf 828752497295687716) (lf 121510330785941) (lf 121510330785941)) (lf 68727329235005)) (node (node (lf 94568470102148) (lf 8855364989270316662824) (lf 94568470102148) (lf 94568470102148)) (node (lf 8120639543) (lf 1004418178778546244) (lf 8120639543) (lf 8120639543)) (node (lf 16980353243) (lf 91266713714726) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 6107144219) (lf 9298239972726016966702) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 134153237332076) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 7305793462074738245692) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 9150593983432754987092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092566125297862) (lf 74774039166984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 114356189331536) (lf 68727597867093) (lf 68727597867093)) (lf 1008919579315667022))) (node (node (node (lf 1089541) (lf 1135030259721961488) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 1004410480452206634) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 8117450188125295378468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056863)) (node (node (lf 3422773267) (lf 9297942734051098345516) (lf 3422773267) (lf 3422773267)) (node (lf 138001394393259) (lf 108858027212870) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 891806191687614506) (lf 1827023) (lf 1827023)) (lf 3326251)) (node (node (lf 12684861595) (lf 123159530176596) (lf 12684861595) (lf 12684861595)) (node (lf 7047159879) (lf 8117306057544056471560) (lf 7047159879) (lf 7047159879)) (node (lf 15772246187) (lf 936852082492309564) (lf 15772246187) (lf 15772246187)) (lf 3178869)) (node (node (lf 6715398561535624495238) (lf 9150666047623862812768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15101206735) (lf 828743702276407316) (lf 15101206735) (lf 15101206735)) (lf 8121147507) (lf 1117012567442522202))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (node (lf 925741) (lf 1004418177570586674) (lf 925741) (lf 925741)) (node (lf 8120901717) (lf 90167201955876) (lf 8120901717) (lf 8120901717)) (lf 1958111)) (node (node (lf 1243039678052057092) (lf 9298113870836938735660) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 139100906021021) (lf 1004418179583852624) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 945853784188928050) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 1269911) (lf 8855392018564662329398) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 7674647250169005228040) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 891820484265033796) (lf 16040943823) (lf 16040943823)) (lf 3359103)) (node (node (lf 31338833158153) (lf 74773166751752) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 891794095985967124) (lf 120410819158163) (lf 120410819158163)) (lf 66528306077785) (lf 1008898681950502928))) (node (node (node (lf 11342520453) (lf 9298167905236374257692) (lf 11342520453) (lf 11342520453)) (node (lf 8929061901273685835922) (lf 122607895412792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 8117414160427787976742) (lf 53332555817045) (lf 53332555817045)) (lf 17249018097)) (node (node (lf 14429642887) (lf 131953073193006) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 122610311200856) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 882806689282687032) (lf 7047258149) (lf 7047258149)) (lf 3162451)) (node (node (lf 1319069) (lf 9298122896727891165262) (lf 1319069) (lf 1319069)) (node (lf 1712325) (lf 7748515291257270468616) (lf 1712325) (lf 1712325)) (node (lf 17181843664) (lf 1098986069003272260) (lf 17181843664) (lf 17181843664)) (lf 1080956280485314600)) (node (node (lf 90068884532266470469812234) (lf 122605479460884) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 7305658340891777351716) (lf 51132995624981) (lf 51132995624981)) (lf 8389615675) (lf 1080959575597105168)))) (node (node (node (node (lf 1138821) (lf 1080980466318344208) (lf 1138821) (lf 1138821)) (node (lf 7315365933) (lf 1004410480183771174) (lf 7315365933) (lf 7315365933)) (node (lf 134705007206597) (lf 7305757420083579682852) (lf 134705007206597) (lf 134705007206597)) (lf 139105067245789)) (node (node (lf 5301985295) (lf 8265105207707556298792) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297257) (lf 1004423676336767044) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101304989) (lf 828755795830571050) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 12550643867) (lf 131953610063926) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 7231790284410349322248) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1108016365720617126) (lf 8117450201319434911804) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 1026913085091496068) (lf 8265123247394833252438) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092016033906830) (lf 74774039298056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320661) (lf 990907372917162066) (lf 136905641320661) (lf 136905641320661)) (lf 981901280086278228))) (node (node (node (lf 2483200005) (lf 7822176177757792567324) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 105014769811498) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 8117459195324550135844) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105595)) (node (node (lf 12013707411) (lf 119858310889516) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 108858631249990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 945849386142416938) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309875)) (node (node (lf 12684861589) (lf 131955757547606) (lf 12684861589) (lf 12684861589)) (node (lf 7047094341) (lf 6936723444023752441864) (lf 7047094341) (lf 7047094341)) (node (lf 13429734148749317144620) (lf 945859281747066940) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 1004384089891045384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 846758099712180244) (lf 1728595) (lf 1728595)) (lf 7986667575) (lf 1135043458626453624))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (node (lf 925713) (lf 105015306715186) (lf 925713) (lf 925713)) (node (lf 51133398212635) (lf 90167202086948) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569)) (node (node (lf 10537312389) (lf 8265123224305089069100) (lf 10537312389) (lf 10537312389)) (node (lf 138551150198940) (lf 114362027966544) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925351) (lf 1098976173398753330) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 1237135) (lf 9150666024534118629430) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 828737105206640648) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 909834882774548548) (lf 16040714415) (lf 16040714415)) (lf 94568939094032)) (node (node (lf 7046897705) (lf 74773770788872) (lf 7046897705) (lf 7046897705)) (node (lf 8929206034056162730178) (lf 8117513229723985657876) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 113643749955258445950943320) (lf 783720896249823248))) (node (node (node (lf 1171595) (lf 94569274638376) (lf 1171595) (lf 1171595)) (node (lf 11437512781245968597014) (lf 1004418178241675324) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398294557) (lf 882796792335859750) (lf 51133398294557) (lf 51133398294557)) (lf 3187075)) (node (node (lf 12416376969) (lf 8264979110216524578862) (lf 12416376969) (lf 12416376969)) (node (lf 1663171) (lf 134148203995224) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 909828285704781880) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 319523) (lf 8855446074954330406990) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9002893888271801679880) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 1098986069003403332) (lf 7718199347) (lf 7718199347)) (lf 1080958479508570156)) (node (node (lf 102815948431499) (lf 1004393987374891044) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133264076869) (lf 747687705076613156) (lf 51133264076869) (lf 51133264076869)) (lf 16980599003) (lf 13825064976)))) (node (node (node (node (lf 1138823) (lf 1008923970718318608) (lf 1138823) (lf 1138823)) (node (lf 12684992683) (lf 122606687289382) (lf 12684992683) (lf 12684992683)) (node (lf 1098999269653364932) (lf 8117414159328276348964) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664395965)) (node (node (lf 13892706439) (lf 9150666016837537234984) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 107764958199876) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8117414162626811232298) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 12550627467) (lf 123157785346106) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 6125057697579801018376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161833) (lf 7674737350748855124028) (lf 7584161833) (lf 7584161833)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 9150593984532266614870) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 7748371182666264117268) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205973) (lf 9003002015344788996178) (lf 136905641205973) (lf 136905641205973)) (lf 1117009268907638868))) (node (node (node (lf 10000343173) (lf 8855211860285916020764) (lf 10000343173) (lf 10000343173)) (node (lf 3154485265) (lf 1004403883919212594) (lf 3154485265) (lf 3154485265)) (node (lf 9076798001593970114710) (lf 909817291930681380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535)) (node (node (lf 12013756563) (lf 138550008840236) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 1099000917913403462) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 1098971775352274986) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424567)) (node (node (lf 8117414157133615939732) (lf 131956025983066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7046995977) (lf 747672312182259720) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 103361341489212) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 57727112241189) (lf 882780300131205128) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 7305793440084505690132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712130743) (lf 1008892084880637968))) (node (node (node (lf 11208351879) (lf 8855392004271011168284) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357025861650) (lf 1004411580903374904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139091) (lf 801731999043043366) (lf 138003542139091) (lf 138003542139091)) (lf 8658034785)) (node (node (lf 5838921751) (lf 9298167914032467279916) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 115455096979538) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 846777891995222072) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 1826959) (lf 8265096221399022469198) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 7674692286165279014920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 9002947964452679057476) (lf 7584194665) (lf 7584194665)) (lf 113260637044752)) (node (node (lf 101716168335497) (lf 1004410478975811604) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056095482002) (lf 81370840498196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141303956283577) (lf 1008900880973791248))) (node (node (node (lf 11476787339) (lf 8855220874082240544808) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 122608163848252) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 891803992664358950) (lf 68725987057693) (lf 68725987057693)) (lf 3318163)) (node (node (lf 12416458889) (lf 8855401021365870575662) (lf 12416458889) (lf 12416458889)) (node (lf 15369674949) (lf 122610311331932) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 9002947957855609290808) (lf 16443547813) (lf 16443547813)) (lf 3359067)) (node (node (lf 1368227) (lf 9298239990318203011150) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 891787500258377736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 9002947965552190685254) (lf 16443662515) (lf 16443662515)) (lf 13826023502)) (node (node (lf 8633913991695816810658) (lf 891817740586237988) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972254741) (lf 7305676355290286866468) (lf 48933972254741) (lf 48933972254741)) (lf 16846250203) (lf 15033171984))))) (node (node (node (node (node (lf 155653) (lf 1080966172666970128) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 122606553071652) (lf 3020251173) (lf 3020251173)) (node (lf 64327135043605) (lf 765702103854563364) (lf 64327135043605) (lf 64327135043605)) (lf 70926889492573)) (node (node (lf 1417355) (lf 136350717116456) (lf 1417355) (lf 1417355)) (node (lf 9076653868811560468630) (lf 909834889686761540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 945847187119161382) (lf 139103322218715) (lf 139103322218715)) (lf 3293461)) (node (node (lf 101165808402568) (lf 8855446057362144362542) (lf 101165808402568) (lf 101165808402568)) (node (lf 6912925767) (lf 134153237332072) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 101162318233656) (lf 7047274535) (lf 7047274535)) (lf 3277149)) (node (node (lf 10773348923201055662114) (lf 8855419056655101018196) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532717255) (lf 945830694444744712) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 1098987168514900038) (lf 16309182643) (lf 16309182643)) (lf 1080963977066709046))) (node (node (node (lf 1335443) (lf 1135026961187029008) (lf 1335443) (lf 1335443)) (node (lf 11142328842320922066958) (lf 1099000915765919782) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1098999269653250196) (lf 7674728330355460833316) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153060609204125884)) (node (node (lf 1204243) (lf 8264925065921484406828) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446215706) (lf 936857586962661446) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843423) (lf 882798991359115306) (lf 1843423) (lf 1843423)) (lf 3326247)) (node (node (lf 10478164998020239958042) (lf 136353267253326) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5973352519) (lf 7305649318299359805448) (lf 5973352519) (lf 5973352519)) (node (lf 7181262891) (lf 9002902924058358759484) (lf 7181262891) (lf 7181262891)) (lf 3342701)) (node (node (lf 127005875314855) (lf 9150666044325327929434) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223377) (lf 7674674278363839266836) (lf 6510223377) (lf 6510223377)) (node (lf 1117027414004498644) (lf 1098999263142936668) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1117010368419266646))) (node (node (node (lf 1613957) (lf 102265050841116) (lf 1613957) (lf 1613957)) (node (lf 925743) (lf 1004411580500721714) (lf 925743) (lf 925743)) (node (lf 8120901719) (lf 8117513238520078680100) (lf 8120901719) (lf 8120901719)) (lf 2023663)) (node (node (lf 1243008891726479364) (lf 8043735273822407524396) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8389107741) (lf 122609103339594) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 882803390747803698) (lf 942183) (lf 942183)) (lf 3522875)) (node (node (lf 1319063) (lf 136355548954736) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 7674611221371986198536) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1098981670956892220) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 3825541157) (lf 936853734980976648) (lf 3825541157) (lf 3825541157)) (node (lf 133605092925651) (lf 882786897804951572) (lf 133605092925651) (lf 133605092925651)) (lf 16577650871) (lf 11274616848))) (node (node (node (lf 7305658333200028598407) (lf 9150566931048665137180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322978) (lf 122607895248952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 7231970444888118886438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050873)) (node (node (lf 12282159251) (lf 113261375242286) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 122609640243282) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7748515317645549535288) (lf 7315726437) (lf 7315726437)) (lf 3440975)) (node (node (lf 270353) (lf 8265105228598277226574) (lf 270353) (lf 270353)) (node (lf 1663173) (lf 9002857859474782650376) (lf 1663173) (lf 1663173)) (node (lf 16175186128) (lf 990899676335767620) (lf 16175186128) (lf 16175186128)) (lf 954870333855924252)) (node (node (lf 101166412497032) (lf 990873288258060308) (lf 101166412497032) (lf 101166412497032)) (node (lf 48933972369429) (lf 6789149506826970382372) (lf 48933972369429) (lf 48933972369429)) (lf 140754200477880) (lf 954858784151683088)))) (node (node (node (node (lf 155655) (lf 1080977167783411728) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 1099000915631702052) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470319301) (lf 828752498369429540) (lf 134704470319301) (lf 134704470319301)) (lf 68726792364093)) (node (node (lf 1171471) (lf 8043735271623384268840) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 107758515585092) (lf 8120639529) (lf 8120639529)) (node (lf 15101305045) (lf 1098969576328986662) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 6107389979) (lf 116560447045686) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 134155384815724) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 7453367414664683094076) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 125905692598437) (lf 9298167936022699835476) (lf 125905692598437) (lf 125905692598437)) (node (lf 8191291231262545068174) (lf 1098953083654438920) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316500) (lf 114356457766992) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1080977171206242382))) (node (node (node (lf 1409359877) (lf 1117024657037197328) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 891817740988891178) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 882795693897973796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1007727)) (node (node (lf 5570453523) (lf 100067101294636) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 122608834773062) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 891806191956049962) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 10805813397) (lf 131955623329876) (lf 10805813397) (lf 10805813397)) (node (lf 5973270537) (lf 738665112659066888) (lf 5973270537) (lf 5973270537)) (node (lf 1126030764498567338) (lf 936852083566051388) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277173)) (node (node (lf 8486322024707362447522) (lf 9298240000213807661152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948559) (lf 9002839851673342902292) (lf 16174948559) (lf 16174948559)) (lf 8121147495) (lf 1080987066810892384))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (node (lf 335889) (lf 1004423675128807474) (lf 335889) (lf 335889)) (node (lf 8120967257) (lf 1098968476817227812) (lf 8120967257) (lf 8120967257)) (lf 1958079)) (node (node (lf 1243039678521843716) (lf 8265105209906579554348) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 139100905906333) (lf 122609505861712) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990885) (lf 990889780731117618) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 1269903) (lf 8043744286519220420662) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 801715506368626696) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 891820485338775620) (lf 16040943791) (lf 16040943791)) (lf 3383707)) (node (node (lf 57728185999397) (lf 122604674023432) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 891794097059708948) (lf 133605361377491) (lf 133605361377491)) (lf 66528306077753) (lf 1080956277062172688))) (node (node (node (lf 92368171745412) (lf 9298239962830412316700) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 1099000916973879352) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 846767996390572070) (lf 68725987057755) (lf 68725987057755)) (lf 17249018081)) (node (node (lf 14429905047) (lf 136351119769646) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 6980100184) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9002893914660080746552) (lf 7852630117) (lf 7852630117)) (lf 3227987)) (node (node (lf 15100813469) (lf 8265123242996786741326) (lf 15100813469) (lf 15100813469)) (node (lf 1810641) (lf 882780299661443080) (lf 1810641) (lf 1810641)) (node (lf 1990771) (lf 990899677409542212) (lf 1990771) (lf 1990771)) (lf 13087637548)) (node (node (lf 102816082665643) (lf 105013293449236) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 7674593222366639472676) (lf 64327135158341) (lf 64327135158341)) (lf 8255135803) (lf 1116988373152940048)))) (node (node (node (node (lf 1204357) (lf 1117009263874179088) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 1004411579695415334) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330671253) (lf 7453331372673524531236) (lf 121510330671253) (lf 121510330671253)) (lf 139105067245757)) (node (node (lf 11745222795) (lf 9150548923247225389096) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 107764958167108) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 828755797172748330) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 14698127515) (lf 136351656640566) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 7748299118475156291592) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 882808888037507132) (lf 8121032805) (lf 8121032805)) (lf 3539297)) (node (node (lf 1026915284114751620) (lf 8855419057754612645974) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 1098953083654569992) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 115455700959314) (lf 139104664576213) (lf 139104664576213)) (lf 1008922875703066708))) (node (node (node (lf 4630683653) (lf 9150341751067296202780) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 93465468461098) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 891802893152731172) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105591)) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 122608834904134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471083827036192) (lf 93465468403754) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326259)) (node (node (lf 14832345237) (lf 136353804124246) (lf 14832345237) (lf 14832345237)) (node (lf 5436383241) (lf 7231871349203642138632) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314407980) (lf 945859282820808764) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375481)) (node (node (lf 1384489) (lf 1004392885984198664) (lf 1384489) (lf 1384489)) (node (lf 50033618231379) (lf 8117414150532183326740) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803) (lf 10469212176))) (node (node (node (lf 10134560903) (lf 9297996768450533867548) (lf 10134560903) (lf 10134560903)) (node (lf 11216124825265393434640) (lf 122607492759602) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 104576584825608357357961242) (lf 1098968476817358884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 14295474325) (lf 9298140892434703007788) (lf 14295474325) (lf 14295474325)) (node (lf 1135011022429847708) (lf 122609506025552) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 7231970454783723536440) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 1564823) (lf 8043744288718243676218) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 7231970428395444469768) (lf 14698504331) (lf 14698504331)) (node (lf 8855513644349823500462) (lf 936856480538820676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107214061027344)) (node (node (lf 7046766601) (lf 122604674154504) (lf 7046766601) (lf 7046766601)) (node (lf 8043744303020015894674) (lf 945837292856688660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 113643749955258445950812216) (lf 11543085072))) (node (node (node (lf 1269899) (lf 8855211866882985787432) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 122608163684412) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 882796793409601574) (lf 68725718605853) (lf 68725718605853)) (lf 3219847)) (node (node (lf 10805747849) (lf 8855274920576303972398) (lf 10805747849) (lf 10805747849)) (node (lf 1728707) (lf 134155384815704) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 936849883469054008) (lf 7852564517) (lf 7852564517)) (lf 3473751)) (node (node (lf 352291) (lf 9150593980134220103758) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 7674737322161552801800) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1098986069003436100) (lf 16577896691) (lf 16577896691)) (lf 1080958476085649452)) (node (node (lf 129205167038635) (lf 846766896274964516) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672078421) (lf 747687705345048612) (lf 64327672078421) (lf 64327672078421)) (lf 16980598971) (lf 14227767312)))) (node (node (node (node (lf 1204359) (lf 1080981565829988368) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 1004423674323501094) (lf 12684992677) (lf 12684992677)) (node (lf 990909030104334484) (lf 846766896878944292) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153060609606975708)) (node (node (lf 13892968591) (lf 9298239969427482083368) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 122608700719172) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 846770195413827626) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 14698111115) (lf 131953878499386) (lf 14698111115) (lf 14698111115)) (node (lf 5436399685) (lf 6272631650169745866760) (lf 5436399685) (lf 5436399685)) (node (lf 108807751488355205487820840) (lf 891816086218522684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178861)) (node (node (lf 100617059377319) (lf 9298167937122211463254) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 738671708655091732) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664461525) (lf 120953259130968) (lf 139104664461525) (lf 139104664461525)) (lf 1135023667417153620))) (node (node (node (lf 11074084997) (lf 9297933718055750565916) (lf 11074084997) (lf 11074084997)) (node (lf 7583686701) (lf 1004406082942500914) (lf 7583686701) (lf 7583686701)) (node (lf 53332287348821) (lf 936838888352776228) (lf 53332287348821) (lf 53332287348821)) (lf 2056439)) (node (node (lf 14161240211) (lf 8855274919476792344620) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 936859785985917002) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005126304) (lf 828760193877082162) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522871)) (node (node (lf 778273) (lf 138553095848026) (lf 778273) (lf 778273)) (node (lf 7047159889) (lf 9002758780282980319240) (lf 7047159889) (lf 7047159889)) (node (lf 7584211023) (lf 1098981670956761148) (lf 7584211023) (lf 7584211023)) (lf 3539321)) (node (node (lf 3825541159) (lf 1004410478170505224) (lf 3825541159) (lf 3825541159)) (node (lf 102158438002440724053245970) (lf 7674728321559367811092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880279) (lf 1080949679992307728))) (node (node (node (lf 13355835527) (lf 9150539909450900865052) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 1004413779926663224) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 6936804525309719674918) (lf 121510733439131) (lf 121510733439131)) (lf 1056889)) (node (node (lf 1237139) (lf 9298239971626505338924) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 122609640079442) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 846777892263657528) (lf 1990851) (lf 1990851)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 8855392031758801862734) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027415749) (lf 846751502642413576) (lf 14027415749) (lf 14027415749)) (node (lf 7584194641) (lf 945863679793578052) (lf 7584194641) (lf 7584194641)) (lf 123156241842192)) (node (node (lf 101716168319113) (lf 1004411578487455764) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 81371108933652) (lf 1744981) (lf 1744981)) (lf 140754200477940) (lf 1080958476085461008))) (node (node (node (lf 11476885643) (lf 100066832859176) (lf 11476885643) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 1099000917242314812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 936839987864404006) (lf 68725718556701) (lf 68725718556701)) (lf 3350935)) (node (node (lf 828750302433935496) (lf 9150548926545760272430) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14295801989) (lf 1099000919389798492) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 945857082723811384) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 1400995) (lf 8043744303011894837332) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 936823495189987336) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 945864779305205830) (lf 16577880275) (lf 16577880275)) (lf 14362894422)) (node (node (lf 8633859947400709554314) (lf 1004411579561197604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 7674611236765148987428) (lf 64327403610133) (lf 64327403610133)) (lf 16846250171) (lf 16107044880))))) (node (node (node (node (node (lf 286725) (lf 954876376337989648) (lf 286725) (lf 286725)) (node (lf 4094009387) (lf 105014367158308) (lf 4094009387) (lf 4094009387)) (node (lf 121510330785989) (lf 801730899531415588) (lf 121510330785989) (lf 121510330785989)) (lf 68727329366109)) (node (node (lf 1286277) (lf 138549740404776) (lf 1286277) (lf 1286277)) (node (lf 1515577) (lf 1004417079266902084) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 990883183661350950) (lf 14832853205) (lf 14832853205)) (lf 3326229)) (node (node (lf 101165808386184) (lf 9150593962542034059310) (lf 101165808386184) (lf 101165808386184)) (node (lf 5839052807) (lf 134148204068959) (lf 5839052807) (lf 5839052807)) (node (lf 6912794663) (lf 1098979471933505592) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 9150566961834990714964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 990866690986934280) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 9003002008747719229510) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080966176089964602))) (node (node (node (lf 1597587) (lf 1080987063388209168) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 1004406082405629994) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 7748515306650433257508) (lf 1761367) (lf 1761367)) (lf 1056891)) (node (node (lf 3422724115) (lf 8855220876281263800364) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 1004417079401119814) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 882798992432857130) (lf 1827035) (lf 1827035)) (lf 3162411)) (node (node (lf 10537361557) (lf 138552290541646) (lf 10537361557) (lf 10537361557)) (node (lf 7047094343) (lf 7674584199774221926408) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 909830485801779260) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 127004935774343) (lf 9298239996915272777818) (lf 127004935774343) (lf 127004935774343)) (node (lf 7583965201) (lf 7748461254658811691028) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513980628) (lf 134148204101736) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1008926174237950042))) (node (node (node (lf 11074183301) (lf 113260167282716) (lf 11074183301) (lf 11074183301)) (node (lf 368681) (lf 909832140035276850) (lf 368681) (lf 368681)) (node (lf 6510288981) (lf 990882084149723172) (lf 6510288981) (lf 6510288981)) (lf 2023647)) (node (node (lf 10182981046450943836164) (lf 8265096202707324796972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570745373) (lf 122609103372362) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 9002893911361545863218) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1319055) (lf 138554572243056) (lf 1319055) (lf 1319055)) (node (lf 58829979607051) (lf 765686710423339016) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194319) (lf 1098981670956924988) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 2751766537) (lf 1004417075240370184) (lf 2751766537) (lf 2751766537)) (node (lf 118211795902611) (lf 882786898073387028) (lf 118211795902611) (lf 118211795902611)) (lf 9150697582724241866934) (lf 927833887449874448))) (node (node (node (lf 1122313) (lf 9298140883638609985564) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 1004423675531460664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 7674692302657953431590) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 14429642899) (lf 119858445107246) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 1099000918718709842) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 882806687940509752) (lf 7852597349) (lf 7852597349)) (lf 3457359)) (node (node (lf 6509830161) (lf 8855401038958056620110) (lf 6509830161) (lf 6509830161)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635)) (node (lf 140753663541456) (lf 107759119564868) (lf 140753663541456) (lf 140753663541456)) (lf 1008913529384468508)) (node (node (lf 1400875) (lf 1004423673115541524) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 6936723459416915230756) (lf 51132995625029) (lf 51132995625029)) (lf 140754200461496) (lf 963865983540641808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117005965339246608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094009381) (lf 1004403883113906214) (lf 4094009381) (lf 4094009381)) (node (lf 117112149942421) (lf 828752498637864996) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658288700)) (node (node (lf 3154255887) (lf 8265096200508301541416) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058262908968) (lf 122608700555332) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 139103322218709) (lf 6936804527508742930474) (lf 139103322218709) (lf 139103322218709)) (lf 3440927)) (node (node (lf 10537361555) (lf 117659958689846) (lf 10537361555) (lf 10537361555)) (node (lf 127007486173319) (lf 6124985639985762959368) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 7674728343549600366652) (lf 16577781927) (lf 16577781927)) (lf 3473761)) (node (node (lf 774711505958748292) (lf 9150666041026793046100) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8781650092566125297806) (lf 990866692060708872) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936101522781798484) (lf 1098992666073038928) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 963886881576763476))) (node (node (node (lf 2483101701) (lf 1135039055815114768) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 1004417077522071594) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164807) (lf 882795694166409252) (lf 135804116164807) (lf 135804116164807)) (lf 1007711)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 1004423676470984774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106389051217826615441096736) (lf 936842186887659562) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3244337)) (node (node (lf 121506840682645) (lf 138552693194836) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047012361) (lf 738665112927502344) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314408036) (lf 936852083834486844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309941)) (node (node (lf 8486285992611741450374) (lf 9298276029010826690656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16175079633) (lf 7231970434992514236436) (lf 16175079633) (lf 16175079633)) (lf 8121147479) (lf 1080987068958376032))) (node (node (node (lf 2617319431) (lf 131951865233436) (lf 2617319431) (lf 2617319431)) (node (lf 925737) (lf 105015306682418) (lf 925737) (lf 925737)) (node (lf 51133398278219) (lf 990882084955062308) (lf 51133398278219) (lf 51133398278219)) (lf 9445859000902036996286)) (node (node (lf 10537312403) (lf 8855401020266358947884) (lf 10537312403) (lf 10537312403)) (node (lf 103916332482716) (lf 990906280049344592) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876163) (lf 97863514914866) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 1564827) (lf 9150548930943806783542) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 7231952413996934955016) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 891820485607211076) (lf 16040911055) (lf 16040911055)) (lf 3408255)) (node (node (lf 57727112224777) (lf 1004423672310235144) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 9002947938064399990804) (lf 133605092909203) (lf 133605092909203)) (lf 66528305946681) (lf 1116985074618007568))) (node (node (node (lf 1138699) (lf 9298275991627431346204) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 1004410481660166204) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 9002857875967457067046) (lf 53332555816989) (lf 53332555816989)) (lf 17248952545)) (node (node (lf 10134659209) (lf 138550143057966) (lf 10134659209) (lf 10134659209)) (node (lf 1614019) (lf 14966128728) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 891813887195267128) (lf 7315693637) (lf 7315693637)) (lf 3277139)) (node (node (lf 1843361) (lf 9150566958536455831630) (lf 1843361) (lf 1843361)) (node (lf 1810629) (lf 882780300735184904) (lf 1810629) (lf 1810629)) (node (lf 7852679251) (lf 9003002007648207601732) (lf 7852679251) (lf 7852679251)) (lf 981891932693938220)) (node (node (lf 96218878664843) (lf 122605479493652) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 747687704002871332) (lf 46734814781461) (lf 46734814781461)) (lf 16980599027) (lf 12214255632)))) (node (node (node (node (lf 1335429) (lf 1135023662652096528) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 1004413778718703654) (lf 103915460059301) (lf 103915460059301)) (node (lf 134705007206549) (lf 7674692301558441803812) (lf 134705007206549) (lf 134705007206549)) (lf 141304224719069)) (node (node (lf 13892706443) (lf 8855446054063609479208) (lf 13892706443) (lf 13892706443)) (node (lf 16711622825) (lf 107759119622212) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 7231970447087142141994) (lf 16980353181) (lf 16980353181)) (lf 3227941)) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 666607517547266056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 882808888305942588) (lf 8121098345) (lf 8121098345)) (lf 3162467)) (node (node (lf 1368103) (lf 9150566962934502342742) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 1098953083654602760) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028069) (lf 115455969394770) (lf 139104933028069) (lf 139104933028069)) (lf 1008922877850550356))) (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 105014769844266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 891802893421166628) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105583)) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 108864469827654) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 93465736839210) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359031)) (node (node (lf 121508719730837) (lf 138552827412566) (lf 121508719730837) (lf 121508719730837)) (node (lf 7047159877) (lf 747672310840082440) (lf 7047159877) (lf 7047159877)) (node (lf 13429788191944845590572) (lf 990895278289256508) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424633)) (node (node (lf 2751782949) (lf 1004393985495842824) (lf 2751782949) (lf 2751782949)) (node (lf 63227757764691) (lf 846758100785922068) (lf 63227757764691) (lf 63227757764691)) (lf 16712130791) (lf 954848888546885648))) (node (node (node (lf 11208302727) (lf 8043735265026314502172) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1004406083345154104) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1098968476817391652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056893)) (node (node (lf 14295408773) (lf 8855446056262632734764) (lf 14295408773) (lf 14295408773)) (node (lf 1135011022429847708) (lf 1098992671106433104) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892547) (lf 7674692312553558081592) (lf 1892547) (lf 1892547)) (lf 3227973)) (node (node (lf 1826967) (lf 7896161339924160348238) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 7305757404690416893960) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 936856481612562500) (lf 1974385) (lf 1974385)) (lf 1335312)) (node (node (lf 101716168335525) (lf 105012488142856) (lf 101716168335525) (lf 101716168335525)) (node (lf 8929188018558074372242) (lf 9002956945263654748180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113643749955258445145505848) (lf 927836086473162768))) (node (node (node (lf 1400971) (lf 95668786282536) (lf 1400971) (lf 1400971)) (node (lf 135802102669491) (lf 1004423675799896124) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 882796793678037030) (lf 68725987057749) (lf 68725987057749)) (lf 3252619)) (node (node (lf 12416458901) (lf 8855392014166615818286) (lf 12416458901) (lf 12416458901)) (node (lf 1613893) (lf 120953259155548) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 936849884542795832) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 417827) (lf 9298167932724164952142) (lf 417827) (lf 417827)) (node (lf 61028331806795) (lf 891787498916200456) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846332147) (lf 936857580050448454) (lf 16846332147) (lf 16846332147)) (lf 11678277678)) (node (node (lf 102816082649227) (lf 882810541331480612) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076821) (lf 6936741473815424745508) (lf 51133264076821) (lf 51133264076821)) (lf 16846315739) (lf 14362001424)))) (node (node (node (node (lf 1597575) (lf 1117010363385823248) (lf 1597575) (lf 1597575)) (node (lf 103365704237220) (lf 105014501376038) (lf 103365704237220) (lf 103365704237220)) (node (lf 1098999269653364884) (lf 846766897147379748) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153060609606975676)) (node (node (lf 927837190347636870) (lf 9298275998224501112872) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33539064487963) (lf 1099000917779185732) (lf 33539064487963) (lf 33539064487963)) (node (lf 778331) (lf 846770195682263082) (lf 778331) (lf 778331)) (lf 3162407)) (node (node (lf 14698373275) (lf 136351925076026) (lf 14698373275) (lf 14698373275)) (node (lf 5973270597) (lf 6789140484234552836104) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 8117459208518689669180) (lf 1925227) (lf 1925227)) (lf 3195245)) (node (node (lf 96218610196615) (lf 8855446081551400173658) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 8117306064141126238228) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298276040563618513108) (lf 1098999263142838360) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1008923975214694486))) (node (node (node (lf 13221568645) (lf 95667980976156) (lf 13221568645) (lf 13221568645)) (node (lf 385065) (lf 882810542271004722) (lf 385065) (lf 385065)) (node (lf 5973401685) (lf 936838889426518052) (lf 5973401685) (lf 5973401685)) (lf 2056431)) (node (node (lf 14161436819) (lf 9150422824656682041388) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 111057050468426) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564843680) (lf 846774592386596914) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326265)) (node (node (lf 221207) (lf 131956428636256) (lf 221207) (lf 221207)) (node (lf 5973352457) (lf 6936741458422261956616) (lf 5973352457) (lf 5973352457)) (node (lf 7449960527) (lf 990895279094595644) (lf 7449960527) (lf 7449960527)) (lf 3187075)) (node (node (lf 2751782921) (lf 891817738707189768) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020455122562727954) (lf 7748515297854340235284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247) (lf 1134992876326060048))) (node (node (node (lf 11208417415) (lf 9298113862040845713436) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 1004418177973239864) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 7305739406784581795878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8657969249)) (node (node (lf 1237127) (lf 9298276000423524368428) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 115455701016658) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 9002857885863061717048) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 2214830097) (lf 9150539936938691559502) (lf 2214830097) (lf 2214830097)) (node (lf 14832771275) (lf 8117414143935113560072) (lf 14832771275) (lf 14832771275)) (node (lf 7584161873) (lf 8117513256112264724548) (lf 7584161873) (lf 7584161873)) (lf 123158389325840)) (node (node (lf 101166412513444) (lf 1004418175557320724) (lf 101166412513444) (lf 101166412513444)) (node (lf 51133264076883) (lf 1098959680724205588) (lf 51133264076883) (lf 51133264076883)) (lf 1153058410315284664) (lf 1116987273641295888))) (node (node (node (lf 13624500363) (lf 102265856147496) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 891820491177246788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861204) (lf 936839988938145830) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3375377)) (node (node (lf 87970997764232) (lf 8265123225404600696878) (lf 87970997764232) (lf 87970997764232)) (node (lf 1026937276495052932) (lf 12818677864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134155788124324) (lf 9002956965054864048184) (lf 134155788124324) (lf 134155788124324)) (lf 3490139)) (node (node (lf 1466531) (lf 8265105231896812109908) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 936823496263729160) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 990900775847395398) (lf 16577880243) (lf 16577880243)) (lf 14631329882)) (node (node (lf 8633913990596238000266) (lf 936853736860024868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 765702102512386084) (lf 64327672045637) (lf 64327672045637)) (lf 16846119099) (lf 16643981328))))))
set_option maxRecDepth 524288 in
private def p21352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c0c94e0b89f616826f2cde501951a1638386849bff010c0c74dfb80860652343c6c70d0d37ce02581908e4314443904def8cae0b8a6e8c4ed1ba137662f786650c9d373e03881e88d631cfc358410782f2011c0c94103820605140834dbd817e0f6a683c2f100ba027418d425f8052039412f8280997b00a4087815c8d5b1d34356468b8e161d1c3454a6181c604122f7c5f10bde13820c8c179032106be0bd81ae8e4305ec6de438f895602741c747118d9e19ee38987108cef150c32745e78b0a02fc1334531898e19ec29b44d780fa136426b84d30402045c014404d9a0601345a885e71816073c6ec8cbd19e6138c68285210422061c34b86770e4229842ad853094c329846828def1b9e341a530ca610bcf01345a884fd0ce5178e2f386350bc53766018802f1bfe339a65eccbd06ca339a67ece050d2d32f6026833b16a129866f784fe8ce70cec673406f8cee1c84299404d9a0a01343398c0b09fa01ba33cc4cf09920c5a339c04d1bde060427f86790ce51a86263867b8e3a1cfc38b46798a4237ca339c04d00f233ca026cdef1a0e013426884cf0ce6302c33d8ce7007e00a435081c90cf11a862b7857119fa02fc65e46798ce6302c3508ba9006637bc683817109c6062434c86790e5a19ec6738d0514c2163e30384030b1d1a863398c0b1bde341c02684d1099e19ec673803f005202cc65e857109c634146fd86a1016a33f46ec83e914c11a860b88185040608543508cd89bf719cc6fcc1c91815376634c86790e5a163c6e7c60714c30dbc680469f8a4214ca33dc673181600dc17381711bde341c271869f00762ea433d8dea8d3f19cc605803702e201346f78d0709c61344267802914c219ee36d867b0d3637ea339c04d1bde341c26884cf007a3414014869f0ab6080c27e8ce71a0a138c10e821919b2324c30485230a621c7439086730cee1ac436b82e71bd629845d48dcf016632f2530c2e71bd60be45d483ed016a33f236fc16b02011a7e02684d1099e00f401484fd19ce13245308a6506660c8467a8cef062e0c6404583811b82043c36f404d802237e434f8cd9009a13f4673803517520874350c1330115013634f8cd909a2132c5308a65009a324c10d8e0b03fd01366fc8c0b00ae31840dd8d0502e601646778503009a088c3508dd88d3f015c630817309c6383c60581bb1a0a1a7c10a81849c1f016467784fd1c1938060458127025a05726fcc05718c201646778df91c0238361908ce69c17015402980111c060aa40ae4e099b921c72703c6d71c0b1ccc3904e038262022a700c17309c613f460581bb031137e602c8cef0642339c6fc8dff89fa302a6fec223192537e6682869f80b233bc281805718c21a4c339869f009a05cc0dd819b04da060438b82e91bde138c27f832719ea37e4263852106ba33ca6fcc01d1a0e1344266857104ce32f26f7cdf909f6302c27c8ce7006e05c42718def1bf707240c44df989f201be0378ce69beb07240c34def9bde2ea427c8ce71a06134426784c914c229941998321067633d46778b5100b20c5c01d8381005203d40574def8d3619ec36d84fb181613e4673803705ce340c27182f908020ccc680836d19e91b7e0b5815c825f1714076828080df01bc6fc8cf280df340c6f7812f0daa19cc36f82e7099201bc011801b064233bc18b8373069a14846824def94c2299401a803117522d44218c0751bdd04be17384e3099201bc011801b025e341c27d8d051a06302c29083211bea33bc18b8373069a1b7c33986930e3a061c28d8532825f0b9c27182f907ba37ac1ff83ed1752340467e8dfb0046133401083d9023a0f5c264801b0026298453283170862025c0ae812f01b137e66fc8dfb99de0c846814df98992008c00d831706fa37de67a83331a0537ce68284fd181637d468184e3099201bc175836b19ea15646f985330e820d326fac20b00ee324a6f9c02300360dcc1ba831719dd37c62ad85329bdf01cc6f6c0f501de05726f5c4f3006a101417c4de989ea062a6f3c5c501da10da6f2c6990d071c9c3414de3875a37862a385669bbf152411a4ddd8be6118a29cc077011512fe25284be8a6b13442678127025a1a92261c539098614d22b5c0f701e205722b2c5650c6e15aa6edc5210a6d02be05880af02b937661048dd29baf05e40eb818e871f154c1c7423385be08ca312c4ab0aa60e4a311c6230c6618926dbc17f1b6d372e00480031b951aa6255838e8d4b36fc0ae467d8cfa1a92353c6a90d4d001e39f86de8003001c00085050331373e00380051b9d375639f86a69ba7001c001852303d1374630485368e37038c0ae46bf8cfa1afa377c6790ddd19d633a871a9b9f0a742b8825a9b9b13f46e24dcb8a420d323a0c6df0d531cfc38e46a18d420662117c2df045d1a8635087410d51372639f869e9b8f0bbc17f4dc582f206526e1c70f0d031ca43404dc181ce03ac01440e581d203940144dbf81be03740144dbd80c606c26ddc0b304cd16a631d863703de08ca2d1c5a9099a168a6dccdb907be0fcc6724db999ce0f9c67e4db7816615ec1334db586420cec19b8b768ef30cf468a418782e2061a3b1c63b0c66044c15847558eaa1de412187629b6715742af8d428eab091412987549b6318ec31c8daf80b6017c0ae4dad848a094c3f64dab808203626d4c16905c5) (ReplayFast.packedGroup 6 0x66c4a28249048622e474188ed123e15240f68e79029a0acc3198e509d2317ac152471b89521c6a6e7c66f1b9d3a3e39386ca910b1ffc124888511713a3606980cf00512216044888487970f2c014442d8de610b2745c22f046a15340ff4e898d3a1b72442c8850ffd39f60a980fc910b22142fc8e598cce090c72c493581260dea2fcc5f91289221644282d8922b17fc23348858bf2251442889491cfa0b4c2b287ff128211ec32a8163072a066c38682430de623b42a48e79013a249444281ed0462067448a8153029a068402d83171d0e24d472886350c6639dc21d4e8788823a1618185b301b610b2741c10908f63a060b18e609cff03841404e7d8bf2251473dc3af0ac917e612987fe84c317e408b8261056939e60f682329cef179c15a46898df61a22442c885049a1ffa73ac1471ce7054c07f4e7180ae06ba737c4910979373e0b68dce9cdb04542324e6b821611d422bc5e908ad1d2636387489cd30d3c2324e67823e17fc2324e65807a064a731c59d0c39398634581249cbf042c0924e5d8206038414c4e5b8e22066a72cce5111d9395e2b289449c9b01540364e4b821617a41da84549c7f15241194e2b8aa608ca713c21d1bfd38860e08b2c9c071bbc36c4e018bd211526f4c1530209373e24984bc8d571aac347471781a2040202ac05300aa05720a0c1410e2d1d4604180288e9f00f40c7474d8a9208c2362c6c50e291d2e05f858504d11d1e008801d01b11d1616f8e4a8e7f0104700425f85ba097a29ac0410a691ce616e8e268e670b7c710472d82f6393233bcbd11c7d163e276858e821b127c08645f18be219da394c2df1c551c1e17387068e2714946e746ff806637a2369c0391c0512ce01c806c830705c40c141e982ea07a20cdc49d096505ce0b9819a833305cc0cc434d85d60d320c4c171031106160b88184831705c40c5425b82ee096a17cc2e705f10ef617683bc87770bb41dd43c185da0f0222bc49f08ad0de625183788da31b4c36846c58da61b1235ec6d30d79050638981408d1b1c4c34646e98e261ba2363c7130dfd1a76363869c8d6b1b1c35a46e78e521b9a379c7390de51c9e3a387448dfb1d1c37e46c38e8e1b0a348c74d0d211bee3a686fa8de31d3437846e38e9a1b8a360c74d0d811ade3a686b68e331c9c39647058e4e1c12381c7330e051abe39986ae898f1cfc263400f8e7e003a375c73f0dd518c63a786308e2f1d4431846918e9618c2263c717098d1a3e38c84c682831a440a046718d1e0502007c671001d115624f845488571284215442d894210b21bdc4a306f50d2e175834a86930bac1a443bf85da0efa258c49d096112be24e84ae9c8b05a47224b9b85b62e6a17fc2ef05fd37762538ddc9c5f18fc7174e2d82f638b270bc4a91c2d38c617a8e309bf705e46fd4dff82f237fa0f5c52503d536f62c28dbc9bd70b9c6f5467980b219e26efc2df1bbd375e0238dd684630b7c118423785be08da0c9c1790325063e0bc818e872712ac1c941f982fa07e20fec17d03f907ee0be81fa88bf129c22f435b85e60d6a6ddc17f1b750e36255838c871712ac1c5439189560e4213fc2dd04fd0a0e16e8282850b0b7414242b585b60ad2157c2db055d0ab616d82ac836305ec0d841b382f606ca0ffc17d03fd098e0bf826284cf05fc13343db85ea0f6a1eac2f507a906ae0bd81aa86330bc418c443b895210ea21cc4a9087110de254843685030b7414045a9812a16a2135c17f04d509960bf826484d305fc134420182fa080218bc2f1062d0c4e1788312862b0bc418a43d985ea0f62219c4a9086510d625484348977129425d4467894e119a231c4a708c51186253846088cb129c23244b9894a12e225bc4a5096d12f625284bc86370bc418d4e47852a391a1e9c2f507a5388e0be8e229cab13ec0834e0f82f2383a6f3c4a91bcd179e0bf85e6825f0b740974e5389aa168237bc7130ded1aee39c86ba9ca315242b141ad835606b400884c90325393e342872e9c9b016c72481ae9c97193c116815c8637018c288831a9c93026404a80289c8f0b742dd80e10501391624e866309612f465e883e307fa0fe45df4bd197a20fc41f68bc097a32f442028d5c87af0bd41eb4c2787e2357a2f6c5ed0f82092c3e645ed8492094c43a410d821a17b41da8454973717d41574b999736309c5cc83eb185512d624e84b485ff00fc17f45438a8a150c270427d85ba038413e4e43821e00a2720c70d0e6f1ce439b4df389fa37ca71fcbc91ad60f946b14e3d97c235bc1f78d9a9c7718d431e861c87af16141eb4e398cce187a1ebc0bf07ad0ac616d82b09c6f050c0a580fc8d571b1c3554e358292055c07e4e3382d6052c09d4e31816a0f62717c6370c4138b602b81b087a7129c25483d28a17143c285864e9c5707b4157425982ee0962622c3e507de2db25cfc2f5016a0f5a5cdcc4517360f9c5cf4c4588020fbc62245318a4605d410685308cef199c33b4e2985ea0f5a713c0e105050ace16d82b29c4b0b6c2fa82b29c4714ac03f81fe846b0b7c11a419582f213ec0ca4e218462387e2a8854d09c1387670e8d67065e352a70ec33b0646360270dc63d0c66179270ccb3b03822e4a70bc0e3086d38560a1814b01fd07ae0ba807103d5384e0bc821d1bf51c1e27782f88db71c1c36d4e118286052c0824e0f89fa)) (q (ReplayFast.packedGroup 6 0x7ec03f84eb143e3c0c55b8aa51542156429085330e4a1a740c381b5039e06ac4df46ab80fe07240fd414f801207ec03f84eb143e1aac4e289d1137206ac0da81870d2e38140a749d180fe287c7818a7e938b1aac00481fb00fe13ac4e28df503f601fc2758a1f1e061a5c702833306422a941b08a851be1271603f8a1f1e060c8455b46ab83f601fc50f8f03040607e43558205064228b2355ca1f145207ea004c0090c8707ec1088a368013287c03f81fb09d6190c0d581b500120612321c1fb005e00dc03f8a1f1e062712004c1fb006e1a5c7028009029f07ec03f84eb153637c429185210d55002603f81fb143e00bc01b8f030c86053c1b5836506de119400489c5938a26fa004c9d100fe287c78182dd05be015c0d984d50012148455083271579274650f807f1e062adc100c32715a5002634b8e050d26287c03f81fb005e0804019800909d605c426385710ae637c44f68b0b15c61044718407f93ae2bfc03f81fb09e2287c4e881ab036a061434b8e050a6e180416e82df00ae06cc28081711e062ac41748693098e13542648f070c7619242958a4f0ae22c142f285a093af287c0fd8203040a27da4e8c9d113ae287c7818ab113a20dac1948ad093ef07e451949d79e2a2a524e4c1c7030d01fe2918521146601fc56049c5943e3c0c78b832f064e0dac4e241fb943e07ec4e48a0b13ae3c3c54a49d7943e3c34326863b06d615845698aff13ae157c05087fc939307ec4e481fb143e3c0c50389fb13ee0dac19389fe9393287c78689c9152a3c641b28ac09393287c786864d0c76158c781855b0ffa3c3c1b589c9154a02844df4f198c9a287c7818159068a0e4c31d8563152a2ac44e8836b15a215741ba80a110192726197832b139106b60bd81ac9e2f26e453fc32f14fd07ee50f8f0303f63c34503832113f507ee50f8f031e2a07ec4e84f15943e3c0c19d8323156128de50f820303f2081451b4f138af238a2788c6071bb52a162908aa09453080c10281f914511aae514807f1509149629286ab03d53c3e7818a7f1e1a0cbc4dc4eff8faa090c45041fb86420cec4df41f985b60b7416f81fb1dfe07e2786c1d9035521c612188709e1717342fc4f098af202d42088e289e0f076c0d5452b85b60b7416f826504c6135400e81b284033c0c16e82df0a02140c0d98057137d01fe16d82df0a5601fc100434d8a4a0d32782c1d7020d3be627385711df13c0e16e82df1e03144403181b29dff134c00d81b29dfb016418c4efb8db60be277cc5cb07fa1632777c0bf0b0a09aa775c2db05be3baa727c04b09fa371a510c0cb1c9e163250fca210c9a18ec16f8a1f0ac63bba77bc24311d53bd62728df09de715ec1324ef190a60aec4904049809237926d5c1351b553bbe2ad88eb04861ff2422c845057a214a776c5cb0bf13bae03b81f89dd3145c2fc4e9f808a371a38cc0330e31379627c8e9e8e3337940c446998316163438c86989dcf1064772c0491b8d3b8e27c82fe9dc300f476fc4fb032506ae16e82df00ae06aa76ec17d02f608c276dc3cf08753b6633585628aff160c2bf4ea78052392475341838066060a769c233046a07c40d084e08ba716bc22285d29cdf052c23346f581c603fa373c6350c8a158a314c0910dea1bc4373870906f618a476945eb82de19a473742a3821217ac1514ed782da12ea76ac66d1d5536c631b8db104693b4e0b383a5096909ce2d980db04e53b4616382bf1179398634e868e963f2c7c0ea81c718192c7e5a981c9163d20f623a8473131912c60b1810b08de3984258483990722354237883c907311b423d88389d9f03b421d40bd8b5e175205cc0bd01720572766c2db022605724bcc1130565203e407839b074e25e2407c82d0732203a765cecb135726ac416839f12f13b2e76583a9074225d2765c829073a203a764c553013a0e42763c57b0b493b1604c81a90469035e06880d700513b0e01c808a9d830f0c21b4eb38aa63aca75fc22f02a60a12308c5e90c213af6373870e9d7703b421c4eb981c610e275bce4904690d561aa83c30c7a118a75ac2f505e61182759c09d04691d4606f80dd010e1d421aac3c308c210dc1aa8dc09c470e3c71189249d630d5408e84648e2f1c5c082810301ae36fa38bc06900d636fc38b80288dcb0d3c758442d885a1b92758c6330c6e3abe2328ead829a1aa2750c6350c6e3a82755c48d09753aa6020808a8d131a240924ea783de08ca752c14d08c938ae0ce8231045e19147154ea1833a08d4715c153050525162888063063125060f68925813a38aa3ffc3950ac917e63ff8253128a17e41ca8ea5124a151c75089410cde159a752c39b0bf13a8e01d8055005139a62f98e689d430e942fc4e9f8832371a74ec4cb09b6169274dc4cb03f9395e092868d0d9d17e63ff85f904a6395a74cc63f1cf13a5e0d4825d00513a460848e909d2b043c08880289d230afc74848b98c6a18f431045f98ffe17e4124808911713a4e33385629d0716f4327457f8afe193a72cc047032925260238dc48d2b19d434a467b8d9e19ec25a45fd8bfa0aca48fc1ed1cf2053471248ed82be1954428c2bf1d05195623d8655033517e62fc8850910b07b431986370566053473c45f98ffe17e41d788ec8bf325043ff85f9110a39644a448ed84a62512442c66302be2214162847b04a6) (q (ReplayFast.packedGroup 6 0x158432384170bba12a42558313062a132428080591c26252410c8a85101e2b5456c8a71142e28ba478c15b082a08f6174819586560c84547415b8c8218e40ad861d061218820adc90b05d2192c320815b0c7212940a884a7047a254c4e781950432158c11982b313b227c427d89d51e0a23d457d8a2314f628e452a8223053a23c423688f291eb054432082b302b6192c1198901149a29dc5188a1d0ab60a7411188f49203056c3258233094a129c3068a111202289a0cac047032a293a480c2230ab62404236890492a7191c31c89b10bca254a4d8c047032a26c4527495382ae191c4f3828305d2192c31c821d0ac627644f88db712a629ac1708a7a92a7254c30682e114cd254e0ab86470506295c51e8a1114ea09bc2ad85d112a5293e4ec89f1961a2bf43068a7c93cf279c72a81d913df055c0a4810493cf27645868afd0c1a273c53e49d993b2181c30589cf14f5276657d860914ee273e10e89b182660b622b6c267056908f648582e90c9618e42b1823d136215b457d855b128d26c6325815b094e269c10c823315a115b610184a9094e26c42ad855f15322b5410e821906c229ec51c8ac7120605d417582f51b7a103c5278a55153a15b414e84e90a4926c625289ad13b211ac06a8990847b192c31c8563008e0ba43238195047a177c4d8855b161a29ac2e6824b11bd26c650989b0847b011c6eb8949031e132c26684fd03ba293c11e8a930676273a4eccaa310d908f60ad864b046a129c255823d15a62ae4481cac7089e2b9211ec8d5134e08f4481490b93ce27bc4ec89f10c0e190431c861d121627bc174864b0c72158c55cc55b11ba2ad6124882e93b32ac4485c9e713de0ba4325864102b618e410e821913b2188411985630c1a156c4858243105d29064ee864102a22a2c2b78573153e29044f982b313a92abe01080d8953312a425585050a062a62551c46f135929b62918df094cb141402781c30331285e2b786090a6127ce09b84a5094e105c56049e386760c841998aa715ae271a4eec40b148d261e282850313e60c6c4fe485d90ba261a4d9c2e91366278a42ec98b08de21724d9c343065626cc56b89dc9427284c2e685cb14c9284e57a85d114d9114e25484ab0a0a140c50b831b1545114625484ab0a0a140c509831b1505050622984510281286e25484ab14360c6c5564a9994460c6c55c4a25895212ac512831b1575293e25484a7149d2a561748aeb06860cac4e78ad7155d294625484ab0a0a140c50e831b155d27b627c8ee493d7113c35549d58af626fe05982688e5f0774732467189ee26fa2c7c4fb07a910a62bd89ec87ab00f46e243d38de619c2184c21d15610ba61748a9913aa2bba174c36f07a60c245708ae316122c0c1748ac50c8218e42538af90c3a0fa4227860713110f4e1848ae115c62c2458182e9158a2a543208639094a191c2538aef0bba0f4c20a8af90c3a113c30389a90886268a1e9c30915c22a540ab814915de03fc2148ad715690c265818ae3161213b417782e9158a14841758a9502ae12a40a484a71b7a103c52889eb02ee15c405383d307ba101c57c80ff0b1e2b5c395872f156a001c26386850612372c06543d38952129c1ea83d3002a13346e34ae395c62b842068a4895c72bbc27c8a9502ae05242148ab515ae3b9c07f4ad7895212ac51f49d593aa0c7c55a4aa189aa099a207c40f148d0ba625484a709562a8457082e913d602d41ed84db15a701e41ad42e98952129c1798aa115c236f452880a716060d9c1b28af915321004277803505f20ba436e485f894a129c42f898908de2632568c24512052b3e15a82d2959318e432385e49583186c24c4abd8af609a2550ca9515422bba55bc01b0115275625484ab06720c5402c89d4954310a45504ab189f637ea552c4a9094e290a550cab50952129c2558313062a134c00d835a80ff00dc03f4a95952a2a6e32586390ac52a56254893304a612a43fb4a85894a12a45298a7f888a11344984a5395de27341a0833b159a0dac5474a4f816a0f6a523c4a9094e291a524c57907a5291e05a83d494870bd46de4a3f80b20c5251bc85f10af11b442b4a338bfe047c1594a2d8a4207ee27781fa94530ebc6e74a1f82f605e40ef4a0b881a0bfa503c66b0bc927fe148828293f719142b049f78be6117a34ac695030d27b6153826893af09d40d849d184ea099a4e2c5c51d9d26fe01b818a8d5f07cc08d82ac84ab066412a86af0d4526e670182f891831a6c36d873d806e13dc17c46b58cc6066a355c0ad0ae60efa321c0a701890116022818a8a6f148c29b458d8da21cf2299c25b0d6a1a3a295c2c511810d76279803506ba1b7417c435d814e0ba634380ca835706ac39185368403148c29941fb85f2381c29941ab8db637aa03fc045030d01be2e6858c808b3bec34d4009943e14ac004807f143e3c0c5218045064228fa022c1ab00121aac02281fb00fe13ac321835d030e294c52386970ab6148403741ab808a00240fd803706d628fa022c009143e3c0c022852b1485053e67e8532808b01fc1938a1f001214ac524400983f601fc27581710012053c321804506d60d941b781ab05d2140c35581870d261a5c7028201064e2af456785211bb6131c303857315ae2b2427c840d1b8d080603f81ab029e0dac10041ab829e0d941b586430012) (ReplayFast.packedGroup 6 0x14846864ae38a0a088c29181991c123bd2570cd17183e0774568c33b16c5146e568851a95a70dfc33c4555899613242aa4ad1899637fc2f68213040e301403b81fd04522ae22f6cc1f04122fdc03b81fd045217b45f34ac79936181c6504ac58e9e2cea45fc047031d22f65cb860b171d146626584c9165e015c73889d7045214d46048c05053a22f428c88be958330bc55dc33b165d2aa626584c9165e015c4eb8535049e09aa28dc63f0c6e0db4310851b155237fc55c855b10ea23740e0860d17e12ae65fa85ed838217b2554cdff183e2f9c2ad81c110e920ee635860718dd146e31f863706da188426684cb099220ec28d8535154709d422989d68a3709ac28d85ec907720ec2ad8875049a1f724bccb650c0e2d7a41dcdff183d08b6116883b1546084c4bc4aa392f22a762ad88b68b5714742d583370d221cd42ea4a999ab60cec5c14979988213f40ee8d5906762e0241dcc1709fa0774687833b16b5155611481af003607f229ac63f055e0ac4114807d03f909ae46e82bd117908b6135822d0a6a15541098dff182d14d6135853510ea156c2aacdff188114d60e08c8117da319c2ad84fb11ba1824641426b8c7e18dc30f84fb1882305c2ad8213116d08b626584c9045a06bc2aa8e7100b6018c1c68365120108b6264863f045208b415782b312f2275c03a8011011508b62f681d5045a010c01c8b26845b08a454c85ed03aa08b454e826b0ab6063c620426b90763b4446e422d84d608a454c822d099e19343258083153a14d4551426b899a132413a89d7003a09aa551caa915462d12554c64d0c96015c01480fb01ba02e408780c095472e045a5855b053a22f254ec18f182d2a6654c8213040e32c254ccd2f04123262292c2eb0a492a4e76e8ea6950b387c7694a7d82fe3a5a12fc4dd04bd18a61cd8628808b13dc0224a1588de285253dc033031129de2778dda907b11bc41e4a75813236c2538c4951cc5068e2398e4a81d303a40d149ff81c227fa505c4f914150afe2de8eda85470afc151465582c61952537c48b1cd11c4e0b78a6082eb05d438946ff82e21bfa535c6631b5112f61d584bc826b030c09a4a6785b2044c15a4a5b89fa384a52bc4f70802011252acb1f038a074c5964a518a4607a209bc13701b102be05780d8949f171475d4a4d80ee01cc1194a418cca179251cc11508c505b60b684b892e7018418a480b901a202c1cd83a712e5202e406880b0732209a51bc52706b520361d283a3072e2032518c509062d289e3268645095203ac21c8a2580ba05720d1c1a3050507460e88b1e920328c44808a27065e2892480ca3112022da41938b6e946328dc5138a31144928de4808b669463289c1a08d48944b28946ab4a27866a289a517ca2f06420c746c84a2f9b120ccc6bd4a2b8a0a0662513c33b064635e2512c34106523532480c90116fe0c845ba490186660c745bc470388862402376c7030dd9213615d884c94470aec4254a1d8a96138225ec483069e1b9425e8143028e119450dc63f0d51011601b8044943301dc0ff4a178c6e18fc30e4a158216058c09249018cb602f2407c90106562854480830106d6203a50ac1951201284605480a71495283e25484a713e715e41ed49f18af627424f3c57b0b41277677289b293b728dc42c451f89f6147a4ecc4fb0086147e0eb819285db131c28f82ec939f196c25849c383b201b24dbc321120126c6266819292a70fdc1f58adc920324044a983431435261e0618157029203fa485c0b301b1240656b8901154e12942558a9b0761240631c83950c9615a42af84a50956248c1cb893e91e71a6c34280c48e6304cc75446b381520f94065450183b23b82260c149081f103c0ad4453803a099a207c0c301fd01be281850500de286a12cc1d71c1d01be281850500de242c512406f8a0614140378987149210344db406f936e103c03785050a060d0c4a9406f80de140c28284c50a022b5c50a88f503b6015c4eb826d1c1e291447980ad04b21acc342845101f226ca228c0330195103e281850507ba114c5128a49081e261c1f0845088a7140c28283e307ea0ff44c38a5113ba26ca207c3dd0a061414524898707be270a037c5030a0a286c207898700de0f7c1f08a5106de1142037c5050a06103c4c389011362056c47981cd1366010450d84c1098a0cdc228836508a63794512806f0e561cc4375869d031200141df844f13870dbc528440f936226cc28285031436103c4dbc33708a126c60ab81491357030c0804987895212ac50c831b155101be26084c500dd254e25484ab13860c6c4db490b8b12140c28286390c8e17747768a1a920312a42558a5b0636283a47ac1db1c59073e0dd81cf136d23ce25484ab130d23c603b81fc901f2b341938aac8a63256423b8970882b09d413242ed894e12ac569415b826a0ba40ad836f06da278c4ed413585d2056c407841506da278c325863906da15841b782e9101e129432384ab153a114452c8a870ab204d42ef8a9f0b9a26aa09ac36f13ba2a2c1768135094a129c72c841713e6086424c8a6f145629043008530901f1394274836f153910560ad813500860ba425484ab082a03641b7801d01f20c540ca8db5150510560ad89dd05d210544078a8b066e2b72407c15b06da105417488f1101e2a9c1998a82901f0bb4325863906da)))) (q (q (ReplayFast.packedGroup 6 0x13ec0f184cd14ca06641254a6583ca13f40f1890100c628c42a9824b84962b8a406cac118a50e0e40680010706299257dcafb185d2bfe5fd8209186d0e0e326864b0c6e00e407d80f315fa0e0c0ae8ab580ea2ad257ec3b106da12ea532c80d15c2000453285aa958b3b0c09c837094cb076c3a78a6515c621d42a9874f0c9a192c31b8039115e03cc0ae84bf0456202c5624ae195c216aa3a7c1dd0e9d2bee1048bf88917122c30e4af995f22bec19f833116452bee6128339164d2be65948c3d066a30a2577caef18a52bd603181ae95d7388458d497b965206fc5f7480d901a25ec2d54a77989608245ff497b849625ec2648ae103c229dc57182290ce92b861258ae08ceb2bac33a820918060cbc5fd4aef8412300a575cb2f04122c72572cac5045223c2562cc4104122ff24bdca6515c62b842a981e1033e08a451886750412300c5fe8341163922f65c48db516d921d60a6897b045d0b5e08f811505ad2036406800109f618dc43a88bd05b1203600085ab158a20346ff4ae3849208e43f5480d856e0a1c14b8249104e20b40b48239089a1fac33d855310192b8612482470f992b4624383c308352b1e2ad8d5890eb18fc31b8874958b092c2d54abb989207045f74ab780222ada28ccc530a3230da55cc2a714312ad6095808a94cb2ad42ae8a64956b314c2af8c4093eb27d455a8b23063e2c9255ac32d0672308a554c0f308712a760b4867a94ef0dfc03183168ceb314c33a8b2e94cb156c61f49f5965230a41918c3092f70aa403e8e8a92f318dc32285dc917b124c76b48af828e04c429c822e90eb124430e483b82d2113433d47119c8a1c44535467b8cc619ec53541998c7e18dc0ce819906da18723a2c2530fbd15b601080750ad90666114863f0c9618dc32282d105b2044c09881990e89180e010808a8333066415a45ed848a094c3e944ff83aa3862000c00106eb092c1ba4001800217b427f8603183a0b846064771892e0362351c6370c8a1792302c19d13fd180e31b863f09f6187c45b877109f6180c2ae86048c0722ec27d855d0c0513fe27f84fb183a084c45b84ff09f6157461f836d09fe1a8c27d8c1d042618fc31b86210ee11a8e27d8c1d0c1a313c27d855d06da30fa27fc63f0c6e187c351883b042613fc43a88dc89ff1a8c27f855d06d630fa43ac60918a920ee60e86a38c7e18dc30f84fd1bfe077435182131a8a34545b0824b156a084c3038d3f06da1c7e19a8d2c8d4718fc31b861f0d4622dc38f86090ee11c7e38f87708eeb390425a477184a61f8238fc55d1b221a8c306836d1b491a8e45b84fd1a2a37fc0ee8b61006235142ae8d2d0c060db469f836107fe349c3838e0714ed182e64681bf1729181630686091b4a0db46c846039a8a34b4303836d1a7d17b600085ed09f6314a2f6c0011a8618fc31b861f0d4616ae45b855584a61f52000c0010a372a742ad837584921ff213ac7dd0486229a000c00104ea13ec28d427586ea000431b863f0c3e1a8c13a45359e1632ea13ac6450c6e177c13a437580020dd428dcc1f05c2303a28cc321185d0dd6322863709f6177c77488b684eb351c7858cdc833302dc133404f91760af445740018c7e18dc000855f009e06641ba827504260ccc60884f905f60dbc30f8c211836181c4c883f518310dd627e81dd04ea084c199834116a906662af84cb099218fc31b8199183e09d41038c0500ee07f42a9822903c20ccc61784f906de0d9430f8c5718a230ec305897b06ea30dc135c059062d066631f863709fa13ec0ee861f0332181445b404f8002013c6ff826b042609d62af88b684d7132c2f6855f099221d40e081d517ce2c842aa8e7117ee08842918ef50e3a37540ba8c1506ca0ccc608404f8abe013c60f826b040e30142aa8ab884d7307c31f863710ea07040ea8bf5155214642cb861e809f157c31f863709f6187c02786050c7e18dc27d861f10ea09ac0e081d504ea2b1212dc571014e096a13ac4cd099618fc2aa8535056609d4116c0bb04cd013e27e83331a2d0006265822d0a36013c38f8213041200045fb836b00ee30440fe85530452180c0f04001836a13f427d81d703ba0db42ad84cb09c60d842d5800116aa34646898d0d192e181c29080770a5e07f438e82211b922992000c55b0996138c19d8b6516b22d7c4bc8b3f07fe148403b852f03fa1c7439182211b921b6c00087068e3f08b4027851b09961dc460f836b040e30bc602807703fa08a438f47718c7e18dc27e84fb03ba187c0cc86a3849618161618946809f013c28d41eb86fe28c2027c04f036a132c31f863706da0dac1b086210c0a156c13588dd0536182430686a3185630e42908ef50e3a37546e481eb06763004595807703b607f45f882210aa628ac33c805118651a8e27d81dd1ade0cec5c846058c7e18dc1b6862106d6013c3028c2f0d461c7e0f0832115a630da351c1db157519d61978c368c0b13ec0ee836b06da181419d88bd117518166b68d750c1622ea301c6790642304a2d5cc6506762cca0cccad11a2d013e0da828709c618fc31b853b06da0dac1b0862115c2156c3ba877111ba013c4fa8c1b1822305430386030c0a148477a871d0e3e19d419d8b2103b62f9c28285ab098d013e0da84cb09f6075c0ee8979107614140278ae3158e01dc0fe822103321a8c702833b1dea) (q (ReplayFast.packedGroup 6 0x314404945458a8e15143228aa90cf508960b482248cf70a4442340938cb605a425a87090d5a151c29d81e1032e024a112cc3b0cf5024e3f187f30cf6024c15b822503ce087a482cc391209315631f8637043a187a5fdc1e503be015c5fd4c518c7e18dc10e8c4f86da188261fc1e503be01a40d943d9817e0f6249ac5f90ff61f8c3f987f70cb624d2470c28b11c130f62fc828b0fdd30ee40082c50f69241648287e29873094c77b4905848a1ff21bfceb906fe12fa47dc4bb103b0db425f47e791f620743f347e9920a1fa247dc24311f52416129890491f7094c47d47e98fd2209a40ec2451039241e1218906920b090c4824909987236b41218908987336b441647e9848a1fa2619c0b5083510ee31f8645087512be08484ae985733bc7068d0284ab014412a46618cc20b8a610c03700662f0260dc65d05c53056697855b1a59303e2bd826696fb34142ad8d0296ef2df46078341064e2dda607cb89065236025becb7d1aee0cbc6c54c0998120cdc1a18b549813345419c8b60980334e4688833b16b92cee5be8d550676362a49bc5090625097e0318a3081d303a412f490f968a2cea3d8c84b121e1ec2425c44d1095249e222884b0f3e112c06b897e921f11043d2484b888a1e82423c65d02d212d438687370a8e18fc143867b108e0adc71c8589017a17542d8890e908f05a425a870d0de6249c582884310963a1c4234927922e24dc743892697ff213c15d891c97f7193431f864b0c6e2fea5fecd6f1b4a0c846c34bf98af6382a49ac16912691f1e03a807302b90e5e3e583970f8d2d2602e83168ceb19d41028211197232b41978b48912b22642208894955309ac5544b8397062fe41ba48a18c6e191475c84bb0a1222825fdc50b03652fe65c18549049208e43f14bf5872a12fa5f9c3950bd52fc620e84250af216825f6c14d05692f9e243845e8fdb08e412487ec8bdb006c04c8e8a8543058c08485ed0d8a0a825eac0430a712f2e5e58213040e32525e5cc8f041233725cbc20917ed2e2e31f86370c3d2bee0be817b02fe3afa49ac397060624d425a4aef82de3aaa49acebd1269228657788a0945f28bc57d4b8397063bfa59bc1c7166d16360b082c51bde16345c54b91892e285a3a1c169096909fe0bd817f04fd1bf63a1860e8c6312840d185e90dfa18c25c7c5170bad28762a78a1c971719442c585d4970715542a488b697032d142704b7b97aa0f845e34b659b7e32f25a5c19f00c903ae21b843301d60c5a5a2c2f505e210ca55dcdf91a05234655d88d90882234255dc44d088a233252aca5515752cee6e0843894ab07240db8c88944f0f1470b48a98c36168a0e8c1d114a92286322826b06260c5c70b86f5003a289c205812901b11f7e3ef82431151189e31387da8a3309ac28c4001914208e412480010a921f8a450c0011142090c3ea48a18a92228259cc09f02b912be74084ae960710e45818432965701ec0fe4b259b1635541908d768877119c0a5843a94ef2c9453b442d81b610b2593c58b110110b618185b308592c961028211196d2c7e0e481b7167128be5178d73064e354258ecb1d187e06dc63f4b1d839207045f648ab83aa06fc0e38bf2914b13f427d8d7490e308e43f447d3848622aa313c24311490a9631382a48f830a1c0f2424790e21f04123823f0fa51f0643887c104721f0a438c24d049221c2076c0ed05092c6e0ce81de9617120c25b4b098286118a216c42d06f52c1623d82c50e212c0e07383d895ff2f045e5832117b52bf6609832118212bee5178d5a95df004418b48bd8cc6396c53545ed8cbe12d2268c48f097509d670e88bc8497092c2f68274800313440004ae5806e0be2467c11f022e0f62461c0ed05051f5e1d187da8e8b00dc0c4467f8ffa0e6c491422b874a196c57241818e3a1c946ea869d1ba6061a000c6370cfe092c2a987d7099e0004570867f0302092c1078211040a01a457785530c6e08ac40586a582de12fa0c0c24b040a08440c088c3040a08440c0874503c208a465c8341169108ae01c864d0c9634bc658807704561b4c35248c386d6078411488a799722d2419d8ca88e8b32c411481e08cff14ec322874500ce15543ee824302ca229c2a988c301220e6c051867f0dc60dec18083031d72233a577c03900ea390c7614ae582ce113425a8dc301451d163a288b68faf1f5c1d847458e8a17b42a983b10c6e1f5e0b78afc8e8b2b84000818103ca2b84000818103c20a5c3a285170bda154c57283a707321f5a572c553033e2dfc6c58a3115a70cb46bc4ac582c20b146f74a398c8a3ae24a5c94b17162dec18f8b709297252c6a7832d1ad1252e19183391b050b5e16b8464915f00cc0c34383880a01120ccc40b1b5502e618d8d07045d015618b8099045d000600085ab070606645708055017121d64c7828b129502e612581df04522bbc05c8ad315fe0c841b58afa8173092c0ef822915de015c2a984cb09922b9418b832715fd015627e84fb03b2092c02a8039115e154c31b8afc80ab21d42a984cb0c7e191402a8153045602541418ec3158a04e41ad8a17147239dc16840558c9a192c43a8039115e01542a984cf099618fc11780770a722b14014813906b602e42314ae383a606f45f949cf8bf21fec3fc89cf0f692b063e687c714cb0e743e54199870616ac0008ae103ca) (ReplayFast.packedGroup 6 0x18dc336866f06920c3435483a70e0a26121e2caf3093e0e540a384b9019212fc3378669091a0eee18683a7130a26942c589a68693128c24f855912b10c3640888230b16209211dc13715e6128c24f84a1093a264c4b6896f061a0c2c21783c5028e056404b809d104223fc1d3899f0476010401c86f48477127424f87a70942264c17a849b00520f3c1e380b509c2260c1a485f107761264044823b11a50f16251849f093a25b41ca89710d5212844c9896f06161e9c17a82fb026e2bcc1a884e1078a260c382c70515da0d8c1fc8a9692e3127c24e84a1132625bc21787a7094625b417a82fb026e18dc50e83c51306127c24e85dd15da112c4d0496f893a127c251896d0942264c17a839512de28e41c8496f893a127c3d384a312da12844c98137072a054c65884390c8a16f41c5891586a21382377c3dd15be0fb41f886ee871b0e2c1c6863f1d49118622f84610c7e3ab23d0c11f12291e5624387948793128424e879f0946259424f89930f4218fc50e83c917cd1d0625e896a8ab3128c24f8558887710ec1c545f78bee17ec270470595ee0ffc20186ef952e3b944f446e18cce159a2acc96f0b1625c217dc33d06662a346a78af305f60ccc546855909ce181c3a08365157d138e021808a88ff19b425b43bb93ca0ff4574434987ea100c4f0413795e61bb409b8b0105f70cf4578413789fa133426584e30992127c24e83951aa22824576833f064a274c559803f04d60bec09b8363069e2bdc30383f51312260c33484b6826f2b0c29083490dc2001c37787050e3a341c53c813715be0dbc57b860719ee376c2018203041627a451a8e311cce286209bc49f094215bc23f83bb07822bdc1f880a5026e27a26a8c33d06ca15642718abf0e82181c6a7c36f15d11d0629083490e8214ba6a4c26b1395341e10a8dd099ff102c7184cf7893e127467b43bb893e12842b783ba8ddb1bb4199833115d91bb654b833d151911fe24f84a10ade0fa423f86ed077511fe24f849d0c0e0fa423f4cfb80ee00a267bc60708fd33b603980790d510d26251849f0a420d22583c0b500512bce579833d160d197e0258dcc8337197c0cd48bd82d222f2672c03d1387015c4e14cdd8b22165c50e4cbd85ba16ec3274cb780c632da65dc16f0971329e2dc85de994736bc0d94b419946329c1978b40996f144418b4cb18b8210e2656c2f5078e392264acc950461326e2bf82648d3313d434c4c998b1617e22bec5810afa193a64ac09503fd15a61d78568858f15dc2ba864e824b057c1638124992313ec2d34c8f8b6e16d42704c8d852a1ce2644c29703bd320e2dd860486b30d641c9487b8cca18723e1c5b90871097e3e1887b04861f32049c25f01253206286864e98ff077470747c384a609143e14937928a08d42a9893698d719b425d411181a6033c16f8e4902ba0444746489b9dba00a4724805704691f3e3e78253113531a60db81c518c5319e0bd82368cff19fc1d383990fe52d2e0348b4a93e710944f9841c98af112c2388d9e91e70eac1c74189806623cc0c44c5189aa169261cca29180302242d5c3750b552fee26a8b4897a701b40298059072108361068c1c975b01640364ba7892a188a5c0c63f0c66158a142c0e105092c7e40782e8819b05bc064c66d097d0016066800501912bd649682530fe92bae29082111de9273e17889ce955306f40e98c6c8f4b13dc3d244d182de1342513c5bd144d230e2e288c28a67144457a42bf81ce0afa0a0c49f028105de0bb853286ab3ad41aa49cf8a1213824a8c1bd03a6322249ac9351a920cac6ab4935866e0c7c6bc49079a72070463448fb9a720ccc68848f780b228c2474c31f066e0cc46bc48e78cee2f441fd83e117ad239618e83331a41238e0a5846291570a241468950912b14842918c90912733d45a883411a05211e6048c00869b01c41a6483f82fa05e410f482991562c7c57547ff97462eb41f68ba68f4b13bc2748c528f1f13ac27884f71ae11dd63ba840507de33fa3bacced07e2339238fc70f0f3610fc3d2470f888a112c3c74703912a111422688928d8b1b145b08b5506662d6a362c6c106820cec68746c18e3e3452356cdbf02090f662c283d8895f058c257468197a60fb45e144558bd2042c23a84548cf702d42c3465b8caa1b1474842558a0e09521bfc16f0c6e19141bf422d856608b41574545944e2e0225ac65b08861dd4381448989121872151c0891705023e1518565075e023c25a808f0ff512d612188e88963241c41444ad8abe15746d342a38c6e023c3f4816f11f5097e129824311ed089667b85cb19f5028e67a8d8f0b9a362a049c813048a1f92047cb83011217e42268b83120a024c3ff825f02ce17e432d84b50e1e1a0404780a300ce07942a2821d0432196c121822505c220fc47784b1054628cc473408f8a8e024404788e484bf024c48285f917060224226825e854720fc47688e284bf0a1c31f863704be15941b68621056e2a7212fc287044b090c41f8b0511dd024e48287ff0bf211345c18089012624142fc8b830c8a097c10e82190aca314432d8169096a1c2436084ad044a30f473f825705c21ed440089cf054628cc3f84545920a2e0c628856484bf12b448280930a8e077c5fd825f0a76293c49a4093920a1ffc2fc844d1706022414389050bf22e0c11285650a8a))) (q (ReplayFast.packedGroup 6 0x167a0aac395197603aa09ec669090a12da09bc4630c6612da08ec11d061d03ae376823b1d3e127400b84a304761e2c3c484a112ca127c4b6803f08260f0c17e80eb06aa17040a58ec080bb05ac07f401784760e5400b813700ba00fc3728617090e169a09bc137093e127449c4137802e127c250866f026e26541d38818826f005c33481370b92017431a803f072a08ec2cf86ed081a104c1e48436826f017400b839502aa04f409b4155802e127c24e89a10cd6267c1d38820827b0a1c09e863501c605bc65d810119fe385a09bc017027a017431a803f072a04dc0668cbb0cd2385c204823b0b3d04f624f84a1093a264c3368996826f005c01f849f093a26842ed8a69067a298a02ec017026e19a4336805d007e15ec31a85890c5e127c09e862b09420e540aa8999132e32ec23482bd02b20a1c1458e7f12990af624f84a1056e0b1415e88610ec625520acc60f1d1e306a0aac017007e15e431a8e16826f017401f8579002e18d424f84a1093a385c4c9405d807e15e400b86370c660e541a7838b061a1aa200bc03f072a017409b8363002e15e42ba815902aa119c21b4155893e12740aa4159802e0d8c09b805d093e12741a78155944e260a00bc23b072a0d8c1948159002e04dc02e849b093a1e540aa415985ea0bcc178843a82ab28741dd83870bee13841ab86a902b205543274329802e04dc02e803f093e12744c184130dd9005e24e8017026e127c1a4401786c600fc1ca834f08c20e3417a857907860c2c00b8eaf0bf60ca200bc03f0a96005c376436386c6017409b849d094225fc24f8993007e0e541a78461081a0dc21b1c1370942127402e897f093e121c4c94137872a1a9202ec39500ba12dc09b849100b90d4e145858c826f00fc1ee81370b92168a09bc13700bb0174250849d126104de25e805d093e12841ca836280bb04dc02e849f093a0d2641083a71bc6267a02ec05d028e2fd20aac63d085e0c3209bc05d02b2126c01f8137058e054c0a683dd072a0d3c537838b05e20c2c0aa85b90c9e10dc2fd845b0653005c1b8415587ba168c01f413780ba054c32283890871005e27c8dc7002e138202ec03f00ba04dc322815505f715e470b41558c8a152c1ee803f16061bb427c8dc7002e273a09bc3dd007e126c1ca86a9072204dc18586ed05e613e46e38017122901761ca805d069104de16385790aea055421b405d847600fc1ca81370af219145a2854b0a9e0174270423b807e13e437641378c8a0f3c21b838508cd01762a3849d097a1eb41d3875c807f0e5411d805d161608ec02e8483007e0e5411d805d065218d41e583530cde18cc57984a30972050c23282fb12ba0e9c403403f872a08ec02e83290c6a0f2c1a981371b8e120c00880170972051421c803f062d0f2e2408ec10793051425c43bb89aa136418583868653017411d84a309420ca41dd866d097a25a21ddc39500ba2c2c11d432980ba08ec57984a309420e5419483bb0b160f2425b84bf090a051c1a4896a87932bcc1dd858b00ba08ec25184a10cd21d021ddc39500ba08ec25184a106a6255c24084b70cde259c1d3880886a7017425e823a8653017411d83950c6e2c2a187c11900510bee17d83f907ea0f8c548845915110bee54683ed07fe2b6c22c8ae880bb08ec09b84a30942127402e89650f121e2c17d830f07760ca417f848707861704075c5f701d613841a9845e86530ca4192833f13810ca6555832913950eee24e84a300ba0bec2508eb912c903ae1e680ea85f71274251805d0f1212844b2803f07920f2c075c5bd01d500fe11d82fb026e170457683bb067e274c17f803f090e3b040a5835487971274251805d0f161e242508965047604dc57983170bee138400883c901d616e44ba83cb06a62f9a1e5c49d0946256c6e3844b15b60fb454643c9862e0044135823b026e0f0c6e384991a920cd45464387943a0e2c1c8835702a632c4270430f861e2a3418e8aaa861f0c941988a8080bb01741c3823b07860bec09b83bb05fe274c19f8aec80bb0eec17d8aed04760d3c1c38137072a0c9419f805d071a270420382fe80bb08ec1a784a1093a1e7c1c382fb026e0e541878319002201746e383c90d510c3e17a854f061e1aa44e9809705fe00fc1e5438784760d3c1c34499867e0cc44dd4387872a08ec23084a1093a0e1c17d813715e61bbc243897e88cf052c0a98a1b08cd0e1e11d8395079e0e1c322863f070a39bc21b4387872a08ec1c3815306910e1e1ca83cf047610dc31e830d06930d3c354430d829a0e1c233423b893e128424e839504760c344c98349093210dc31a8821074e159c4cf4349861a08ec1a44499893e127425080e313250f3e21a843302a619141c84349893e127425089930c8a385a186c49f09420e54186834906c703344cb43498942127c5f9830d13320e54579858b078a25f2186c23b05f604dc57986ef061a0e5411d8437028a12fc31b80c90972054c5f98af3091a0d24354836307750c361ca84a3093e18d432284b7097e051c18686a9091a2562186c23b072a18d425f8145086a0bc425b85c10b7216f45f9813715e6123424f83490f22245211dc23b072a0c341e2c48d19750eee17d8aed06622a5a186c23b15e6127c1ca830d096e19b4337866907750c3611d83950d4a08ec24883c505f604dc579849f072a) (q (ReplayFast.packedGroup 6 0xbce0b7849118d50bc619d8caa827f10ac09f8e0085df16c414585d485cb19a4268426f8cce07362038562815b12541b84003815a07341018002839b1db4124875883470a3458240ad8e8202b40e681a30eea1e020d1c1a30e3d0736220877c83471ec417a80ad05de106c26e84cf02de31ac1c585a0815b02b408ac36d0ac902b63a0877d088202b43d782530ebd02b60c587410efa11a405681150906124424687ab0f661e6c085816103460b14344418b86da03320c2c14b0201055619b831f1a4104f619e8d4c822b124c3b440ad8e82212c246870e804f17a432b860e804700dc27b89b913d5006627b8744801f178c2fc40038006133c00c819300061f3c01182ef05e60bd40ee800f1aa6357467380271aaa02b4761836d022a3594227876e815b08743ff4027801e0bbc6b382f1064e352a007c0030f9e077417782f118560b8400f8003099e384a001c003001e009c1b680ac804f0bc401340ad85e235dc1908d8a80a32c94013c31d0666360200fcd1d064234e2007c01f0006003c1ee80271b55007e17782f11a960bcc6a982f51aba30a40078c210f2e0f7426e84cf05ca0bbc17a85a50ec603ac3be8305076e0142007c2ef18521f4417a82ef1aba007c0568573185205c41798d5305e2352c172813d1842062c34986eb0d560ef41828307001e131a09ec2ef05ea357400f8573185205c41798d5305e2352c172813d19ce359c28181cd030a09bc349413d81f21f3a00fc2ef05ca0bc46a582f31aa60bd46ae8c291986007c6b5813d0ade13d40b884dd004e099c13489c505361df41828525194a0bbc26e8cc3004e09a41538d1105c2202209ec56f09ea05c401986ff01521a4c34e86eb077a0efc18283070d1e003e1a3800e803f0bbc001801f1852308426e802705e20bd41338269138a0bd417987a105de35746a982f11a960b943bf877d07720c146b4805182e213c42908e610315007e26e8027099e006420b87710b4d000e3e782ef05e20bcc17a88230f1e352c6a98d5d1852113c0018765083a03bc21a82f105e60bd43bf877d1d6a117c181814d0c7e0e4c3bd400385de1f4417a82ef1aba007c00c87cf00da0f741f48d6b07d62f0409e8cc3015a03e46dc81b500a2000c1a5413d8f9e03e42678ec71b6e055409e434b85ea0bbc6ae82f31aa6113c1788d4b0ae6061434980070dd60f04181834a80a3007c00c87cf07ba0bbc1788d4b00da06d40c386931b92014463987910a0605542838cc282ab133c7638db704f6055464187548a0f05c417a82ef1aba0bcc6a982e50ae609be26385211ad10146028850702e609b41378db719851e3e41182f105ea1e3c1f38d7d064236523c7c019003e1f3c03681b50f1e01fe27b807e8f1f0bc4618832118911d9617982f50f261e3c75a811508be1e740a1863309761d92411c2ef05e220666b28d7f06423672354c6a91de120263e782ef19ce03e45e047ff85de0b84688414f805e13c40a781868fcb0a1c08147d189e235a23e7c2ef05e209d23d3c5bb02a91e964bd81b7166d1e7e27b81868f2f0bbc17a8bd11ad61e565ef83ef1b311e4617782f51b3a36541f38d668f1f0bcc17a89f68ecf214432a47658eca11f423d87968ecb1d9423b87668f1705bc76a477582de31aa3b1c5b9168918a61818e87088218a21f6cd931aca0fb46cf474185e20bd4382c0e30869045608a8eb48c4b027431246fd957a1d2c05d8ddc8ddf132426a81368ddb17a40d186510b161bec37e46e582d63b32354c2c510891a9e1d68cb68c5f32dc315c3ad0ac9185e3358e508bff3acc51882348bf7113449545f780b212ca2e2c50d0b8a3bf221dc50d0b723bf2204c40915c610ea2cfc54711ed166e3e38b388b1b1f1412188768aeb1f5412688728ad3220412687f4896f15a425b87fc8ad3093c12987c48acf0934417455991160e7c44b454f817e379a2a5c2010d4e05d2299c78f0f4a30bc2728c2c89b716442cb84e089b313642af8ac689b3355c2ae8d70897f293476144b986a21aa225bc24d1105127e24f87ce894305ac0888100893f093c126882c893b204c1268890893736cc60a449997920fd45e1448f8c363242005c209001507a60be805905e200e467d400b8446148c515800b03d112160ee8ee088cf08fc12687e488c7118c5f481c11859118e0e481b718e90e3626d838c88c3093c11f824d0fd511666fe8c60832307640c8443b88122f940e08c0c8813072463444078a92023a1f2c63513f50f3e0e981c518910f363a5812e8797038c1e4c5b9086d0eee3338e5081db1714076438d83e21cca1c5c48f0cd212ea1bec37d196d0e266a084051a250e1e2dd8c8c870b16bc2228b8e86c7093c12987d086af12a474143558cde15a21a7c56f015228821a4c03b160d047e2ff87a1023e39da194c5bb0bc90c3e3ba87fe861b2c9c44342fd9a2a343c1938d0a85f713bc27484f31b4d0af60be8c6682db124c0b6423b949e14cc461415985be19bc2a4864e82ab19ac14985e4827b16ec39c41378a86158a094c03b015e04a46f640eb81d62f746b483ef1b2d03ae5bd83fb07ca3582064c16f020100fe2cd859309c1005e075803f072a1bb400b8483027a13e425c84b7028619b409b8579081a167a00bc03f0dda13e407580170946127c250839512c60554209849102de12fc064863505f6) (ReplayFast.packedGroup 6 0x70a260c1951591114622880a504ce28420e7c20b0a6d071e0a883dd0cc62a3a0a7c211038e053a0e1c9ef032b073c0ca8a05032a073c0e18ad713fa0cac17441c3839e06540e1815102ae052431b84c113f118de0e78195140a0ce44da4195832a0ba2260c41901fd06560ca84c10c6e0cf4195898715ae0dac55346378c6e0dac566463786820c9c31b44c1901e06ec275815107ba13043034195838605444d98419032a181c19d83370c6f1a3c4e64607832a12a42558a8f15060d0c51f89bc8bab22cc45a846d117513065728e89003112963258639094a12ac1b58a010ac2202a0e1ca9b039e13042ea82e90386129425583b083871294255880b0385175617484690c8218e425284a715360dac30e85d514022b54108855b0c0e23744d689a7011211bc43645d5894a12ac40544c185d2175450684c1153e2a6c25284ab06d6202c56c44c1839205441ee8ae50dba1a7401b82111619103e3df87b908da1eea0e7c157039e077426041cf82a211a425484a7026a073c27d8e0f032600544f943df89d200d417c41cf88d204d40a88e0f0849070e4f18a8682a3054458f81c30cee065c0ab814901fe04d40f041c385d2055c0a4840f03850546344815105d2073c1ef8637032a1a3e56b8aac8d132c7c17481c10c72191c2f282970ced198e460801882a30f7c0a884a5094e21720e7c1570292073c07f8ee30cc519de1ef8151094a129c33b41cf93da198a0e1c197039e070c4da46779066223c237888c87bf198c1ef84f90cee0fac4ee43df8cee0f9c1ef8a8e8cef198c524867715160fcc56e46778cc6292427c86771dca277a33bc6631492254a331c66308d2190431c861c8cc7054433b866310bd19de25284a7063a19dc235847110d519de25384a5063a219c23b88628cc7054425284a70cc6215c42c4663894a129c23d8475130505460a88663094a09243fd46638cc6129c23587f904920542331c15104921fd231bc4a5095211341cfc44512fd05460a886370cee11c433184690c96190431c84a501121f6c46d839f04a6235c30e8a4913be1004545836b0dc1054609981508cef198c25284a70112234a331c63702a2129c23b846b127a0b344594637894e18dc04488c48c6f18dc33180891195198e0a882cd116118de252846d0112231a2f9c8cb08da2312298c47708d623520a8c5f302a214c423b846b094e24f2298c5f302a214c4236892e8a63129c494439f894a12a425388cd11a60ed446341518be6054429884a50cc611c44954151873e17cc234814902a204ec5238089094a29cc565866306d60d8454589030c1a236c4c6821507fe280c72c8ae6873f17cc252839f0cc618dc4954663894a129c49c4637894a12ac2388977073620aa298c4a50952129c4ce89a3076a26321cfc4ab0a6211ac2368961073e205a298c4a7095618dc1cf85308c6f204423b88248be711a432086390c4117be00d806c8bab139c2758a0c8b8b191476c409b843604c429c4097812e026c06b443389fa2522073c43301ce10d22dec14104861d5a245c5f3091501860308a248a8705ac09d453b8516306a297c38f196d14961d08a64886710cc52785bd04cd142632286370bbd051624084bb028a3b02250c5091901000e00184a089b7000c26d450780061bba281c0031d6d0e36001838c807f000c01f4137800604da08ec003023913de001889a89eb000c74a44e18006323a088c0030221137e0018cdc89bb000c35644d180062872267c0031525131e0018a848987000c74640d78006035a24ec0031c3d124e00187508913000c53e446180063a8a22fc0030e2d113e001872c8873000c2a1442b80061cca20bc0031bb10fd600185ee81cb000c07243e3800636fa1e0c0031b8100a60018028877f000c27043bd80060b7c5268b651d850ee630384c2804f0b14013434987ea0d22011c3e700450ede164891e870b19641c2439d8be612221bfc09916950af60b782bc81d3137c07441818416060201bc0370f3d0dee331874282b312940ac4301800608840a08e48857b0dfc45040e98b7e03a20c0c4f1030102e649280b884a313bc297423984a208e40a04251907e0504121875282cf038c3e141418eee0af41db8141077a0ec20a0c777077e05041ce83c1073e0ef43b041418eae0efc128877707c6094c14d817902fa0f041de876b02820adc10f83b8828302440b3817b02fa3b7411786450a7618fc0a6815315f61e140a08287143d05063318a6b117a1b3c23486e906f60de41808345087211943d187a90b66036c0a043e38eee094c0bf817b02fa3b743a6822f0c7e2fb43c343c1857a05ec0be874d0f190efe1db8777077a1eb4129875c877b05ec0be874c84a31ddc0bd817d0e9a1ddc15e8251077a0e743b0839f0f190ef60bc817b163909461db87ad04a21d721cec3b70eee0af41de839d0eb90ef61db8777057a0ea41d08788873b0e743ad43b98ee60ae43c342bd813a154c15e43b78eee3b740bd817d045e051c31b84bb0eee3b740bd817d045e051c31b881c87272e5c60f402788ea009a1c5c5c50e710d2e5e8867711ce1e521a4c3f907c6357a1a3c3f507e60f7c6b1431d88e611f423c89a284bf118412f41058006054c04b809b020a0d240804307925e0b144244305893a094c12787c885eb0bd45aa832f1a290bd6191832116c1))))) (q (q (q (ReplayFast.packedGroup 6 0x76411a839305c21a1207ec203040a37ec0008a4d0086022c34984c90cbe08e40f1894b033e32dc18c809d01f91a4e10182051bf60004264865f03ae077475982351692252a33bccd5066e3362297c6930a5e35142e78d388a5f17342e88d3c8a3318ec3268562864714bc28c867706761aaa0aac1551a2a0cac68542fd85fa239469683211a350bc65a0832305e22d0a191c32106462d1a33bc6771a850bd617a86df1a151aae1048c9c8d27337c66d85cb19b11a166848ceb066633e230fcc9d0412350a297cb6304122cfa28ccc970412345a03ac07501150ef62848ed884530ffc6a2420f8cca187a102c2030a32081410780770a5e08a4342821306d630447598c1d0d260c841c98c1311ee08d21c9c14d0d5a3b0a114c2030a5e083c1b58077040a146411c822704521aac60883bd16420ce41c946ab84261a16102852f06d630bc6298337072514be10780770a32080c35586850a5e3acc7618c390dc3159440546a1803a13da297c5190d5608142978213183a0ccc19386a08a5f314c1998327185e14bc61b46ab840a305c1098c408d0b081434246a1982214bc60946858d42084c3428c1c8d432cbc620834118a504ee0a681470275177e31e86330bbd0e4e1028c4b04263062107c2050d420e4a102c5190d563acc10782111a86081464f807704061b841b58d1706420cec6918b6311ee07a47618235021e1ab61b686ac8dc3350c697833d1a7514be1b2852e877b00e402b8ec302d60ef2355c211041e081464f8519044e350c03b82df0472080c355836b1a2e0c8419d8d2316c6018c4a280391d861af627a86bc8d5708441078205193e14641138d4300ee08e41018d2f064e0d046918b63196e1aac71146df9a420cec5ab46bd82d61c6a356c039028e0c04067813a8d5700e4761866387c6129a28cc6630a321aac10986ad06d62032356c6630d56084c6298519165e0d0462046ab8cc6307428c8b210d560dac19d8c108d57198c60e86850a33198c35582070426301410188f109a6092c2b283ad06d61462355c6630406307c1048bf711e2134c60e824b0aca0eb41b5826b15f91a86103821318091a4e60e833b16411a3e07d80f309491a2607d80f302ad1a1660b834116411a061d683128cef0cec68b46638cc60844102820f0406327c6a188f109a60dac68b820304960cec5b183ad06d609ac68b83211a45198e10185650495193e3358e1b0f4e070c0d9464b89ea055a323c0b30051181e2de808b0bc30f8c36f45d780c222b22daceb911a110b6118824a838b10b47774183838a060a2b8c0dd018115be3038800877333f41dc454194fe17e2176c2ed04cd14fe294835a85d7148417584ed0ade1a8434f45158e9610b67338a4287a7046c1cbc11700510a7e2f085b504cd09c61cb839b074a22220bbc9351649036e2e486010b4624ac49c8c9918ad02f62e487f90fea1fec2368c990892367a055c5af0cba10b41e98e850516036c2a0853f0df21bc435e86d10e6a09c460d80bd0bae15c4055829f0a2a05da320c1471cf918e616e80e102ad181e126825304860924443894711de22ec30384070bf20d544a183a50c720adc2b1888501121aa231cc83b050e0a2c48b86379d423942303c2530486251c30b88ee8be3299c15743298cda0ca207ec2df01c605ac088871b01fa01ac27a459b8c221d2470044a38cd2124425d43d38946111406d83d31d0916160b780e3020115fe180823680bf017c02d81568afb02fc2c289d08ae70864558456b815e049c0ab45378a6e15ac5eb83ff177d15ae1f383e9179114de3408be08a170a5c08144c190fa018614585f88047008c03044a180461282255c02319350ef601183bc8953008c2cd44a780461b92001c023000504a601181288223008c08844a580461f1a230c0230af90b1e01182c688a3008c65144318046393220bc023197902be01180ae8753008c6f642ed804615fa174c0231d990b9e0118460847b008c39f41c7804617c20e1c0230a150656011841682e3008c218415d804615aa0adc0230c9d055e011815c80df008c0308316804712ac254806f147e055c01182f7047a2ab20abc2e9066e008a063c2c51179008e0118a9506de031a0a8c3a91111031e0638a8e815311044c0406f94a6008c54a80a900de26f41748369067a271a0a4c21911e2132c6fd4135843237fa063c2e9066e181a054c34305d101be19b82e8804706540ab8149135604d40ca864702ae031c58f819705060ba405484eb02e201bc0a883dd095226cc20c8f091b6e296452f8a3b05ce2b9401185730daa0bb452e4135818e2c7c17480a90376054409a89b3098210640e385d10bf104d60ca864702ae031c58f819705060ba405481bb09d605441ee8a7b0e321a6c0528685141e28442bd8450818f191c0ca86390bbe0ba450985f8815302a409a8149032a055c08040a9815212944fc40a983860ba4054803502b6031a054c2e9038602a4063c9b515ae0c844fe40a985d226dc0ad813505d213a40a883dd05f21b7434382f7032a11a40cb80a908462a9471a8ad7018e0c8452240c782a20f7429b40a9832a191c0ab828302b60ba4274815107ba0be436e868705ee02a409184a7018e14de05380ca894f04d40a884690952129c521841c818f0c2451e40a9818e029405380a9141e303c52541c380ce) (q (ReplayFast.packedGroup 6 0x4c409581568007191400141398992394a05bc0b70ac102360468537080604e217ec6ab05f9176633686690b4506de0db8c7a85bb0b74615445d88ba0f6a294c57b0b4d149e29385288a7f14fc51b84168ab316642f142dd85ba33a418f8cf085bb0cac19b8ce084570b7411545259c520d2a1aec40506b90f9e1f38d98879f0f3c55d415195821564560852502a1173624e8234899f3b14267428d851a3b2a2a5cd3d1766100c69b4105828e0412088c16b0221089e1fe867481b7089c06d41cf89e2073a177c65d05dd140e76e8502871b132c1c644f780023bd2263c5bd098d10ae2de842a87d7011c1f5437f84322f5206fc0df06fd070e0cb81c2869f0fc41a7449989de152a239c4730dd904be1f9812e8413082430f849887f302042f042099aca35ac2018bc080fb16f4104407b80f601f41d4412f87f204ba233c4670f92090c43c4281802617ba13fc57b09ed0396140827f01c90fae4d889be82730fac09c8d628b63085c56745618176055a1cfc39f1315153e62e81c119b51466426891a888f25e414c43c1878210da104c4390411023671e808d184e14da054c447089a02a2283c5b91481071e50f86670a321b9c28383bd038e136a12ac22304a902f605e815a897f12fc45d452b8cce188227bc5790181017e02f81ae88cb1194223844b11b1130615d852a897f0b1441b446b96ba34e41a08d2a838700240e144659192113446342ed8ac2378451b428988e2234a0bbc2c310a5045e159811705da0aba09ec8ab089a1104144894e80a305dc09e80511a960c9c6b3413d91d20c9409e43d187a23772106c20d042a08341058c9c88a711ac433420d841a300a1bac2c106e910be68b8b630676350a1e6c4c107270a342fc437585720b0c42a4355852e07921a9c5fb0bf10926217815a841314b41df412f8c3e2f8204dc54f025d000e31e83cc800300040018203048d000610480030002080c1ba80390aca14640348353013629dc1aa8248813716f403b809b07c60e4a1a9c203000208241ba803903ba2e0c229808306a5114e398860687270eb41c9424986ea000c1018b8304910d5614b81df00ae114a124c7ed089a0d54124445383be281c324864e879b14b42df4393956a12a2104c20306ea082433383579706158a154c36d142d08261ab83750aca000c10182470552078c32f83930d4e08221c9c20307250aa6001837504062e0c2b182470c660d5c2b2800105a2197c1e685f104120eb414882a8879b080c1ab83938002000c47884cb1c250d5e001820306ea091c2b281e1075a32dc1b585cc8493092443843538ac6199c16c42d7879a379a16ac021013d0aae16385a50992171a154c2a91b8a004400a8aa1062d0aa626484cd08a60c5a108c01100363a6c6e241f98bce3582076c5b106a5036e0fc81471656134c2284003800603b4108854901b612ca076c21101da1d3407689250006080c65b85d91be60822115c5bf02b506c602d81b081b7006c06d40ed8422394433385650a92000c16f8001040601dc16a82a901da08aa154c6d3007210c2115c2030002084403b85490e6208ac73a823481db3b141b58e270aca000410183ad0b9a0c5c18a8cb709a62ae4076422b800608440008e270aca0dac39085cc8423080c0018ae083ef09e40ad40e78bce039a09cc4010a6d023629b84051c79000e1ba83bb06ea02343a6819d034238fc02d81530a9208840a08203027223d400184be82730dd40468e3f0e9a016c04a82210282000410182d9098619040eb85d8811b0dd41dd808c81b7004435040bd86ae17041df408d8d0a0dd42a4822102820004101808d007a07640ee85031bbe008400e814702a60b642618100811b1a141ba8549036a08840a0800104060b6416882a703ee0aa4034806b02d60f8c261839309ee119464480a50182023465683dd02420d542b2836b0a661504108800503121a0c6248c290db20f7a046c20300020b4416c868500d60e4c644816b08ca0234155806706ea152409c83550aca0d8416b85a30ade17e406d822b01791aae3558c23065630b2355c337063e30d2342c37507761a141ba8221028200041018e5105b20b440b581f7055229d426181030002080c16c822102820dd4728816b14ea130c0eb8e731bbd1a4e40a828b10051a161ba83bb03c2000410182d905a20e4c0008203010e0b62104c2f10412252a16ac2a902560b5233ac4050806359230fc3fb07fa0fdc6b745c389420c5a2dfc5c30b7e0efa232c22102820b7c0fb82a907c6055a08ec11d08c9176e11081410aa2153401f89788a5314a40ad421197ba08445ce45d9924a32dc33a45cd93ea08444a545358bb2176c0ad43938442050411381f70cc50bf66248c29064230c2109cb2918920cec614420798522e742008c46840b03041804001840a080c0008dfe81fb0eb418b4001840a080c6fd8ab10996000407e88f105fa2f2c19182070c3e1fb42e68d4704123282103c207042614d465c43239db2092a17ec203040a37ec26580fd11e2197c0ee8323040e084c45340fd81fa080c1028dfb00022934264865f0d0a0764759823504d60e4c17e4685840608146fd8001149a010c045865f099203f434282df0472078c19182f5033e089c35e83188d0b075c0ee8eb3046a2d2417a40fd8426080c1028dfb0002293432f869301fa) (ReplayFast.packedGroup 6 0xb7e3f487e7088624220ccc0b503310b0e326863b0ac60b7c48242898a620a2446d41a5834a16fa15cc0e707ad013e02788bb05722482027c6010586013a3abc7570201177633586e70bb91d5e2de849285cf16f417384dc853f36dc14f4755813a3b223a9c29715c10fc66b08d7507e22f1a3a8c24f104d1ca674c87288e93051c0a9c15302011d0600086e5089a189a259ccd30966332419e8cd08967334c3a0836b198d015e02b84b28e8b033c2fa474386d615923a0c33719a10ce619c8b9516e60cdc5c643398e820ce419d8da28e8335cc1a18d6a8d7b0b14418460b8d7a182a30ec66715c104de2c881368bbf177c30e41cf8302073a39dc06909851bde0bb852e897713342648aa286472e0c191413f8e761bdc363813e895705bc25142ab8b46185415544a7875603320aac15505b1051624083c3028a12ec31e8b0884ef056c13b84aa83fb05f41f181ff03fa0c04253473f802a007403646f980a6027a2a2c3390df10c2e18585448df30c7c5bc41f79d66154c0fb44ff89fe1be22e6c5cd03aa07045994421892e188a0aac21b02a9107e20f8369084116c669f8d3706862d7a282c5b105b105ce28281728e6b17dc16e4733889617e2398c44b01d9169e2f18a410b4d0f9e2508318873f0ce419b8b2c815309d4054839f124e0f9a396c1d7043208ba107c5df041d1c86304871f8a4606aa38dc6a905e905ee64c88ba80c705ec031802885570aac0ad423b8c3a08ec311471789923142276c57b01750bee17d87171ae613b46b8471789ca139c6ba470f83c6251417a46f9972606fc64541ab89da06aa378c5f90516210a030c061122512fe2fb805082ef05dc25f440b88161ce22e0cb23068630b22c1ca3f04d6170470b40dd8b060372377c32b1a35163600088d0847f163411f46ed8086064a375c24311451ba601083c70781039e52780e68dcb00043ef42c1833a3aca0bbc2c102ed1abe5c1824b05be056a27ac5bd005213d4045468380e6027a33aca9d116906ce0e181b28b9b2d840df8c6c872f0ab435783968b1b09342c6423f8f8a08fc3f1407b80f6035a1d0c95f102a0e844c744f589ea0302005c1c100151516112854487a316f42e6411982320f4206dc14d01b50e362de838c8c8f05fc32340ab888a02aa155c635055515ae020856a8a9f2aa42a7425580020952229c9db08a61a0a09ec13d10d221bc23688648ba322ec41b847b116904f609e847b08de26a223bc26708ee09922e7cb83085902ee1338265017638922bfc19d1185089631a86748147028c2bf82248b17162c24f457f8b9e17446c8440b8c8a15fa124c40b04911b7e35486a78a5e17e219fc46b067a0cfc5b045679a5634b42e58d30816f05bc05b439990260e64403436386c6159c44e46a194462462142c0b30509055613082d2803f055400f8d1088b700544e884d513ad100e20186a687470e8c3fe83a5127d0e8e1d383a30ff507be0f786d888371aa442343db80aa3c0219ac41b0dbe0f6a199c45b0d420ccc19a8b9480ab249402a409d926e026404e8314885710ac13086d8860f067c0884055860e32dc26480548b07098c2c182b28dbf30cc21242bf88560afc36cc301045d04f609e89ae8da7067c01446bd8382075459e4461913e226423d883485ab1d1c05782d501b1092623082488d5b094c49f43e987d22242355ca9d12550c1e4928cb708562fec1174047808e3c14324408d860e1aa41ec808c8d4f0ffc5d7467b9772100468c4205845e05340a982048c9308c4215822f0c8a18fc18080b30cf5176e2ed85fb860208ca05ece170c9202f2198c5fb06621a9c19b834316d11a9e1988d5706722dfa350cb73068235ca342c3a507461f3222dca991b210a161428298887f0e7c054844b07cf10fc4cd4331867e0cc419e8b6e849333fc22d824907cd160640b82c50f6d0fb642d83a70f6d0fa612987c887cf11845cf434996be344c19d8d3e868f0d1c1a44229845234521a3c34707ce0ffc1f443e7868e0f9c6b540bd81c610dc31a80bc87b328cc1ec858086930fb41a48d6f07c2366a2c0c2af055a1604467438987122ed2341c86b08e2218a05ec63d0c8a02f206ecdbb04ce037407f46758c7a191432480bc873f02a41cf43e987d23572339c87f057620c2334cb811c710c3618685f88013078c004465d8bf20a2c488464f8bf20a2c486460383da1d32018c03500622c422dfc5bf0e7117d600a8602879b129475442518b7217920acc1590e0d07ee29181fa847717d416741599c0e094209ec4751341002600486e70aca0f34334894504e900265c086e7079a065c0048e1102b2187c081865d0dce281c2b283cd047a08ec2a48e790cd21c0c0e883eb1cfe04f20acc66f02de056432746698d4e3ae21e6c6e7140e1ce41e6865d1a0619cc5a8465d8cba33a41a18b4e8cbb0cdc19c8b528a83152426743b98a92140a11dc3cd047615020c3c02f09e20ee40c3464f8386017a303ccb70c0d091e1a18b66847b2b84081861f047a38fc123423d82fa010403b8eeb07c608f230fc1471bd1181e461831312e6143414142378aa608da2fdcb3b0bf62e241998b6c8bf70d0419a8d6681fb2adc07e4237813a08da243c421084a121c52145ef88ea208223bc0bb0565114e18e847708a504be09782088ac323ec198877888bb109422e84208a6f))) (q (ReplayFast.packedGroup 6 0x39ec1ca8c39078a0fb414283950bd60f1400b83a71321005e142815f04c60e5406683c5002e04944c78651058a0b8c18288750582009a092c3a70509005e1428263072a0f1400b83a7050a0e541e28985097a009e1cd895c802f1b2c39386cf0d8e1a343648395019a005c08585e908ea115c22a8125068a0e3c1d08651074e1e644ae82c5004e0ddc30886910b5a0baa142c395078a0a6c40885eb102e30e43db8263073223cc1a28e6b0e021b4440b87b70b020a1214dc395078a12f41cc428582c20e540668def060a1a4c160839884f311d408581611cad098e1ca83c50125096e0f682ad029a1ca205bc2c3016d0896034806b07a5026e0cf86d880c7026c03141f980d201ac014402d844a0f02015c2851952098c13c8d17005a00ac662829d10fe09343f8402b805a0b545e382631ae21d2c0fc8d7505f60fc401541f99dbe005455e402d84c600b445286ec805b0a1413c829b05aa2f1c6b8858909ce0b6c12d8cc5005700ac01685cb1ad100b62fc834f052a07e2015c2d5178e098c6b8802b005a064c5b884bb0bee31dc07381c1090e220212dc25b0d621cac77c8d6885b70f741ec83f085ab098c15fc05f117d0a1609a826383ba2dc41318d7084f335c471381dd16e2098e1a18d6884770c141dc8466844f0824113812f0802367a0fec54b07fa0fdc6a041cd872a17e406683a283630c142c58362835b0b0c2b541a989de1a7a0d3c0150dd105c61618170811b0adc046411785b6045a0ccc2c30799051e2488622827b136c43d412d8c0e293a08dc6bd110d041e21b84350a1a0c5a074c3dd0a49037e1e282fe81bb159412f40bd8aca0e3c48240b997be02e45e4833717c502e61b58be3179e0cf45ef40b186be1892054c66f039901f60ef81c3187d01ce2eb867480cb11ec2f74047808e2524265806506fe01dc020874503f9019603980471bfe16f4032807981061cea032c0730106011c096812700ca197c2de82c30986008c13a407380ca011c4a484cd099237fc32f8e590b7a0b0c02080750bea3aa455b80d900e601e40ae83a900fa02c40548ad1017a178c16c81771a6e14bc09e40b18082011c32f82c31d5201d403983a9017101960238949099a13246ff865f1cb216f4161804100ca01d42fa8ea9156e0364039807902ba0ea42f1807d016206641b6858d0e0a038c21b83170c8a33b2058ce590cbe252426680b1017b08ec5d38e3b0c66199c167856d0c0a092a058c2d902ee211a054c65f06e216f419a8319023a18cc31f856306b20ec203ec48d0e262bbc19a863302390196041812d024e011c6ff85bd0586010406a874505ce30e4249856b052e0c043a0404780ca241403e805f015207740eb818d04320874023823101620dbc05cc36d066102c671782970b4501f602f80a903ae01f2054c08500ca241402f82190b7a010405480b9029a02c4369822e815316f402f8065120a0864492818d043a01040a380f502de08bc11984c7033e191431f854d0d46035c0148647016a02f42c3831b0b4638bc1b780a8817316f402f8065120a02e402083e3043238ac492818d043a0b0c0ab830101660344074805501ba07640d085bd1c9e098c48086a906da0ec41fa86210bb2188a06ec21900be019448280410b7a0f8c161815700aa087418080b301d2034405c8e2b124a06343248231057e1a8c2d18e2f094611a41b6880b087e33d461e865d05c2094c48e880b095e1bc205cc2c3024e04b404084c30046037a02fc219043a0b0c02080dd020e03e407880f71c1e1324252811b0ad605340d382950352022422784bb00b609e402f80b5055a385c05c871b094602a20d4c0dd034e0a5416180f701e2046c2b580650432010448282310602191414241a78586037407b80f1023615ac08384c91caa08640d881a7088e08c20d3c0651209046e06e82190082034408d807d035a176c14c407d80820344032821900f9046e02080d100ca086403e80dd058603dc07884a50b7a035c03281a9120903760328219043a010406e80b307d61bb4266826702360acc31f84cf1209046e0d380dd008202cc1f586ed099a099c032811b091224120d3c0dd008202cc10c86ed099a099c032840b1209037672a85e301b903a61cb80990e51037606e821d1caa019410c8e110c3e0ab4482849f046614bc0448b8b0d51037667280650432010439f807d8db22412032c219043a010403280e90aca2e0437382af00fa39541de8e3901120dac1d7836d01ba33945d68eb90d52153c29784610e06206203ec18d0aca03a40328219043a16f4044808506d60d841b6807d05aa035c03481a703c50b5610e821900ca03a4044856506d60db41d68b81055e14ac35486e71cfe0b0c020826301ea33943a682d484c7078c1ed82f480fb2e04157852b0d521b9c03e82630886281c2d144438d52035c51380690e1d098e1de86a681d303e406ec21d00ca08645c082af0aca02241b6836b0a56106a032c219008202cc0748065020e12ec36c80dc81d3086410e804101d2110c2b2808906da39541f58e0f0dda242c5d68a33099a039c19a40e99c220874059821900822e04159826904c603a41f540dd847e019602085bd016603c416180f7094a00a407c86e70aca086410e81d7052236ec06e85e709aa053421b868100c9110e0208069010a191a074c08501d1) (q (ReplayFast.packedGroup 6 0x7445d141cf839e0dac5d241cf872a073a0d2c5bd0992134c0d241d1866e2ea20e7cbab174a0cf45d441c7800215d20c2c1430309070e1eb88c30bcd06be0d78c4516d60fec5c241af96262c5c1f08b14816302c41d841ad835a0a5c1a741ad8c2e08fa02dc05b0d0505fe1cf85c08233143418881a70051019608c806482af1ccc1a9415382a61104226881f048623f20a9c153088a12c20a9c81b048623e2032c40f00ca2094237882a8233000451480890fc21f64236862681ff30f41d2865c80ef01dc76140b7920a07b42d5409f816e027c30c82c906ad02de077809f059217d42bd82670c32185405b827b0d5d02de16482a70b9d027e184857b0c36186430a80ef0c022754134801d0bea086c08c836b013e02dc1d783ab06360b94134873f0e9603fc0e88415105103fe1f48b9904be0bc44a58221039d02de04f80ef0af609a408c836106d617d410d857b04d2007430c86150e7e03fc05b827703d6091a07fc61900aa189472883b0816f15ec134873f003a098c0e181ae813f15ec132809f07760a440e3808f1d25027e08c857b04d2099400e80210612054c13d819d01fe055c1d5809f016d055e0bf83b109be023a0a9c29103bd0466077857b04d217d410d82650c3205fc08c84f906ca000c07f81330872054c14885e5011d054e27c813304bd046618480ef0af609a42fa821b0c360dc430c86fd00420bb42bd82690042186c37e82650c3218540bf81ad02ae074c08c815309be105a0a9c57b04ca186430a808f02a603fa08cc02106b614fc265811883a738ac0fb8a3704ed06b600e873f035a249412f41ad863624020abc57b04d2008430d86fd04ca186430a817f0b3a055c26883510455055e1ad8a37063a054e13b827b03bd05062de8438826708840a0849c81df03bc104412b827604d2088c0f1022103fe30c861502b503be151816b01de04ac1138089156203fc30c82c70c2a056c0a98157059604cc74981ad1cea05ac17582911de60a5c09985bd03b601ac034802909ea0f1c74e8a19085906b61138619058e18540ad82cb05220a5c04482ab0b8e167426981d30495054e14b829101e6038c2e3850f03c103fe077813302d6054c18a80ef892e22e407f8e2f1d26049c06980cf01aa089c0448ab102d607bc38b80ef052206b4166830105d103be17381e501de0baa07fc49702d604ec719813501fd0b360f080f301f204ec09a81e0824b04941d283a711ad089e21082cd044e16aa18ac5bd09260c92113c6671722158a104c08915c218741ab412f880619ea05cc12f0412089c05c8bd8820f041c18a41ad81e203dc0d641378cd6165c2de8136866728bc1358332857f04840024145828a18d431982be865b00044e441fd83fa0a1202ece5d00b909d65dd832b178904d62de806b00d204d2123c275048e0cdc2a24247848e0cb41958b6e848f091c6a6434f8b8a281a0e9c1a103a5009e013839885870b0c347433585861a22173c2c305cd0aae16182aa84ef0b0c13b432985860f9a0fbc2c303ed01ee161807a84930b0c1244325858614da18ec2c30a4d0c6e16185c286330b0c29a406f858601ba011c2c300450c1616184a085f70b0c2544129858604a2175c2c309490b1e16182c685d30b0c22842db858610c2057c2c3015d0656161819482bb0b0c0ae415b8586056a0abc2c302ad0b561a18ad2857f3b041e188e2852b114c41e831d131211ec4c140b9880202e208cc0211d3a169408c835a84bb1a143e583a7112d02ee05d8b9a83df1d4c520401380262aba0e9cc9507a106f61ba81bc837f0a5419441bd898220da0dbc6950a39039600980e4826b0b0c0b5864a81cb00840f740c782de117a036c47b018d005600a825d01c9017e2de83f880a706d402f805300da118c0db823f007a04d20dbc1b5096d04d639f83b880db0dac0da805f037a31fc52a81bf0bee06dc1928b1c80a706d402f81bd01f206fc2fb8053179a0c7c5ed405383a606d40df800100a629546d08da31c4e04d448387211969014e02f8039036a06fc2fb831f00da06dc0298135045e08fa0e9c1b500be17dc0df81bd090a06dc52a81d3063e118a0e9c1bd00be12140da85f7037e06dc52a832506d62c720dbc1b7186906f60da84091c1e074c0de81b50e6a017a0e9c1b500be06fc2fb8c6318ea31ec18f895083830ba42f641bf838207240e981b500be17dc0df81c1039206d45f78c790642383c63941bf86560cdc5f58c5f18fe31c20d5c26d181d017e0df8829036a06ac02f82bf05b610140218edf0c150afe02f81bf035620a40da80431dbe182c02384051631017e02f81bf905206d415f81d5037e383c63a42bf905206d415f81c11c1e2cd215fc829036a383c5b741ab905206d402f82d50b9a06ac16d82bf16310b6e41481b503820afc58742d5905206d471341ab80be000441481b50356010c27f8edf0c1604d4304871f168d06ae02f8001105206d427481c107be1b5c702813509fe29b4598405f800220a40da81d5037e010c7138c6d1916063c76f81350c163164304852300be06ac5d041f382fa00a40f98dc4855b10e476c429d83ae12ec0c94285976e0a745d8828506d62eba14ec33d17650a6e6ea8dc900150a165db83371765098e004825e82bf082c10040b987fe02e2092c7d70fb903360f6842a804f0e6c1d3895c802f) (ReplayFast.packedGroup 6 0x35c0068ee1006a1a1c06280a5000a0fbc1fd869d0186310c08782f701d5043e3388215041634cc2148cb28213000433840d7801a1a1c00280c301ae0bdc1a583dd0bee0ae206bc2f7080a0ce2006c0d70d3a06d400c80350d0e0314052800d000a0fbc1fd84050132190c33e80c305ee043c0848c491886301c0938c0f0afa09b40b98bee824f1a740da80190d0e00141fd80350c860bdc061867d0d7e02641f780c5001a029406b8405021e04246038c43188e0f7400585e704da0a3c2e482e111523062084c1b507ba07740ec81090222332c64281ab02e5044600585790386333424782e1197d043e1ee84b3069631340ee81d90385035e34e81b5003200d434380c5014a00141f783fb080a0f7432182f706720bdc0be84fb02120cec5a680d71709042627d8ccf1b2a035e04a857b1e26169460782930a0d026620080048103008c04080de812b13ec294403b804600ea01fc5bd007e39e404c8749012a035a01fc54d0a12154401f40f78d16058423786b481e339e412f40d582420622069c2c31d85033e1ca825d03a609c204ec3b9004a0272045c29d0022116a03cc2bd049101d6011854280e7148c27b829b0e3901be07b80f103310196011816b0ead008e04481c700ca01cc1d6806f01f2033c069816b024e0574180868306d6008c12340738aca0196044824b00de03c406780d302d616f4180811100ca0702037c06f01aa05ac0f281e31c9e29840a2406f8b7a01e2032c5bd060d013e03a81c71706010c2de8083009e0194014806f042101963a1856506da06b4032804f17021b9c03a808314520eb407781c70002010c1ca8047003a043c6e28ab102921324265831703fe16d45fe8109084602fc1588605056e01ca037c029033e140a032c075145200042b2836d06c22e0473680ef0ba9013e03a856506da010c1b08b811cda2e0c51480ef00021d0c023804f0be22ac403781d100ca108c05f85fa80df000403a8a290aca06b437383ad009e044c5c082b30262010c6e284c900de16d41b687431031013e03a856506da0d845c08e6d01de1d0c02382d1009d01960008065036d013e51480ef000238cc09d8e3f036e013c032c065035211b43e9404f81de071c09a804f069101d60008565035a010c29c808b00ea0db40bd83af034e2e040db87411d620b6441c82b3037a34da0d3cb810aca199c7498c4f06120aa20afc4f102bd026e008809a830716640f7402f8002060a010c02f065900560108014804b00940d341a5852206920dbc0010c4d06a600086ea82ff0e5419f417d82fe084a03dc17d00f50646023828483170b4407782ce82f72e0c52684e282b323842fc4145928a091a092cbd91b3e311c1c18d648247132426a85b70b4d018e4618063121d04260bd88b080670dac0918033021210342c183c502b20512019c03301f20492019c10900660dac1e24033824a31fc091810907ba05641b582850936305c6988d2d0ace00cc00081b7098a1a620acc3950dc1049609285e30212104c3ba8123024a05641a783b082b3042409181250bc6104c23f815910160f945034159824a042409185e3081a160c0a24125824a048c2c18a0b0d4d04961b58125028b34b43778d2a824b048c0848565078a202a091c36b06ca02f2084c1091dc60dbc0fe874315e9047e14b873e82133b8c07c800f8a5e003a06fc103047200e42f04097812e1d22033ce551dc2040a026c4fb0dd9002e06f836b009a019c5a8800b0212047c60580df19ce340c6828001079e2df4190803719de1a5c1be8e05035233ca08fc03d03210426084800b03be071a084c06716a2002c02683d481bf037c6fb8ce681bf159467a800b00ce2d44026800101be0492005c12319ce37dc0058c0b0246339c6828203079e00dc34b8e05028a340c08f8aeb021105160a2800b03bd051609180670e6a2d42091c36b0016302c68284f10b7a080c0338b51009a33d468183cf010a0d946798aeb0e4a0c9c34e8cef115e016417f80d7039d047e6818cef064e33d41b582dc8017019c5a8803d1386047c6818cf50abe002c1938df719de339c1b7821d011208640238d0119b2116402a81cf0246210208fcd0516fa0dac10e836106da08640238ce719b2225468081cf0c1a00d42008158801734142b2836b00160d84679400b99ce080c2ab81a90e3a37246ea806716a2339463082191a06002c649403b80760362033c0671a0504261be8cf280cf019c19d836b19cd019e0338892815712040a24091823e251c332809104a224ca048c8b7023e251c077884f0ffa059410489130156065c0c5827301221ae435b8553124a1b0c36483b703ce24745ff8109054a0b8a0c5c1a1084e082448988b70b7a062c49281f1051617e408f89470cca136c4a287550c4a0d7c2ef418b8412244c491828b031502ae75980918ffa248c04881650f060e6c055818b831617e2104c8b703ef06741c685bd0b7e063458d418b8ffa0a5c641811f1226251c179893f0c52141c499411f823e24fc0c58774823f30044278c83052e1ff40fb811f11da24720fbc5c90399047e162847b0cae1ff432a87090e1602dc3718727124a248c04881f70c5a17a41bc893b068a047a0fbc60f0b12178a0f7c665073907ae2f3841e820f0e0408341d38a8e2f4a0e8c2890be6231a0dbc1c909d606da0e7cbab039e)))) (q (q (ReplayFast.packedGroup 6 0x1b9c00c87391d72054c00585d7002a393c0f580ea8077003c0348021006e011c3a4803d19ca17fc117823517062e2c02f81ed0186039a007c021006e011c3a48ce500a600f4140818f00ce003c06f811b0ce619a45c580f0806f3394023803d03ba12143978c7f01f600ec087873f099a0b6c14c8a4f006d00ee6728047007a0774242872f18fe03ec079811f021e133416d87c3006f03a422e823a806b104401d4031806a00c41b58b54806300c45908003039200045b18035006e1a5c702836115d62d62018c00316c600042ad8031167e086402788b68063011c5b180030ab60004142803506da0dac5af8b55080200c40fd403582fe2d6a017c049108d00b601683bb047d00b674981ad080d008610e804f0b5500161b58c1700662c841a0800381420d84050800306d63452001c02d01420db400180210509000e69f8c9d0006336c6a1803508021c1c36b8e050daa37542778d270142000403d8a2d02ea3514111824118da01fc4ec8c1c800702e468a80a3050a34e41fd80050006011460e4005814602e46a2802f108d000e05182851a8602e468a80351a720fec38386dd0d0e032c0538cc1000a048405286b31a6a0a1c050823909f6303c1b0836d06fe010c55885150006021403140b9814600cc3f240a3808e02e405187c08173028405c836b1a2a00b410f81c6805b00b405040b99caa0a1c00740a38066345401080a1817e350c0518b610142307424d814f0a420d9469340a38d822d82050c0b90142011c05140b99a861b1425f80010936345436284ef03b231b405c8c9d0402088c023872309320a1436d8d27006a0be41b384011a7d02e600085650936086445b40a1808e028468a80b91a8a121436240a19a5a00cc707865f04b215945b081b50936086463680a1193a088c12a87eb00aa348205cc2851bd61b7434e80b904061bfc60e80f5005e336c0ee835d1982159424d808b00a6220a07ac2f70d8902e617b86c5050a37ac36e8687080a00bc66d874f1a8630741c1820d057e01da017c02f017202fa017c285006634546f586dd0d3a00bc60e40bf80661584696403b816a00ea05cc03301723452016cd4309de0db469f82f7017e3514114807b1c0e00b205fc00106da34fc01082850ae6295c60e4021808e30746a184ef06da0bdc00f8d3f00421a6c36d873d07e634e2010c001004200dc5b081b50bed02e6023828509e637ac36b8e0500f700041b683611a7e349c7888d42805b1cf46f581911839005603485bd00d60214014856506da0d843738b810032019475c82dd01ce0f4c00a802d02aa086c15a81c51b7610742d180b8805b0b8400f4019803218ac30340198aca0eb433c801904d613542698a3f196e167c035806900ca16f47498b8103be0f54016807b0d520f4c11681f3056202cc09d407b806619dc66d4019875a09ac26a84d3147e038c33c8cb70262167c0358069000201942eb8e9303be2e0401680bf027603d403d8018827732dc2cf8e9304d628fc098813b0e92377a09dc13917021434071806b00d2019426b84370bce0ac436f40bf987a01541218158805b16f4169821707a60ad42b68267017e00b205cc4250172193a09ac16b0b7a124c17d41318876281a093c5bd023a39b455b4111804605c47614107820e2dda087c03d1759022e0eb808a808b0004022410785aa2dd41958b7e81ff16f42df40d5875a28fa051c04b0205025e3038f00810315944828d5700a202046ac84d909ca025c05180ff043207b410d8c251a1e0cc40f480a5036a03e45de80d517fd03fe02880551209033e0c0815e814701442fb888303aa2da204bcce30102014448282e11a1e086c02a40819ab2355c2b2851a809713f439780a30016041c2f18e4f009605e41e28ce500a6020406785651016025c32289ff01fd025e04b83c507220e2c07f408199ca028c04080d79b1632bc63e80731b19028e040810709fa1cbc025856519ca028c06b822f0c921d22051c04b09fa1cbc08385650bc6393c1e28ce500a6028c0408179101608dc04b810f05be289c18584d10971043e2f1808f0721042614681508103197c10b84fd0e5e020408380330aca012c6728e4f174e033635480cd1209028e06780a3093d041e27e804b1b8e140427e84190cbe1cbc0c28089020e386c2c98559070e03ac32f8a5b043211da083c4fd1cca197c3978419030a0224280840d0826012c0bc8107010a296c10c81f907c622e42b8828309d9041e27e89e70b4215dc075c0c30a0a0ac2073c2d30d52007a061c2d30185035e2f180a31211031626f8194813305fc04c40c38d5200ca02cc059065102be0b786f481332d6c696834308d500663a380af01b202d4083400d83a20492002c0350d0e1a74002864307f6003406180190212339460340198d0e001420280350c86003425983ef07f60264061869d18b6031460380190376333a062cccb07ba121408840c38d0e001401a8643001a0fec5a6833b199d003607380d7001a00d434380c5014a00141f783fb0d3a030c17b80eb035e01346218019039606e400589f1190903ae07380d7001a1a1c00280990d3a0fec061804d01d6043c17b836d15f1043e00c8671040608f42be87a481d70bdc5c382070032072c0dc800b0afa321a073c0d7001a00d434380c5014a00141ee80eb00723c4c5d680e681d7) (q (ReplayFast.packedGroup 6 0x19044828089004e086410e82330c7e315415986a9000600bc1b5836d003d00be6988f0b19ad008e01180f0804f009c10c8043005a06341ca8dc7007500b60048904804f02240048047043a0864013823f005a00dc01782210086080c04280390d52351c650855d1c1e041c68c8367093234a201cc3d91c1e002411f825b124a03c401c8231011612242568061061d00e611f83950aa20cca01bc21d028d00b60048087043208fc49280f1043a04240a880e5049a093c04484490f7a068c23c83630e222e2c1db82bb1009009e0048219004e024a00fc01f0049009e4928026804b002457a4023808e003c285401f843a011c083821d0c46086402380890119005640087fb0f6a196c3f840098012005401c80570e7e012a004c01f0bba04540118009003e1d0c2124023803e15940168015075a0dac19c8247061a32dc0294009803e005402080230012036405a856506d60db41a385688013002400a81ad053201bc02080d10a82005411f401f801200b400a801f008201bc0d682990b460344012401f835a005473a8037003e00b409c802d002a15941b5824701fa08fc02a8e790436106a012c541047d007e0d6801e801315941d6836b001232dc1234015804a019400a8059043a013a02cc02503ca15941b581ad005a019a00ac0250aca0dac0d6802d002a019c0f24015804a03d42b2801506d606b4016804f0432011c00785a3075a0db465b808d05e90096006856506d60db41d78287002a06b40168b81072a0094007804f043a086402385a300c6041c60486aa804b009407c80390aca0094069820306c20dac1b683af002a06b40168b8100d202842d1829502ae0492012c0590ac900562b28025008e005402cc1e106d6016a00ac565004a0dac0d6802d022203e400a402580ee15940d6802d004a00141b58014804b01dc0128079000a076c016856501e603ec006836b05d6016407383ad0c061be203cc0d50ac900963738025000a021406540778aca0dac2b283ad0aca06b41b6802d048e10945f88cb709f60782033c0150009018e35482af17f21094046405b8c5e091a02cc00d066a02e4073404b877208fa010c7750cda1f0c03c83c8803f1524041401981e20a5c107800b801600641aa80f08017007c2cb80430326002c33282971c36188200fc597008637140c980190b2216640778665013e185400f8747052e03d472381b30c3e131a00fc5970086064c2858019803203c409b800b0b22165c2cc85a711720c2470d804b05fe1dd42c885970b32169c2dd81231c36199403e805900a1002e2c8859701be007c00586130c3619941b4806700c6056c2dc8020803f186c00580990c260dbc005861b003e012e332830504d610ec047400b8b22165c00581410266012c322859900b6019e24883b080b7037414b85a68017165c30986650632105c30d859101de016c0058067017601dc081400b8922184c18c866502b616e407786a10016026a02dc6130cca056c2dc80ef082e0c6402d861b0b32027415886a101361244005c519087a0b84005409d8286052c0a6810102523842033c41702b6045c0fa80668137166409b8af481231ab43fd408f8b2e0312037c02300dd007600e809a810f03c424f4083811e08fa03ac29701210176162827880b702cc14f403780460172017c0f10361006614b80f0801b0224002c1c700320a5c2d580a9001a00dc02d8005005e385403a402f838e2e0c749800102ee00c4001832f0ba20d2468f865f0c5e0782002c05b006e00340e385ab17063a4c2ab81b50002008c0bb80030062211c1a1802f0b6210cc0028d3b030e34f202dc1150b5500de2d5856506da071c00c80f301f2003409580d2801b00640e385ab0aca1b9c5c08b831d260a5c05481b500020b640c5802302260eb402d81dd03b601a4035836d01060dac1b08135005214cc09380a5001a0f7404e80370e320bf2006c4650b46003202dc019038e16ac2b283ad03162e0c74982d90aae0a440da804f01060dac04381e1018632dc06d805b129627d41788221019d016605883b1014e0d44312401980322e0c76c85aa8043007c02c8846803300840e380010b5615941dd80a90c6e0e542eb810f11b2237c0368837003203aa087c5ab00420eec00c81030046043a010cb83004205ac12583230dca3a4c00c810f838e040c0f282d91cb21bda010c1c70042187c70881e503c618e4780865f048d00861258019838e2e0c00c80651d260b640bb802081d305840b480e8820f04bc1c441059016041a07ac1df001e078a078c1ad096d03ae01181028183030401440e982ca1eea072c24d0ea1037e2de82ac818b16f406240cb8b7a07e2063c5bd0231030e2de8662817f16f406340b98b7a0892053c5bd0279028e2de83d2814316f408e407f8b7a0f0203dc5bd0209019e2de84e080c716f426f405f8b7a1372025c5bd09a101262de83f4808b16f41f140298b7a00a201ec5bd077d00ee02a8050806f2bfc13a831f066e2f32019c36b0095003e00780370d463b640238ce50e9208d448240218066007a007cce5007a011c01b81850e92003c01084fb0b1e011401d8904808b16f41e880e507c609fc0fc403b801e09bc0078b81008e00dc01e80210b1e017c0c28bf901d60052010c00f004200dc023818519ca000401d890500ca39ec3348b810aca) (ReplayFast.packedGroup 5 0x66c38a86d10072306c1298032807300a4004803700da15ba017c037089217240b18029001211e40cd87150da21c3439b82ef0a76094c002802f0067008415d87f0805300e40008045007600b401180410052003c0778001008a0084019803b0bf220ec01b402185920082014c029009600c2014c023005a00ec01b806d0ece0a1c0218029007a38aa025c00101120112020c28703ee010a01dc00101e201040164021807a000a00bc00b0915002601d8659074e00e4255880100421fdc0048517097a1fe400b84450b5e172464c8471076a04fc2e94021874e00e42558801072a0f143fa865902da1ed461d847d19761a9424186350ff2385c08583b30aba166a00dc0e3004202ba009cc3915de004a008c011003601a402f4009801219fa024c0091259011e0048882808b002445b404380120182020c00900e900f600480b6807700240e6403980120e8a01bc009012100ce0048bfe80630024427402b8012244a014c0091239009e00488ea804b0024491401f80121ff200ec0091265003e0048946800f002449d4003843e002410e80030032007c10c8043010a2e9c24a8e2f117200740038231001e02b4255840d017a202c03f82df01ad003e00e8365001e0cc2003c0431dbe165427d81d9000e0d940288511007a0d4465b40078012165400384ab017a1444082401d8012000c10e801f092a38bc0218ba71dbe165427d808504320d84003801d0342241200ecba709f6165424a8e2f000e22e476f80190462002448483950b1203bc28980c70fce00741d587e901d203d414384b4803b0b9400483b0800f0124296803c80070864021821d004602140448003005a00240c6801d019a1aa401481a10049000e0158033004e008c10c821d0406000c07a81d9006210bc2ad84e50676020464b83610402343438e80711baa001c528834d065e08841b980971a1500ae0138023043208740eb81dd006e00c4001802b0676325c0398c64806f00240218023031a02240eb80cc80670024044802700460634021821d006e075c0668032806f003c023810280670e540ee86c480570cec015402581460092013c0330012008c02381031cea1cb4482402584c217f401e401f8012007c27d8219008608740238085004e006401b85a50af215ec012851f040a2412012c009120a00740228024806f013400f4027803e010c76f8009003e025402380850432010c64885a30af2241400e8045052e00960078e370181007e00f8023801212da00fc0090046022410c8043043a063400f81d7005a08c462a80cd0006009c012802f993215ba013cd47194201cc637401f8012003c01180471c6e))) (q (ReplayFast.packedGroup 4 0x9143e287ef0fc60b042bf8e2b0fe6181c3fb821b06063492001c00d00021ed42fc801f00060a1c1c98c3d0f8a038405f80c9002616a412287e28007000400f84ab10022b14366805d0e6e1fe405583850fed000601b80030bf211340008037008200343da8163000a00a4004837b0e2a1b44582800b0cc1000601680230006003400080410fea00140148009050e30f43028ea11c56067431e81e7007a07c407f8a710029000e01b8041001a1ed40148009000620043b387f1006e000402087f5000a00a4004801700da1f8c143803e8007010400687b500021fd40148009006e00640c182b70ff203dc50a4001805200042aa8089000600a412987b48007000c00bc2210059000e01b81630052002423c819b0e2a1b44001806d14d6094c002800b806615ba001c2870052002409080010072002c02087d50046005c169801503ce000a00bc02f0bf2320c3f780010faa07b44a087f3002e01540b34017806e058c014800908f2066c38686f31d0e1fda005c02f0bf219940058017194e00dc0b18029001211e40cd87090df6094c00280210ff21fdc08687f0807300a412987e2805f008c01c8287005e00dc2248029001201043f7802d05c20674715827d03ce00f412b82a10fe101061298028807300a40008555006e058c014800908f2) (q (ReplayFast.packedGroup 3 0x1c4c09682d7002201ec03580a30c71002600084ab001e30e401882c50bf2000c0b2802b008614ec367868d0e620124004801d0156001c23a8e5e8013000c0b280010956003c162853b0d9a1aec379844504e63a140cb802504863acc0134005849a000e001801f000a0a5c12787c4800b000c000866d000a1fdc00d83cb194e00d42c240058002000c3ba8483000600040df87ef0b6600143fa8c390f6a007c25588010ca61fe425386310a7a1fca002c0030f160002001c0050bf200042558801001a1ed400187f50b46008c00482910e621fba004c5f9000212ac4008c99000212ac61d87b5003e2004225824f01da) (ReplayFast.packedGroup 2 0x6094c01d85f9000a011c00084ab001e30e40b78031058a00240708291034a002c00e8445000e00941898303001a0bac05f400d8956168c0248c991b09001e0008c39006212ac00784bd0756001c1e284730091002e148816f1bce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21352 : (runProg 6 (evenMask 217) (s21352,get4 s21352 0) p21352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s21352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1075,Z6208,Z1075,Z1075⟩,⟨Z2154,Z7198,Z2154,Z2154⟩,Z3177⟩,⟨⟨(R u70 Z281 70),(R (R Z5228 u26 26) u90 90),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1390,Z6535,Z1390,Z1390⟩,⟨Z2375,(R Z7381 u118 118),Z2375,Z2375⟩,Z3395⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5500,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1765,(R (R Z6703 u116 116) u118 118),Z1765,Z1765⟩,⟨Z2594,(R Z7678 u108 108),Z2594,Z2594⟩,Z3741⟩,⟨⟨Z864,Z5841,Z864,Z864⟩,⟨Z2010,(R Z6867 u118 118),Z2010,Z2010⟩,⟨(R u113 Z2955 113),(R (R Z7788 u108 108) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4408 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4894 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z6286 u118 118),Z1129,Z1129⟩,⟨(R Z2186 u108 108),Z7247,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u24 Z372 24),(R (R Z5313 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1468 u31 31),Z6570,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7443,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3500⟩,⟨⟨Z671,(R (R Z5531 u26 26) u90 90),Z671,Z671⟩,⟨(R u36 Z1821 36),Z6753,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2706 49),(R Z7702 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3813⟩,⟨⟨Z950,Z5864,Z950,Z950⟩,⟨Z2040,(R Z7065 u116 116),Z2040,Z2040⟩,⟨(R Z3013 u90 90),(R (R (R Z7846 u108 108) u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4680⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5099,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1189 24),Z6412,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u36 Z2247 36),(R Z7276 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u127 Z3255 127)⟩,⟨⟨Z455,Z5362,Z455,Z455⟩,⟨(R u32 Z1514 32),(R Z6618 u116 116),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2509 49),(R Z7585 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3589⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5582 u26 26) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1837 36),Z6783,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2823 63),Z7729,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3868⟩,⟨⟨(R u24 Z977 24),Z5995,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2109,(R Z7132 u108 108),Z2109,Z2109⟩,(R u127 Z3061 127),(R Z4768 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5178,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,(R Z6474 u108 108),Z1280,Z1280⟩,⟨Z2343,(R Z7338 u108 108),Z2343,Z2343⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5418 u26 26) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6664 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2540 113),Z7643,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3666⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5822,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z6836 u116 116),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7757 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,(R Z4038 u72 72)⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z6151 u108 108),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2138,Z7169,Z2138,Z2138⟩,(R Z3120 u108 108),(R Z4798 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4877 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1080 24),(R Z6223 u116 116),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2168,(R Z7225 u118 118),Z2168,Z2168⟩,Z3195⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z5288,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u32 Z1399 32),Z6547,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2380,(R (R Z7389 u108 108) u116 116),Z2380,Z2380⟩,Z3451⟩,⟨⟨(R u15 Z621 15),Z5506,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,(R Z6708 u116 116),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3758⟩,⟨⟨(R Z888 u26 26),Z5846,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2022,(R (R Z6875 u108 108) u116 116),Z2022,Z2022⟩,⟨Z2965,(R Z7795 u116 116),Z2965,Z2965⟩,Z4634⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4899 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,Z6310,Z1168,Z1168⟩,⟨Z2191,(R Z7252 u108 108),Z2191,Z2191⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z415 1),Z5325,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,Z6580,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7451 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3519⟩,⟨⟨Z704,(R (R Z5567 u26 26) u90 90),Z704,Z704⟩,⟨(R u36 Z1825 36),(R Z6759 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2743 113),Z7711,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3830⟩,⟨⟨Z960,Z5868,Z960,Z960⟩,⟨Z2050,(R Z7113 u108 108),Z2050,Z2050⟩,(R Z3017 u90 90),Z4698⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5108 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z6422,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2254,(R (R Z7284 u108 108) u116 116),Z2254,Z2254⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5401,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1535,Z6630,Z1535,Z1535⟩,⟨(R u113 Z2525 113),Z7617,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614⟩,⟨⟨(R u79 Z746 79),(R (R Z5586 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R Z6791 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2841 127),Z7734,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3878⟩,⟨⟨(R u24 Z983 24),(R Z6010 u108 108),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2115,Z7136,Z2115,Z2115⟩,Z3071,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5188,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1286 u90 90),(R Z6483 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,(R Z7348 u108 108),Z2348,Z2348⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5427 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6675 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z7649 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3686⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5826,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1961 102),Z6841,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7761 u108 108) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4184⟩,⟨⟨Z1046,(R Z6159 u116 116),Z1046,Z1046⟩,⟨Z2142,Z7178,Z2142,Z2142⟩,(R u63 Z3127 63),(R Z4809 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4884 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1089 24),Z6252,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2172,Z7238,Z2172,Z2172⟩,Z3201⟩,⟨⟨(R u15 Z309 15),Z5295,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1428 76),Z6555,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2388 102),Z7426,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3465⟩,⟨⟨(R u79 Z646 79),(R (R Z5517 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1811,Z6737,Z1811,Z1811⟩,⟨(R u113 Z2636 113),(R Z7692 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3762⟩,⟨⟨Z913,Z5851,Z913,Z913⟩,⟨Z2028,Z6880,Z2028,Z2028⟩,⟨Z2992,(R Z7831 u116 116),Z2992,Z2992⟩,Z4654⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5059 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1177 u88 88),Z6336,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2230,(R Z7260 u108 108),Z2230,Z2230⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5333 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,(R Z6590 u116 116),Z1496,Z1496⟩,⟨Z2477,(R Z7472 u118 118),Z2477,Z2477⟩,Z3553⟩,⟨⟨(R u70 Z711 70),(R (R Z5573 u26 26) u90 90),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u36 Z1829 36),Z6764,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2775,Z7717,Z2775,Z2775⟩,Z3849⟩,⟨⟨Z967,Z5872,Z967,Z967⟩,⟨(R (R Z2081 u72 72) u100 100),Z7121,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R u63 Z3025 63),Z4716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5113 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1201 24),(R Z6440 u116 116),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2303,(R Z7288 u118 118),Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨(R u76 Z489 76),Z5406,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6642 u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z7626 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),Z5648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),(R Z6824 u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),Z7740,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3885⟩,⟨⟨(R u24 Z987 24),(R Z6018 u116 116),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2128,(R Z7158 u108 108),Z2128,Z2128⟩,Z3091,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5193,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1364 u31 31),Z6508,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2354,Z7353,Z2354,Z2354⟩,Z3317⟩,⟨⟨(R u76 Z594 76),Z5449,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6683 u108 108) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z7657 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5831,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6846 u118 118),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z7766 u116 116) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4301⟩,⟨⟨Z1053,Z6168,Z1053,Z1053⟩,⟨Z2146,Z7184,Z2146,Z2146⟩,(R u127 Z3152 127),(R (R (R Z4814 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4889 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1108 70),Z6272,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2182,(R Z7243 u108 108),Z2182,Z2182⟩,Z3216⟩,⟨⟨(R u79 Z343 79),Z5308,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6560 u116 116),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2397,Z7437,Z2397,Z2397⟩,Z3493⟩,⟨⟨(R u79 Z657 79),(R (R Z5526 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),(R Z6745 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z7696,Z2665,Z2665⟩,Z3774⟩,⟨⟨Z940,Z5856,Z940,Z940⟩,⟨(R u36 Z2036 36),Z7043,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3003,(R Z7836 u108 108),Z3003,Z3003⟩,Z4661⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5083,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z6344 u118 118),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R Z2240 u108 108),Z7268,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5338 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1502 32),(R Z6596 u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2502 u108 108),(R (R Z7486 u116 116) u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3574⟩,⟨⟨(R u70 Z717 70),(R (R Z5577 u26 26) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u36 Z1833 36),(R Z6776 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2779 u38 38),(R (R Z7724 u108 108) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3861⟩,⟨⟨Z973,Z5990,Z973,Z973⟩,⟨Z2095,Z7127,Z2095,Z2095⟩,(R u127 Z3050 127),(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5174,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1259 u26 26),Z6456,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2326,(R Z7304 u116 116),Z2326,Z2326⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z510 u90 90),Z5413,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6652,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z7638 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3637⟩,⟨⟨(R u79 Z754 79),Z5818,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,Z6831,Z1912,Z1912⟩,⟨Z2871,(R Z7752 u118 118),Z2871,Z2871⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨Z999,Z6128,Z999,Z999⟩,⟨Z2134,(R Z7163 u108 108),Z2134,Z2134⟩,Z3101,(R Z4794 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5215,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1376,(R Z6523 u116 116),Z1376,Z1376⟩,⟨Z2361,(R Z7365 u108 108),Z2361,Z2361⟩,Z3324⟩,⟨⟨(R u76 Z605 76),Z5495,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1737 u38 38),(R Z6692 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2575 113),(R Z7671 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5835,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,(R Z6853 u116 116),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z7779 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4360⟩,⟨⟨Z1070,Z6196,Z1070,Z1070⟩,⟨Z2150,Z7192,Z2150,Z2150⟩,(R u127 Z3163 127),(R (R (R Z4821 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4831 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z6212,Z1076,Z1076⟩,⟨Z2155,(R Z7199 u116 116),Z2155,Z2155⟩,Z3185⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R (R Z5232 u26 26) u90 90),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1392,Z6536,Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z7382,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3417⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5502,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u36 Z1770 36),(R (R Z6704 u116 116) u118 118),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2597 49),(R (R Z7679 u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3745⟩,⟨⟨(R Z885 u26 26),Z5843,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2013,Z6868,Z2013,Z2013⟩,⟨(R u113 Z2956 113),(R (R Z7789 u108 108) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4896 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1130 24),(R Z6288 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2187,Z7248,Z2187,Z2187⟩,(R Z3228 u118 118)⟩,⟨⟨(R Z375 u6 6),Z5322,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R Z1470 u31 31),Z6572,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7444,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3501⟩,⟨⟨Z690,(R (R Z5563 u26 26) u90 90),Z690,Z690⟩,⟨(R u36 Z1822 36),Z6754,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),(R Z7703 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3816⟩,⟨⟨Z951,Z5865,Z951,Z951⟩,⟨(R u36 Z2047 36),Z7108,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3014 u90 90),(R (R Z7847 u108 108) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4682⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5102 u26 26) u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z6414,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2248,(R Z7278 u108 108),Z2248,Z2248⟩,(R u127 Z3256 127)⟩,⟨⟨Z459,Z5394,Z459,Z459⟩,⟨(R u32 Z1515 32),(R Z6619 u116 116),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2510 49),(R Z7592 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3591⟩,⟨⟨(R u79 Z742 79),(R (R Z5583 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1838 36),Z6784,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2834 127),(R (R Z7730 u116 116) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨Z980,Z5996,Z980,Z980⟩,⟨Z2110,Z7133,Z2110,Z2110⟩,(R u127 Z3062 127),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5183,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1282 u90 90),(R Z6475 u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,(R Z7340 u116 116),Z2344,Z2344⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5419 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6666 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2541,Z7645,Z2541,Z2541⟩,Z3680⟩,⟨⟨(R u15 Z762 15),Z5823,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1955 102),(R Z6837 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7758,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R Z4040 u72 72)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6152 u108 108),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2139,(R Z7171 u116 116),Z2139,Z2139⟩,(R (R Z3121 u108 108) u116 116),(R (R (R Z4799 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4879 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1083,(R Z6226 u118 118),Z1083,Z1083⟩,⟨Z2169,(R Z7233 u108 108),Z2169,Z2169⟩,Z3196⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z5289,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨(R u32 Z1401 32),Z6548,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u102 Z2382 102),(R (R Z7395 u116 116) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3452⟩,⟨⟨(R u15 Z622 15),Z5507,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R Z6710 u118 118),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z7688,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3759⟩,⟨⟨(R Z889 u26 26),Z5848,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2024,(R (R Z6876 u108 108) u118 118),Z2024,Z2024⟩,⟨Z2977,(R (R Z7824 u108 108) u116 116),Z2977,Z2977⟩,Z4636⟩⟩,⟨⟨⟨Z35,(R Z4900 u72 72),Z35,Z35⟩,⟨Z1171,Z6312,Z1171,Z1171⟩,⟨Z2212,Z7253,Z2212,Z2212⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z423 1),Z5326,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1482,(R Z6583 u108 108),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7458 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525⟩,⟨⟨(R u70 Z705 70),(R (R Z5568 u26 26) u90 90),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u36 Z1826 36),Z6760,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2745 113),(R Z7713 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3842⟩,⟨⟨Z964,Z5869,Z964,Z964⟩,⟨(R u102 Z2058 102),(R Z7115 u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u63 Z3019 63),Z4704⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5109 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z6428,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u36 Z2256 36),(R (R Z7285 u108 108) u118 118),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5402,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1536,Z6632,Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z7618 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615⟩,⟨⟨(R u79 Z747 79),Z5635,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),Z6811,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R Z7736 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩,⟨⟨Z984,(R Z6011 u108 108),Z984,Z984⟩,⟨Z2116,(R Z7140 u108 108),Z2116,Z2116⟩,Z3085,(R Z4780 u72 72)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5189,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1287,(R Z6488 u118 118),Z1287,Z1287⟩,⟨Z2349,Z7349,Z2349,Z2349⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5428 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6676 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z7650 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3697⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5827,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6842,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7762 u108 108),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z4242⟩,⟨⟨Z1048,(R Z6160 u116 116),Z1048,Z1048⟩,⟨Z2143,Z7179,Z2143,Z2143⟩,(R u63 Z3128 63),(R Z4810 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4886 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1091 24),Z6256,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2179,Z7239,Z2179,Z2179⟩,Z3209⟩,⟨⟨(R u15 Z320 15),Z5299,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1429,Z6556,Z1429,Z1429⟩,⟨(R u102 Z2389 102),(R Z7429 u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3488⟩,⟨⟨(R u79 Z647 79),(R (R Z5518 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z6738,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2645 u116 116),Z7693,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3763⟩,⟨⟨(R Z914 u90 90),Z5853,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2029,(R (R Z6881 u116 116) u118 118),Z2029,Z2029⟩,⟨Z2994,(R Z7833 u108 108),Z2994,Z2994⟩,Z4656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5066,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1179 u88 88),(R Z6338 u116 116),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),Z7261,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5335 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R Z6591 u116 116),Z1497,Z1497⟩,⟨Z2478,(R Z7474 u108 108),Z2478,Z2478⟩,Z3560⟩,⟨⟨(R u70 Z714 70),(R (R Z5574 u26 26) u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u36 Z1830 36),Z6768,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2776 u38 38),(R Z7718 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3854⟩,⟨⟨Z969,Z5960,Z969,Z969⟩,⟨Z2083,(R Z7123 u108 108),Z2083,Z2083⟩,(R u63 Z3037 63),Z4732⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5114 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z6442 u118 118),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2304,(R (R Z7290 u116 116) u118 118),Z2304,Z2304⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z496 76),Z5408,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6646 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z7631 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),Z5650,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),(R Z6826 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),(R Z7743 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z3986 u72 72)⟩,⟨⟨(R u24 Z988 24),(R Z6019 u116 116),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2130,Z7159,Z2130,Z2130⟩,Z3092,(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5194 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1366 u31 31),Z6512,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2355,(R Z7357 u108 108),Z2355,Z2355⟩,Z3318⟩,⟨⟨(R u76 Z599 76),Z5450,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6687 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z7662 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5832,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6847,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z7767 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4302⟩,⟨⟨Z1057,Z6172,Z1057,Z1057⟩,⟨Z2147,(R Z7185 u116 116),Z2147,Z2147⟩,(R u127 Z3153 127),(R (R (R Z4818 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4890 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1110 70),(R Z6276 u108 108),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2183 u108 108),Z7244,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3222⟩,⟨⟨(R u79 Z344 79),Z5310,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,(R Z6562 u118 118),Z1447,Z1447⟩,⟨Z2401,Z7440,Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u79 Z658 79),(R (R Z5528 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z6748,Z1817,Z1817⟩,⟨(R u36 Z2666 36),Z7698,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3794⟩,⟨⟨Z941,Z5858,Z941,Z941⟩,⟨(R u36 Z2037 36),Z7047,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3005,Z7839,Z3005,Z3005⟩,Z4668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5085,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1185 24),Z6404,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2241,(R Z7270 u118 118),Z2241,Z2241⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5339 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1503 32),Z6600,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2503 u108 108),(R Z7488 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3575⟩,⟨⟨Z720,(R (R Z5578 u26 26) u90 90),Z720,Z720⟩,⟨(R u36 Z1834 36),(R Z6777 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2806,(R (R Z7725 u108 108) u118 118),Z2806,Z2806⟩,Z3863⟩,⟨⟨Z974,Z5991,Z974,Z974⟩,⟨Z2104,Z7128,Z2104,Z2104⟩,(R u127 Z3051 127),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5175,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1260 u26 26),Z6460,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2327,(R Z7327 u108 108),Z2327,Z2327⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z531 15),Z5414,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6655 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z7640 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3639⟩,⟨⟨(R u79 Z755 79),Z5819,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z6832,Z1923,Z1923⟩,⟨(R u24 Z2872 24),Z7753,(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R Z4018 u72 72)⟩,⟨⟨Z1004,Z6132,Z1004,Z1004⟩,⟨Z2135,(R (R Z7164 u108 108) u116 116),Z2135,Z2135⟩,Z3110,(R Z4795 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5219,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R Z6528 u118 118),Z1382,Z1382⟩,⟨Z2364,(R Z7367 u116 116),Z2364,Z2364⟩,Z3326⟩,⟨⟨(R u76 Z608 76),Z5496,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u102 Z1755 102),(R Z6696 u118 118),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2576 113),Z7672,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5836,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,(R Z6854 u118 118),Z2002,Z2002⟩,⟨(R u113 Z2947 113),Z7781,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4392 u26 26) u90 90)⟩,⟨⟨Z1071,Z6198,Z1071,Z1071⟩,⟨Z2151,Z7193,Z2151,Z2151⟩,(R u127 Z3164 127),(R (R (R Z4822 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4846 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1077 24),(R Z6216 u108 108),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2156,(R Z7200 u118 118),Z2156,Z2156⟩,Z3191⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z5233 u26 26) u90 90),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1393,Z6538,Z1393,Z1393⟩,⟨Z2377,(R Z7383 u108 108),Z2377,Z2377⟩,Z3418⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z5503,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u36 Z1773 36),(R Z6706 u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2598 49),(R (R Z7680 u108 108) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3746⟩,⟨⟨(R Z886 u26 26),Z5844,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2015,(R Z6869 u108 108),Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z7790 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4897 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1155 u31 31),Z6292,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2188 u108 108),Z7250,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3229 u118 118)⟩,⟨⟨Z406,Z5323,Z406,Z406⟩,⟨(R Z1471 u31 31),Z6574,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7448 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3506⟩,⟨⟨(R Z695 u6 6),(R (R Z5564 u26 26) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u36 Z1823 36),Z6755,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2719 49),Z7704,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3817⟩,⟨⟨Z952,Z5866,Z952,Z952⟩,⟨(R u36 Z2048 36),Z7111,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3015 u90 90),(R Z7850 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4688⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5103 u26 26) u90 90),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z6416,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u36 Z2250 36),Z7279,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5398,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u32 Z1516 32),(R Z6620 u116 116),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2515 49),(R Z7595 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3596⟩,⟨⟨(R u79 Z743 79),(R (R Z5584 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6786,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z7731 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨(R u24 Z981 24),Z6002,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2112,(R Z7134 u116 116),Z2112,Z2112⟩,(R u127 Z3063 127),(R (R (R Z4770 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨Z139,Z5185,Z139,Z139⟩,⟨(R Z1283 u90 90),(R Z6476 u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,Z7343,Z2345,Z2345⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5423 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1659,(R Z6668 u118 118),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z7646,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3683⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5824,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6838,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7759 u108 108),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z4164⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z6155,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2140,Z7176,Z2140,Z2140⟩,(R (R Z3122 u108 108) u116 116),(R Z4806 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4880 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1085,Z6232,Z1085,Z1085⟩,⟨Z2170,(R Z7235 u116 116),Z2170,Z2170⟩,Z3197⟩,⟨⟨Z300,Z5293,Z300,Z300⟩,⟨(R u32 Z1412 32),(R Z6551 u108 108),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u102 Z2385 102),(R Z7396 u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3456⟩,⟨⟨(R u15 Z634 15),(R (R Z5514 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,(R Z6712 u118 118),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z7689,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3760⟩,⟨⟨Z903,Z5849,Z903,Z903⟩,⟨Z2025,(R Z6877 u108 108),Z2025,Z2025⟩,⟨(R Z2989 u26 26),(R (R Z7825 u108 108) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4638⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4901 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1174,Z6314,Z1174,Z1174⟩,⟨Z2214,(R Z7254 u116 116),Z2214,Z2214⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5327 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,(R Z6584 u108 108),Z1494,Z1494⟩,⟨Z2454,(R Z7459 u118 118),Z2454,Z2454⟩,Z3536⟩,⟨⟨(R u70 Z708 70),(R (R Z5569 u26 26) u90 90),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u36 Z1827 36),(R Z6761 u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2750 u118 118),(R Z7715 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3847⟩,⟨⟨Z965,Z5870,Z965,Z965⟩,⟨(R u102 Z2059 102),Z7117,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u63 Z3023 63),Z4710⟩⟩,⟨⟨⟨Z88,(R (R Z5111 u26 26) u90 90),Z88,Z88⟩,⟨(R u32 (R u24 Z1199 24) 32),Z6436,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u36 Z2259 36),(R Z7286 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5404,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1546,(R Z6636 u108 108),Z1546,Z1546⟩,⟨(R u113 Z2527 113),(R Z7623 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3616⟩,⟨⟨(R u79 Z748 79),Z5638,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R Z6813 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R Z7738 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3881⟩,⟨⟨Z985,(R Z6012 u108 108),Z985,Z985⟩,⟨Z2121,(R Z7142 u116 116),Z2121,Z2121⟩,Z3086,(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5191,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1341,Z6492,Z1341,Z1341⟩,⟨Z2351,(R Z7350 u116 116),Z2351,Z2351⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5429 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6679 u108 108) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z7651,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3701⟩,⟨⟨(R u79 Z788 79),Z5828,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z6843 u108 108),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨Z2912,(R Z7764 u118 118),Z2912,Z2912⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1051,(R Z6162 u118 118),Z1051,Z1051⟩,⟨Z2144,Z7181,Z2144,Z2144⟩,(R u63 Z3140 63),(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4887 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1094,Z6260,Z1094,Z1094⟩,⟨Z2180,Z7240,Z2180,Z2180⟩,Z3210⟩,⟨⟨(R u79 Z340 79),Z5301,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1430 76),(R Z6558 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2391 102),(R Z7432 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3489⟩,⟨⟨(R u79 Z648 79),(R (R Z5519 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),Z6742,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2661 36),(R Z7694 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3764⟩,⟨⟨(R Z915 u90 90),Z5854,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2030,(R Z6882 u116 116),Z2030,Z2030⟩,⟨Z2997,(R (R Z7834 u108 108) u116 116),Z2997,Z2997⟩,Z4658⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5071,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R Z6339 u116 116),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),(R Z7262 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5336 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,(R Z6592 u116 116),Z1499,Z1499⟩,⟨Z2479,(R (R Z7480 u108 108) u116 116),Z2479,Z2479⟩,Z3561⟩,⟨⟨(R u70 Z715 70),(R (R Z5575 u26 26) u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u36 Z1831 36),Z6769,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2777 u38 38),(R Z7720 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3858⟩,⟨⟨Z970,Z5964,Z970,Z970⟩,⟨Z2084,Z7124,Z2084,Z2084⟩,(R u127 Z3045 127),(R (R (R Z4754 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5137,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1205 24),(R Z6444 u118 118),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2318,(R Z7291 u116 116),Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z498 76),Z5411,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1550 u96 96),(R Z6648 u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2531 113),Z7633,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3632⟩,⟨⟨(R u79 Z752 79),Z5693,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),Z6829,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2855,(R Z7749 u108 108),Z2855,Z2855⟩,(R Z3992 u72 72)⟩,⟨⟨(R u24 Z989 24),(R Z6020 u116 116),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2131,(R Z7161 u118 118),Z2131,Z2131⟩,Z3094,(R (R (R Z4785 u26 26) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5205,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1369,(R Z6516 u108 108),Z1369,Z1369⟩,⟨Z2358,(R Z7359 u116 116),Z2358,Z2358⟩,Z3320⟩,⟨⟨(R u76 Z602 76),Z5451,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6688 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7668 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5833,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z6849,Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z7768 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4303⟩,⟨⟨Z1058,Z6191,Z1058,Z1058⟩,⟨Z2148,(R Z7186 u118 118),Z2148,Z2148⟩,(R u127 Z3154 127),(R (R (R Z4819 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4891 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1119 70),Z6280,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R Z2184 u108 108),(R Z7245 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z346 79),Z5311,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,(R Z6564 u118 118),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7441 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3496⟩,⟨⟨(R u79 Z659 79),(R (R Z5529 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1819 36),Z6749,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2669,(R Z7700 u108 108),Z2669,Z2669⟩,Z3810⟩,⟨⟨Z948,Z5859,Z948,Z948⟩,⟨Z2038,(R Z7048 u108 108),Z2038,Z2038⟩,⟨Z3008,(R (R Z7843 u108 108) u116 116),Z3008,Z3008⟩,Z4672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5087,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1186 24),Z6408,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2243,(R Z7273 u108 108),Z2243,Z2243⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z450 65),Z5360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1504 32),Z6602,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2504,(R Z7573 u108 108),Z2504,Z2504⟩,Z3579⟩,⟨⟨(R u15 Z730 15),(R (R Z5580 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1835 36),Z6778,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u63 Z2814 63),(R Z7726 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3864⟩,⟨⟨(R u24 Z975 24),Z5992,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2107,Z7130,Z2107,Z2107⟩,(R u127 Z3056 127),(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5176,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z6464,Z1273,Z1273⟩,⟨Z2328,Z7332,Z2328,Z2328⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5416,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6656 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z7641 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3641⟩,⟨⟨(R u79 Z757 79),Z5820,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1951 102),(R Z6834 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u24 Z2875 24),(R Z7754 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z4034 u72 72)⟩,⟨⟨Z1010,Z6136,Z1010,Z1010⟩,⟨Z2136,(R (R Z7165 u108 108) u118 118),Z2136,Z2136⟩,(R (R Z3118 u108 108) u116 116),(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5222 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,Z6532,Z1388,Z1388⟩,⟨Z2367,(R Z7378 u108 108),Z2367,Z2367⟩,Z3328⟩,⟨⟨(R u76 Z612 76),Z5497,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u102 Z1756 102),Z6700,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2577 113),(R Z7673 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5838,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2004,(R Z6864 u108 108),Z2004,Z2004⟩,⟨(R u113 Z2952 113),(R Z7782 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4400 u26 26) u90 90)⟩,⟨⟨Z1072,Z6200,Z1072,Z1072⟩,⟨Z2152,Z7195,Z2152,Z2152⟩,(R u127 Z3165 127),(R (R (R Z4823 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4876 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1078 24),(R Z6222 u116 116),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2167,(R Z7222 u108 108),Z2167,Z2167⟩,Z3194⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z5234 u26 26) u90 90),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1394,Z6544,Z1394,Z1394⟩,⟨(R u102 Z2379 102),(R Z7388 u108 108),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3420⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z5504,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u36 Z1774 36),(R Z6707 u116 116),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2610 49),(R Z7681 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3756⟩,⟨⟨Z887,Z5845,Z887,Z887⟩,⟨Z2016,(R Z6874 u108 108),Z2016,Z2016⟩,⟨Z2961,Z7793,Z2961,Z2961⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4898 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z6308,Z1167,Z1167⟩,⟨Z2189,Z7251,Z2189,Z2189⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z414 1),Z5324,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,Z6576,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7450 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517⟩,⟨⟨(R u70 Z702 70),(R (R Z5565 u26 26) u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u36 Z1824 36),Z6757,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),(R Z7709 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3823⟩,⟨⟨Z953,Z5867,Z953,Z953⟩,⟨(R u36 Z2049 36),Z7112,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3016 u90 90),(R (R Z7852 u116 116) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4694⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5107 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z6418,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u36 Z2253 36),(R Z7283 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z481 u12 12),Z5399,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1520,(R Z6624 u118 118),Z1520,Z1520⟩,⟨(R u49 Z2524 49),Z7596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R u79 Z744 79),(R (R Z5585 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1891,(R Z6790 u116 116),Z1891,Z1891⟩,⟨(R u127 Z2840 127),(R Z7732 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨(R u24 Z982 24),Z6004,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2113,(R Z7135 u118 118),Z2113,Z2113⟩,Z3068,(R Z4776 u72 72)⟩⟩,⟨⟨⟨Z141,Z5186,Z141,Z141⟩,⟨(R Z1285 u90 90),Z6480,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z7346,Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5426 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6672,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z7647 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3684⟩,⟨⟨(R u15 Z767 15),Z5825,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6839,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7760 u108 108) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z4176⟩,⟨⟨Z1023,Z6156,Z1023,Z1023⟩,⟨Z2141,Z7177,Z2141,Z2141⟩,(R (R Z3123 u108 108) u116 116),(R Z4807 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4881 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1087 24),Z6248,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2171,(R Z7236 u118 118),Z2171,Z2171⟩,Z3200⟩,⟨⟨(R u15 Z308 15),Z5294,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6552 u108 108),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2386,Z7423,Z2386,Z2386⟩,Z3463⟩,⟨⟨(R u79 Z645 79),(R (R Z5515 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1810,Z6732,Z1810,Z1810⟩,⟨(R u113 Z2635 113),Z7690,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3761⟩,⟨⟨(R Z911 u90 90),Z5850,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2027,(R Z6879 u118 118),Z2027,Z2027⟩,⟨(R Z2990 u26 26),(R Z7826 u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4652⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4902 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1176 u88 88),Z6324,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2229,(R Z7255 u118 118),Z2229,Z2229⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5328 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,Z6588,Z1495,Z1495⟩,⟨Z2476,(R Z7469 u108 108),Z2476,Z2476⟩,Z3547⟩,⟨⟨Z710,(R (R Z5571 u26 26) u90 90),Z710,Z710⟩,⟨(R u36 Z1828 36),(R Z6762 u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2774 u38 38),(R Z7716 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3848⟩,⟨⟨Z966,Z5871,Z966,Z966⟩,⟨(R u102 Z2070 102),Z7118,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u63 Z3024 63),Z4712⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5112 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z6438 u116 116),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2300,(R Z7287 u116 116),Z2300,Z2300⟩,(R u127 Z3263 127)⟩,⟨⟨(R u76 Z486 76),Z5405,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6638,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R (R Z7624 u108 108) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618⟩,⟨⟨(R u79 Z749 79),Z5641,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),Z6819,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),(R Z7739 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3882⟩,⟨⟨Z986,Z6016,Z986,Z986⟩,⟨Z2125,Z7157,Z2125,Z2125⟩,Z3087,(R Z4782 u72 72)⟩⟩,⟨⟨⟨Z194,Z5192,Z194,Z194⟩,⟨Z1343,Z6496,Z1343,Z1343⟩,⟨Z2352,Z7352,Z2352,Z2352⟩,(R u127 Z3298 127)⟩,⟨⟨(R u76 Z593 76),(R (R Z5430 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6680 u108 108) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z7655 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3703⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5830,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z6845 u116 116),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u49 Z2920 49),Z7765,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4296⟩,⟨⟨Z1052,(R Z6164 u118 118),Z1052,Z1052⟩,⟨Z2145,(R Z7183 u108 108),Z2145,Z2145⟩,(R u127 Z3151 127),(R (R (R Z4813 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4888 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z6264,Z1107,Z1107⟩,⟨Z2181,Z7241,Z2181,Z2181⟩,Z3215⟩,⟨⟨(R u79 Z341 79),Z5307,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1440 76),(R Z6559 u116 116),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2394 102),Z7434,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),(R (R Z5520 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R Z6743 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2664 36),(R Z7695 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3765⟩,⟨⟨Z917,Z5855,Z917,Z917⟩,⟨(R u36 Z2035 36),(R Z6883 u118 118),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3002,(R (R Z7835 u108 108) u118 118),Z3002,Z3002⟩,Z4660⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5074 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R Z6342 u118 118),Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R Z7263 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5337 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z6594 u118 118),Z1500,Z1500⟩,⟨(R Z2501 u108 108),(R (R Z7481 u108 108) u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3572⟩,⟨⟨Z716,(R (R Z5576 u26 26) u90 90),Z716,Z716⟩,⟨(R u36 Z1832 36),(R Z6774 u108 108),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2778 u38 38),(R Z7723 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3860⟩,⟨⟨(R u24 Z971 24),Z5968,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2086,(R Z7125 u116 116),Z2086,Z2086⟩,(R u127 Z3049 127),(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5173,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,Z6452,Z1235,Z1235⟩,⟨Z2319,(R Z7292 u118 118),Z2319,Z2319⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u76 Z500 76),Z5412,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1551 u90 90),Z6650,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2532 113),Z7636,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),Z5817,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z6830,Z1911,Z1911⟩,⟨Z2859,(R Z7751 u116 116),Z2859,Z2859⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨Z998,(R Z6022 u118 118),Z998,Z998⟩,⟨Z2133,Z7162,Z2133,Z2133⟩,Z3096,(R Z4791 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5208 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1371,Z6520,Z1371,Z1371⟩,⟨Z2360,(R Z7360 u118 118),Z2360,Z2360⟩,Z3322⟩,⟨⟨(R u76 Z603 76),Z5491,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1712,(R Z6691 u116 116),Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z7670 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5834,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1980,(R Z6851 u108 108),Z1980,Z1980⟩,⟨(R u113 Z2943 113),(R Z7777 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z1063,Z6194,Z1063,Z1063⟩,⟨Z2149,Z7191,Z2149,Z2149⟩,(R u127 Z3162 127),(R (R (R Z4820 u26 26) u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4892 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6282 u116 116),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2185 u108 108),(R Z7246 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R Z349 u72 72),Z5312,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1453,Z6568,Z1453,Z1453⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7442 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),(R (R Z5530 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1820 36),Z6752,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2700,Z7701,Z2700,Z2700⟩,Z3811⟩,⟨⟨Z949,Z5863,Z949,Z949⟩,⟨Z2039,Z7049,Z2039,Z2039⟩,⟨Z3012,(R Z7845 u108 108),Z3012,Z3012⟩,Z4678⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5088 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z6410,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u36 Z2244 36),(R Z7275 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z452 65),Z5361,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,(R Z6611 u108 108),Z1510,Z1510⟩,⟨(R Z2505 u108 108),(R Z7583 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3587⟩,⟨⟨(R u15 Z731 15),(R (R Z5581 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1836 36),Z6782,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2820 63),(R Z7727 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3866⟩,⟨⟨(R u24 Z976 24),Z5994,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2108,Z7131,Z2108,Z2108⟩,(R u127 Z3057 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5177,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1277,Z6472,Z1277,Z1277⟩,⟨Z2342,Z7334,Z2342,Z2342⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5417,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6663 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z7642,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661⟩,⟨⟨(R u15 Z760 15),Z5821,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1952 102),Z6835,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u24 Z2878 24),Z7755,(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z4036 u72 72)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z6148,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2137,(R Z7166 u108 108),Z2137,Z2137⟩,(R Z3119 u116 116),(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5223 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,Z6534,Z1389,Z1389⟩,⟨(R Z2369 u38 38),(R Z7380 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3392⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5499,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1762 u100 100),(R (R Z6702 u116 116) u118 118),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2593 u116 116) u118 118),Z7677,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5839,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,(R Z6866 u116 116),Z2009,Z2009⟩,⟨(R u113 Z2953 113),(R Z7787 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4404 u26 26) u90 90)⟩,⟨⟨Z1074,Z6206,Z1074,Z1074⟩,⟨Z2153,(R Z7197 u108 108),Z2153,Z2153⟩,(R u127 Z3166 127),(R (R (R Z4824 u26 26) u72 72) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21352 ok21352)
