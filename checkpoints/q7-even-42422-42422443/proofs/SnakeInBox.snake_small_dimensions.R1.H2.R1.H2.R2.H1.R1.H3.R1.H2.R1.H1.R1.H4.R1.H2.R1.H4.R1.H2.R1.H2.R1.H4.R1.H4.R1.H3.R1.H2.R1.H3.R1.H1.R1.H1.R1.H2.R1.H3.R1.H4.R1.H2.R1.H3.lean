import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s30691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1099008059235991656) (lf 90117)) (node (lf 352291) (lf 963849490866536464) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 864791189650931766) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032807) (lf 7969876222341210996748) (lf 8121032807) (lf 8121032807))) (node (node (lf 79174032212100) (lf 3277173) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 1080966172666970136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 9150666034429723279432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255348851) (lf 7969885233938512265236) (lf 8255348851) (lf 8255348851))) (node (node (lf 720655664502898824) (lf 981891931620196380) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3691405351) (lf 864776895999770652) (lf 3691405351) (lf 3691405351)) (node (lf 135804250415303) (lf 990910678095855704) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 8117513238520078680100) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14698111123) (lf 1080983770423492698) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 1135039055815114796) (lf 516151) (lf 516151)) (node (lf 8389369885) (lf 7969876220142187741192) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 9002983983354093436978) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 981870486713761816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 8855419040162426601526) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 9002956940865608237068) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 12886327440) (lf 1135017065582231576) (lf 12886327440) (lf 12886327440)) (node (lf 598033) (lf 1135026961187029076) (lf 598033) (lf 598033)) (node (lf 68727597867093) (lf 1098959680724336660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526745) (lf 1134992876326518812) (lf 4362526745) (lf 4362526745)) (node (lf 5973401625) (lf 630578721601978376) (lf 5973401625) (lf 5973401625)) (node (lf 16846119099) (lf 801732000116785190) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361549) (lf 981863889643962384) (lf 10537361549) (lf 10537361549)) (node (lf 1630403) (lf 9150503890549486485550) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 972852293282758664) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 8117513256112264724548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 7046750245) (lf 138546786959384) (lf 7046750245) (lf 7046750245)) (node (lf 7315497035) (lf 900825484228100160) (lf 7315497035) (lf 7315497035)) (node (lf 132507057823949) (lf 7969732111551181389844) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 1116999919636250640) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619585683) (lf 1080983764853276696) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369477) (lf 860278798225293332) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863540) (lf 7969759141945038684196) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966516703378) (lf 107214598209590) (lf 98966516703378) (lf 98966516703378)) (node (lf 67623924949035) (lf 918834384642424876) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 7305649318299359805448) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1098969576328986662) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 79170474704912) (lf 221207) (lf 221207)) (node (lf 1026932878649893058) (lf 9150422829054728552500) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 666609717644263436) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 9003002008747719229510) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 837765199679471754) (lf 1080962874132037656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 9150566950839874437184) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 8707628896098669903892) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 112163272884248) (lf 11745239183) (lf 11745239183)) (node (lf 3557072917) (lf 1116978477548273692) (lf 3557072917) (lf 3557072917)) (node (lf 51132995510293) (lf 860285396503117862) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 7748515306650433257508) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 109956800512035) (lf 2214797333) (lf 2214797333)) (node (lf 12550840477) (lf 981894675969933356) (lf 12550840477) (lf 12550840477)) (node (lf 1126020867820241050) (lf 7231889363602151653384) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105591) (lf 990885383489945642) (lf 2105591) (lf 2105591))) (node (node (lf 1318945) (lf 9297969740255699828752) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 1080962874132299828) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 7969741114352389636108) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 9002984000946279481426) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1134986279256752144) (lf 1400995) (lf 1400995)) (node (lf 5973286921) (lf 9298023804341949300790) (lf 5973286921) (lf 5973286921)) (node (lf 108807751488355205487820872) (lf 9002893890470824935436) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109960827576454) (lf 3424633) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 918839882200645656) (lf 16040452267) (lf 16040452267)) (node (lf 16040681615) (lf 1080976068271833164) (lf 16040681615) (lf 16040681615)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 112163272884268) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418967) (lf 7527172387765978988572) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 134153237332072) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 8117540260117842952228) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 9150395804158429397038) (lf 1564855) (lf 1564855)) (node (lf 139103053766861) (lf 9002893888271801679880) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050873) (lf 1062947375842918450) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 95660598984728) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233316286277107722) (lf 8855301948771138011194) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792478765) (lf 9002983962463372509196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740152582155) (lf 3539327) (lf 24740152582155) (lf 24740152582155)) (node (lf 131954281660560) (lf 1080976068271767576) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 7231871364596804927524) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46731190542357) (lf 963877534721294388) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120623129) (lf 9298275991627431346204) (lf 8120623129) (lf 8120623129)) (node (lf 8120901717) (lf 6124985639985762959368) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366109) (lf 882796793409601574) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813397) (lf 702640709660016656) (lf 10805813397) (lf 10805813397)) (node (lf 46734412161093) (lf 1116988373153251374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 8707854069482969071624) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 8117540277710028996676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 303113) (lf 918829986595848216) (lf 303113) (lf 303113)) (node (lf 42336231399437) (lf 9298059838636526469184) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 9002749779680795328532) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112710479126669) (lf 95668450738200) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 1135039055815114776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045651) (lf 860285396368900132) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 9002776810074652622884) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 1135007169977434156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388745191374874) (lf 8117306057544056471560) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664527069) (lf 9002812842170206535722) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10551816850932691550222) (lf 6641611572038928285712) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026932878448541828) (lf 7896071253637961613364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 6567779557548658819084) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 7969939306820854759498) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 900819985864507416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 918844280784126024) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7969795161945964691476) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 117660831105048) (lf 11745222791) (lf 11745222791)) (node (lf 12148170917) (lf 9150368772665060474908) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632852) (lf 1098983323579875366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 8707745998485074772004) (lf 2039929) (lf 2039929))) (node (node (lf 5972893705) (lf 112163272949836) (lf 5972893705) (lf 5972893705)) (node (lf 16980123829) (lf 112155823800364) (lf 16980123829) (lf 16980123829)) (node (lf 6241869909) (lf 765686710423339016) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 1098971775352242218) (lf 2056431) (lf 2056431))) (node (node (lf 270365) (lf 837748701165731856) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 9150548929844295155764) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 7305676342096147333132) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 1062964968028962898) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 3020201989) (lf 85764859985944) (lf 3020201989) (lf 3020201989)) (node (lf 110514274869385) (lf 918834385179476022) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 9002902897670079692812) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 1080969471201902616) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973564558) (lf 9298140910026889052236) (lf 15973564558) (lf 15973564558)) (node (lf 16577880275) (lf 8117540251321749930004) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 878300895061114926) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 9298059818845317169180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108004270019068054) (lf 6272523563778688778248) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599027) (lf 990882084955062308) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 810727101253746704) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581217) (lf 819750795330633774) (lf 1581217) (lf 1581217)) (node (lf 138553297944780) (lf 9002902895471056437256) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249018049) (lf 891820485338775620) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 105557411594264) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 918836584202731578) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 1062926485121990668) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 878300893047848976) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439150206995) (lf 119852807913496) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 882810539452432392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187076642734132) (lf 8117315080136474017828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371656237074) (lf 1116991671687995444) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 434201) (lf 900818886352863276) (lf 434201) (lf 434201)) (node (lf 8120901657) (lf 7748299118475156291592) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227553884) (lf 909818391173873702) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537312397) (lf 702640712344371216) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 7084369478396991160372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 9003074032256896827400) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 990899677141106756) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 1333122666856742920) (lf 1116988373152940056) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6241755205) (lf 9298077853035035983936) (lf 6241755205) (lf 6241755205)) (node (lf 1135039063399366860) (lf 7969741118750436147220) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 918820095555379338) (lf 107214597963800) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929061901273685835922) (lf 837755296490553372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 945860936114782244) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 7748434241857140441124) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 12550758555) (lf 105558753935404) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 6272640657369000624136) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131228) (lf 891806191687614506) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 7084360451406527102992) (lf 1564833) (lf 1564833)) (node (lf 12027664485213765386246) (lf 900818887158333492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693637) (lf 7748371178268217606156) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 8707854105766852788298) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 981884780365135896) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 9150503904843137646664) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194665) (lf 9002812830075578630164) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 138551552344088) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573477) (lf 9150395794262824747036) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419557713788998) (lf 972882534818578482) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131097) (lf 891802893152731172) (lf 8121131097) (lf 8121131097))) (node (node (lf 6107144219) (lf 119859854393428) (lf 6107144219) (lf 6107144219)) (node (lf 138551351525556) (lf 117653516222508) (lf 138551351525556) (lf 138551351525556)) (node (lf 68725718605909) (lf 7969795155348894924808) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 8117459203021131530290) (lf 1958079) (lf 1958079))) (node (node (lf 270353) (lf 7527172381168909221904) (lf 270353) (lf 270353)) (node (lf 7047028807) (lf 9150666023434607001652) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 765688909446594572) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 8707854113463434182744) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 98967120789636) (lf 837755296490422296) (lf 98967120789636) (lf 98967120789636)) (node (lf 110514207752328) (lf 963870381587464246) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726059) (lf 9002920912068589207564) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 12953444497) (lf 109956800512024) (lf 12953444497) (lf 12953444497)) (node (lf 5167980561) (lf 1080981565829988436) (lf 5167980561) (lf 5167980561)) (node (lf 16309182643) (lf 990873288862040084) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 918841538044854318) (lf 14161207443) (lf 14161207443)) (node (lf 450613) (lf 9298077833243826683932) (lf 450613) (lf 450613)) (node (lf 5973401685) (lf 7453115184498247565320) (lf 5973401685) (lf 5973401685)) (node (lf 16846315739) (lf 1098968476817358884) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875817996) (lf 900799095143333904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 581699) (lf 9150449847353957941294) (lf 581699) (lf 581699)) (node (lf 138553297830044) (lf 945830695518486536) (lf 138553297830044) (lf 138553297830044)) (node (lf 3187075) (lf 8117477227315245695044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 117653515894808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 1080966172667183162) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091627) (lf 6272631656766815633428) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000834017453136398098442) (lf 918841536031588368) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816619602099) (lf 981902372551442456) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 860278797688422412) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028021) (lf 6567806592340562624548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 878304194132918326) (lf 99516339626131) (lf 99516339626131)) (node (lf 991297) (lf 1116991671687872556) (lf 991297) (lf 991297)) (node (lf 16644776150) (lf 9002677715489687502856) (lf 16644776150) (lf 16644776150)) (node (lf 16980599029) (lf 9002983976757023670310) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117288054694580748428) (lf 810727101253910544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840344261) (lf 7896026217641687826484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 7231790286609372577804) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 1098986069003403332) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 900818886352863256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755149) (lf 1116998268757901376) (lf 6241755149) (lf 6241755149)) (node (lf 16175194343) (lf 6567806583544469602324) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 107215269134360) (lf 3154255887) (lf 3154255887)) (node (lf 7852171315) (lf 85767544471580) (lf 7852171315) (lf 7852171315)) (node (lf 64327403610181) (lf 1062939679261188132) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130775) (lf 8707664933691781955620) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 900827140743299136) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1135012667535654956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 8117315064743311228936) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 9002956957358282653738) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 7896017190651223769104) (lf 1237135) (lf 1237135)) (node (lf 15503794375) (lf 8855355988668131672116) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 9003074068540780544074) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899151881) (lf 3482023) (lf 4899151881) (lf 4899151881)) (node (lf 1351139264859242508) (lf 864793387331960856) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1062970472097464516) (lf 1080973869248577608) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248952557) (lf 8117450179329202356244) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 878300893853155356) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443154581) (lf 9150404801462079504412) (lf 16443154581) (lf 16443154581)) (node (lf 12618104419007622332438) (lf 1098986074036666436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956283609) (lf 909817291662245924) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361547) (lf 138551552344148) (lf 10537361547) (lf 10537361547)) (node (lf 138551351476380) (lf 138546787287084) (lf 138551351476380) (lf 138551351476380)) (node (lf 8389369941) (lf 9002812823478508863496) (lf 8389369941) (lf 8389369941)) (node (lf 8658067569) (lf 945853785262669874) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329809) (lf 9298059812248247402512) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 8855274924974350483510) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9002812825677532119052) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 9003074076237361938520) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 417827) (lf 981863889644453904) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 8043645207327418089526) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121098345) (lf 8117450174931155845132) (lf 8121098345) (lf 8121098345))) (node (node (lf 900799099506311300) (lf 3309941) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 1116994970222805016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097415308) (lf 9298239987019668127816) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679251) (lf 891794097059708948) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 7986405427) (lf 8855301932278463594524) (lf 7986405427) (lf 7986405427)) (node (lf 119311441649815) (lf 118760074444888) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 945846088681275428) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12550627467) (lf 1135026965952036954) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 1135043453861691436) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 8117450172732132589576) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056881) (lf 990889781536456754) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1080949679992307736) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 9150666024534118629430) (lf 50032947060747) (lf 50032947060747)) (node (lf 9224444023324234301610) (lf 8117540246923703418892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 16107700398) (lf 112155823800344) (lf 16107700398) (lf 16107700398)) (node (lf 7583899665) (lf 1117024657037197396) (lf 7583899665) (lf 7583899665)) (node (lf 68727597867061) (lf 9003074038853966594068) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 8120705079) (lf 8855419025868775440412) (lf 8120705079) (lf 8120705079)) (node (lf 48934106505241) (lf 8707493781512778776584) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 9002812839971183280166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 1080943082922508304) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 963865983540953134) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 8707836055084459556872) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 945863680867319876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 11074084997) (lf 11074084997)) (node (lf 319497) (lf 810743593928343576) (lf 319497) (lf 319497)) (node (lf 5167996941) (lf 7896107289032050409536) (lf 5167996941) (lf 5167996941)) (node (lf 139104396091597) (lf 8117306064141126238228) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479093899) (lf 1135014318145765392) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213631667) (lf 1117012562409111576) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 972882532805312532) (lf 64327403610195) (lf 64327403610195)) (node (lf 1117027414004498612) (lf 8117333094534983532580) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 963870386754863158) (lf 98966046916740) (lf 98966046916740)) (node (lf 11584834533905444192282) (lf 981884780365135916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 51133398278219) (lf 7453223270889304653832) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050869) (lf 9003074048749571244070) (lf 17249050869) (lf 17249050869))) (node (node (lf 221199) (lf 1080943082922672144) (lf 221199) (lf 221199)) (node (lf 918844288368394372) (lf 7379562419573154644020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8929278100447367282850) (lf 8707529812508821061644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1062958370959196230) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 1116991671687872536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 9150666030031676768320) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958119) (lf 9002776801278559600660) (lf 1958119) (lf 1958119))) (node (node (lf 1187983) (lf 10939432984) (lf 1187983) (lf 1187983)) (node (lf 7852171301) (lf 1134992876326191132) (lf 7852171301) (lf 7852171301)) (node (lf 64327672045589) (lf 882810541465698342) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 7969876235535350530084) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 1117002669690388552) (lf 1677893641) (lf 1677893641)) (node (lf 16980074677) (lf 1080973869248479276) (lf 16980074677) (lf 16980074677)) (node (lf 1126020867820175514) (lf 7305676339897124077576) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105583) (lf 8707854088174666743850) (lf 2105583) (lf 2105583))) (node (node (lf 2214830105) (lf 7084369458605781860368) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 1116991671688134708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 747674510937079820) (lf 16443547813) (lf 16443547813)) (node (lf 3506477) (lf 990907373722501202) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 9298140877041540218896) (lf 1466531) (lf 1466531)) (node (lf 7047028745) (lf 7527172402059630149686) (lf 7047028745) (lf 7047028745)) (node (lf 7315742795) (lf 7969885229540465754124) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960827576452) (lf 3449251) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745419407) (lf 105558753935384) (lf 11745419407) (lf 11745419407)) (node (lf 16040648847) (lf 1117004865827668044) (lf 16040648847) (lf 16040648847)) (node (lf 16846332147) (lf 945837292588253204) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 13086916652) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 900805693018800156) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 5460866824533992112136) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 972867686445547556) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 6863008546213539004462) (lf 1564847) (lf 1564847)) (node (lf 121510733389981) (lf 7969885227341442498568) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050865) (lf 1098976173398753330) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3162451) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 98959536521240) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698520779) (lf 9150449853951027707962) (lf 14698520779) (lf 14698520779)) (node (lf 68727060930661) (lf 990868890815528972) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740152582149) (lf 878287698908119056) (lf 24740152582149) (lf 24740152582149)) (node (lf 16107700368) (lf 1117004865827602456) (lf 16107700368) (lf 16107700368)) (node (lf 50033618231379) (lf 9298276023513268551766) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582258228) (lf 7305658340891777351716) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 46732801155093) (lf 981891933230809140) (lf 46732801155093) (lf 46732801155093)) (node (lf 532533) (lf 95663149137964) (lf 532533) (lf 532533)) (node (lf 5973385241) (lf 6272559592575707807752) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419804) (lf 8707745999584586399782) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805813389) (lf 6641530507245635469328) (lf 10805813389) (lf 10805813389)) (node (lf 55531042086981) (lf 1135002771931168814) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 9003001974662858768392) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 972885278631592004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 860197) (lf 95663149137944) (lf 860197) (lf 860197)) (node (lf 59929625469003) (lf 918839882737614912) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218402152652) (lf 6567788569145960087572) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 702640716170477700) (lf 98966985670680) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 1135043453861691416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995624981) (lf 882810541331480612) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147507) (lf 7231925407792333471780) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 1135014320695902262) (lf 1677910023) (lf 1677910023)) (node (lf 12550824107) (lf 1080966172666970156) (lf 12550824107) (lf 12550824107)) (node (lf 12765696388745191309338) (lf 738665112659066888) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980549869) (lf 7305793452179133595690) (lf 16980549869) (lf 16980549869))) (node (node (lf 1319067) (lf 783705505637187600) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 8855301945472603127860) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 7231862344203410636812) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 972888577166475338) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 918834384642424856) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629963) (lf 7896125307828606435400) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129856946281) (lf 8117369114535909539860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171591) (lf 119859854393368) (lf 1171591) (lf 1171591)) (node (lf 12148170901) (lf 6715425576528734748700) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400518164) (lf 891817740988891178) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147497) (lf 9002893903664964468772) (lf 8121147497) (lf 8121147497))) (node (node (lf 84628054144109948558278664) (lf 981896882039767116) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980123805) (lf 1080976068271767596) (lf 16980123805) (lf 16980123805)) (node (lf 6241869901) (lf 8707628889501600137224) (lf 6241869901) (lf 6241869901)) (node (lf 2056383) (lf 9003074050948594499626) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 7379562399781945344016) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 8855419039062914973748) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7748398199865981878284) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 1098993765584797778) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 6778363941) (lf 783712100156669976) (lf 6778363941) (lf 6778363941)) (node (lf 119310502125705) (lf 8855355989767643299894) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 8117477196528920117260) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3375485) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 1116998268757737496) (lf 131403384971407) (lf 131403384971407)) (node (lf 15973531790) (lf 9150666036628746534988) (lf 15973531790) (lf 15973531790)) (node (lf 16577880243) (lf 972858890352525332) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 918820091528314908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108004270018969750) (lf 6567671468958578475016) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599019) (lf 8707854084876131860516) (lf 16980599019) (lf 16980599019))) (node (node (lf 10477894764999764770828) (lf 819734300642705424) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2105537) (lf 9297978763947629002798) (lf 2105537) (lf 2105537)) (node (lf 121510666272924) (lf 909801898499457032) (lf 121510666272924) (lf 121510666272924)) (node (lf 17248952513) (lf 8707755023276515573828) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 109955994976280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221707) (lf 9150503897146556252218) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792233005) (lf 1098955282677825548) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 878301992559493136) (lf 24740957888517) (lf 24740957888517)) (node (lf 63225878454323) (lf 131948912214040) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410953375891) (lf 972882532000006152) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 747687705076613156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840614172431630340) (lf 1116999922052169780) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 991285) (lf 918833285130780716) (lf 991285) (lf 991285)) (node (lf 103972048106303450790821912) (lf 7969660047360073564168) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020102025498824900700) (lf 945847188192903206) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 121506572181645) (lf 8043483056850111528976) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 7379517383576880857140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 6051198665889813790732) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 8707854102468317904964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 819754091852234776) (lf 1400875) (lf 1400875)) (node (lf 7315497029) (lf 963875879145603136) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 747678908983590932) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 102265520603160) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 864776894657429532) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 972882533879054372) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 7969795170742057713700) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 1080971125435793466) (lf 12282159251) (lf 12282159251)) (node (lf 16845856939) (lf 981890277923356716) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 7231871349203642138632) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 8707755008982864412714) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 7379508356586416799760) (lf 1269911) (lf 1269911)) (node (lf 12027736542807803314182) (lf 8855337974269622157364) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 7969732107153134878732) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 9003002010946742485066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677795335) (lf 3375473) (lf 1677795335) (lf 1677795335)) (node (lf 1351104630041640972) (lf 1080963973643681816) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 9298077857433082495048) (lf 121509793800333) (lf 121509793800333)) (node (lf 8657969257) (lf 7305793440084505690132) (lf 8657969257) (lf 8657969257))) (node (node (lf 10035172900632860393480) (lf 89620667007004) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 7084369465202851627036) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617969311018801217558) (lf 1098983324385181746) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8121032793) (lf 8707755005684329529380) (lf 8121032793) (lf 8121032793))) (node (node (lf 3959644179) (lf 131948912214051) (lf 3959644179) (lf 3959644179)) (node (lf 1135012671697354908) (lf 119852807913516) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 51133398294557) (lf 8117369107938839773192) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058960071049406) (lf 8707755013380910923826) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 532513) (lf 900799095949033488) (lf 532513) (lf 532513)) (node (lf 4899528713) (lf 9298239976024551850036) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 9002776796880513089548) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 9003002018643323879512) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 125356406513826) (lf 864776894657298456) (lf 125356406513826) (lf 125356406513826)) (node (lf 972888033719779464) (lf 1080963973643927606) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 7969939272735994298380) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 16174817455) (lf 963880277192015896) (lf 16174817455) (lf 16174817455)) (node (lf 925773) (lf 1117010363385823316) (lf 925773) (lf 925773)) (node (lf 9224480056519836713138) (lf 8707854076080038838292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 107214061338670) (lf 12013756563) (lf 12013756563)) (node (lf 3691421721) (lf 981870486714220572) (lf 3691421721) (lf 3691421721)) (node (lf 48934106603545) (lf 7748263089678137262088) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315707) (lf 9003074047650059616292) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164982626875768844) (lf 918813493921251344) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 614467) (lf 7527172397661583638574) (lf 614467) (lf 614467)) (node (lf 761945) (lf 8707809033486695284744) (lf 761945) (lf 761945)) (node (lf 3219847) (lf 909834883848290372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 119852807585816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 9150666026733141884986) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 6567779561946705330196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81000834017453136196747268) (lf 107212048072720) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617462112403) (lf 1080981565829988376) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 972882532268441612) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641205941) (lf 7231889378995314442276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705049) (lf 1135006070465789996) (lf 8120705049) (lf 8120705049)) (node (lf 136354006221000) (lf 6125057697579801018376) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180253) (lf 990883184466690086) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270363) (lf 837748699420786704) (lf 270363) (lf 270363)) (node (lf 112713432342661) (lf 8855256909476329340980) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 7748299120674179547148) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9003074065242245660740) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 918833285130780696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315496973) (lf 1135012667535818816) (lf 7315496973) (lf 7315496973)) (node (lf 1974511) (lf 7969759133148945661972) (lf 1974511) (lf 1974511))) (node (node (lf 3154239495) (lf 109962102112280) (lf 3154239495) (lf 3154239495)) (node (lf 29140480991253) (lf 963856087935975452) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1062954526426628132) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 9002812838871671652388) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 963875884313002048) (lf 14429905047) (lf 14429905047)) (node (lf 12953542837) (lf 918844280247222316) (lf 12953542837) (lf 12953542837)) (node (lf 138003407855771) (lf 747672311913824264) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 8117540263416377835562) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 8043591143241168617488) (lf 1564823) (lf 1564823)) (node (lf 13490512007) (lf 9150503893848021368884) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 9002749775282748817420) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 8117540285406610391122) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 918836583665713176) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 1117002666804412488) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663541484) (lf 882786897804951572) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940489) (lf 878301993364799516) (lf 9731940489) (lf 9731940489)) (node (lf 134702322458773) (lf 9297978754052024352796) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 972886383981690950) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 8707773020082839044132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 1080981565829988396) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 9002956961756329164850) (lf 1056893) (lf 1056893))) (node (node (lf 105563922071696) (lf 918813494458548240) (lf 105563922071696) (lf 105563922071696)) (node (lf 5973286981) (lf 9150422830154240180278) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 7305793435686459179020) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 1062970465587101788) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 1080943082922999824) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 8855301946572114755638) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 882782499758440460) (lf 7584161865) (lf 7584161865))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1135009369000722456) (lf 11745452199) (lf 11745452199)) (node (lf 16040681671) (lf 963882476215369804) (lf 16040681671) (lf 16040681671)) (node (lf 7852679219) (lf 9002902902068126203924) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 107214463729708) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1062968272133914712) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754200461528) (lf 8707809048879858073636) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14698111115) (lf 1117024662070427760) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 6715425586424339398702) (lf 1581247) (lf 1581247)) (node (lf 51132995575837) (lf 882780300735184904) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 8707854092572713254962) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 1116978477548142616) (lf 3691372583) (lf 3691372583)) (node (lf 12175256454401242972170) (lf 9298276005921082507318) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1941613) (lf 972854492306014220) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 963882476215304216) (lf 16107552912) (lf 16107552912)) (node (lf 925713) (lf 1135039055815114836) (lf 925713) (lf 925713)) (node (lf 66528305913909) (lf 6272640672762163413028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944596496403) (lf 878301994975412276) (lf 15944596496403) (lf 15944596496403)) (node (lf 450585) (lf 9298140883638609985564) (lf 450585) (lf 450585)) (node (lf 66526426882073) (lf 9002641686692668473352) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 7748515307749944885286) (lf 2072701) (lf 2072701))) (node (node (lf 14832345243) (lf 1116971880478343184) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 981880382318870574) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 9002983960264349253640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 8707809066472044118084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 860199) (lf 819750793317302296) (lf 860199) (lf 860199)) (node (lf 51132458688581) (lf 8855337980866691924032) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590605) (lf 738671709728833556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720901) (lf 10939105304) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 1135026961187029016) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972369429) (lf 860278799299035172) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135041812513980596) (lf 765702103586127908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 963877534855512118) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11585104751532957909034) (lf 1080963973643681836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388745191374922) (lf 7748371176069194350600) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304224653533) (lf 801734199140040746) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 516123) (lf 1116971880478507024) (lf 516123) (lf 516123)) (node (lf 8412634141899923931268) (lf 7527136372163099492404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1098987168515031110) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 1135006070465789976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 9298239982621621616704) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 7231925398996240449556) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 13086916632) (lf 11745222795) (lf 11745222795)) (node (lf 7852171285) (lf 7527055294175667142684) (lf 7852171285) (lf 7852171285)) (node (lf 64327135043605) (lf 105014501376038) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 8117450188125295378468) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 1117002671837872200) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980074653) (lf 1117002666804314156) (lf 16980074653) (lf 16980074653)) (node (lf 1126020317460381850) (lf 7748398197666958622728) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105535) (lf 9003001993354556440618) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 819734302656217104) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 1135006070466052148) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 8707610877302113878028) (lf 15369543845) (lf 15369543845)) (node (lf 3522861) (lf 8707854110164899299410) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9150666003643397701648) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 9150485880549023481910) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 891789699013197836) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 963875879145439256) (lf 16040452263) (lf 16040452263)) (node (lf 15973564614) (lf 1135019264605585484) (lf 15973564614) (lf 15973564614)) (node (lf 16443662547) (lf 8707809040083765051412) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 117660831105068) (lf 5570453523) (lf 5570453523)) (node (lf 855784546461073558) (lf 8043681221830785957916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108004270019068102) (lf 6051162634893771505672) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389615675) (lf 8707836070477622345764) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 79167790186512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 139103053766813) (lf 891787499989942280) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050817) (lf 9003074055346641010738) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 1409359877) (lf 1409359877)) (node (lf 56628003266567) (lf 100059182366744) (lf 56628003266567) (lf 56628003266567)) (node (lf 15772262603) (lf 7527172404258653405242) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 8707854071681992327180) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 810727101253836816) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 1135019264605519896) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 9298276037806919712880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 7748380198661611896868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 1116991671687872547) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362510361) (lf 819754091852234796) (lf 4362510361) (lf 4362510361)) (node (lf 8120901705) (lf 7231790284410349322248) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227619436) (lf 9002893904764476096550) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 121506840682637) (lf 7379400270195359711248) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412128261) (lf 9150666020136072118318) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1062924286098735112) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 8707836088069808390212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 7046733833) (lf 963865983540641816) (lf 7046733833) (lf 7046733833)) (node (lf 51132458688525) (lf 8855355995265201438784) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416012) (lf 7231871355800711905300) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7526974222789667537028) (lf 107214463729688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 810733698323677212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 891817740586237988) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 7305712384087305895972) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 918841538850160698) (lf 3691192343) (lf 3691192343)) (node (lf 12550824091) (lf 900825483422728236) (lf 12550824091) (lf 12550824091)) (node (lf 121510733439179) (lf 8707601867903835865096) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980549853) (lf 882798992432857130) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319063) (lf 6715425569931664982032) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 9150449850652492824628) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 7305649320498383061004) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 9002983996548232970314) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 100061195714584) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 8043699260418551283784) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211053) (lf 801722104512135188) (lf 7584211053) (lf 7584211053))) (node (node (lf 1433743) (lf 136350381572120) (lf 1433743) (lf 1433743)) (node (lf 16443154611) (lf 810733700471226396) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 972882534281707562) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 7969885242734605287460) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269787) (lf 1135019269370642508) (lf 1269787) (lf 1269787)) (node (lf 16980025501) (lf 1117004865827602476) (lf 16980025501) (lf 16980025501)) (node (lf 8389369947) (lf 7231925392399170682888) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 882803390479368242) (lf 2023663) (lf 2023663))) (node (node (lf 4362346521) (lf 8855301925681393827856) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 9150566944242804670516) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 7969759128750899150860) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 9003074072938827055186) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 810733698323546136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502109321) (lf 9150503894947532996662) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 909804097522712588) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 1135012667535654936) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 9298276018015710412876) (lf 130855441318030) (lf 130855441318030)) (node (lf 16846315731) (lf 8707836061681529323540) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8855355975473992138780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 7231754255613330292744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599003) (lf 9003001990056021557284) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 837748699420622864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 837765193840148526) (lf 1597507) (lf 1597507)) (node (lf 138553297944732) (lf 8707773004689676255240) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157563659344281792) (lf 9002902928456405270596) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652258) (lf 112155286667288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698504331) (lf 9298077849736501100602) (lf 14698504331) (lf 14698504331)) (node (lf 110016382146554406048989228) (lf 9003074034455920082956) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 878304191582781456) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 136347495596056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 105012488110088) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641320629) (lf 8707610890496253411364) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371454885892) (lf 1135014320561684532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120606745) (lf 98961684070444) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043081) (lf 666607518621007880) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067245805) (lf 9002956955159259398182) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832345237) (lf 8855139796094808195088) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115941660810297348) (lf 7527091336166825705524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 6272559594774731063308) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 9003002007648207601732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 837768490630152216) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167947789) (lf 981890277923520576) (lf 5167947789) (lf 5167947789)) (node (lf 7584210991) (lf 8707610881700160389140) (lf 7584210991) (lf 7584210991))) (node (node (lf 918820095555379332) (lf 107214866432024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557187621) (lf 900805692213264412) (lf 3557187621) (lf 3557187621)) (node (lf 64327672078421) (lf 990896932388569124) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130803) (lf 8117369123332002562084) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 1080969471201902636) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 7748380183268449107976) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 9002920928561263624234) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 7527082309176361648144) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9150485879449511854132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 8117306059743079727116) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 1062960569982451786) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3408241) (lf 1677860873) (lf 1677860873)) (node (lf 1351139264859291684) (lf 1116992771199516696) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 130305886822541) (lf 963880277192114248) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 7748515297854340235284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956877) (lf 107212853051420) (lf 9731956877) (lf 9731956877)) (node (lf 12148056213) (lf 7527091322972686172188) (lf 12148056213) (lf 12148056213)) (node (lf 12618104419557713788950) (lf 107764958167108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950943320) (lf 9002902910864219226148) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107389979) (lf 131954482479188) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525532) (lf 131948912214060) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725718605853) (lf 801715507442368520) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 9002902918560800620594) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 8855337954478412857360) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745223) (lf 9298276004821570879540) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 7969795157547918180364) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 1062968266563846232) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 918820090991050776) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760746303624) (lf 1116992771199762486) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040943787) (lf 8117513225325939146764) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 16174669969) (lf 1080973869248479256) (lf 16174669969) (lf 16174669969)) (node (lf 630801) (lf 1135024762163740756) (lf 630801) (lf 630801)) (node (lf 2007157) (lf 9003001981259928535060) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 8120623157) (lf 1080949679992766492) (lf 8120623157) (lf 8120623157)) (node (lf 5973401673) (lf 7969624018563054534664) (lf 5973401673) (lf 5973401673)) (node (lf 16846250203) (lf 765703203097755686) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 79170474541072) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 900815588623450158) (lf 680003) (lf 680003)) (node (lf 1585337443753328672) (lf 9002956938666584981512) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3227907) (lf 8707773037675025088580) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 319525) (lf 131948911886360) (lf 319525) (lf 319525)) (node (lf 5167996997) (lf 9298239979323086733370) (lf 5167996997) (lf 5167996997)) (node (lf 139104127639757) (lf 7231862348601457147924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017453136398098436) (lf 963877532305375248) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 133602945179827) (lf 1117010363385823256) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 105012756545548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 7305676355290286866468) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 810733704834072708) (lf 878307492667850806) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 991257) (lf 837769590141796396) (lf 991257) (lf 991257)) (node (lf 136354006221000) (lf 6272631650169745866760) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599021) (lf 9003001991155533185062) (lf 16980599021) (lf 16980599021))) (node (node (lf 270359) (lf 900799095143497744) (lf 270359) (lf 270359)) (node (lf 125907571875973) (lf 9150404814656219037748) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 7969660049559096819724) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 8117540278809540624454) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 98961684070424) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 9150548936441364922432) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 8117333085738890510356) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 109964249595928) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 981870486713892892) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 1098983323445657636) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 7305793448880598712356) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 1080971125838446656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953542813) (lf 109956800512044) (lf 12953542813) (lf 12953542813)) (node (lf 1126020867820241098) (lf 8707610875103090622472) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093889000144529899582) (lf 972870984980430890) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1564815) (lf 8855247882485865283600) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 9298077846437966217268) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 6272640659568023879692) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 972892975212986450) (lf 3375405) (lf 3375405)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 102260219002904) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 1135017065582329928) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 8707745989688981749780) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 918823944650850332) (lf 10805715085) (lf 10805715085)) (node (lf 1098977826827436180) (lf 9150422815860589019164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415315) (lf 972888583004946506) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477940) (lf 9002920925262728740900) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 1135026961187029036) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 7453367386077380771848) (lf 8389369933) (lf 8389369933)) (node (lf 8658067521) (lf 972875383026942002) (lf 8658067521) (lf 8658067521))) (node (node (lf 303139) (lf 8855355968876922372112) (lf 303139) (lf 303139)) (node (lf 7047028805) (lf 7379562420672666271798) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365720617126) (lf 7453367388276404027404) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506491) (lf 1098999263142936668) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 1116971880478834704) (lf 1368227) (lf 1368227)) (node (lf 7047159881) (lf 9150449851752004452406) (lf 7047159881) (lf 7047159881)) (node (lf 8121032777) (lf 8707745985290935238668) (lf 8121032777) (lf 8121032777))) (node (node (lf 109960357789828) (lf 3375481) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452175) (lf 900825483422728216) (lf 11745452175) (lf 11745452175)) (node (lf 13624729743) (lf 981896874993287244) (lf 13624729743) (lf 13624729743)) (node (lf 7718199347) (lf 7969939277134040809492) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 100066497314860) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 9298023790048298139676) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1098997069152944216) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 9002956954059747770404) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1135039060579942512) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 810743596075876398) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 8707745983091911983112) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056833) (lf 9003001997752602951730) (lf 1056833) (lf 1056833)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154436103) (lf 1134992876326060056) (lf 3154436103) (lf 3154436103)) (node (lf 12175328511995280900106) (lf 7527136375461634375738) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930667) (lf 8707836057283482812428) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 131954281660560) (lf 981896874993221656) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513271052548505616) (lf 1135043453861691476) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 68727329169461) (lf 6567788577942053109796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 107214463991860) (lf 29139004497941) (lf 29139004497941)) (node (lf 991287) (lf 9150666010240467468316) (lf 991287) (lf 991287)) (node (lf 5973385289) (lf 6051198663690790535176) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 7969876236634862157862) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88521223348365) (lf 1134986279256260624) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1080959575597416494) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 990866691792273416) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 9002956971651933814852) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 837765192095219736) (lf 7046750217) (lf 7046750217)) (node (lf 59928551710789) (lf 9150485886046581620800) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 8707601874500905631764) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787525) (lf 13086588952) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213598867) (lf 1117024657037197336) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 860280998322323492) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748852) (lf 8707628904894762926116) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 98966516703364) (lf 1116999922186387510) (lf 98966516703364) (lf 98966516703364)) (node (lf 11585104751532957909018) (lf 1116992771199516716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765561280206010400794) (lf 7969732104954111623176) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249050861) (lf 8707664936990316838954) (lf 17249050861) (lf 17249050861))) (node (node (lf 516111) (lf 1134986279256424464) (lf 516111) (lf 516111)) (node (lf 1026930679425286276) (lf 864790090139303988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 6125057699778824273932) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 9003074066341757288518) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 864791188308672536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 9298276011418640646208) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958063) (lf 7748434233061047418900) (lf 1958063) (lf 1958063))) (node (node (lf 1171595) (lf 117658683621400) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 783712102706954268) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1062954526560845862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9150697582724241866934) (lf 882795693897973796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5972893717) (lf 112155823800355) (lf 5972893717) (lf 5972893717)) (node (lf 12953493661) (lf 1135017065582231596) (lf 12953493661) (lf 12953493661)) (node (lf 1810525) (lf 7969759126551875895304) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 1062942977796407338) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 9150404794865009737744) (lf 4362346525) (lf 4362346525)) (node (lf 4899528773) (lf 8855401024664405458996) (lf 4899528773) (lf 4899528773)) (node (lf 1099008066820014244) (lf 7231889365801174908940) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359023) (lf 9003002015344788996178) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 3557138469) (lf 9298239956233342550032) (lf 3557138469) (lf 3557138469)) (node (lf 119310502125765) (lf 9298059833138968330294) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266891) (lf 8707754992490189996044) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 16040452239) (lf 981890277923356696) (lf 16040452239) (lf 16040452239)) (node (lf 13557612686) (lf 9150548943038434689100) (lf 13557612686) (lf 13557612686)) (node (lf 16443662515) (lf 9002956945263654748180) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 136350381572140) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 8855337961075482624028) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 972895731106496662) (lf 6124949611188743929864) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8255135803) (lf 9002983975657512042532) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 783705503086870544) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441222253865320480) (lf 7527091332868290822190) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103053652125) (lf 8707754990291166740488) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249018097) (lf 7969885260326791331908) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 102258474057752) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 8855337977568157040698) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 9003001976861882023948) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 810727102260609040) (lf 42333143965709) (lf 42333143965709)) (node (lf 32439284441139) (lf 117653516222488) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 860277697908342792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676543674628493180980) (lf 7969741127546529169444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83417800140907063963435012) (lf 1116991674574110772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120705077) (lf 864790088797028396) (lf 8120705077) (lf 8120705077)) (node (lf 5973286937) (lf 7305577260705321746440) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227619420) (lf 891803992664358950) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832378013) (lf 7526974222785304559632) (lf 14832378013) (lf 14832378013)) (node (lf 97926681115943860034904130) (lf 6863008549512073887796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1098953083654569992) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 9002983993249698086980) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 860169) (lf 1080959575597105176) (lf 860169) (lf 860169)) (node (lf 59928551710733) (lf 9150503900445091135552) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598604) (lf 7748380189865518874644) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918813498284261508) (lf 100066497314840) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 819740897712635932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 46734814781461) (lf 909832139095752740) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 7453286336677250744356) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 963872585778118714) (lf 5838675991) (lf 5838675991)) (node (lf 16845856947) (lf 918839882200645676) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 9002749773083725561864) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484317) (lf 8707746001783609655338) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319055) (lf 6862999522521609830416) (lf 1319055) (lf 1319055)) (node (lf 12027736550504451858498) (lf 7527172400960118521908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852630117) (lf 7453223273088327909388) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 990902975675990090) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 963870381587218456) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 8855355999663247949896) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211049) (lf 8707664924895688933396) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187857) (lf 136352529055768) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 8855247889082935050268) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 882810542271004722) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131113) (lf 8117459195324550135844) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 117660831105108) (lf 3959660571) (lf 3959660571)) (node (lf 105565599989916) (lf 1135019264605519916) (lf 105565599989916) (lf 105565599989916)) (node (lf 6241869853) (lf 7748434226463977652232) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 9002893911361545863218) (lf 2023615) (lf 2023615))) (node (node (lf 270361) (lf 9150449830861283524624) (lf 270361) (lf 270361)) (node (lf 5973286983) (lf 9298140896832749518900) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 8117333081340843999244) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 990910672257384536) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 819740897712504856) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746303684) (lf 9298077847537477845046) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 8707773006888699510796) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 918844280247222296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630857) (lf 981902372551442516) (lf 630857) (lf 630857)) (node (lf 16846315699) (lf 9002983966861419020308) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 12013723795) (lf 12013723795)) (node (lf 4362526773) (lf 9150503880653881835548) (lf 4362526773) (lf 4362526773)) (node (lf 1777753) (lf 7305541231908302716936) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1062939679261524004) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164982626875818004) (lf 864770297587499024) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 1135028616763637916) (lf 9002920909869565952008) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 5637505048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246155) (lf 981886979388637242) (lf 15772246155) (lf 15772246155)) (node (lf 110016824868412175078228012) (lf 6125057704176870785044) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017446539126980612) (lf 878307490117713936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319405306755432466) (lf 138546787287064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 860277698176778252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 9002758795676143108132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371656237060) (lf 837769597188259894) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532505) (lf 1080962874132037676) (lf 532505) (lf 532505)) (node (lf 14564376776) (lf 8707529810309797806088) (lf 14564376776) (lf 14564376776)) (node (lf 139105067245789) (lf 972868785957175334) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345229) (lf 9150287701274697891856) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 819754093865517108) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 6567707499954620760076) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1062957271447568452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 58827026571307) (lf 864790088797028376) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315628109) (lf 1080969471202066496) (lf 7315628109) (lf 7315628109)) (node (lf 16175194347) (lf 9002758786880050085908) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 105564055535640) (lf 1171471) (lf 1171471)) (node (lf 3557187605) (lf 918820090991181852) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076821) (lf 105014367158308) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 801730900605157412) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 1116998268757737516) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 7969741112153366380552) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 945849387216158762) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 810727103401459728) (lf 1564827) (lf 1564827)) (node (lf 14430052551) (lf 918833285667848244) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 738667311682322444) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 1098989367538286666) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899086345) (lf 3457393) (lf 4899086345) (lf 4899086345)) (node (lf 1351139264859291660) (lf 1135007169977434136) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 130306960629901) (lf 981894675970031688) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194349) (lf 7969876226739257507860) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956873) (lf 878297595318222876) (lf 9731956873) (lf 9731956873)) (node (lf 16443154597) (lf 8855256896282189807644) (lf 16443154597) (lf 16443154597)) (node (lf 12618104419557713690646) (lf 1098986069003108415) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554777) (lf 7969903257133114802212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361555) (lf 136352529055828) (lf 10537361555) (lf 10537361555)) (node (lf 138550948823196) (lf 136347495596076) (lf 138550948823196) (lf 138550948823196)) (node (lf 6241820749) (lf 8707664918298619166728) (lf 6241820749) (lf 6241820749)) (node (lf 8658067577) (lf 9002920932959310135346) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 9150485859658302554128) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 7527109351664846848054) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 801717706465624076) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1098997064119681112) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 85767544340504) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760746287240) (lf 1135007169977679926) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846250155) (lf 945832894541742092) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 16174817425) (lf 1117002666804314136) (lf 16174817425) (lf 16174817425)) (node (lf 925769) (lf 1080983764853276756) (lf 925769) (lf 925769)) (node (lf 68727329415253) (lf 1062930883168501780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161436819) (lf 1116988376039227438) (lf 14161436819) (lf 14161436819)) (node (lf 532535) (lf 1116978477548601372) (lf 532535) (lf 532535)) (node (lf 8120901719) (lf 8117197971152999383048) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 8117369124431514189862) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361557) (lf 963849490866044944) (lf 10537361557) (lf 10537361557)) (node (lf 1614019) (lf 918829987132964910) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 8117540244724680163336) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 7969939303522319876164) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 136347495268376) (lf 2617548809) (lf 2617548809)) (node (lf 6241755211) (lf 7527172407557188288576) (lf 6241755211) (lf 6241755211)) (node (lf 139104396091621) (lf 7748371182666264117268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720907) (lf 981891930814890000) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213615283) (lf 1135024762163740696) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076883) (lf 860277698713649172) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298276040563618513076) (lf 7748398213060121411620) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85771907383428) (lf 100066497560630) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 864791188308672556) (lf 1531963) (lf 1531963)) (node (lf 16644776136) (lf 6567779555349635563528) (lf 16644776136) (lf 16644776136)) (node (lf 141304224719085) (lf 1062940778773151782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 918813493921415184) (lf 270351) (lf 270351)) (node (lf 125907840311429) (lf 8855274923874838855732) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 8117234002149041668108) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 972886378143219782) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 963869282075574296) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 8855419045659984740416) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958123) (lf 765693307493105684) (lf 1958123) (lf 1958123))) (node (node (lf 9731956871) (lf 112161125400600) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 1080949679992438812) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 860280998456541222) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 7453367401470543560740) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910037) (lf 1116999922857476160) (lf 1677910037) (lf 1677910037)) (node (lf 16980123835) (lf 963880277192015916) (lf 16980123835) (lf 16980123835)) (node (lf 990912328639266970) (lf 9002758780282980319240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105595) (lf 8707836073776157229098) (lf 2105595) (lf 2105595))) (node (node (lf 855771900466610318) (lf 9150395787665754980368) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15503909063) (lf 981883680853753908) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 7231871351402665394188) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 8707836095766389784658) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110510650499205) (lf 3178869) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142112669538808283150) (lf 963872580610506776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472097464460) (lf 9150548940839411433544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986913395) (lf 9002893894868871446548) (lf 7986913395) (lf 7986913395))) (node (node (lf 10805715081) (lf 107212853379100) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 972892981051457618) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284696) (lf 7969939285930133831716) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1117024657037197356) (lf 516155) (lf 516155)) (node (lf 6241755165) (lf 7748515291257270468616) (lf 6241755165) (lf 6241755165)) (node (lf 8658034801) (lf 8707836078174203740210) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 9150503874056812068880) (lf 319523) (lf 319523)) (node (lf 4899512329) (lf 7527136373262611120182) (lf 4899512329) (lf 4899512329)) (node (lf 7584161895) (lf 7748515293456293724172) (lf 7584161895) (lf 7584161895)) (node (lf 3522875) (lf 9003074078436385194076) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p30691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42223ebc88b0fad210642d8840a2771ab41da9139902e220a79ac10921ed393e7278f34a26f2fc414f89dea26b0a1c04e8264a2671edc441513180ce0394847512f8bf21bf2433c5dd10cd0a5631c863f0b8503a63b9829503bd039607480e5004d0ed61cb83b4a25b004c2d6821ca25716d400d908ea2531e1c2ce51238f0e14ac2bd8129221e42448915127a22219ea870d0e10986137426c8e74a1c3438426884cd1ced438674384e51f3d2ff65fe833721c13c9e19b831f142d2ff6543832517f93c961d284b89ca33c9479384e51ca13c9626e84d91c99393e8938e4f09ca3c92893c4d1099a3932892c57b2111448e0f3912182de065a88fc4d11f41447627284d11f45446e0c2911981ba077a0dec781222a12ac42388491146225c428883d071e06f427a51178f0214a42bd910f03d221740cb87c5901a1f12844c1f3211144560ba870f222712ac2a450e5a1ca3b8471e84cb1dc90f1e02283c6a223196432b85c29113222c444510f83d215ec2ce510d867a0c9c19c8a66a21701040405109888e118470c50b18bca42c2883ce7f1f5e13147d351059d3a3ed42678fe6a2071d843b38750a1ef0e5c01d8133216a0ed225cc6990971301e60390f69e6b395c79a84cf1e5912e608f84b8a20315ec2bb8b16a1131e1c2ce9089202d43fe0b884ab0a8d43f61d186210b8541560259054a1f7010c03180808fb720043ed43c988ca0f22603c337064a301a87cc051079143de53a831f152543d608a84baa1e7004c00d8080a1e343a487550ef808204fc876c017010143ae0318238a1d317e42fa8772856b080c15a50e7874a045425c50e5a1ca38fc2638e42a1cb13842678f00a1031e2c84050e3874a12e2870ca69063e2a1a86fc5df043943760208086a1b7025c0698027031243661d283a30e2a16242ae50d78626055c04350d58c42028c13350d38cca19842e143b1872e0ec212dc201011a096a868c9f1161202b45ad50cfa19e3eac1fc8f8ea19f10141f68fbea19b05a40b18dbca197432c8668e03088e38b2866d0cb219a111470350cd8896432e70b8e1308ba37f2864c45908aa110c7cc5015a02a43248658bb106762ef2865c32106522f32864d01514c6294c1918a56a18f1d9c3af8702a18b0e1c345868f06b1430e22684491f65430601b90be8443081411050bf8ba20eda40bc84f102d087e2f28051043d42f6085803905ce1344827904ba09604ca3dbc84f0f6d08660248218a1770cf435642218092088285cc5db0e961afa85bc74d0d8142d640c87b990021ee2859c5df0cf542c6028821ca15f117422f8d22a15b16c42d98722a15716a42d58722a03b17ec80e50a1825a065a1c7c5290b390df63bd837d03e60e3a17dc20505f64282854c39708a617441d950a78ba61834100808d20d209643ec87cca14b1fc43d950a381aa1e243b947f1911e1fc2850c04d043d427e0718100a13b42742eb85d31f75427677485cf1dd5426e08f84bca13314642908aa2806300c41d94237840e01bc1468236a12f14642908ab6858b009c81182c506214256328802702ee077a3f3c8a30fcd424e0e881dd0201424642987bf912e1efa06ac7130e22170a068c0d1001a0352847c207046d4076103901ca11b05c42a5504381da410a845c09b08714226405885990b62162843c049043942163878175068d420e1c3871f2103195c3b9507f870e1c843b9507d8d32047c166507b8d12170c36b86c2a0f30b7c2728109026941de19b832517fd41d62f8805d07a91c1607d80808e031c143b08700a0e71e2c3a8507190d61f3a837c72908c618da015c02b08b603c405b506d8f32203a835c72909c61aba834c1fd006a09c410a5067807e03ec06750658c1a09bc31a5063902621ae442886aa0c319a415240f9835603e4065505f8b5e16a4132479f8f3e2204357505d8dca056c18848219042223c407505b8ce218d282cc5d5007613941db50578b7e16ac82ac4730791414e34b8721059d4146268810b0269413e2eb82e704294136372815b0a21412e3e887b590e21ed20a3c7150ac105060a3800f0281022e04c80ca8113022c0058088a093044409e504781320a1413241118222043c0ef50458fe2223c43f50438cce1242820c66709290f0e1cf83c2a07f01b4013501184160bcc808503da046077a40fc84f103d40ee447882090370e7c1e447998f32206a818c39f20611f6644787d8a06f081481b482f8f3e20ba81cc5eb07a5219e23883c88f371e6c433503785ea086281ac825110a20b2819c39f078d40c62f083c8a05f081410c502d8226051210ec2050439409e8138dd6a05708141105029822a0512813c5e51c09409642b87af90f21eba328c15502b2009a326c6510b521932811c15702a6009a810c715203f05f42b0501d80de08e280dc42b0921071e0e381c30e1a0d2439890198fee228c449501786fa0e3a363c0ad01e51b0636385ab0d81405680a9017066a0c745335017a02a301c18d8a92a02b0cbc18b832d14e90a46103829104c1404e29585290a322af2808c1130d1e0b32647caab0a42323a807c17902fa10e2806c4a513e127d624e89f4a017019c03581dea007012c8015009808e0512803c4c109a63a22802c39709b60ec2016c02d200a00ac0178db2a00b00b469380351a1500b6016803300723432801c4690791) (ReplayFast.packedGroup 6 0x44fc531913116720d7c14c8bc1171209548aa91530c7a1914131821b1d85455610c80c104c23b0a8a9c47f0906435410f8ec2a28f026c069513794c62bc40548567226e44fe5ed849b17e2038c32d829f09262f341eb913f211144de2b381e90b122fb45f18171025214ac0cb90890f7e2f34429859d0f06441e14f8bf0a1e31e5c4074bbd83860d22054ca63015244c23e4c1710e16444a384c85910f502a6054849f094244da34fc70b0a9102a653191310e122f541ae8b39178202a410f821b205e08643e440a98e1202a45fa8a6321e207bc8a0869e8e130de45788bf501522f545de821f03d21604883869f8ef61c2428b859d17c6214c34f9146a2a31674398913b9102214a054ca63015244c619b8bcca21b03240dc5107a05e010c20f50d7890611f4215859490ef430c5f445ff8a562f8a054cbd517ea02a410f85ff06ba2ce410d902f04322f043e4c5df0086013453181f717ea107c28b87c90ace15b40dc817d17d91f260f7877b0e1a167442988810e6218bc8378bf08bff2f54578821f1672086c81782190bbe010c026877b0b0207a420f85170b3a214c42b87df110221dc53185ff13be45143e445ff853e17fc5f88129126318bc496cd37049e3a7a3e4c075015a342a0b9c09d01461242054cbbd17ea298c8789141015102ae02f806103bd02a628b835d17821c3459c8931125a435c4ef81eb00ea1dec2ce885110a6215c3f387f711021ebc60387310c5e18a45f8829b1712036412a828304fe03cc1a485ef044e02a405581730f431e843e450d7853e435c3bc8bf0a1e3298c5fa914103de1dec1ae8bc10e1a2ce486b89df17c614ac784859d036e21444298dd30fee2204058873117b609bc2c5834902ea2fb286bc70d05320a7c5c48bf104aa18bc13a87310fca227a861c51917c542060e48864833707a459c80ad03361f043d786c7094a03645f8829b17112ef65ea908107222ef285fc65b09252ef65788bf50b0242fc20a8a6315e20e14360814117c604a47248e431c7a391419284cd048a2ef471f8e3700c614e42ca815b0dca15442a790e901d2423a860cb39015a1b1c0e18198a17f298c578814117c604a42958e40a17b00fc06590a7802a0202840ca6315e205045f181291a4e093c72250798baa44ea2ffc931125a0a6414f8b8917e22ce432a862f04ea1ccc33a82570b921ab42ff88710b4941be32d867aa0d70f5c289504f808640ba823c77b0b02167242ecd2709a2353a3ffc7ff10b940e608f8699059d401600580170289301e39785cf0e6103a61c580e8858b0e2416241bd8d9e06f2454c38921ad229e10390f0914b081c89848a3a1c2441a1c7c781071d22862e7906a912f173c83746c783ca1b1a44ac44f2185224623090c08e271c4c84043c987460f22447d10d180d222e0fe90bc910b0e5c85f487984e2429a018c39700610e661cc903890b700e482740f9807e03e2427c03b20f1212e104904685070e0c1414259840209621e7c399079d0f561cc83d484ff0e0c13f44278736109a1a2c37f06890a061c18280842b07f410a42b784060ada1d9c3970765203601d9004875f0e5c1d743b7872e0eda256c39d09590f461cc83d087a70e641e944b1873a12c23ffc80d0ffd1f9640687e48393216c0e4483990b620e23e1c85b0f85200642d884a8f63216c3d84009900200223eac8010fa91eb640087ac8f4b20043d247f590021fd23d0c84f0f411eae42787aa9063213c418487790f221da3f6c8790fd91f8643c87e0906f222c41b483f911620fa440c8971129212644b8848906b225c41a47f9912e1fe23efc8970fbd21864518860908f228c423483b914620ea3fbc8a30fed21c64388880908b21c44224829910a20a2412c88510491ea644287a89087224442148279122209a42fc88f10bd1e5e44787969057223c415475d91521d72432c8a70eb9218e452875c90c322843ae45a590c2169242fc85f0b491f2e43285a48f93218c2d241c98f9607223d1c7c9039100263d180088f431e84004479d8f3a00223cbc7970011453e2418438a26b013c40d434386fe0d0a1a3c37f068d0d261bf8348884b0e6c2124429873610a2257c39d095d401e26d9006a253082489a4867873e219a87ec1f322510f1e1cf83c6a1d7081c8755055873e415287cc39f21f143d610490fca1370e9487a4219840a0862845c699213542161d1908aa0b30e5c82c50698ba641a2829c20b20a541d61bf9084a0af0e6483a50218096415a2c6c58d20410a5e1c582968437081410d426184120982132c20904c9098e1048262a0070e8c80143c5873e0f121e0c39f07810c3e1c4830e86270e24189431587120c5225ac3a509690d661c383588473081c11c4235840e08d211dc2070475099e10482668523027414842c984160b22166c20b059912f61d284bc896f0e9425b4233840e08ca1f1c3a107c50c361c4830c86230e2418842d184160b42165c20b05950b3e10582ce84d308241344439874610e225dc3a50975453632d901aa01f0e8c807514b8bbe421a86ac20921a90bee2f182fa843f081410f507d841641f282ec38920b945260279030a28f225c44a872ea14b0ad48528134a28b04a45f15143836a05023ddc88b0f7545062bc8be2846f17ec11b47c78f8e072289fc52117d139467288e571e72136c796513d8af2)) (q (ReplayFast.packedGroup 6 0x47862be857f0aee2c828efc38702f6077a8bcc0eb0cb645e28eec17d0862158a8edc5790a5642228ecc7830c5e1c2c2b68730a317099432f918aa3af199c0768492a39b47345bf417982f2456e073915aa3ab06a408851d3809e050a8a9c1f304aa1c3c0ba9153069247463fc8804a39f02648e551cd894a27128e5c61904c9458632a825504ee1f743f087e710120a0c0df9160a39307cc8a947758e1e1dd28e3d1c7141a126c4ff51c7893a129464950a182e215cc85051c5807e032a8dcd1b903020b228e1c1d9062946e683e91b90595470630f8266a37f049c0f18196a37b1c2c39847bb8f76065a8ddc5810afa2c5a8dcc6970ac146ce2bc81ef236546de08982c8a36b056c28951b38a5646c62ce913b0e5d46be12a81c6a35b0e941d1855ea0eb0b6483a51ab886606142b151a78856469a8d4c18103bd469e3af8763234b158c0ea8490a347035c0cc47bb8f861ff22ffc16f0e1a17fc0cc47a38f761e8a8d0c70b211a1fbc398519f808e032a8cec1710a91466e0ea8562a3331e6c40851978222050a8cac0410156009a8c9c24b1a9d46460558080a31f44ec2ce518d808a0f0a8c5c621092146262fb83e2a2b31c548ac518787b6123a8c2c65b2307190c33d5181a03a10728bfc041028545f62d485b90d8545ee2f1821aa0bf40bc10d800d20bd45e61ed8492a2ef21244295163a02e06643e1880aa2bf227c1da515d8842410a349c6930dcd05de0bb8179004d45160ef8305052d450624091378bc21b0a861c6dd0ee5430634987729ec301348154ded806e02ea5fac16f0e1a0d225f6c61904c52fa62f0903297c71df45edd0170e6222044024bd584aa0d225e6c83f09ed2f063d687ca971305f48ac4b3980960f0a44fc7d5103121de81183128a97215c2a546d38e4215920a8c6d302a213da066c04701990b1e38d817f058e0d6242bc8470f791ebe3df87c68bff1cc406bc7c5113d02a606b85ff0f1602a442b87af06d60d9443b8bcd03e6454c40187f70b1e190c3c5859b22ba2ce45e0829d03ea03245c48be309060954071810113be10545ea914517da2bc60ba870f0691277e6f682711ebd21de2c786430f16457459c8bc1053a03245c48be304aa37bc1388f628f5f2bc443b89df226e07a43d78bcd22a6202c3d887c322be43023d7c1e901ae17fc3c580a906be0a6c59c8bc1171202b40b780d904aa06643de87c10fce1ebc13f823f01e521de578913701ae0a7c8b1485781ae17fc5ed885706d60d945e681f322a620143ef849717aa2ce45e0849d13be0a7432d80e309262e241eb825517d221dc22b845904ed21de861908890af2f6c578857f01ae125c24e8bd513be0a7c32d80e309262f341eb887721111dd60ba854a8bff17fc5fa914122c517fe06b879301522fd43ba89df053617fc1ae914116722e245e08255093a2f6c0f8885717c6092c7b0517380c6423a5f1c26304c2435431d80c308fd215e386877b0b162fb45f1817506921ff43fb88591002224c2ce854909861cba2ffc0d716721dd44ef8af117ea160414d8b8901b207c43bd915f0d8e1ebc42b85ff0b39455e215855e94c717741e04775853e035a25cc77d202d035e8b982ab22e62f340f984b90eea405c40187e714c61e541b280d722ad45d62ef821a97e305f42b14a63a2ae12e43b18bf122e62bc425289df22c6038c248842b14c545ce1c984b8a2e317ec1f1503d83aa0402499c1710aea24be385854a8fdf200444e44b997e2455c25c87ef06d60d945e6878503e6405c40187e70556035e5f88b391782035c151838b03ea03240808933125e127c5ea807d00fe199c821849321aa10bc14b8027203a05dc81e47ef8fde2bc489b9163979a17fc84451598856158a86dc5d304e241a4838863694c715bc5f647ef95e244dc25c8b3906be2f040548bf122ae2bc425289df22c6127c5ea81e90f0605bc86d87ef10b21f0c2ce819702ce298a3f7c7ef0ffa21ec1a4875b053219d45c482410501436e0718af1178205bc59c892f0c4a09b413881990f7a1fdc1a487070e1e2fb42c4842b091e11fc2b183db018e060486d44b9897245628adc42f014912e65f88bf509720d7459c915b178145be2159042977b21cc3f387f7177a0a0a8adc62f0ef212944ef82991712195412a9141038f1c3439881c711261f9c14144b997e2456c5f8915717ea1de459c837706f218bc25289df01c607e425c8a62a2db10ac8b5c1870e42158a25cc38715e224cc8b58bed0856061c39090430922123c0ef85650eda198c1eb83db0232057425c908f061d45ae0f4858102e21c2c398889d10b220042ce854b0a4210845f4916987ae123a8b3c129032d17fe2ff8a62a2c709548b1516583ce45828abd15717b5458e14c8b88a2c31e1480b515f80ea298a8aec2a10337197433d40a98152066c1b59158a2b7127c5ea5159979a0cdc53140d781ae03845c4865504aa0a0a8abc49b17e1455680b82790fc220228a9c787202d453682182a4a263010c8155107a12206620cdcaf1226e2bc4531910713be01d45f181290a5644940cd8bcca20f298c5789131226e441a8a2c49f17e2038c8a6510795e2441c054513f82de0662883c52f03d244fc2ce90fd0f06441c5e6513f83d2214c3df8337179a0d7c5e0816f228a065a898caf117aa44c489bc57b17c544c689b8a630152) (ReplayFast.packedGroup 6 0x2e141808cb7021200ec16b8ccf174a04cc87b87b5102a0edc1c4849913c92e9601d8b85196e059c0b18cd3195e00fc6778cc70826333402e8ba499df01540328ccd174b2e142f883e7076a203c3cc83d2910732f46848cb7174a220c1768cdc999f2e1407d8243195d331e0b18083195d220e65e923d1a1233bc65b8ba505a6332c663927d197e0e1c1c482d1001e040c00e8cd1099a1a0c441928d0d59220e01d84cd11061edc40b813520b2062c21d80d2998f48f466884cd0d060b4c1cb85b924e2331c9138cdb248a40d494486af10fe20ac2578541210a333c3089254a51348f46688683099a16e49388cc7251240d621d847708de335466780930c22150c257903508514a26392929aa4ab2e140ff885f0bda335a913d227248b4a249225227a44e49161758cbea44f16e491e8cd1099a1a0c169922711061abc3929244a44f1a0c9135245870e0e143948c37a48a33525d2d23d070e0e241c58385059246dc165801d0b721a3c1348cc706e233446658cbf099e1dac1c3876507160e141b781b70b1a33543a8925b199e150c61b8ba504aa2dca913c817244e10ec82c5227899e20c440b84af20b215042239085199d3426174922699f30e1c1c4868f05e20b2a177c38707120bbc8db4cef99de17242ea8cf499df32f467785cb1a12172c1c383890d1e0b2c1788cd699df0ab46658cef05e233e265eccbd24a94a76007801d019d4a5e00a80ce997b4a5c65e8cb5970a08fc07d8cb4a53716ac2dc864ea4e30e1c1c59270a5331bbc356529784822e1292dc46f24b5225e3068896a52b41c431a5269812649a2949c41d20654a462f29086a51f002c819528d8dd249aa945c68d21c54a26084810b199248f4668528789da438a942c32906762cfa941c5b10c9d4a06005821ca4bb098c92e8260970b2e1493081dd07160e1485f82a2a4ff169c2d8864aa4fb0e1c1c4811305a149ee18f8c1ca4f3176c3a486bca4ef21c43564f3589ca3cd293ac00b002e050a939c74b0d8933be1c3838919f248cc6775271813209a2937c621014609a2936c4410c6947c6306885e991f323c8f88aa4a4d70e241c2888ea4d318442134c8f89da147c64752678016206a40ec82f103949964c98323132d498e41887d2a4c30e241c5925f8bf601bc11d525d8b62005411d525b8c2e421292cc5dd1035495e20883c6a4ab0e2c1c282a0a4a7019404352518f9a40ec213524f8dd214fa926c54d2109492e27d924980ca0f8a923c0930c2210a2922c1b706e933960db8387070a1d341ba46ed8dda13743564cc58cf60a8a5c2cb85198a092c672524388ea206a920c387070a0dd291fc68d0d7948f61c383892433047c34c82d0a267185c3234ce9808a0f12671c04b10351ea63d480b699c311d41e24cdf98c60ca46024b85a46e2e1265cc5e304392e661c3838b24552e165c283870eca1dbc1c5838505ee33a490c8cb919ca1bf43778c2b1732095466f8cc184c609842d4800d043932e66728cb9170a0bd4660803305ee33a41748ce105a6172489984e519c548665c282f719d20e2490c923d19ca1bbc18f8b46a47b0e241c2923b96ae0c9c59f5219970a0bdc90c523996ae0c845a34ce3a162338a91bc7710eca0e2c1c282a3229619ea914c38707162fb2899c685021248a41918321226542ee3428109246e0ad43f987f10f6e21fc85d8132a46f0c941939133826644cc356523583620dba919c68f059548c62ef8220a45f023405d47a98f521f3a804c1b3201148b61c3838506e148ae04c8260a44b177423883c0a4470fe42f5805907a9487e2f083c6a43b13ec87352178d0e04342565213822a050a673c5e1175f10541e34b85975e33849098b84975f487466282d5170b0e241c59217170a0e1c5d7921d198a2cb412a8cdf04c6098430c809919ce09c465c521da2f6489c670821f19c6488c90b8389070a33a490e8cc1243e00ec272922517621a14914c2b50fe61fc43db887f02660cec3565227870e0e2416582c90b56003c8155225a4260b7c670521d99d20e1c1c491b7243a0b64670522399ca17342e58cc5043e338a910c6850d59487e1c38389020604241648ce0a42f485c1c2921ea1371a3484d521f863e0c9452b521d99d2339490c921b8dde02a290cc7650ede1bf290bd21319c2485c16a8cc4a42f484c670921705b233a290bd21319c20bec16b8cc0a42b010c2f1902aa4270e1c1c482cb059246dc2d5868f001e33048158ce905ce3312908c3890716483e0318232a3ff14948ff520d86fe1c3443050c18d2e4302905c70d0e611ece3cb87b3026540fe0ef91ef207d48260c387210ac146c63bd91b0a40f037406f8026a40b05bc3868346a35746ac219871d08fe11ec2ee8648a40709545fa52018b0206628ffc14f0d9e13d2655c5310a4232aa8fed023004e0aec18851fb83d205c42b79107a20e16728f1c6f30de240027e8d1e3156a149c54f4c7f9fa231fa8fcd1f916fa15bc57151f98ada160456e4fd18a5e3f428fbc62f0e6547d60ad8514a3e715b45134c7fa3e631fc2988a9aa3e7147c2908a9e9fa314b428e8abc9f33432c44a8f9908c23f428f8c531191d47be08e811903bd47b6565851f157d2e0e318862d170547ae520862d147947a63188ac8a3cf479c2be85811439479e556857f144d4796297852b18f5478e29685291531))) (q (q (ReplayFast.packedGroup 6 0x12c2ee92428f3b1e744128058905f111c305882d105e209440a84290002221281ec5a904cd164e0db8592a06b169c941502788e23f562ee91349ec311241db4d5f876e227c66a489784de225a672cce51031350634782ce9a6f00540654d2b86960dba694c45f076d2b160898142914322842b785811589342634786c49087210c4084cef822a12da5edc3a521152c8602190de9637177c17a8f608e671dec3994a21964215b458d49678efa1c2c5ed496180de45c2450d1f31441222e3c7870290bb47bc87141cb839640f2418c26b1ad5207e047860b24a11fce1a590d48fb71da42ae47b590621fca376c76d0cf518a638a855c8b4b186432744b18c32192a1dfc53115450ef62d8908e8057188421c400980960114028804f001a002c1d385a70b8a16a42f085dd077e0ef400485a509a218a43768db110ba3494170827120d21f3c435802b0b46116c82d402ba0d21f3c43587cd105609c4085802b1b2e10e42a084b109da0f8c8eb8241211e357a376c00b0b4a134412786298b4e400478c8e331b5e0b84005823f1e82423c13d828510f23da22d2c5a70b4a3a7c7508e451a6a3704171823f1ca6423c13d828510f2397a2d2c5a7049e34dc6938d391a160b8c1208d29211e09ec14288791a55108e2c8817d0b310f360be856480e714fc36c85368057182c338926c801300ac00483cd00e609346d9407380e6093472343cf86960b3a02cc08f0c1601621e6c5c51a6e349c69c8d0b0d060b8c83487d110e24a62004c5ab0b5217142d38029001e0034005810b079e1a0c12780091a9a34341e6883310561ee43ed887f08460b4c16f8d3f059e0cfc1a5825b1a79108e6a6868320a21abc450818b0e4a16646a443cd873a12b425784ed0a820f8c21c8d411a8617ac047860b089e31a44b383cd0f410026341810b073a07f417380091a46108c25684af09da15041f184391a2e34642f5860b0a86169468f88710f6a1abc82886018e4a062c2cb442385ce07f4419882f10561f5443f885b0d5e1ab430086290b49002617381fd0d060024419882b0f721f5443f905110b61ab430380b518d100262118683021612b425784ed0a820f8c21c8d8f1b2a13bc0478da300120f342218c6888470b9c341810b12c241a43e687d30fa220ac3db8871095e414435786ed114215040c587250b2e367a12dc60d04de096a1e8c2471b8d0f3e1e78d25049a376a1e7c3cf1e3609346d843cfa32601ce22d840b18d101662278426805716ac2d485a70052003c006800b00560f3c02c90011e3238cc6d782e1021600a483487d30f6e058c099405982161714014868300b23fd47858e251b4207f413882e719de216c25787d30fa215043db887120a21abc450818b0e4a165c7f74059821616a42e285a70052003400580731e2e36b471881fd05ce016441987b90faa04cc828885b016a222a02cc683021600a4006800b095a12bc276854107c610e47e18fd500b2023c00440738d06042c2d485c50b4e207c8138d2105ce01cc0048cef095a12bc276854107c610e47068e1508460f42677c2e703fa20cc41587b90faa21fc099885b0d5e18cc445c07918d101ce08580591c1a0f8c27684ad10661ee4039813280130b9c0fe868302160e743cb800910fe20cc445481f85ca25846a586830216207c256883310561ee443f90510d5e22840c587250b323c4240fc96109da0f8c40f8ef099cb1ee409949618d06042c0fe827105ce216c3e687d1105621c4445c4ad0d5a13b4374853a80573a7c7508e451a6a3704171802b09da0f8c741881f88b60f461f98c68805709c434190690f9a1f4c41587ab095a001c01543cf8a2e12a41e783e309da413444583d11b5a207c800488b9c66348440fc165103d0f46085888b02ca36bc1e88d4a9117042c40f8f191116412c834488b85a60b6c1668f8a903f042c34184ad10661ee409982d305be0b9c1668ed6879f0f3c7068ef11f863f146c6827102ca222a1e7c10b09de0f3c1fb8dad1b5e352c69083d18d0607f413884ad24c6216a1e7c4ef0a2e12a44b08c75153205946d68daf1a96348413883cf0fa6216a1e7c4ef0a1a143c3b681d91062207c24a83d1079e10e400285a10a8212c266ec3e908c20eca66dc6e523e9335601e821499a300740694cc985f20e1c1c281b5199132f65c2824119e9024665e8090999f079c8b14c378e9630da65fc10d197d33263a68372997f1a1c2574cb78e9232d62ed86c4986f176c23789e58c2e193a436cb8507160e141208cb505411fd6438886c8f9711b49264499856e1fd43e5409191061264665405b83fe024402d8008893332dc4f28498974b0be41b949e593ca0e1c1c28ba5197e138461b4ba5870e0e140d8837493cb33246688ba506da333c17c89e4999f0bf40238ccd822a04fa5d2ccc919a20e1c1c28ba519aa06dc1b74ba589c232fc0238ba4999313342638cdd0e9a3352663c5a9195f16e435e4ba5836240a24f2ccbf09ca138466e8ce519a912666648b85060232dc24c859f0ba2175466d8cdd13ca0b5c5d28cbe93cb0e1c1c2874b06e20dd417c818b197e042401d90a4893333245c28301196e0e241c28499197e2e944f28bb718020cec17c8cc9174a2e14180804719ba1a1435681b110fe04fc3f8810305692e961c3838505a648d24f2cb8506020e2453644999992) (ReplayFast.packedGroup 6 0x32a4298851f15754ece1eb8538a7631a3c16653af87464eb6071848ea75715bc630534d94e60c8c5484cdfa69a337a9d4c1f303d207bc50d5333a6663c2a9d3c61d04d14e962b7857b18ed4e8e8678c7ea6e31a949b88ab6a6f74a149bd53a1812e02540ef539f8096032a9cec11b069a0b229cdc61d04c94e6604f81dea72f0ba41ac53958a3e2aba9c9c00b002a034a9c8c6ef1fe546ce38691b2a6b30e949048982a40316049ac9200a71f18741314bdd8c5e18c45ee51178092022a49ec129222d236646c832912794e36295852714654e2e1298358a7030cb4054533d86220c3c0ab908e873b4e0499e8a3e8407080c1ce53898c2619229c3c20704160c3a3ddd20502de1eea9c2c6130c954aee33192ba9cfb3a342608e7c9d0339dc74083ed1a652d261908b48a707044409f5285874a0e842865239a50a48e29c0c529267a28da463c8c5118e170a0d1c1a301a54dfe15e8310a6fb0b7c76940b9817228ac51b812d14214dee3288512a6f31a8439753778b12158a9a5c513269614329bac09d04c94dce8718564a6e31a843518a5c81af035c0cb536f8d4e02a23e3c7f90f8d4db63868344a31f463c905536b82b6446a964d2c91f720fc47ca536990a21fdc90153678696098a9b2c0af15a94d8e15c905ca6c3056c18a535fa31e1cca9aed35f26ba2bba9afc12702522f829aec12b163902e69ae80b915994d76093812916694d6e3b1876d0df94d66848859ca6af0d6c16882fca6ab0f9c773535386be0da416753518ef615e42ce534f895613d29a6c33b0642308a9a5c15509754d2673b8e8107d63a4a9a3c5630aba060487153458d9e13da9a1c52119314d0601e83b6a67f04440ae435586aa077a99ec52b0a622dda99dc11b03bd4ce60c3817f09754cde0ad8312a66b005c0414fc39b5a3edc1f68fc2a6673a4c16d8f7ca3cb046c8f253319fea38942308faaa65f212440251a382e2468c8de532d86960bf2274c4a909d14cae2b2859499532b1c2908ca8a6530d2c1ba5327a64e4ca44c8831d13254ca6194833513994c9e4f380a906362692992d32501522eec1948a60a64b4c9419a831d14e54c96611831b158d4c8e19e8a90a64301ac11c43cf85da0f3a981c09726054c7e7748dd908923bea98ed2f11dd211546ec531b991218bc64653198c5e18c4639487d8b121d423f2c7e510f94c469888ac70a56328a98bc18706b14c56037908ea62702d46ec53118a6214a45594d919b2236bc1f58d88a61f061c0be8376a61b01b428183e2a3cb0d341674fd1a3ca3f42985c631016a370a984ce7b258e3a82983c265260b003400a8086a1031ddc368814d210134de0058d36a60706840654031888e00c2980c0970342034a97fc32314594bf61a8826696772cec3168b32a5f738cc6e082df1bed4be60db80d09f270fe42028f92a5ef1bbc7fc52f5803a032a05ed1ef097902e60958ad8800302f400080b8a5e74bcc76f844f1b954bce23084471b9d4bc6229845b1b954bbe04c80cea5db045c16652eb807e033a974c3fd2151453e08492ac89330054132439d873a126240fc441103d42ee17290ba8c37186c8a742c58b7e0b1294cc5c92531337601b8cdca3ef1de48fb520183d248028d9c77b236506f628f81bc914f484445348e983d223a26afc5d91abd4abe2b792aea5cf03ec8e252938bb64a4a7b0c0371ec134a601b8d28a3cb14c48f247c98ae61f2287fc57321fd4b8e2ec92e2a5b309bc96c51dd8b1647728acc1e709712e262c491589123162c5c4485b872e22420fec1fd10b54b9607190bea5c700f41d952e187e20ff476e52df86e20de40bd8358a5bb08141038eb71c6e139475451f58b9647d28a3c04b08d2451a96dc5d909c2357a96cc08d0c1a096296bc54d08714b5602681b505ea0512969c42f01ce123a8dac06508264372867c6e52369362e8678d8b07ce3602968c1d3039a06e2967c58b09754b3603481de93fb128424f849713f94b2e0fa80df03bd4b1e26f84e51d310fce1f992cb258e0fc46c252cba5960fce1ff83f2a5974b1c6bd52c987ce0ff47e243f388160fcc7c852c787fa0f9c6c652c5847a2e12961d0c1059d4b0607181dea57f081c1d085fb01a923a62b7859c91cf239c47485c2a57b12ac2b98e88a577197c2e1516383d21e1c8b145558142155421c4d5f807a357a95cc09904cd4ade3b187690ea14ad63c486faa56707d4064909ea55f05c495752b183d2065a957c1e9033143e62f290f8a55b1a1415a52ab8bc60bdc10d52a98bb6186494950b98bb642e43a585b90c914a9e3c091faa54b0c6453652a385ee087a950d0df0cf54a7e17b9214a5271d2c324519f8362467a946c04304394a2626886aca5071784949527d808a4292898c5e305e244c2939c0470362022a938c09904c949b62ed9272a4c706c40a052558a3e14c452f51f180c61c1601f870499c317740258ce0840308042e391f0a4a30bd410c524d809232e224cc10d0d0e1262922c01d001a04fa8ccd1990765225e1cb84df112e418c44852438d061ab2913c04d205d416e82d8810a3eb10140185037809a40da8f9cb1f015a281a8c9c61904cd1e8e02182ab06ce40ba0b5c7a302d545c602090a580c6021a845c6190c91416e3cd860885e71a3c08982f3059d33562ec8cd491131bd4444886287a701742f883d2a097)) (q (ReplayFast.packedGroup 6 0x1b5435986fca8a31b649a2c3d720d607642494525829e14949a2544f854e510e07686672862410a9a5c7150e221d9c29a92b50d6e4d2c1ee80d4a5430f5c8eb47138f16196c8c180e325424b9438980652886196c248878b0cf618e480790dd289707d4a23c74f03714a8607d8713a886038c32d849125ca1e2c0fa810125660314a2392a10cb61c4c053865b0f1619ec6708090a88f1dbc2fb9447201e42140ef943f0b19511e3c586170cf5510e32d878b288619ea389c78b0e261dcc38a9084a8874b941ec83d722f20e8432d80e309221e2c0fa86430c7218fc14f94430a2e511c2e180d528961dcc1c4888f289b1acc95a544ba01e1dbc34886df03be16340ae801d0871510e97283a107b218fca2380d50c72170c3c5865b03ea190c0718491201e0f5c8bc94430b1a10e4842800d003a040486f84132892077c3b986df02b951265c28cd30482340aa21d2e507420f6431f944701aa18e42e1878b0cb61a44a218772a88f196c972864301c6124431c83d7003e10e42c685c10046438aa22c20f04f1510e97294430c7e511c8259444a88f0e243b7838501c607d4080841306da1d2c95a9014a88b029c8438090a887196ca20c78b0cf550fe284806d07c550f636c8512a87717dc3b954398bba40caa1bc5e5206550d626384df1fd550ce1038296a863435414b542f9f62132c7d14caf8bb632bc324542d87460e7c2dd85ad0c9211e2a02d4051f7150ae2d385b10c9101a61f18069092102160328084a853079405691a2a84f013c1e141378c2a1922098c7690ebe19ea001c137000604c2632c7830ef63192591c57b0ad22c8a66ec5d119b906f62b481bca7cf17649f352398c4a48e29bfc6df26fd4cde3729336a62b17ec98a51dd8e3a477281fc3a1207d45161c59144a84b199c32d82a297ff50945ff8c4ea84b0c7c19c8c1497ff0c9c5ff542382b614daa10c74b05f9507ea0f824b048a3abaa0fcf0b047a3cda9fdc33706722ad270bd3fb1c2d506ea0f941b189d507e19c833d151150763c0859c9d6309141258eb0a8370cdc5555013801e005c0434c9ba026326c9cac5312729506651b852f16b92dc651b852116e13aee28c852b1471379e6f3827104de3aea6f3cde704da372a7cec97d130212ac4ba4f679e2e3d9c7184e179c2e110c22a8f9c9c2f381c21e8e16a82f004400c8086a82b0904a02541387ae433aa08c8a321c2136c2608e8ea81f2c042b78c54a81b435423d540b80c64f8aa04c49b18d1501e0508559031137fe2688dfe9b9f10f46e754059fd6133c7505403899a1394a0182411d1539367268241223a3ee265fd403197e3922a01c4cd09ca38fa726ce3d1c9a090473d4f5f813611bc06949df93be3d7a1e8c3d1012517d62fa8234a6874d0c559851915754d0e2959342a80330141928a909bbb14a489243d19a2237741e893d2a7ff2d7451b852316e14ff65a7831f168135466b482451aa1343e69082451a1d35769fe8dad048a35729fec24f04863cfa6eec2711bb93b066d08d570482351a1e8c26f07a134469fe8d109bbb08fc6ee49df93be3b041378dd2a7fb09bc1388d3ca7f7110422d84531bf93d7e7af8e2704d63c32049c0931e7e3c5c11f8dac8127024c6a682411ab9024e1268092a7f304fc17e4d179a2e0fac69053f7880a0fb47e253f5898a135c7f353f389ba13542618e88a70b17749c243d187a2375a9f8cf011c86134478a515f99aa176401e915ea7df130478353ed8baa3c62049c0931d694fae08584cf21ed227e66a889f25c54fa62e690009a774fa46ad8d4b048a34ea6adc24b047a356a9f4c24f0486092475953e78ba2172c78b4efb887a114c77d53e58b9a174c2ec8fb6a7c717d484747a18bea0a348474093848e3c5a02ec05d03fe024c3d04d7f9afe34b469884cd1a7135fe6bf84e5099e36726bfcd8909a235fa65fc4cf1e0d20be4178cbe99a3003c66853e19ad209046a853df8d061aba213c821084d4f767708e3d09a23baa9ebc65b27ad30fe61f8337152d4f6e32f908527594f6679282fca7af0da433382a2a7ab39ec1ff8d34a7a74f4c123824d1d494f4e762823f1e394f2e9e58d6107fa35a29e5c40b27953446688826d1a1937761368ddc9ecf09ac7b348319a4620c46a649df84da277a97fc1631c8141e601d84e520f1285e34c8a16a473174484e4c4d989a126c24f8c3e95f348e497f8a3e92bf2be419d895e928f004400f80d291a323444a353d19d12133473c48d982e215bc95848d191a20cec46c53cf84aa0a029e6c3ed1c194f2e1ff8f4c989b313424b8c44a79311dc08053c78d721bf264dcc9b0a422ad29e2c42b091d4f0e06080c720454f069c88feea77f09ac78453bd839a076408053bb8e1a05bc06b53a78ed205fc9dd835881af035c3984af995f20c8451241e783da079c512537b8aea46f2865c51726f5251e4a388ee9f331dc430e8269274e02740ef4bc18d4214a42bc91b0912b432c7cc889508c6117c7ce46cda072336a365c6cb0d9a2f028b3c58722cd4dee9bd8c7ea4cb220439541fb835607ea50bc11f097527be01f808293cf279c932833b0652278a4f3c9ef134a0c844f3495f94360c8c50b48d191b20c8c468494792be0c844a3518f8b02463a9ddc7712773045c99d53a7813e4e9a4b1c9630a5e23b29dbc3a1275d4ed62ee84189953) (ReplayFast.packedGroup 6 0x160432d849d154619ec31286410c7650a42ff9457156241fc53e47ed8fbe1fa22a5c54b0eaf1e340e3899d094a127455991851545152e55b8a37068a2acc0e18a1f038e26740568581093a12845518a990cb61d5c246842108562ac40b8870b0a964aba3abc1c3143e160451b8777038e267405681e507960f5c55793950d9e1674900885503822f321a2d371038f28dc14c81c71496095453e835b14ba0d141998ab4868b071c1a28299149628dc12a835b14f90d1614c8345156e28dc0e38a4b04aa1d5a1a2ca370fda2974952879103861de450f83450ff2227442c94d30a2e07a42ce47f98db647dc34e86fc838f071c3fc8ab7068a0a645258a3729b21e4436d829f15661de432a862f235e29f41ad8a5d041e09d43f086fd11361a748fb54d9946e1fe455b83450386287c55a877729b20d6c53e8bf50fee224c905862f0fd953663fc8ab7156a1ddc51b82991496297414f8ab30caa18bc10786030fc91fe614c81c70f1a28dc0e187f906d21b6c0a08a5d041e0d7ca6c94d129b64aac37e54d184c2098c00e94d0a9b738e4a3282e50e723b22a6cc6db0f1a238c47294670df9535e1eb93ac8ff32ad41b483488fcb09d43f286748fdb0a7c55941c7838e2adc5368369063229723abc35f14f9071e0e38a36868b070c2c08a1e838f0a7c559862f0386287c53682991496089432a82810fd21f7c3fc827517ea083c53e835b14b9070e3ab8ab506ce29743c8836b070a071c559829f053628dc4ce8a4b0386083c06c8aa306ba29f412a87ed0c761904131821b06891fb63f691aba5561bb437e47ed949628dc53e8255133a036452e820f068a4e3c33d4345956e29f43868a4b14ba0c6453686db068a0ab416c933d1d92194e2d385b30d890d161a28eb90ff61fb413f82830446194c18981532585126611a82330b6212620e3c36b156e1de433481f7070a238c472835d146e29f431794d71496070c12a86551546071c2528567133a03242b68ab102fa46ac95980e3037247548ca54d785324dc6252899c8eaf0d9c1a4c33314b9070e51b8a4b06d62adc319835d06ce29f452e870d04aa083c13a87dd0fc21f9c3fb889b06920d140e182ad055e09fc1418a6d04461d5c187872d0db64dc455a54d584c24e6604e9398a9a71b6c38154d18b6216e4167933ca99f0cc419e80a8a99b285c66d54cb882a4632470c8e111be009a9c0d4cb27022aaaa65c32f0676296a323c43b073e191c70b4e0788b2115c70342b5821a0ad276fc44308aa3b7aa64c45508b63edaa63c76d28160c4aa62c61708714cfe99f81dea47716f42d7864e9f4b114c7d24af995f248eaa61c20d28be3dbc16d8e7ea86717442e585d520014fb62e593eca677116c2298e00a6470ce49914c63958e0cdc6314fdf8c6218cc6524b8397062dfc3198cac8c8f16ec2d686469cfb0824a194de784e239f267ad0cf262a4cda665c38902a64cec662c6db062132f615d830c9963379c7a78ee904d6381a028c0510f6717941e24227844e1e5a3b8c771197a332a3b8c7710eca0e2c1c287b319622c8466247b3970a091c67a405783fe015c0b187b295f30e3457c4fa588aa11447164e7d9cfa3a547d684cf1fbd39f673e84db098a3e9231bc60d0c6d53065898581191944e61d79139253150de0289436a8f30054a3c4427887a109c971535f8ef64d7aa5fc10b09a21a0c25754bd807a00ec71d4e67a97a39c42668e66a97b13942678f7aa2671774899519d8b0207a48d850a18ae646723aac5732142215c88a47538eaa1d4c25584f50a92212441e54bb871619943b9510783d2441aa53c185294d51be01f946ea9731d2c3274c0398060cec1918a7098072a3c1948c02a007400c9de54b7881e52aaa52c3d7294952d602583d9206552ce23589e4a0d71b6429a906aa927524c20b54b18bb619eaa57c4190a7d52b6176905ca95717841e054a98cc60f7c249548d8746176ca4653458ec61d849a25493a926206aa53c181004d5296287850d03b21db424954a383ea427aa50c48d091e1db40ec8514a3371c542b2481f891a123c3b4919a8e3b207c83446d3830e1b4a38cc7190e3a170aa4fc65b092152760718492a937013c81954998eda121428a549785d240aaa4ac2852629524e022841ca9230124065548f808a206aa46c6170b85522e33b8772a497104c92552538086494a413c2e52531208e4138822a913196ca43c78f0cf552163c794838db21beaa40c5a10c1151fe04d9066a8d70194a35547d802e04faa3dc04508220212a3cc00d0101182e023860aa8ef11bca3ac09b019d51ce0208ccca8e3404c09f546f8136009aa36c09501361242a35c411010d3d7e02180868c1706c47af42b58d0e0ad2214c60b085105ce32d8173239551a69c7926f0921519e35986b7257551961c486db0ee500ae051802aa8c71b6437e545fa8be0b9c16e8e649e973d2c7a683f91ac1382e7008e0b07d638929b2c0b126c9518603c80771321144e3708512a3830d4c8e0545f9c7a0b7c7654989a8be25e44c486a51269517e9b789770d46249a9b7c6a126dd1a4634a86910ee5406680c83489053406439748139052204aa2ec68b0d121dca0ccc1e5015a06623dac5e30d8912b6342810d255a1ed4256545b8e1615c43955459827204ec07254578dae1b542e154558c324ae2a29c78f052a)))) (q (q (q (ReplayFast.packedGroup 6 0x840674e018c96385a475c8eb0da62352323c3a30c8d377e78a82d91da9357e2c0857911fd256636c9284916f22dc1cf83a121e6128c20c8958892b199c1d083a301da1252694cfe3099e3a62683cfdb1f5213347f94d0582fa46b2681c65b091925de29885211a0625dc36c896e9a07145c290928512dd3406076904099ff0ae46624cfd9a8240e408d814699f71b6c1c48311061e055c3d0877299f31b6c187912f267933c629a948499db4bcc98f4cd396520cf45134cc98ee6155c0ff47458e8a1cec3b94cc38a5a14c452c4cbb88d61242409c813094d32ce35d8700979b0c4c2fb86e524912ec639e942a974b05bc2bf80b5220d2e662fb86d9249108b6a2f822c9727184c30a8772971b114422c8e0097173a5c72082dd1cd126ce25289b296370bb43804ae5a6ba288c0968a60955f1e243814a8b8a9a1652425c6bb0bcd20be417884b06420c6c5e54a1f9dc63bfc2678e40912f1a3425d48838eda1d8c381434181ce0d02437d3e527ce3ba42e38ee690db1acc35b85c290d312744ee485f9e161bbc787485ba5ee3fd2427c79129a5212e5308317152120be5dd8a73065a30123e5ce7f09aa39e23dac68d05ee1d343da47ab8f563a5426c8ea28f57136c2728ff88f4f06d40a24797814611f23b2c455006e0eca37fc45b1bbd1b36a6486cd1c6117be22985ee8d9b53242298e048bdf11047cd45ed8db2144221bce7b09ba3ee21cbc03b07650ade34282b686f70bb41748f1886e7070c5454341886e1242177c6d90e0500261e1800907810ace071949e8563163c241425b864a2ec203cc25b00ee01e44c6425b937a01d451942598dca4d82116d4c31dd508ae2a68a1684530f5ca4e4227a6ca26f2100c0a30c4209920ffc6910975076e34681d18a9a12ea05dc575234502de366905c80b70984073946880b316a42dc86c480af512402b90b10ee1015e5c2839700b2341402d922919da02dc01b808d03b6330c0e882d303fe33c408482f71a0e139402b80ba83ff016c3b283890ede0e1467c86ff111d07460ed80b7014e0164682838703a2075c1c2836f288e0dc20edc0591a0a2c6c02d40bb964232ca05bc0591a0a016c8a58cba80b70e9c04880591a0a016c3a580b705a648b205bc0591a0a48a46768cd304d6016c3a5803d0bb208543e987ab016e340422f92db245e330c0c580ba816f334c02c8d05245233b413585d9007a08543e6903b00b602dc2249268816f1d2c2ed94b319f9016e669805b016d04ce26f8d28816f334c4368cba80b70164682876507121dbc1c2922919da1bfc1358af880b30e9c1c3838900b2341c02d8cf119f248f444182f30d1e334c67f846119860b2c13884cf05a6357a02dc05b016e48dc66940bb870e0e145d240b780b6029c1d3820d0121016e02d8ced0c1a17441cb8b851976118401b826f011a02ec66980b7031648bc3d387ab0fb21f4c12d92d903b6085205bc05b19da32ec05d8cd3011a09bc01b84610c1a17441cb8b8502661f6412d92d903b641a43e987cf0f56205c43580b70766128c31a41db83fe0acc158885f045a1e5a099c387070a1f3443482150c6e0b4c3928372817732ec01b846100b633b402c8d070ba202ec0c58387070a0bdc1b740bb84de0e1c1c2922f0f5a21bc17b86370e4a0dc202dc38b070e49bc67e844700b2341c2e88625074e0e5c5c281ff07122e6465d8037011e016c6618109017649043a684811a0206442708ae515ea3d8411590f081770164683838b070e49bc67e8b85173232ec02d8cc303a2075c1c2818b03721d341808133017609c41b882f719a502ee084808f006e111c1cb81ff0176089c3d341338ace0e1c1c4838b070a2e2c5c98b8d0e1a07cc8d8405b99fa0164683876b03ae33242b18d01213633fc2a184c7105d01661c3838b00b2133427284df19fe330c680923d022a33c402d813319a6076c676926f173233f438e8cba83b704cc669803d00b2139466184df1a02133467f8115247a33c402d86850ba20e5c5c281ff0c1a09b410a87cd0fb21fc442f81db255a001c114825883b70c045c2413380b2133467f84e51986045426f85ec80b70b7496a8cd280b30e1c1c5805b19da49bc67e8b991976216c407903b00b1016e02d87cb19fe114c0ed405b8c1a17445c2837b198604cc230885b0402016c66982ef19e104ce661860d0ba20e9c5c2837b110633c402d845320b1016e16f81090d0a00ec1cb81ff101e206440a87f110be1ee402d8871255a0adc2f7884f02661ab4357816f0682078c84047cb822a212c230844708ba32ec67e8d010a9a1f2c2dc84ba90970e1c1c2820119a6212c65d82f52469212e08a88970bdb4b5468041db8402334c1778cf10d0a12a40ed85ed10b6421c65d45ed8c1a17441cb8b8503fe203c42f85ed1a050bbe30685d1074e0e5c5c281ff05de48f44418cc319fe00dc046885b02161a0c40787970fb2217c11692d884030e1c1c4826d1abe0b4c17382dd198646dc67841db99fe1a0c26681db0ede14442d38d030ba20e5c5c285ed0402203c8fa83af19660f941f5924919f520d686082d0868705bc1a147f98516423a3abc34d05a1152e66f8ac6877b0a141de884a89d716742758345906a214a0e3c77d02e215d466741c38eae071c4ce8a370386287c05683451566152c55a879103ca238c4728ab70ef6) (ReplayFast.packedGroup 6 0x6f41ca90d9118200841e689590f020e3c88781f111550f36460895912e248dc47f402191ca0f34010805d095623aa1e6c427037a16fc2d685bb0b6a0e841d283cc884f017446a402180ba23540de85bf0b5a16ec2da83a1074a00841e6c8e719b60d7c46843ad901e0eca010c05d11d621544ac883f11821b3c27a81c110a2211c2a385490c1e0f3427683ad07ca14e44ac802100260e948968eff0196109c0478e1a879b2564276839f074a14e47cf43ada76e0eb21cac395004a006c010801311c10eb64ac801b002614fc91a43ab895613d40e0869e837b21841d581bd0b050eae0de83ab0b7e16b435e8025073e004c1d283ad079a131c45d43cd804a004c1d28fe709c204fc74743ad804a004c1d284df099a139409f8e88837b0e541d683cd037a34142df85ad0d7a0e841d183a50af23f9c7b093ad29423e74252942d11710f36308896c837b017446086a1037a255a1d6c3ab1182159c1d686a1099a23c4368895907420e940f791f7071e215441f84f5065242021d6c5bf0b5a1af44ac83a107460e941e683ad1fc10f36323839500ba0e8c1d283cc87570e5402e83a3074a11341d583cd11821cbc35093b71ec2230c25289868e5f16fc2d686bd073e0e947d386478e5e12ac7b083a107460e949db94a10c8e22f2397c3a107460e949db8f61294222fc323c4a51f390eae22683ab0b7e16b435e8395073e0e946828647037a3ed47d3854312d618467b0942c889b0eac2df85ad0d7a23041cf83a107460e942c186110c8e1cbc350890326b215cc2268fa08e5f0e7c1d28fb51f4e150c480858726b1191e2df85ad0d7a0174460839f12ae254435085711f6918461d083a3103d160e02e83a3074a165436993b71ec222d42528952889b12aca50897e879b162c369894c875716fc2d686bd07460eac4ac8fcd07420e8c1d283ada94214e21d5c8c112b20e841d286a11f2e23c429c8cdb0652252a1cacf61072a10ec2d685bb073e0e8c700439592b239a407d910707420e7ca57431d9f6238142268f9a837b0d844c4405d930a16fc2d686bd119a0f344608777037a017418e89890afa0e5447f89592402482c89d90fc863b10ec1cf831d072a0eac7dd431d887610f418e83958c66242a18ec3a307563f6202ec1bd079a16fc2d689850d7a0cfc4608025003600842dd8395073e16d41d083a3074a1a842c1864705a21254134823b00ba06f421d8985063a16621d5c5ad0b76193a02ecfd31fce3ed47e08f871eca3cf4343810d07560eb42f8861100b9191e0de83cd0b06230435085bf0b5a261435e8025073e004c1d286470e5e341445dc13f22091cbe1d083a519b606f41e688c10d4210ec2df85ad130a1af42cc853912b23f240d9909a8c8f06f41e6858311821a8421d85bf0b5a261435e85bb073e0e8c3238fd31f6a111c3278ffe8c8f06f421d89850b2e0c767b081b70c8d06f60de88cd11820f3447f86a11abe1ddc386831d17821cbc0dd9018863b233424a88f704aa23d20dec8bb1a0a0f344608909121a25c42b681bd12820c741919201124d243646083cd0b7e16b44c286bd073e0e8c1d286a10af244140d8847a921334141e685bf0b5a261435e833f118200842dd896912d62604350849504d224647b28255121122ee45d83cd118225a435080250036008400991b311c122ee2c5897c837b06f4430d3b71ec222ec2528974837b0f3446086a107420e9466d82ff0eee1c340de897b02ea24343978893092a1fdc5ea891c837b0f3446081bd0e1a2f040f893b7117d0f364308985119a240c1d183a5079a1da41d0848c90c326144c188cd120624f446086d112f20dfc3c0856920822144430849512362482820c38f03de23c249ec3a3074a1c1c38783cd130523364668985118225e40b7893d11e1246e32a8f61130d23360c58d5f119a242c8208495123541060b792030ffa1f0c0cc93b71175233646087770e1a062c2df85ad130a1af401280130d421cbc44987f7240a0ab409f88cd225a0bf24c2c97d208207541d083a3091d26062b4856b12d125f67b088c1130a25d44c083a1074a06f44be83a3294126164c293b7094a22fa4c2c4a5276e23041d083a3074a22ec0de94a1117923067b08985094a4edc460523d824e236291bc78111d148d60419106922f0dfc1c18916a45f078c0f588aa8da30e841d286cf0da123be04383f2919b533c4778333119948061b388b691d70e8c1d288eaa3ef0e841d2814f029a4202368c6d1210124761d083a5122a336c48e40f381b203ca8fad26510a546169a9830c92ef13147d0496f897e39d2421c843076125962038f9092b325dc4b7851712b247d48fb91850a6225928fbc39f0742105c46e51f58a5e145c4ac852d11dd25be4b785bf0b5a16ec2da91f492ef14644bb88e4a3eb14ac47351ad8706125448851a385f20de28cdc6db061d3efe1f383fd1f7d39a6009843b1cd13f261cf83a31f923eba8c2c39f0742105a8bbc77b2401441e8838da1049644b46a35107a25a09241278f0a806317440184fc99c5211247e64f97873e0e8c1d28f97099a3f22878c543248d426e1cf83a521c23ebc74bce97099e3f82840c94b19b625fa820c3a3074a466a4aec517282122de45b8f6112b922de9db88b69ff316040f4877b0a321f248bb859c9ec30e841d18d0280e714dc03985149cd3)) (q (ReplayFast.packedGroup 6 0xfca4a6c71510f9252e75c826f1db125261378f1a928b49b433d49439d22401c73c49378b1605f449b49419d762dc249fc58b018610cc23d493d80da4b3249dc907037124e60bb81b8926f07d4886493581d6009a495c1f1178124a68219314924f143486786dd05991c4e04d804b08d2033c8a385dd0c2e193c389864a81830304080486d809e484a2f9c5f32875004e009886c924b004ca37471980261c62491c013294d05de00981769243004c9a5491f8026514a48ec01328ad246e009945890ef004c43b49198026519a48bc0132785245600992ba9227004c903490f802647f2484c01321a5241e0099194914b004c452429580260a52480c013222123b600990a291c7004c84a48d3802641ea06ac01301a9233e00990228ca3004c32840278026009a2e1c0130b8522d692a80a88023008c00881428ffb1ff410188b4919710ac45c48c59106521a3fec203120e16dc462833d121d16de1058207233512f61fe87648743371c75a826f1d4909662b7916284af1eec13d820b040e16dc10489128407095c3dd83a104aa080c12c8019040a16bc2de82070412004469d808101f612f414f835b06d2253c46986490a42277a25ec207040a507c47687fd063e12f212bc7bb074209544768257064a0c6446544bd919e14844a143a191c6004400c83a1010203ec48043a1840e082410293d327c234f2177c57512cd080e12c8019040a081c0088d3b010203ec0438901082a104c17787bb0b82008c471825511da24541b183a106b612f41018908922b24dc19288d291db1eec13d820b040e16dc104919b061a4cf40e9876706b2255419e88d291c70814103820912290bbe103820b05de466ca6788ed0666232a177c207040a34ec0088019010e104c20a808101f6240412c85c10046438c1018257919e0cc449142038f76082c1028207041208947598ea51d4e3aa47558ead0632095c12a85cb0bd6080a12cc7bb0416008c00c8205040e004412c89171a760bbc04080fb010e240420a853522fe238c112891c91c716bc2e086c325ba533c47142ef922e081c105825912320e4c177891d299e246a48ed4cf119d24660088019040e081469d8087041609643dd827b1231245e103820b04b21eec13d8019040a004469d8087122e24661518903111d245e48c839305de245a48dc32711d9245e1b383690b82082c01182050b5e004448b4919840e082c12c85c10046006410285af002234ec0438535111e0da41b389178d7a4fe248acea5048a3b12489c30d267a074c3b3835892231484844490d853e223a485c0370761242649f89491276476c4674905970a091466b49038db214d44454901840e082447fc24b11f708f46f1826b1e3923e60eb877291ef14e420e48c783d2231a47ac1e922ed109e26a842691e3038c65d48ef8f2233ea475cb8528b9239e29a945091cb09246ad42c58b820b12160c17f0581238617c91428eaf046c3ab48dd8e2a4dda099c5d50265235e2ec93ec91ab054c65e48d188ce44ca466c47725f1232636a944c8f0f1e1c63243418cbe0d02072c01304f61eec07248c78ef6463a461d3db293923061c6895e917f078c8b348bd8d1a2172162c6df058922ee26e93f4916b17042d785bd0b6e22d245cc0e3092105160088144916f15bc84648b5864a231a459c27b20c122c612c8538915709141258eb49147391c16b8ed890c31e2c8c147fd91ae14844ad47bb8ffa1eea426d3d706dd20c61038d3a8ffb03b43338e7c8f9314041f147bb91921eec19289128f77082c103919b123e0cf446443a1830e0e82330c661052d1ebe12a8655177a19d2397c1e3240a16043fe87bb10b2059c0cc42c185820d62368c2770c8f1f843fd461189f62582307c03b0baa42ea123c247049a3aba2dfc0130f1e449a2ddc285054516d6530862f14c906ce37b86f90ee503360d9809b019916b683683b28b0712944eb44f5894a126c4df44958dae17f2226d0e11146257474b442789b2130c7d043cd89aa134c25f8fa68743082c104872106b10e7e2b2855f0e2a1662010d34520dd006e36d888a802700841f2801b073e004c1d088ee80434edc01088dd073e0e84879841881071d24327405da8c614dc380402187424ebc87989590042441a012c789278d008602e808300420cdc45b402180421b6c2df80250b6a1e4424a933d059e05ae17686fc81070f3419b8495116e0d9c02e89170106008429a8959245e0c9449c89451166250448a88fb029e01d406c816f025205aa1e6c331064a2492041c495225a44ac00d8013010634ea1d2cd1110610e8e2028f5080bb0cdc02e43958ada42220dec6db0625017645b835d037a23fc45b835d037a0e54198805c83331dec2ce405d83c60e941d186d30742336c45b835b00ba125449a892b122246b448289290aea05c40a78199276e22c20ccc0d90f5e06621cac325128106f645b835b00ba0e941d186d3074206f466d8331126a23e4495892903c605c43e4884d0f8a459a0dec5bf00ba16b43628025002604fc24a801b073e16d41d282cd0476393c0de831b060223e473381291cc906f62df8025059a01742d686c5002604fc4a588fb124a1a9c0948e7105aa40ac724402180420cf4460405d86be22da010d3b700ba23540de8365037a0e5486c8021079a25c42b788fe879b15a42bd89008043) (ReplayFast.packedGroup 6 0x1cf430a864ea5771b640ae519fa48a467a956d0b506214a960279438a52f0dd49cb8378a50b18543915239813e4bf280cc0ad203117662ea85d924723c6a879d45d0d851c6e1ac871b21e549be22681c29d3b39cc74e51118136188a841d083222144663b3926ea0c34184a6a4351a3960d449149118a4f7185c0524e13887a384a93bc74b0bb649c65c98648847744bc37e86db047548be5cc84928c3f187c917526f8c4642d2932c721262d495697093551de1491e01f930312ad49069d080d2a46f191431e90b4a11b16f42d78648844349c42d482208dbb005484642958be60f8c36e8294a46b41744b0522f86a6098a90bc69121c5484e1ac8374a41710bc2484ae5a6ba2b9455952078a16121c0ef52019c4a1bbc71451fd815a2bba8fbc9370e45335e3c88cd6a3d324f41f151e3a01608ca8dec1f5037146b69a384b4a34718e43c5919d8c7e1cf48cad0b50ee5463e3b3834f062146264a986fca267019c11c484d909a0dd268bd1331a2e10149e6518386d20d7c817821b001a40f28bfc0c51ea5445e2d990e2a137086488b908706c2426a8bbc6db0049459e3c494649f8340bc10d800b1f81458e28b93a2a29f43a411c513b8ee643a485a8238a26737ec70283f91a29249e83e8926a25b13842728f14a12b42547ff512b89c233ea893ccfb09ca4412888c71b0b8539d686186e10b852e2e5c58e7526fa3c3a76ed1111dba0fd4773511188020fa4778510d8a7e518c29b4c4f989e0dcc2908c52989f14ac627510780924bba87ec65d04f61eec1c5863f1de525fe4bf85690ada282287bc01326b543ce38f85c287db384470483ed1a49216e8f1885aa1e314dc3c49462a1c3133c2728e20a1b31a4442e50d38c6647a2545c599151611f2653c4dd0dde3fba58fcca70b022c7a85dc57916513a0e27284e31f5139ce26d84dd09ae3ed2697cd2f1cf634d41f68e829a5f39cc20283eb1a5d39ce69683f91ce542d637186df0b85352e6d68d6904da352a853c19f267d428e491856284bf09ec3dd834b04be254c17e46218c4243544a9932ca13716a495c509983be430c0ae509589ca138c7d94eed9e163b8c1f58eeca11b00740ae50819dc639042708f08a0f7141429e506da3aa06a40cf8f3486a30d4404f9192a0c30d440ef4fc3a6ba2b940e14f938e7a1d1c3b94f4b99be077a6c7d3d72711142e036850a9ac73f0c7c98d8707d6363a1d1cf4b20c20e8c6b1506187d60fb46b447118c9e1c442e150418f1e254c815c91d0df9408e05a80b1135940660b788f49fa71d9c01240cb812e032a7e4c5df21153f062d382389f3b05a40b18e949f2f088c5c290c1060e2e4c2e141a3812e068a7b0c6e502b64e844874f53847205dc46781de9ea31d9c3af86fc9e7b1414185815c8b07160c5f04f3582ba077a041c5db01053bce48e88ec9d874e84067454991161c042ed891c89e7044c01344f181fa03d40ef41c190aa214441f884709e213cc3ac81c10a913af675e8ec3132204b44c54ec3825204ac4d54ebd933a275c09389b09d772f2428e8a589d5f03543a84e97a742009a747c37926520bf2661ccc30151157638c855c9c1f0b841728f0e97b72f6c90c4de98abe42b266fc11702b9152e66f934d0a951dae3b5856297932f2452f832117711ea613887a89b9b430416648f99b9a23e4707826b1ea523e613682711bd1156e2ad88f89cfb1c642b14bdba2d62f6a73cc9230866029273acb8b05ce0b6c7c04dcd9b9a3bcc1378ebc9cd33b0c6ea826f1e252c362c0856d161939960c1817f004d142e28591889c6b054c09049139226040270dc655279d38060fa91de8fdf46f43f7869e9abf0d2c81c4c658b0e3192399c6a10b0e1cca6adc5d92681039607282969a230a141004d0581fe077a222c44521e133ee67d8d051d1e137c73a4d05898e132473f4cfba7a23a72672c0ed217d335e36d86fc997b1c348ce4b67997a2d8c5ad862d16cd32f698c8c6f0c66320a65dc5db196a0164344868b12d61922648c6d90a6a1c0a643c76d117131d663a816902ce349a63ad2ff1a8d31963bb9378817b1a4405e4c4f8a322a32621c74b23452f06100916a96fb02645be43cf8d1e0f3a5dec03f01f6429c0674b7d836e4b9a3d4d069006a1ea254dc5190a562a6a5b9cc430a422a1a552cc750a422a62413c5d515490c063428301229e41144134b718a32297a3d3c1130f4d2c96005908e954b0b7c79a49bfa0b2203c3f881090d0a453c2ea9059137e205419492768c6f09b431b480d82ce00ec672880c9407059c87b481d89de280c40e921694170cc41958a8687630dac1554135807604d485a83b0940713bc82b43b78b9600ec1db49bfa0b200ec6724989867249ea4c3d24d1a7521062bd8579164913e642084f8930b003400e814293072de42b68b72930315e42b48b7c92ff280c2bc8a0a8f8f1f1c5ea497da702313c5448335178925ee84c8aa50a5632124bcc9790af215a46484979991a15b464349758b7216ac32549718e9619324b6c00b252d2416294910e91334b1448243ab913a200444c883f075525ae33c948a92d338d41358f6a92bf18ec32085c292bb4f5c35c87890e2a1d443b9895b8c7a191448e495986ce0a8a4abc03f2321254e35d86b50b85254617682cc924f249c0aa850e8eb711b497c428385061d6c5ea494f87c6))) (q (q (ReplayFast.packedGroup 6 0x43a41ba93a9117a0bfc383872104222434872810b281e04d4772490d84220cdc87288a117c62ada470c29d0052190431d82092452187c48e896a803f08b401480910c8618ec320878f003e1b861b8838708b31ff4219ccbb2055007e048822d005211dc235863b02e6104c03f807d0f1e0a74320867701fe03dc3fe801f123a41044878233092905ce3fe8548812305cc014904b005205cc116878f053a10cc22c80910dfa3d4436d92dc8123029c2ed86f7258a02444b54459845a1e3c14e8433005219dc863946525b910ce07d817284070b3496f4173845a10cc0e6820303ea0de41ba8cff02e600a481a86e0886705cc0148203206a0a7484984331a7510fe9be841884af4b140d9422588b210fc2288dfc82e7089403f807d01ee03fc0148203253640d491d822d0f1e240c12b81730ee352341594173845a240c014820325361e3c37e8f510ede1b6c0b985a505fa4b7a2d2c7571e95095e94d90352476095c2ed948d05f2310c47085a5272a48b40cf91d51275095e37e876f0db6429c9c14225805208b43c782250ece4b142ed86fc844b00a4116878f260a404c07f867704065194486896b245a00a46748771170a08b43c7829d2396080c37e82f90122302c12b845504492436014822d0f1e19dca328b9919d2243437b831d17f924361018029045a1e3c14e930523964a6c33b946501fe03dc809876f0db2204c3ab92df05fa01040cf813e902702ac79a4203805218fc11686390e961e3c101902a84af1dc492a826b07ce33aa116c22d121a095c4094ea98a2e10748b142c3a3ee0dd212bc0290c8218ec3218389053e095c85a8d6305864ab44b5834f215a0dd41b882eb126d095e103820b04ae0c341ba80c927790b0e2e18d6305864ab26b1c91727790b0e9bf82c306e110ce847800b0866402a4b2d31511ed204e14f890d045a00a414e8203233a40d41c48d3b211e002c00a806b0866472c965837906ea463c40947f1a8ba1af2370c29d046a34ea219d30103950fbe2c0935e863b0c747df8f8f07e23eaa18ec3fb07de2592112c225173508b614e822d262a4b9209ac5cb20b60eba085cdd71ac63b9c7888e450216064409a42b5a99e4e8c19583331525084610782108427411491042118496084c1088d63063a0ecc40787f1056a3d141358df6863b3d341358e04845b03dc07d80ff005219e433b829f053a08b4321863b0c820acc235890d07121ff485a831312d6055c98f86e100fe0c7421990ad069e0c3a370c31302a6074c1c4930512760de41ba82b9061d0d46022946a803f00a4320863b0c86003400a801d003e4e5491492390c3e0d443b990b521321b74370895e845b00a49bc807f24b24de403f807d01ee03fc014829f121a1ff48ce831d045a03fc1c480f70142077c0ad829f283614e405180fb086a164464d8b8d06af3d6c9df8e22863b0e248ce8027119e4e5c0ef422d803a00a414f80fb01ee4de403e807f003e24348ce93950c3248e414e861f0cf22fb433b80ff06ae16942d593730bb64d9ca0d93a5045a0c742cbc24504963aa2116c597036a0d8411693a2a74b03ec14f941b1b9e4de403e8029121a007c8ce829d01ee01fc9ca8bed0b4a176c30c9367274a092c9d7c23d1e814e969d28361248a0bf29d2c2e3274702a419e833914ad373e76f8dcea72f05dc0bf8374a72b02940bb818306e905ce014829d02e533a62ee8ce8a6f33f44903c53f283d46761c486790cee18e48ce4c0b80520acc30b84390c9e16ac2ed8c0b05a21d5c1c3920720fd302e17e926506e100a6376802926f21e3c605804919721bf29c0c4e121292c3658693a516214de601486ed053a4b9498a8c0b040a0124486887701360aca605c02901f64e02014d48900521bb414e92e5262a0a7c4478313061e4ef4455c2e9209d00a6014829d25ca4c549bc88ab1ecd00a6376802918161e3c33d86570cb21bf496dc2050bc6254c10d46ed8ec21bb2605d2db277a0a74972931520de1d8460552db8cb619ec3b08029251a169ca44829d121a4b6c82743bf877e322a014c65b0051302e189890c80530a74972937d0cf64b940148411008a302a014d3790cf61e3c3b0829d25ca4c546588029082624344ef831302b6326a9acc37506f2204e15c835880534d6433d866901de204c0148c0aa6b34d649c0c29d25ca4df698a8d3aa6b30f94972806526f24d640228086a6f30a7410082b2a6b34d641fe8cb0a6ef110470a537184863c729b2c2451d694d861258dd8a6bb4a7c9ad5359a5fa4d5613682711be14d3637e8ce70e054d2e64d89dea5ff4bfc1d2534782260bac0a14c0b8f1e1d84101890d214a302a9a2ce6506e922a685288a8964b086c81785a716494d062d385b30d79204e22988132151208e0f99154894f129c41192689ed70cf419b8b049e9f031c0134f47867a0cdc6234c0ba60a21da112c22518153bb61f38cb09bf7382c1f783fb1bf53b7676e8eec904f39847a38f4f104e3daa994ccf519354c7e1c485c3216a430499e53198dca14e298bc2711e154bfe12782491ece4bf66eb826f1d894bde13086dd29a9358e70f8f0304d63d5a68bc5a725010e8e68b83a304de358a979c2e924c90d5e1c4815b0dca077c1ab8772a5c33c2c1278d46a5bb34ec44c90e904694b6e174933ca5ab0ba418852cd8c7218fc06a9194a58b) (ReplayFast.packedGroup 6 0xc945184db99f563a4c2728ff6962315ec2bc8b10806b00d401c8db889eb13d45b5469b8eda1da434d8914a08f131c7f04d199a32300419283729f7b16ac3244fa99fde3ea41f58fbca08b523423d5041922a124a7dfc76909253eb62ab854f08f53e9e7dc84e31f61161e0f181290b0e4eea7c7c5db0e7e2e4c3254f5ba15a088a7a5c00f21d93d1e91b8f3da7ae3e4a5eec06b1e790c061728300937f0b7c4df43ab8ae20eaa59dcbdd16753a0e26e8e829b1f18e487e4951803e363a31bc5d30c6d0376347895081830374060460f89ca183a3b8c6970ee13d160f49046920b1e04482495f8ffa257a066c46d01993cd62a684650b5210e400e8e9d8b5612ea5c2c63f0c721ff42e1422384462e1273bc01f054117562ea91388a5b14b4865490fa70e243a2fec9010bf9389e99d8fad08aa389a739c4d31d391f2e73b8e730f9539de7d48faf09c639da4c4c98918020c9c62c4e9d89b23a72760c75705f9365683b8d949d6b05bc8df4e75866e2962709c311270e233a48fd2ad040e0c32112c225123d3806265912b1f4d372e2d88015211d258e34c9339207121de9c3887691b70cd462c432f865e0cb455a452d92c614c429688da9b2b2a2418f8a6a9a47149c5514d19866e0c7c5364d178f1e1bf25f1cbe315292e365c68e2308aa3ea22aec6910ab92d3e0f78a88969b2d3468c84471a452d3623084491b29027e04f826896334414893911f19f525168f0894483ff47bc0ff4945a98215e42bd8b18923f372c8648e1291d739d43b94899846a345c1194771869e0b2a38fd00b211d196605f80c5004d195e1bc8e0106e110ce19b831f14590c569c69418853f0cac19c80a8853b29042be8a34848f04e409d8026845b3b041238f37047e3c2a101c1f5019204020b9c2ed2846331200fc01f053e1b8411686590f1e0a7c14e801f086605cc69d931504061b6c37e831507e6178494788ea862b2d341958b30840719643fe829d0ee105ce219822d0cb222643c793052026080c0b9878f0db61bf43fe906f233a4a6c5c985db206a170a101c0fb01fe196444c878f053e0a741018173a0de1e3c3fe829f053a0c5460586410c7605cc81542038cb222643c787fd20de0c54605929b06f20dc4101817b0e3e3d44041893a886708b432c88990f1e1ff414e86571a764c5420c87710db61bf42f088eb0016055c40d831108661a3c48048eba11e4f8c2d989448ee334ec44c878f25ba17d411a8f5102621cd421990348cb31e3c955821b26b642ca32bc9030f1e08b43fe829f01fe03dc827807d1132195c9a684150ece1bb436a86db0a92302c2d2861925bd195e116904f01f61e3c00f87fd053e0a7448f86570db61bf4381841311d619643b884830ace42245188331165d23ae111940b11d6251232cc78f0db61bf48cd868f24da16fc35b8b57169d195e03e904f113201fc07b80fb01fe240c00f87fd053e0a74907865711324ff432c8b578d9a092c12292f11d691966605929b056632ec2d288131ea24b7c00e91ca8caf10cc32b86590cee4d6c23e801304020acc1b893a7102510ce3c7867b10c218ec3208432923f240c00f89408ee319dc33c863b0c824c7c85a85fc845b08b414f801f0dc31b845ab8337147d1b8619c833d14610ace0bb934484af0104a38422d803e1ff43c78ee50cf6247c312829f04ae0e24a3286db172608b47a890c70d1640d434e82f90a2e0b0c1b0907f275247e49af908916b1095e3fe878f1dca19ec3b882b328c64aac35a82570dc2257a159c2b30a6e1dc212bc89904ad247e48f86d700490ace15987709dcb195c32c895326b5095e35d825685671e3c3fe829d05664b941ec906f0826185c82089530bbe3d4496e47718f1e1ff4380888311161ad433d86d70ee13b7e9048f2524c938561118235170b2e1487448c98db64ad446487390d6e24048b34dfd834213c25b7c5f323d12d3e51a8b6f169e476c5b44dcf8aa61642643c1cb08fe08041ac49e588ce2792543c0a1004d00a67a38a8706722a7a00fc029003e2c848a593bd053a177c10d90df0016321c84782330bf24b52643c029003e452c2ef829f04362c849de8c8705d20c344474c87803e00a42ef92ab0cf2081481586fd0c2e321a6e5d0c91c0533ae491855e8ed7075c3b548418ad22102621c1d3014a233a605c63f0c7219e448e902b0e6a25aa604c5db0d790c5630c9306830b06140c1872282370e24467802703be046c18a490d8dba077a418c41309291fc62ed87f088b33b7c6e78dca887b10f470a422d8db62e4c8c4401f853e007a048c5811615007e00f8831045a00a404886410c761524486801f0c8614dc22c83790dc24102486c7fd005208b404886430c76007c320845906f224348204be3864a3022486c3d925c911663c780290c8218ec815891d0c860324849867712d61164a2e82f906c20b0a470c77b22a11b861ef92e48217072c8de401f80520244320863b0c8608b43c788e1003e505c815810b02e508462e591990c1105ce1bc837102f6431465a410b845a00a404886410c76007ca0b8549208214dc07b94a8803f08b404880290c8218ec321878f0dc20b4c116809111c2007c01486430c7605cc20a8413120601fc03e83e50f1e0a74320843b0dd21894334867701fe03ec07b87fd2056410417682f90bd2125449c92110466)) (q (ReplayFast.packedGroup 6 0x33d4452806f046e451401381850ee53a5e90c850d193529d603b82a305d629d41b3836924ba3a5c8cf92fe9d2f50ac11c8795801651f2161c2070e020a8c03b888f05560a84146828b045e0b0c07e879505fa0aec74b804b0d611e561038047022251b401342c38e02223c150828d055601dc151925d20060bf418382bd05724bfc7c9928f0c9a1e542d482c30ee5400e801888ea7a742d41874e97911e0aac150822f060a03f474b53cf838614649e74843908614ca764c2a10556038414b49499bb6252476453d1a3ae0a929e7c99f094a2aea9e6c36705554f1e554862f15594f0e3178acaa77f24a420e53bb83624ede151919ea74b2a743178aa0a74707dc155539ba1621ac29cbc1d5052d49762dd828506b60a461c983910c3e49749c782910ee60c2c83053678362467e023919f027e03d407e81108d570264069416982d2059c3558c74a5c309246d7500385d629d682e8c9a916b3f4464d841b20ba4072358c41f1fa1181e20f870105da34ec659841d0c0e4c5480e8cc52006410a355c24b1a69181e69d82ab109e40722cfc659020108b6358859f0d5501de970860700ee22d415a841f083a42c4994822c916b4b8430382b514ea0a6c19990e919ea22d2994c29b262929d6303936701520c6453a92e1056a0a6c994537985362922970c60726e6181c03b92e126ce4de4858902f22f6086c913800f0b560ad4908926f2826438a9bcc60725c202a49b38a610c0601dc9089413116a3c2c1248da0a6cf181ca6752e18c0e4b84a678333158d4b8603b934d041e4b8430394cf06660c6453a82b526ce0a649945367a99e0ccc25289a4a69b42c420f518192be521a8b1ce951969295e04c8a5385124e6a303c0770e0245ec69d9181218e220c42786db22ce0a8444582850516181c155425ba2c6096c52b831f14a5096e19b825aa32b24241524d478db22502661c9151171299e2958bb68c0f4b7c18286568a474074990943c80ef01dc291937280ef01dc2918a670152381c30382b519863684a30824904860a648ca885e94cf01dc29193790a463f4203bd17b0a4601dc661937c80ef533c703917b0666083c7e8936700ee351a291c701269a148c53353958a1a25829a6ca0b109e2ece5d98319066229a2703d4cf153e0ccc52c450da09a4074286850f0bf24c82151c38505452f263c78d3b218e213c14d8e1494cf45ec9be45239c0e220c8638a670a460aac3c78bc91115148e3c8884f0e061b642914a6786320cc4195934d0556006c533534d8f22213c38186d92699381e8bd937d1c0e282c9c6cd3b218e4e329bed2e10492092c6d04e07a6fa149c703537da2f60c64198832b1a76220c863938d14ce459c28e937ca71b1e4442782991c294df619583310632299c1508a8d01c2056c32b451399ea08cc98a823502b2144a9bcd37326ce533c1999379153e01de03b89a4a6f3369417182e51a8e489c6995373a99e28fc1998a2aa6cf533c00f82b5041e0ccc54f8ac70c0a36847858243053246565928f3697731e448ca45238a46147452f45238a460c945dc534d86620c64534851d14dd4d16198831914594c5e070937497672ecc1928a589793519436c8bc8a32b1e3c1554ebba7720b3a597d195165d2f265e485231d754676a6783332339401e2ac848903bd25de48a848c92df475c15442a387160a8615182a0892b1b6c24a4943a00e250c26b896e9287401c4bb89429ce739cc3e552dda1aa410a7dec55909753ece71293171fe93e962a8855908f5125648484949d2b16e47de4e078a5e297216dcf0d1d2a0b6c7bf4e039f4a381c7d9845b1c0539367268cbf997e4f72726ce4f25ba393299dc4c309ba38fa99cd3391fd613147505339898613747454e4d9c9a393a991c64305552a1e28c852b157d0b061ac82c1150d248636c93d70f1224843b9531f9dfe39042688f0ea6131ff432852f18a6a50f2972c5b121d6198296ed403282923b600f864c892b125447652d5825a04ac50e52cb8542066c15542a3803e0a8a963c6711dcd4ab67758ee309863b8221ec4550879327684b8c9c992f148464b4035806a0852947c79524e149b60159042a4b302d413b523b82e2151a91bc3d9085a170a916c1af034a077a08dc6db023548860d581a103bd44663b69118a42343a405451f7a99a14e25a3c33d064a2d1a8f0c50909fe105a7c7c517118d38067c7864c99f70c946124b19963233ec2718e00a1d30cf487451bf96ca180c5b151398bb62e4c39a8648978b29842908be6892b08c424a455ba2722f120e8d2d70b7207420ffc55b03fd2cbe597833714552f1652d83371789467618c8a74a333180c555519586620cac518516386620cac18c8a66a1971e2437e4fa7a612432c7d35151866e297289cc33106562a22895d40b293939d648a949c9417282c73a8bc2a24f492433188b8a23f51948a74f99891e12348eb81cf03b23e62599cb33220b0cc451a50fd865643b61988372a1d30c9c52949d59336129455446fb97b212944ea403d8c9a1e247c786fa806b00f401a50cba6124b1c2708ffca1931e2481550b387124652853c337063e29da60ec33d064a30724dfc4e5137d426636d890ea1272d5419b8a3ca0ef41dc68c4c63a646318a691c52f1a4541fe1ad90d4826b168409a5077989e0cdc18f905b8a3229ba219c433167e) (q (ReplayFast.packedGroup 6 0x4b2a6b3c02b241243526a3c6f10de638ca37ac7810de91c8690c8721142d1abe31986ae98a3003c97a4227844e43421a4c3491569089e8118226989313f46644513894227420b5c16b1a7645d42898d3b0f1e46aa605c73903652d961518c0a93271e3c3fe86b30d6e240433d416b9326144c8cd878f0db605aa4c9c2a31325278e91685989327144c3c78c5118921bf436b86d5003e1ff47728d6712be10cc1508d9516ca14340588993066e278a628c36706d2359c624801f0a261e3c37e86d50dae257c06894630ffa3b9469d850d0bbe40dc86f902b001e185c00f80d10b32485c1128b19114a351a624c2f71a752d96068929d06c206c441a82fd21362d925acc49112ee03ac1f149e3864a278a5a4ca4116922d62607cc51182e0c845564aa198922a841908c0e9af71dec8fa81989327265c18f89929acf144c6abc7fd1dca521a6a8c1f10331351e5a0832514692a7e3068a9e9a6711846c14d1d86b62d1a460c8c115e6286c1948b049a1f32c41ff83a48a27311c29f85129a03418c1d94c4383b2310a623cc47083d337e6a8824f26e1311e29c8c1d87ae106260ad14b1a752f8e38b836e97934bcc1bc4b73a99e296c1998aaa86ab337c1aa4221a4560d841104b6580920392443c8870de92d1e8ce92108a3b2dcc297851d151929be18b8a6e877f0efc295852915552a968cd825a953f174c94a821495374fec1b9833d18b129a634884b4946728cc17182d91a7d28ce6bc82d51a9d28b600583e2937f2a6c55249598a5202a215dc01705751d560f28754916b429c5f148a5914a02d405889b0914b2c4c05689fa8fe30c9c535460f84461c7a303c2a30fe110362068d7a853f08bc15041fb853e311c1998bc280f33c3c78484c91dfd01de75f8dd104de3c1202bc05700ee1c040fd82f726f9015e02b80790dc1167e3338d0101da50c203cc1fb0a26015c9be8bc92162183c30388a51b4201e414c859e914b18148df460f83f6183a303ca3d0aaf0cf45bf41fb80ae0c549a680770a26015c0fd86070629144e02b85570f1e220c86394650866155c44586d70f1e220c86394650a260a6c11a8bc88aaf015c2ab86e08c1f4d349be45578a26015c14d855726fa2f24858859fa62a362c519833d16c9155e9a6937d0a27015c0fd8d4711150e765b6833d146907fe0ff81de83f7015c1ce4169968e28fc1938a2c80af015c03b870105ee155a02bc1690a26015a0c2d0b50625015e0b48c0d083e00a403b816903f6015c60a818506d20a64a15908f0016437c9be418583f60aac03b805702d20da4326843b26fa0bdc17a82e90b3e093c6c08d331b4a183c6b8405782d201dc02b81848b3f3eac7498ff7137e3df20c2cbc907ba167c1278c1d1169015e2ab90b103f605a402b8077210e169c0c280f501fa107c6068029179222d414c8369211e2d9c98a895906b6005c9e282ba830b29a40fd82ab054a05a42ab90870b4e012402b807717920ba498183670722061482e949123d2026c68045238cce148a289d0b126f907ee0fd80771966431c3fe8ee50f1e05a402b8c15223e002c10e937c83f705a402b80770aae42c40fd8c1507ba229433b867921be107c606800f009a00a414d851305ee485c937844d067a31ea452c59f05ee0bd417488a5083e2a7c1d1923520392a7e54f824f10b63076712826f1eb930560b48bc8981b30346d083fd1b01303620583ff1f552f265e48da1048a355a5e4c24f04863cda53ac325067a3032452d0cd1f3a058c1378e5a83f7155c858801f0ffa05a402b8077210e01242d388a514d229d41508029111e362c117896103f63d8253ac01f05360d9c69b908e94d34d342ab48b59fea093c6d148a58aae01dc8a586ed05d20c3c44786b18f2641ba2cfcda31a3a09bc6b3455782d24df2291c0ed052d1436687824f0486378a24ccc1d0385106e1928c1482d3106c9cd841b02d2326a1eec28505420d6c1318dcb04c105a620d81690ffa167c2868d3b09324bfc33b86790bba3f4420e83dd203a3e5c82e4499850a33d424c450d80ee05a469d850d05461ff42918cf520ba4d8c37290cf046219743588679259a3e5c4b589290aae42aa358c59f1a76148c67a828525fd167e151936702d2167c69d850d00960a8c00f87fd00ee1ac467a822f1ec20a6c0fd46b180ee012c20d901d25060bf490c835b111d167e20d86b08a4734ec20d901d1149106e03b870105ee05a444586db179234ec150901d23ad061611c9321046a0a2c9108d3682d301dc0c282f702d2326c7e8818500ee34ec28694ad111e407420d85e106d248fa0b4c18500ee0bdc0c28077218e34ec0b4884f055616ec15080e1045e1ae43fe82ed198a074c0e681530b3e4d620b4c8b502d234ec0c280770d72431c3fe8499203a29a436c85230a1a50f4381942b03a601ac08c879125fe0aac32c80dd242529a683b938d279d22d60c282f900ed229620d8fd089330a1424c41858e0206147e846e794d20c9c54f4185830a4d3469d42c38ee617cc37341858e0201dc0c290b105d222d215dc0150312402a0c2c701054601dc92e82c306d20d6c1c9839114ea05a417e8e97060a0aec0c288a524de3f44183841b262a08dc14581ff228922969d082070096009c0378ea8830b01dc17e82bb057a0c1c103870105464bfca1592711726177464d8053219e) (ReplayFast.packedGroup 6 0xeec866801715b228442958e231fe213dca4e89a901e202046cf44f78822367c7f780f10ce2429a1c4d27115ae22e424689a9079607c425084a515aa2b7c3b583d702562b6c207841115b2218428c8ae30332215441f8151159e28440a7852509ee2b84364878f23024efc1c4412b803e26a42509271025628425a7cb4f10a104ae56a8ad7252a2b540958adb0a6a2b4a095cad515ae4ab432d848d0856124c0ee812b15a70cf4570412b803e0cdc569879309da2b7456a8ad7290e2b6453486410c8611ac20c928d1eda12ac8778e891f423c04095889ea55b196c47983d9067a0cdc5708ad30f2246041c285b90b5640aea2e902aa52b105c32d88f307b20cf45709181290e16e42a452838ace196c4799283251f10ac23d91a50ed60ee438c528395ba15a456c527189361274853cadf1e57007c4d44d8d803e363209ec111027a4cfa37fc6ff1e55417e9c3830f0d1e170a776d1c1214d2a9655282b49b874aa433092929b6b36d46e1826d1b653636598849f166d2d3e423877494df3bb447c4a5f94de297a3e3c1f3169d0dfe1bf80d90f8d2d8e0448056937b0a141ee905e80db140c036440396c612944de43e988060fa2090c1d502410fa61f48d8ca4db48fc56a525d8c96185c6615241893e2c5291fc49f15bd486e1dd8912a4274e9c01352118e8e1cf431e88ea80db01b40ae520b9fbe4c6a5e0cbc124c947d65c18c950c5e324a869c01f21a6007c9e351e991ba50ac73e44ff89fe2172831c36b05412dc68318b712559470e2ca8e790b3146fe78586711e1946ee3808aaf0d89418e83192ac969b17cc1f1444f969a113a8d5c24b049236127cacf9505f9427611e92549e53394c79984cf1e510e867b3824504960e827fdd2dd1dc93ec6a66905c9edb15ec2bc8ae28bb3176484e4f3b9dca0a82253c671094d369e2f0949a9aeb177c3254d599ab2369c1218f3a8a2b3bdc28a4d6d961e126c58443ff87fe35d41fe8d6c87ff102c1ff8f6c9c6323e44ef83e91961118e172921a88bf08f4794445d88be3814718845d1c55117e2318fb708be3fea231c46308c23ec289cc7670ebe44e28cfc6f3272117362e68f170b9e3c622e6c5cd0b92171c78d519d854649028c3c10101c20a827b3cf67230e4bf28c4c63324b1461e9aa8f66a2ff3c4411e8f3a960b4eac582412183b2048449a4df384da37ca6bece9f08c23702227cd871afa113c68a4927a19e249a0d6c0d1035a3b0a1d7c5cb075d37361eb897685930b246e64f97854649c274bc2a317263a5a09ec19f02793d6e15188ea96530a8c7a5883485871a44161490d8016005c727457fa37615fc64a472b881e123a260c4c11c7d09a63bb872a813f09a404f809d121915fe8dd857f1651372e2b589789a0f247468b4427884e341a22cc77f0ef22ca221ec459049610f47ad4d499b96369c1258d4897df0f648204bdf88324c540b5457d97de2f7a2b5c56b0afa32822dbc5b71f2d39ce28b8e729287145c4a150e9866643a288ec01f0c951876075918682f3030c0bc42938c3a0a4a279c20b09e543860fa917e8c43082431042958ec20a527a9c2071ea5329e2718ca69f2f1b6c8c44a2184163e5a406c4db1019280e26d8a0292bb16244ae484190822882868c667219b393c7f150bb90e208b2606cc0d0b56439a85acc5b22c23292727c3db200538766c882451c9d2c8e23d840f091926ce591857b0ad226ca6dfcdbf1c5e134470e50af849e3642853ca530ee5426e82e8538a0ef02bc4e0506389b24fba823d26d0a4513d627a849d0936270a4acc00d23950a4e1499374851f0a3c153453192b214c452e503d8b661b7c99e4ef78ec23bda811c417083e0194885500da6763c1c2628e488553410c154476b87b2198c246455d8b661dac2ae49d3870e274c5e94fafa0864c547d74fdb922a12424fed1e5037127d64fe89f499df3a447f984d11fb53036677817d18193cde0d4819f0155235e007933489fb3cdc46b8eeb0b923b9a0ffc4ff09fa07fa801c93509250e1e24f84a113b90b261c382c89b43248c6d04fe3804e24d490546938bee1a4a7d1cfa307fa0ffc6d74389871243048e184909f3b26ac2528aee963f2c7c2bd90ba8a6314c405449f59f3a126c4fa4a4d8a3e14c45264fb5a3be09a27d7c48f091a03ac9f14c0da1ce33bc2d98e7c880f101c6064fa39b12102c7dc4f9f890a106249ac0e712693e764fe900d18dd3e6e24980e729893e569dc883493a712944e94b719dfe133478744098a562dc2203c40907f6101c6c24f61a03a08dc8594f5b9f36110c7024f3791ae175c2e68fb89e133d6c8474ea98d22439a213d4351d510f361e684269d533e8c2648fb89a0f3ff47d884cd1fc52f96922843897bf2f942b68bde879b0f3468384df1d51341e1e690471f5d2fbe2b4857917dd31de2b68c76884f341c2138fb509823f9a2afc17d0abd047608e94069def1d9c3b6876f11d53b968eb901d0a453afe6e98ee308923bda754c4c91f3d3a5e2f985c28df721a437d4e5b894a1464295899e90d3126c4344d0d9a1a093c6eb4d0182b61b940ff8cda8c6b340431a4dffa15e361c2318d149b9709241278f109b4b0b941fc4d91a80a447474584cd1cf50fe66c893f71f2a0fe47dc4d59848a093c6ac4da3801e007481e821c9b431c642b24d83a1c237fc7044d818c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233c051825d111e1ff403f80ff01ee49ac03e8339066e0284512817703be233c00f8c6302f20b02050c33904ba0cdc03f807d01ee03fc935888f003e318c15a87fd01f612540bf9165101620040508027119e243c8d486e3158645cc3879043084222da050c01f04ba318c03f807d01ee03fc07d849502fe4594405880110060ce419b926b111e0ad43fe82ef157a0cfc0508ac3068e52540518f98868f007c6318e79058102863fb888f15e2094c0508c43084243fc54d40a1a4d6077c0508fae85df1b9482e815b121e0ab40ef911b02da05dc5618a250e1e45948e8834683cf0db415a4183a6d63ec20bfc7fd056a223c93586210572060c013811123de05fc71a4183856a223c15c801f18c6060c37085bb06c60294932842106c21994330833903ce2b2c5128ac30c5e0bba330ca93152a286c547877f0cc1199619b833d1ed6319c63087790cc318bc2ba91a08c43188419b833d18551886541833914f1125612e801f18c60b0412e82a100fe223c15a88d506ab1ff486842d1803e318c160c49b2835097e386877f241a21cc44986750dde1cb212ec0ff01ee01f400f87fd05460a8412e8789092a324412d802527ae1b546828a7f1d924ee41aa82d084bb1ff407b825d04be169c2d98bee84bb01fc03e80f701fe1ff416082a10cc20a2412e82a3197242c410e87010b5614d442e862115c60ba48cd4621804e42640888e1d1a31097e03f807d01ee03fc3fe82c105421984144825d04a60a8c3328027022247bc9dc82fd0d3a1aec8e0862104be36841ba81b311c6507c62783371051199615086610146410a12ec2a10ffa096c08d825d06e1198616087fd05420a8c07d80f7003e3b24330866526b64a7c4a98cbb07422cba160c2a1003e16ec77282a104620b046bc807f0ffa01f407f80f71996009c1b8834112a535e61508d410e010b0603f87fd00fa03fc07b8ccb004e0a8400f85bb01f61e840c19145014a0b048638d418826475a682c7fd0f12125488f8fd304b52ae61768d40892b1b6c8658aaf0d661adc209849494ff0a8c07f80f700fa01fc00f93d70d7224847648ae3004e044417e83631b4520a653f8519212e29f44148ab094ff2afc55c882914fd1e5e8e187970b3133ce3298d412679321e3a690ca857b0af481e48318ed220c48634baf8eda1d9c3b0800b001e0afa571c6dd273120a6386877b0ada20a45784ae18d064a223a4d0c71106447a1dec285077a0a84033806b07224182041c74901064a6c81a861324f21c462ed871103652b7e4f9849d18d11c4630a871095bb1604470425d803a003412e80e495b7416417290bb1029203616b8109101922160fc82a08b8b1774233864a889717745d743b79f160edc1258eda880b1b6c86543b79f16112c8278adb05ea3e2c56e8f8d0b8e010c2028df908b642c410e8f6f0b4e0edc40787d9048a3c8c8b989bd04f64b647a44405880a03ec56d444b849e35e2202c44b080a4f32225cf8b049e42f46bc440585a60bd4738844b1a6e314484390b10b4e17142d58f6f1f1642f46bc816b02c6101411c93eb20ba438c7bd444b889610ec02482f5260639c456e8f8d05a633cc0c581b703563e1c56f8f7708d23dbc01d84e1110a20643dc800302c646446bc4adf889610840db8add216211e2225c04915ba3e3467992f9019e03444b691071f0e026c04a922106ce3ddc22590870b4e0a8432e829704720c2c68b941a91db42c40b548cd919a11dc3a788ec95bb2c8456dcd79049e3e2a1dbce71076e0e5c26d8e6707d63e049258f7495b303dc68248eb91d62d3246dc03b006e371205bd337262a02da197c34915b20cbc46d4ad981520cec5e34ad7894227ea516c3c10786169c5164ad58a022dba569c5b10b5245f47574ad1a57248e40dc4acf92120a9a566c4ff03bd28468e082930ee526a63c782c6925741dc5b448f39d6245fa431c35b0311218637986f11e31212687183cc80a704ec02944c19092136c26048499dc2131471e483da0fa48248dc4753a9260f02364d01d208d16de0a787528a4b02b4a2244f782e2444a1c4d29f00ad0afea3292ba8383007c044412b82562b7c24d8ad7057e07044d442bf8256129456f41c187122b5427b82bf0382038c80d91f8871348fc095c01f057e23cc1c4927102562b5c1dd81c122f23f8c628928289ef13dc4d482bf24e2129456b886115bd13de1c48ad9057e49c456b81c101c615a480d8adc858f1bf433d86d50dae257a0e2c6cf0e1612ac8ff883d107e212443181c50d3d0afe5088ad315b214ac0f78763071249c456b865b15be12944d486630cbe038c16393d715c63db49a882bf10aa4eb48b4883f07962b6c0a885b7159d0b1e1988acc857f10ac56e8667040210bc2108a1103de038c32d8adf0f0623cc295859d10a2211c3ba8ad1057e01fc03e80ff24250afe2158add0cb62b7c3c186670cc6197c071842f1f3e08042108a1103de1da447983b907761194234846715b2170c295859d10a2211c3ba8ad1058e009c03e93bd0396040464390c503f20afc95b865687132b5493684a11e5507069388ad7071210ac56e84f702562b7c3c184a5135252741148a1107962b6c0f785210b3a07042558ad889ef49c456b842b15ba1194234846715b213dc207949d1352129456f948710c22b84571870b125513de479927115ae) (ReplayFast.packedGroup 6 0xe143c882d321fa413c0c187fd1922105437b80a5031e16cc2dc85ab20be027c1d09344814b0cc4169838506be0d74732805903be097c114811b014a0e843cb829d11e5097e9a286dd04ca0e820c7c2d31d76466c9a292f70741060e64887010dfa10548cb86d510ba393209ec05b01421e44648807f00fa03ec14c838501fe03dc0c181c3027a0d6c1b39383031e097c20a827d1972087411d8e1d0b56217213ec07d01fe03ec050829900b601fc3c88c91027a0d6c0c7825f082a104c07b838506ce4e0c3fe884b04fa1ad4820427d8f220e149ad8cd71f29097e3c883850e021d24427929f25ee097a0c7c07f01ee03fc050838500b604f41b3938306d2060c0e187fd0f22324403e8299003e2c84a158e9522e621740c68701196652346d088a10b2a23ca0c6c4151c3a1bdc93b413d8142060c0e187fd00b61e44648807f00fa03ec14c838501fe03dc00f904f14562984204818d046604f4a0f8413082a063c24d8a5b04fa159c2bd8939142909f6479825d88d64eb20c7c3a10402385c23e8a5a831b060c07d80a11456413c02d879100fa0a641c280f7003e335c42786db0452104c93b818e83070c943fe805b01421e446488299070a03fc07b807d00fe007c0c1836906b60d9c9c1818d046609745908e950b4a0bf493b86f7283e14ac2908c1884bb02841c2829900b61e4464880fb01fe4bdc03e823304ba1054858825fa83e0e844a0425d803e0c9411990d70c9a25142cc88f32162380c6098b41171e305c5fb81778f0605da0c6ccd7109e0af435d84132081060e19287fd0142016c3c8807f00fa03ec14c838501fe03dc00f904f0306104c20a9197031a335c36d9277014a08a40c78b3304a34c7412586cc84531b6ca688353069623ba0c7c3a10f42124a052cccb004e335c23e848304021d348e1835d0149063600f823317762edc596849b176a4eb410083a108d623cc49c857b15d5060e1928791070a1d24a0f884f14cd029666b86db199633ca02dc0fb014201c4052818306d2413c9b9835f05320e1400f818d0666290c5308a550caa1dfc301825500b6386c3f587e70fae21cc128867504e237c41488de280b708f402d418d803e2b1c52880a91506083c12a818d048a016e02d8ec4831b09541078e1b0fd61fa43eb87df04a219c413a4183814a028414c807d00fe007c0c18ac714a228fc56580a31506347407f80f7070a1ff400f8ac70532294407d8a3f1596028c5418e6503be052432a83830ef218bc1ad904f0152233c107835d144a4124114825d048a19d43f28dd71c8a21ec13e818f031a072212ed15b04a609d43f68280845328fc565801f158e18bc555864d2625028e3bc80a283071ff405280fb01420a641c280ff01ee01f403f801f06660c9c12f8ac914ee29941ad825d004e060c55f8367144e2a143bf8a410ffa147c5d282291559097e3bb8333014a028414c801f04be0d6c1ae9373148629842da8a150caa180c33a887511021ccc1a4425f8eee1ff405280a105320e1407f80f700fa01fc00f82c106ce097c0b4812b145e28a451e825d0e1a1954013818314721b3c906889318ca070a0c1c0a105320e1407f8cf50826060a12fc3270ffa03ec0508299070a03fc07b807d00fe007c12f8a4f14462a045398255240609743fd87e104524624554425f8eee0c9c05082990c5e180c12f8a471432195433a887511021ccc53e425f8c5e028414c825f148a284c463851719ea2932160c333003e4dcc5218a6114aa097e317877f0caa1c3412f86eb0f5d029619e80a482ff1ffc5ea40a5a99e02841b480a502fe0cfc07d8299070a03fc07b807d00fe007c3fe832505820bbc612825d093608a464a42ef803e01fc03e80f701fe03ec0508385053202940bf83690ffa0c94160833f0ef20bbc0b4825d068e0e745c1858716ed0d1e050829901f605a40bf833f00fa01fc11442ef8ef21ff40f1862f0b0e12641a3833f070a097417743478c5e1de40c5857f02ee17fc05a8ba085df0cfc11442c1867e2dfc5d68cad1846480c12a825d0ff61f848c48229192505fe050801f058205fca6742c1a99e0c9405082c106b62fea160c0a100fa01fc1ad82c1093630ca160c0f701fe0e1414c836906b6097407d89550453016c114425d803a23540a991a9121e1d847844229804e3f8c2178c43298d05fe1ad8c3a814b028405294cf06b60d9c57e40a58142533c052817986ce04aa052d4cf06d20a641b380a482ef195431791ae814b007c5938ae919a61164051c2550e1a18bc3d7824b048a09d43f68e1a8143028c19e80a100fe01f407b80ff01f6097424a817f0f421ff400f8c6324d6124c1148faf292a17ec62e80a502ee3d4c8ad82c0814b1b84210833d003e318c7b581e30f0614845d2941b20362c146308b4f0b39028e050807f00fa03dc07f80fb04ba12540bf833f0f421ff415a801f18c6223c9358a930efe180c0518a1b05421b842dd92a109262a34209851f174a3d74712941b06ea3d1c1378ff4814703fc07d825d056a12543fe807d00fe05dc44780f724d6077c1ee830b119e007c63180a11526180c3d0849302f20d44a0d86cd1e7a1932050c07f00fa03dc07f80fb04ba12543fe82b5111e49ac19c8337014228940bb81df119e0f74052825d111e1ff403f80ff01ee49ac03e8339066e0284512817703be)) (q (ReplayFast.packedGroup 6 0x16c9de4797919610ac3ed476f914a24ac095474590c2217a3a0d137083119ee377838488cb50e433d439b8736023c3ce402f88ca00ba25ec5cb09790426084812e8e771cdc3a082228e67176c2a4890103651cb627d928a82734c5489540238046005c09c89388dd7018c8b8805b2215066e3c7819a8dbb24d424746afa84a22e228fc51f2839180602486aa8bdf13ec84382a30b5612d4871858b0aa204642788c50892b125445d84e309963f822e7c7cb1d0639cc2708ff28b4b15cc85884168ae7010c03292530ad7016c04041ad834613c40d644c3a7aa102c2d244ad81563d7a22bc56b12f10bfe9a28d8c83fb440c95a41d188e64be2015c45b087600ac87c8dd68057077421d84571c5600ac70f802f9e6a206c006800f03a100ae21d802b1c6640c402282dc805700bc6e0803908ae38ac2e9820d03ba189421d82e70b9e13442a0802b1ece07f43e987d10f6e21c4828860127bd00be21d9427005e389420a82dd84923482017c02f1c1a013c21d914908ae38aca13913503ba3cd49a38df71c3e169c1f28e3305ba145c26185ef103a10742568de305fe43aa017c4571c5610ec0ee9427229238cc02782dd226a3cd470f9347036a37dc08686830b5210442078d211c4a00bc2618573095e15045f245738ba620cc41587d510fe15cc10a45ef89da13bc70f90e70b5644d216ec2d305ba1e9c6fb45738c664f7a0eec57303b9173e17385cf0d061344a5f883310561f5443f86af03f915de21d90d3003e47aa2b9c4410bde15cc21d80fb1b26092487c8ef88ae7110422b8fcf08764be20eec45b26ed060e0ee8182814b075405244f78ae613da295c0190a5515ae2bb856a8da3016c20f46bb80b6449a15fc579057d1ad603387f88407016c10140c180b6030203ec01f00f9199610390e08c4324545ac42958ede0a5230cc2071ec116ee62492168a8b1784879452b8016393a24cc499131112c6385856d0a890e2e32d878f20550afe0f7852b0331095e08e8480841336fc104838509963882104c4c909c636ea06fd3f101be39242658f0681bf13242718e3e80fb01f412b80df21161d1c39e86192472016c98b922904124c1480980ff14a64844859881281bf186403e86450bbe095c02d92292552037c98290130b7603fc8c9866506960d8455240df8c32016c14c930680fb193430c80df06be01f206fc2570c320afc91c80de857f016c982919281bf037c95482570e0212c42ef922900b6082407f93052026241c99682b484af015c06fc62101be464c00690df057e095a06fc62101be0afc1428d3b06c645d215fc0df0c420a241c5861900b64c1407f901323261c5c3a392391f262b6405582bf20f519961049239120e3a3a12bc2851a75037e7e48621050a0a6406f92a91a76016c12b8e8e8cc35154a0646218cc2193410091cf2116177423d86610c9a199444286208ccb186402d93068cc32fb431ac35f0541141677b891d0a79037e06f850506ca2fb2282c0df2452141431a873b05121d148b393188c6b037c0fa861906da0d948c9898515a1141606f80e1245207d430c923906ca077c8c98ae30a0a0a247c940df8c32037c32692390c6a11ac821463583ea03840648101071603248de81f500b602ac86e46218c3244a49e440df81be473c0fa8619041219348e5922917da4dd4006801506c24f248cb893881bf016c4ac86190a6e09fc0fa801501be05647da427f80b6021a113c8f70a7507962ad941b22ee3652079c0f3003e1882079c0f3185a18d43268c7316b627c4312829b17362fb406c825503ca0d9c58482270da2480a0f2cb5b0c4a2f3c8ba820f1d8a09d43ee82450fce09fa079c6350c9a2d6c4f8862506b60d745e7917516120344113820f03ca14943f1829b0f62375c5cd824f01e518d64f8874b06d60d7c1b48b0901a2089c616816f03ca2f3c5ad862522ea149410787e31bb61f0c17281928c4319341b48bcf06622a5a306c5dd00fe330a301c49f0a9517fe00f879124ee1bf22fec36710c5171e0958f6d0b022de22e2c5dd13c9169669a83fd1a59161e4cc84a51539117e22f8ee68aff05f421584791cfa11fca5a881e8983176c3244495917633ba22cd0b105f9102601f80fb28ed0e161c28d39049e3a821c2c3851c92092c75043859d42010c86f8ea30ce2010c75090b11cfe0e141f283eb010e01947424385a16239fc750804321be3a8c2e3845308b20e1473189bd0811116675091f10813091472b43858c1a371446d826f0c690d4e01f947486930b541db43478e1615b447042ef83aa073c0dc42378bb601bc2fd83e30a02498410386f91726170c345823721850b0634684fe857b2584291429d8ca21452149c6410bfa257a148c79305363c2213ed0bd00ad055e0ab830c84cb169c8474263983e0c8462d4031904200c212fc25f19f62b2a12fc33d064e29da11dc115201108a615582a10cba0a5a0ebc2a3120d063e2608a1e831b08f41258f2883070274508413d891a0a4c247411b848a092c75540a583a6075c83040a18bba107a04fc01f24b901fe30b85c480fb0a64131405b80fa02841c2829900b61e4409e82d300fe1e848b9823b0e92302c329407f81f6028409e82d3209e43f418c833100b61e44648807f00fa0a641c280ff01ee007c0c180a5232e22f40c6809e814b213c82d941e813f) (ReplayFast.packedGroup 6 0x1e2418d87bb0dfe1d941c6849b0622242c48691d72086199c1ec842d002625ac32283b9092a1b442b38517211124361c691771a31242e24d8b1312f62a8c642916523ae0cb440383cb17ae20fc0a8917718210c461888b9e8e5f23ec37f805b0e5d19960fa805b0192461a2c6c1f511f61e243dd831b0dfe1d9402d838d230e032405f849b173e242c070866723ae24341ec88630cca1634823490ba5422e7a47dd3fb06351d9600f871706351cbe29a80568dff007c18d86ff0e2f0cdc55946ff86360cdc24f8a98868f0c6c19b8a36862f0d1c536831714b9182687b896a868f0cb41908bb686230d1c1888b9c868f007c24f8ba68623292c18d87bb00b60cb41908b8717221b6c8bb8d6306222eac67f82ad172a1cbc9598ae686370d1c18d90ed170d0c6e14c831a865f25744cc431b868e2e5c1978bc706e618241bc836f0e2e199c8b3831b18011826070860904062b52304c01f15c6315a1a3c7bb0dfe18241b98765172e242c47d801f18ae0d1c51c801f18ae2b8c333949d0796255462a801f18ae1e0c47d80e12542080c6298b0111d221548bb883f02a230021a3c667068d2b8e24f8c4095ab007c62b8a398936312a1a3c01f18ae316c317837303de126c1a38c4b11963152485c3730eca2d4247dc373189e14bc9508c408ecb007c14c836906ce2e9c5d58ae706b62cac5ca862f0eca2e74297870d003e2e9c31781e315b91d9602d8f8f00ad1bfe19e83728c13316414c8ba889fb0a34153449597c61d4212ec25d092a4fcc1c243019b7a38947148de1060237d21e9cdb504de09c471c425d892a33bc1c284c91d0d055e59083a700b601f4809815707fa0f9c3d991b50a460a8412e83d30726007c29d8a39266e2d1c9ab83691d290f4e280853a84bb016c5cc85fe82af016c0ab8e07176613f4505415780fa03dc07f83a700b6007c07987fd02ae09740ef83d305423b240148dc326b50f4e02d80f7003e2c841b4836728564c341e944fd8db617fa1e9d3c5091e11ac58688f284bb016c982901300fa007c59087fd03a609742918bcd05420da42fe8e951d82176c48a88ca84bb097402d9305202601f407b80fb003e11ec30b929302363b249ad802882af016c9829013236a43740eb82eb02ae2ff408dd3c50bf903ce1d38b210dfe046c02d807d01e60ff41f387b30a46016c00f8ad524fe0a845b992490db217fa08dc11b101e1e641e9411b9642046c04483e5177a2b0c1d386ff0ffa242c3b292e309fa020c47984e11c8a181e02090ef157a02021e9c0890826475c590811b0112104c1f28bbd0dfe51e48e583d311f6441430343d39d660f4c778460791f6227a1cec74b0c0d046e0448ae3054a19a415086ff07ca2c845de8ac3006e172c1d988110f36104ca3c91cb0236092c12285eb1d4a1824374833d073a2dcc524825506b629ea571cd4101111ece84e8f2e81e703cc61f46ff88761bfc5908ad908be2ef43d94ad9882a33a23d9c45515851bfe21d85970f662ef437f86cd048a11542298de48dff10ec2cb87b3177a1bfa3d9c043082a1eca37fc6ff048a1b322cbc43b15b2532c22fc59708bd2b662298acd959a08f41258f3e95872b0c11e824b1bc52b5600f82a106d21932566d3651e2d2b0e6eb82451b8d0e2e722803b1dcd0a8e151838a895b0a8c25641ad854606b2399c2a30e650b0615182c0957f0a8c57145ff854617fa55ec2a31e6d23ae15188ea954b0a8c56a4a9b85462b62041c2a301051c4615187108e930a8c3a443bd85460ef2549c2a31dd92a361518b4c89ff0a8c27f471f85461c7a161c2a305852a1615191a283ff0a8c0ff4a8385463aa253fc2a31a01278e15189e28b770a8c2dd4a7d8546302a534c2a314d1299e1518ec294cb0a8c803454585461512307c2a30c1d2956151921694a30a8c75d42bb85460aea527c2a327712936151922c92430a8c4904a47854644e242ec2a310b929161519220807b0a8c01e4a438546447a51cc2a324ed28a61518e00943f0a8c7c94a1985463cf2409c2a31025284e1518b6e94230a8c6fe49e58546491a4e1c2a320d91996151866493330a8c8a749798546478a4b5c2a31de52576151900a92b30a8c7a944f1854613c24abc2a3197502f615180bc92ab0a8c4ae493d854624f24a7c2a3232124ee15189568be70a8c2f94939854624ea495c2a312d506ce15181b2920f0a8c5c948f785463322471c2a3267d23561519196917b0a8ca6a4835854620d245dc2a325851a461518690916f0a8ca2e48a585464b02449c2a32351221615190c090ff0a8c81f487b8546475243ac2a323dd02ae15180aa82230a8c088477385461dca0efc2a303bd21ce146940a90c70a8c86c425982e20962430c2a32275217e95f861890830a8c5664833993e329462b81c7163920ae420856f0af61604650482985ae0eda3d7c4e10f5d20861f588f8903b0b541708e6c90070b8c1c247ff96ba2d7c95e8b608ff7010481647f9851a0a823f6d31527c652723f5c76721051fa6151888b0e22345a093c18b024e2a8c96a8a5a824f049c0948bd68fcb0a8c27d88bc8fb7281c2528ca28faf136426d83848f6f0f944a74201a3ae0a8209ed1d7040204f23d8c46928e91ebe26f83848c3f179494642858806127c4e140a585460a1430f82a107220e4c052860e8f4f013c02384828f3b))) (q (q (ReplayFast.packedGroup 6 0x42c114929d148a11a41478591060e513c382816a84530dac1b282f30d1e0db43a689fd039e33f4167801d021613f486a82cb0b220c1c11444fd8d1e082c30d85e112290a3e32d828e82171a3c1b6836505960b3c0a9836b021616443fc831282170d94347836d059e007416581530216291418b929d0e9a082c88c85e108f10c5e143826082171a3c1b6874d002245041b2836d0e9a0dac008810a85b71a3c10585910626240427e410b8d1e0b3c0079031112a25f2008c74b0d661adc31086b90e72042c0d4819f24ea1e242c8946506ca1adc16d86d90022238c48e81d90c460a1c45e42db86d61ce42c8810b0f121bb4a32819f03521b640b98487127a270a0b9d49d12dd042e16d86b90b221bb40b986590e9a0dac085805700b60aaa085c9d30216038c91742db82e6196439c87890d72164437694650db20dac16d8c4f065a0c5c28c8a5e85b71d341b2923306d60b6c95192150906107c08589f485b74ccc16d8671105d05ce32c836b02e60aac07d80568cb31ce435986b703661886831827b0f762422144c289271d183e4848901054d16463a187390ee5153678984e11c8d13ce0229030880713cc7094285850a1284201449781d2183a1e2c95d04710d4e73987cb0b9e1ebc748430195be0b1e24b8ad6835f185c00f82c7253617141e28353035e0c04380841707ae3d2c4248c9b171a322c19e8aa286030f1420986170c9e177c81a91790a9906be2cc83c50602104c0d786170aaa193c2ef9035015615368eb908f01e50c066e786170aaa007c1e283530b8a193c2ef82c70e02105c2cc81b5035e16442a6844d1e9624ac24383d7149a204c64d830906162e2c18082fd17ae275c0588b34878b171430b82c70cee10640b5806f0cf20f1421ccf5114850f162e28c468587171420c841f010a4eca040c6770e7a18fc30b801f0ffa287c7ad891d058618fc3fe8617143e247439e8f5b0a720202079cad901e50b0e29e8b628103020431f9492810318fc00f87fd0c2e1cf4542901d058610e4006801501020f12161c74f0e7a18fc00f87fd0c2e287c48e8f5b150a0b0c2b0901f01a21a4c2f9901d0e960f14032947b2492248c2098041079a326c3b78300878b1ff402b816b081e0f1400588ea858f176ca5c40919622024463e4173932602163fe82c7010a1acc31c87350e65021616385db0ffa0214445854911061b5436b86d90c2e18ec825946d0c42419c20f40858ffa1e3c16386f7120e196439985db0c9e05cc01f91f112be007c3fe8293106202120b9c01f0cb21bfc14d82c70bb6412c0b58bdf02e608cc033806b148a34da0b9c1730d891bfe00f87fd0f1e0b1c37b89070cb21ccc2ed864f12be412c73b872f02d608c437f472f811247c441846ff858e1e3c37b89072096176c327865912be05ac2fd83f308322ff232cc2c70dee1636345892a8a3b26640b542c7a0961e3c33b82c7003e25b433b878f1ea2290c5de816a892b103c5f444358c2e51dc237911c8837176c39f863d0be6170a206c46b0c2e4b5c00e81da87ef291c1a3d389036632ba18fc74b22c50c56185816a85ff25ec48183be8037506c00d8d9483af075c19e87f083af106c555415182a20a6418f8139063e054417f829900b64c1407b918b03ad0bfe1b3904e83af075c18f815100b603ec1d08315283e14dc1b3933705fd075e18f815106d60a6402d87fd003e2c8474a942b0c9a45cc306845f02ae507c2cd88f311e2220c7e84151863e016c982901301f61ff40fa801f02a20d1c5908ce907ee10f430b900f03ae512c32643f7803e0794326434782a20d1c18f805b01f6007c1fb86db1152010c0228251187e313424f833715510fde631849f0051054618f805b02a20f6e014801f077b127c631415182a20c7c02d83470db622a40208045001603ec00f83bd0f420f6c23d86170fda5274949827b12c21c0427d83e99632004a1edc05b0db622a400587a111e10ef602d86db1152010407d81bd25a211ac3574151863e016c1a386db1152011402180fb09060ef41ed93370a6e0544a0f43db80b6282c36d88a9008a03dc526815b12c214dc18e43bd80b603dc1de80a5149a0a840ad82bd23ad0ef699b919b0a6e2c6a1a3c31f00b60c6c24f8bfc863f07d418f909e82a3282c29381510a390c7e18f80bf018a03d43fe81f5003e2914467834706550df659d8b3717b218cc5f94347930e06dc0d88d3b26b6086410e836706c216a45688ec88657223c1b38b46863f02fc06280c901ea1ff40fa9301148a0ef44678ee512f10c6e00f9401003e0cdc18f8a72862304c483940f381e6117a151cd8b054610041f442a385460fdc1fa8d84854710347c8420384f6004a0f9c0131396292c0f581f30f76080c5cb87910942129424e8b9d174e2e7c188831b0cb6189431d86410c862e8c48e82a3175614843b99181058e1c1c3298add06ce2b9a18dc1f30026272c2528903174d0c460f9801313961294a448ba684070cdc52541f394960cf45d4415186564542009c01306361eec1a386ff0eca07cc3c2838d0406126c150880511024a848eb83db02a232744bd91d922de325c5584203866e0df455b4151a3ae0f2c82192a101c2016c403880b107e21642ce8203128a372c64281f52946196421a8151018a224c4678c1084070384101916f1055004e397858d11f6) (ReplayFast.packedGroup 6 0x15aa34ac2ed0d1e042c362456b8ad6021a13fc04321f6018c13f45bd85d2357a2d7c5bd0b5e192a00cc00b0032005c9c989128ceb1cd439f4593935627844e7936f197902be05780b1025510d62528c8087a71e0c2ce87090ce9027e02d809f07ae4ed21e1c07f08310f0632686db145210121cfc6c126de0e12147c3491bbd06a60248434833f067c0d481de847f0f4c6da8e4704d639820d1c0fb127505f612381b881e301fc9c2848c811b02fc4678a44805b532c016404b8ee60d3c45d402d81e2023467185a9210a2ce4025802d03b21caa098c28f1fda138c74640f1811a002446180d0812b164c046c08d036e0344025808d03460234025905519a203f407a85af204221043b8895d004e026c1cf408d811a05f4025800919c6412c2d585af01e21e7c067896d19d62fc404a813127462102078c17d01ea03f44208fbf203d0236025894701a2034c9c9914701ea03f404b90a319d61a5442040519e0e09b47ac402d942206ac5334009881e298c207808d005a00247f48051231a366a028c051049a3c12004c40f0011023620784fb145900b62078051296e2ce41e083c30012509ca65802d0b4e002c1f184fb047e02346e88d451e06116c078867118de007c4f8423f881e0f0c00583c10b4e0f8c27d8051284e532c59c802d001252dc3d8808d811a093433882411a3634c41708d5504e2116ca4a8a9f1ac902360158e1f1d1636647f580f105ce08fc3d48f33011a52547ab47b19a8a102c781434985c60d223d7c98113051e7e02587b08ee343e469d4765a0ca22cc96c4659882219623aac7470e7a26641148307051a287a39fc73f0ee51d0e32189568e8319dc33c839c8e7719e4040432f8ee24e7419742df8d0a0b7c83c4733a6b226f4747472f8bf601bc4ac470592be2e140d745538ee6154c85546ff829e4d3a0f3c1e70da30044202836b06da096a0f3c36b03cd1b260058015053e21da361c3d701da199c53f46938af22a8a141c16f04aa0a0a32cc40f00ad18d631a8a1d0cb21b0c58b87910db61a4c58a84a5248235b44d780e300b607e414c810127261fb44c386fc8d872bfc19b8a1c8d27287458b865b11fa52245b290350fd21b6c32cc32515e9147659080f287b3196c3c7948922f20a84672904307b2185c3f48d8f0a921d9c36d85c50826147231ac33d1439188e7a580890a6a4a2a30dc2451d6d183e322863d0c11178692a845f04960f9c3d944c98992490a2d1d2a10549167e39d86528b23007c57b8a2306422c0a27ec2891c860b9478a44cb90563522240c6fd1ea21b6c70a43a5970a1d42184ce4109ca3c3a165c7d10b461e7a151c7fd06e21fac96f428f8992132c1c2428985c2200a0c8c2891176007418b8a4e82a71adc359890922cd045e2cf82a48217042c0a9868f05da479408b86d103220a3c9a98391001e253a147c2ed02ca0ad20c8c1530216045c20f416585da1d0c0a9810b022e1b440b2874b24660d7c3a6883d051e105c83784830d920a9a0b2c6b702a61d0c39c868f041651944649194822f042c0a9874b0596016c02b410b8e72042c08b874328ca054c34786b70416242442782a0822f042c35b80110e9a1ce43a581530d1e0bb48f2874320224bb491982cd20fa20f42f6834b001e005c5468cb92066045c0b2828f11ae277c09580b91d021ffa0b2c165025602e49a487fe82cb13c44ef411782161adc3a687390e961a3c17682cd001e40cc9198cb90e86005c0a9907d25da17b4546834b202247944a193ff022e26fc2788e30822f1d3439c874b0216054c176907d0d1e4bb42f692330d6e0b3400790332022250c9ff8cb90e86005c546834b00220a3c46b8e31074a27cc5858a99015a05946da410b85da042c919835f2029042e0a9868f05da47943a6874b0c1e045c2c88309060e0b6c2f085e31e4a051c151805702160a3c5e687fb18fe3c942d48191090204ac5ae8b31025a1ffa240c9df069634ac894839114a1064676e8e0b1f524d24170819115da379c09542a39536015a08bc60f022e1d2c165828f0216054c34782ed23ca1d343a187391e4a051c151835f0cb60aaa151c68f059e007400b88d709fa2a341518481112a30b44f88c6b16122f3c636875518d1045e3a1868f05da1ce430d86350eda0b3c00b811704520c4a30dc2ed0d1e038415a81f906be2942307c15305da1d3434786e5209a433c2c8811f207212ec242916a82a71a3c0a986230416186c29b86e5122a16420a9c60f00b6186c34782ed0416054c9d9874086df0a641b746238d6e14fa074c30701d11886176917a8c1f186c307874d05da1d2c085836f0d1e0b3c08b82cb051e380c24191e50e861ce45b986db037a0e4424b460f86be1d2c165874d051e380c241861b05da1d0c39c868f041625f435b860f28c9186e176923306be096a16dc68f05da1b0a165c2ed0d1e082c2f082db0596054c36142db8bc21a3c176820b05b624042f094870d850b6e17682db001e0d2c2f087390416186c2c8903111a610b4311461b8d1e0d7c2f0820b159d0b6e34782ed059a0d7c1a585e105b6186c29182a68c371784176874d0e861ce4347820b1202519456990b285b70d7c183830505b50a3e147835f0e864b2a147c68f05da042c62882ce8453088c84741538e861ce448c946482171a3c1b5836d06ca0b3c165801702a6)) (q (ReplayFast.packedGroup 6 0x12a079c413030a03cc02d811681e703cc0c2805b1e960e4c0418677106a335c99b8538830b03cc02d839304523d2c2098b2106b6061433b8291091906161ad818507823af42528fc2830b0e4c1b5836706ba22ec16786770b564e22079c05b07260a5c114808316420bf41c881851e96105416681c301e60d241b7c2d905ca38ea079c05b1642020c07994cf0b060cae9ad89a8859b0b34648935b14aa3932166c32b061a0c3c36f81d909fe387214bc2290726104c09e808316420bf402d8297168e1bf49ad8f5101e61ff44d4895b054a0dbc1bb42978ffa0c3418781d303b21d9c3b68359052e0ddc54282a4830b0614114c05b0c0d061602d841327a22c8404180b500c6016c4398f4b0ffa104c3c9829b046645cc11485a70b621e4c681849303b2463c48f818511750a4644282cd00961b8c38241858c2e45e433b879305fa0da41ad81af106a19042158291030902d605a824b0c350f061e0824b048a38da1e0ce45047a394a1dfc29b0726018c114823322e64ca430a918f0b4e40d48568fad0a290dbe9cb8358852720a41c240838bb6020c3a583f682af055c22f40838526020c28e4293803e1ff404185db0c8618ec04486790cee104c45b829312be24749a042ad8d121632041c74b010647c41038ce7055a0d0e74a864d28564112156c08300c647c443982070bb6007c33c8089116e104c1568617035e21843a1928f06850db61b68e991cf6131c745436da85e138469443438e46475c1ad8e76855b020c67391f110e611ec1564083840e020c2358fae855b1ff42ed90350c9e1c44663427789221da45f842618a12445ca1f41e5916e52320dfc34906de376a05ad3af1e3102be05789c5016a26da0d4d1f516d9049e6c484491b2d03160f28aa9024e06fc54480c523ce12944cd9089093e145c54b805b083a0f5c4bd40c5818a094c0df8a89024e2ab40f28aa923921294402899b0fbe07d407181a9014e28d43178276818b09840fa80c501c606a2055c0ab0ad506a60f28aa9093e040402d8a96818b07945548127155a06a405381bf0f8e2a240938aad03ca2aa446f82ad149212944cd81f5018a02fc0718a3522c212e453d880523be220446791d9154e49941b081b710790ab607686670a4609840fa80c5017e1cbca4e426183ca27520dfc1e5155206fc252899a837f06fc0a88634837f07e40938aad03ca2aa451a862f0c9a1de40c58581093e0a6454b80e31492016c0808655235e006453d87ed06b6086404941a98c5e28d2093c127152e079424f8aa8824f06a455581e51552049c54481bf0c6a45944058859120a2a8a093c369024d06a60d481bf86da049a0d4c635024e2a8c46f836912422a244bd9124824f156c52d8a3503ca2aa41af836b072229ec31a8127014e02b44cd8299149209540d48261037e2dcc18c83c114d5098613088bd001a00542b593bc837f083c76386711ecd06a68278cc1164a337a093c36b0c6a0d7c3c68a5b146a079455481a90532034409392ab209e489c817850d001e0a347e088bb080a466497d41278c6a296c1078127028236ca0d4ca7b02de296c51a820f1492095413987e30fba1f0c3fb81a9068606fc16b819283cb007c4cd81e50c1a296c156835f06d629ec31a8a35015a0a6c52480d904aa083c0d487dd04e50abe00f8b62855b0ab43068a5b03ca1e4c46f865b116e52c435f85bf258a519418c8a6a855b0ab4691897b077e33c454b42ad955a0794292835d146a29ec349870d003e266c0f8860d14b607943c991b10d3a1a8c555864b055a0abc535829b19f1192e00f899b03e21dec2ce88510fee07949b6825526f114965568635146a3d1442987df003e266c3068a5b0a4a1894a448b728c1b079400f899b0c960da41b3835b146a2ab431a901914f507963068a8915460bfc0f2913d1559192e1df897b1206183600f8a970942266a244c48900ad182e1258fe88bf30024a3d805688b342c430587fd08b217742fc948f00ad17e656c8d3a88b31774962860d014a1774962892b0bf219e433b8fd51036002c847899914860a6c183839d08b24b7a306c6790cee177431c926710c1182e3fe89750c1a140603f914c89130d44a49409981324e7a243c2e505c6391a242c04300ad09ae716826b1ec5102691a919a86df0b646e4430186d20502161c5a70b661b5c8dd4283882249220d4c7e70fee0a0a0b9c05b213d051e20488cd08de30dc3058713028e007c33c8081058605cc1a9830082e711bc0a38679010210241618085810a14fa0a3c713081205cc20c840908de185c3258173014225d432687130352182c61b925b090e12141eb8a1f028e4a740688365148a0dac5ee944e828f1cf43a388cd00fa03f429c8edf10c6459c0a3901f1d820dbc21f417388de1c4c3058c37119a1024280817306a6502463c417388de193439e897524fe496c466872b02e6122439d81d3039a21042b0473b8912496c2378a4501a203f453294990a6d05ce0b9949d06d60342395c46f090e4c342428a45143e4e4c3e4450188de1cac2d383e5080e0fcc243930d090a29140689393003e1edc3268501143d1cae30b864f0e76192a0d4c5df03511c2637b86f91f2d080e10182a08dbb340c4fa40f9802a002c07c80fb260602aa34dc29b06ba02da2fad3150bea124a089c48d0dba044c34d46c580c6) (ReplayFast.packedGroup 6 0xc418b844d0456285c7e6854100ae2c843d58db9088e10a481d880f25d100c63dc8003099e139409188ab00620e9c8578d9c806322ac01d87b9025e040c0028007000616143d687a50d323c9407984fb0062452c50b869909ca0e9c058807b1b62093c800407b89ca0e9c1fc807a8163048c6d5824f1f4d01ee0618049035a4b3c2c4812b08324e92018c4e5006234941278e3280633c9427d8a170a8213b4272803b006201ec23080b1084208ac1f6826f0b7a3d92058c3a70b7a50cc1fc83b3101e1e6481d80b11b623f1c9119000816309bc2148f5480f70e9c1d480b100f636ac115812680633c9427d84e5006237b422483ed08c30ba48ba43ed89ca0e9c7ec822b270100c650b8541074e118469283ed1c5e08ac70c9109006210a21d6cf2509da17447088e2f1c660fac2f583d504561e6488483ac88c311846f6458589c2000a178c5e305e2342228dc1d5039e253a265c46909191206008895687e71a9c8d943c38b5216e430b8976863b0f9418e808907e50c761f9949d10e617841f9935d07ca14fc18e436f8942127c4d14335a1de015a0c7d28b27b106360c6818e85bb01042b58abd200909f64a482711be5021e3c8946280bf0664043805f00b60f94827861f0e02010c13f85730ad6015416e8ff71e823ee47e285f119363f147fb84ed07aa1e641b3880f04fa337471940e584ce039216ec701048a3ce479686f3059a059c26d8ab4810f017c030c05b08264f4202fc1990086021c02f806100ca005c00a904f0c3e02241b48a9b2592046c5b34199a002066478d827f048a3d0a0ccc24b2001051e2e993e880fb016c0a385dd0832015c03e93b2828f007c0a3809fa712192430b88b880fb051c02d801f00ae01f42ed870880fb016c00f8147211a50ac04f807d08e211d40cc90b105ba199426542dd83960cd469d407da6b6016c04f841900fa11dc292836e80fb016c03e81f905321e4484f8481182901f602d809f08324d6c0a3807d003e19941bc837507861e7467f82dc8787051c04f866500b6015c29a807d06ea3b7c415914b1a910dbe04f807d003e11ac4948ec8828f0dbc3fe81470f12027c31e8645003e256c8648609148e52ec15041478bfe1db436d814686df016c02b805b003e14e407183d7078645a204fc09f003e25c219dc5350e010cd60fc82990e3d027e02d8057003e19342d7809f080a4d6c0a3c05b00fa22e40a3909f03f23cea04fc01f12ea027c29c42dda03a3b220ccc01f0bba412c03f8471039647a20bccd0d04960b720b7ca3d0b9e05bc5b5817916ea16143038a3d02520dbc5bd851b03c60da41ad8b8116960664848912082f31854095416f947a0dbc5bd852102de18345c08b7506761a8419a8b55166e0d6c5a58cbd02f118360b78a3d06760cd430d8b5482df05bc5c090930c1a186e1b48b3682df1854095909306de2dec51e852103de10ec3bd8f450b02214442987f70f7e220430d816f1d6a1c349028cbd118e44fc5fa88bf180e1a1435687f520c9186e5a5860d06b62cda30ad09306ce2cdc306c3311479181e5aa836f16f6244451e45578b1645b21b7ca3d0aae0dbc0a8828516ea32443c487911702476c5aa436f8c0e2d541b7832116890dbe1b7860706ea4d8c1bc460796ea04ac1b78b810b02078c15f812910a61efc8908b4b06b6173e1988b3686df04ac1988b3706de2cdc5ba912306422d2c9b18b4486df0da45aa42e38b9e105a112c43b01a20892149c293058b0b8c1b740f18ffa177403f9043091e1234078897701ce1db43b193890776187416286fd054e0da499384a52649173e04184188b832b1c9e18a3e8b63482c2d845bf8b7e1bbc6d681631d3d16fe1c281631b6106a65c181a88b632dd49058b790c5a2da22c6c9a3134e26344ca8177131d15fe7a59479008a018c013455da2b24cbc499452b8856535a292c1f9213d147627b875907ed14366ff850c8a2b00b420c450d9a3e34cc6d44509981a157a16fc349037e252416c894a84d739a4135826d04e237ba065cd151a4a344c68586ef05bd030e00f80490186033c04d821901960d9c27fd043054106ae364890e8187086406581ab0092007c98180c306ce421c15085a709fe08a447644ff851625744ac40cb803e34dc065829b210e42c4132829102d5032e024801f0196022c27f92970ebe452c96544ff803e03443c58d80898f0f34952825c812b11cc04a43f78a361bfa1dfc75f0fd5008e0078022862f048c2e742978ece0a5a148c0fb217909862e0829082330464130409d813a0c5a079c1d901e50b3e00b852a859b0bd417b83848593162c2bf41c58ae2071214ac76705290b062728ada852f1d8455241ff83fe218a148c5ab0ab908a607d89e4830b076416040f3839a13fa041c083082606140798ce50541055e1bc815706e90616041805b01e60aaa041c1c101e60aac03e82a10a4603cc15590a5008a018c3d086eb01e60a8413d8b210106527430882290025055e1a782fc81e7020c07980890532055c66b853b02724cda0abc44b01e6022414c920f1642055a079c0f3030a0e4c90788a721d60a6c5d841858106061466b909a845336441258cbe830b03cc43980630722016c4f2839304523d2c20a84131642020c3aa8885022e4d5c66b83050a7221cc1c8839300b61ff453f83bf05160a9208bc2c9060e)))) (q (q (q (ReplayFast.packedGroup 6 0x1da06dd071042902ce1558023804602cc4e080db136204245048581071a0dcc009862f093e27cc1ad89e9118e05dc29081f325422802084c3690165036e0118367016743f44eb4023894a004e104871718ae036c0098a05094231e43bd8023014602cc58e816f054a02b4950916f268647ec64f40b3802602cc1d88ca4816702cc38b8c5681671dec0098a05094231e424e80a306ba0d9c0b78ab317c2042405981f322de4a848218c9f268610842b6813a816730e438681f7002628140f887fd06fe05b40ba8c9f0b1604bc2158509016606e209dc013140a07c42ce908910a2315c423835d0eea30e2084cab3029205340a78c1b19324174a0983d720d647dc2c5812e816702cc0db82d304f648ac61c8725002628143fe8109193e4774448842b0ed6157c38c9039077211e491884c105250426386825503d615b40ba8e5d02be0dfa059c0a30047004c24e8a0480270544009810918ad004e0b78b1d0046028c00990fd17c20da4652920b0165036e1b48ca48167076c12a92030c8e4962011c02301660da410440b3994a05bc011801321fa2f8406d80b306ce2c741ad8f4526d230e206dcca50046057464f870b00b643f45f0816f00260d9c02b8b1d0a2e0d6c7a2817102fe30e2059cab30a5e31e2011c0db03ce036c0fa80c90166162c49b8c570ffa052c1b88023027624d4215827682972acc1b081ac81b702cc5598c5703da2c740a58ca50972202c42c80db1e89052e0598589119645b442640db95664d0c297852b18f102ce62b8ab30ffa327c0b98b1d016615bc8e4908910164d0c988852f0f8631e491e892117c102ce64f8b1d02e2315c0b78013156607b41c18973194a20cc25c855d0aea02cc40589670f86065c092839b0296036c0e44173993e05bc62b8ab302e631e41018c3906ca329429783948407454c0094173819207d40b9415d8a56004c3fe81f9268605bc101858b0b122c746528f4510a21fdc901815d1871082687e8be082bb061c060805b119610ac07188a514a64e9c30e8d6302b9080e0fc80c100b61ff43cb842b01c6427c43a861d1e9d076e1ad8c38835b0cb45f0412f87ae10ac40f41278cce239a084c38d040503a6074933681f334dc4f740f391a619d206fc06515190376392839e81b3037c13882088187145420e40a380ea31a4051801f058d028e64480c318962da403a8c6921fa2f5c1ad8369186232340518013094627ea061c337018901d687e8075018a0cdc625407597ae0da45b48bd700ea322406184a513f5030e6448c8d00260d9c4a2817706b630c203ac29b03e6007c4fd80d9018a01d46468bd706ce18d44a282ff0d8e40946a840b1a5420a8203dc66d0e4e1d72033c23300ce17d2018c0a513bd001e5e48374800b10d44fb400380761ee4001810909ca136c00283b7000e00c403d929f1da501ee1258f7c8063001c3dc800309ca00ec0848005076e04bc08184cf0b0a01ec018808325161cb427680b103b64a7c01d80c3047a092c79040c3874e21bc76b8ea71d9e3b3476c844707d616b482b40b180763e147c18f1f1ee20fac82b8799101e42a203dc103074e00c413f807b1daa092c7c1407b8106076c8f88e1708fa0312018cf7904964a7c76840078f72000c01d8109000a133c0038d6f049e3de2003c03b0f7204242c28003000a13941db80070f6a34ec3dc8003007604bc08184e5021200141db928b09b6161400388970a9e1ed4018807b0df206cc82e828d1c2901ee018872d074e52ba018cd711da609347be40079ae6093c7c140058f7216140188005000e042c1788d48800f00c431087b9000600ec09781030062001c03d80dd15724a2c34782b902161b0429a8a59142a0ea496780c480f700143dc8003099e01ec6a2824f1e0501ee124824b1b31001e02b80058062082c01d87b9025e040c003800309b616143ea87ad02460e9c898807b112e0014058908119aa030c55c80f9124a45aa061c3cf06ad02c689881db0162030c1d38cd51ba63afc6f640c38d1e0bb41e78cb713bd02c634780fb177a4b3c85e40058f7200c401d812f020601ec44b91310b0a1f540028cd50162153c02880832262030c56690691585030e43981b3018502c604188f323e209ac1ee8d1112c6414c2b1400580620e9c898808310de00ec3dc812f020601ec3968003251613b40028585024602c47778f110a9a17ac1f583d50f32203c229839681631ee401d812f020600c403d83a70161030e17690b68163225c2a881db0d1e03cc0419131153651e405880c5259e471423e40b18b2e47c4676407b806244c401d87b9025e040c00184cf09b616143ea807b1dfe3c048988f03048a3ab4439913101063c14176859f22e642dc04181b30e6e28ac0cd85b480f701ec05880830c1502c61258fdc80f733541369069079e37ac028c03f01f215aa018c03b0f7204bc00280070006133c27285850faa048c1d3803100f602c40418199018632fc7f38cd520d201445be8d828187139403d8083033200ec06190691e4a13ec0418199016a47c41d640c3942e150479284fb09ca020c0cc83a70bb244b477a822b1dfa111c214903b101e0f9c1cb40b18f72000c01884e50162353c1278f1881631ee400184e504964b8203dc4e509b63c3c1d3812309b6092c6dc403180761ee409780070006136c2728123074e) (ReplayFast.packedGroup 6 0x3c60a2807d00f2082c20780f08417051403e81bf849a4f420a2c1210c861162090c07905fa00dc0908145037e11642ee87fd082a007c38080a90c7643a42bf93d2837f04840a280570b8a05762078d02828b048422c84670c7617746819043293e076448f925f078e34ea090c8d10bba423474a8cc3024204ce03c82fd006e274a090c64d08e2177474a8137211a234403e83bb0b4646b409040f380fa0a9203cc07901e61d2c52387fd0bba13046579389078606cc12640f380f21ff42ee86770266103c0a294210c7203ca099c0790bba12243fe863b0c8615241564079826601e433b8679073a1d2c6738d3b046e05162e28677091904ce3a580790cf219dc45b87fd295618ec2a48c08821b190c53140798bba0f1c3a58a472712082c657403780f20a4c1698037063d01e601b82d3063e00dc2ee80792936023e207807d01e101e6952824d05a621b401b807f0ffa013c2ee8112806f1ff416986770cf201e445b803716ca32d203cc2d30526409c4368459051e10ec2338475037e0d2401982d91e323c1c77e8687021a150c0478079095e20b4412842480f30d24169829310da00cc16c8f07204e0a3c25f80790896093c51940378cf219dc01b405596ca255c683403785a61512019ced7058a00cc32280551d96119c09987fd006e16cc3a3873d0be625da099c2c500aa3b2c01984670c8a1d2c08ad3ad208622e498a876d12a24d6c1194037858a0154765803308ce1d3c76a8645006e1ff43078115076e1bbc82182a706d60da4054859b06563b4c952804f2052103c08941158e9600ca02ac0330e960154019872504220edc37782c11c76079c9db40558b960b14019874f1daa191431e8725042237243a3874b0e7a0edc37784df058204cc71d881503ce21c411686a905a619f43418ed1022a01540a285c280ab088c1228ea680670aa40ae82c5254a3b2c1fe803308d611dc6e484bd101e1e641228ea712523b3412783991a7e015486e403382ba00cc15492a51d960ff41db86ef058a3b5426f8c7b1ea231f4048889118ed0aa60ae8033058a0edc71d82a909ca138c76584711da90aa617e83b71c76118c380829317a2102c1fe8d3f08963b2a0aec0370066057476585dd27120b142388ed508ce11d41db835509aa2c8c769415d80660d9476a8371006e3a541968dc900fa0edc37782a9036a05741d384d9099a3b4c768921d28e61062154c2c506e211ac1db807d006e0cec8738ed1099a008c154437180fa0edc01b8e3b05fa0a4c272858286cb00cc1db84df06ab00dc03e80b2868f01f438087da865b01f41f283b7058a084423784771d9e3b5426f83af101e205481d8871065a0d1c768844524e63ae21a3c03700fa168c873432d9daa0edc2e486ef1c760bf4149846309920cec7a891ad1da100ce01b80331b920b1423a8ecb07fa172c2ed908b1d7211bc767821124d240ec40783b3277652f2019c0331c7600dc17c91628067176c01b80330c2e1922019c033049e34fc1968ecb097a203c81d8211006e3b3c95492691d710cb62ed925680670d540418033058a3b4c19684710b363b52196ced302ce1bcc76683f104223b2c26d8843048a13bc753859b1da221cc76a840d09190b1610884591d9600dc326874b076e1d3c76a84df0145084601b82111b9211542218ecb00fe3b3a108c43b042201f432681e701a1084621d8ce11d961934228832c806f00dc0418354806f00dc1088ed4806f00dc16284591d950b161628455119a3722162c3fd074e00dc33c835501063b4c37982451d4e018c3a48c71082e4ca400d4037806e11c476a824f1a7e020c108c59b1da500de1a38dc90cf219dc31d864108761ff43348ecb006e0ff412782451a7e3a9c04180631da6218437982110bd216844af868b0d220edc5b886eb058a17521a3c34706ab093c69f4347848a47c4753432d8e9e3b52195c74b052503362298efb08a24c7478980cd1c8d051e2eb8146862f475c0334315a01a4c7a187d19b11610c266dc87d7086d080e10183091dc50bfe02280aa858f18bc009429b957e2a4a0d8c4d709aa0e120ceccab23d9043e5438c9c81c3038432b4053a36a014c0fa810f0542461c070819c821f014c14c931506ce489c8da8d3a80a706c48da810f05560a84029829b033d066e80e82310cba1ff429b853f12522ee40cd81e528c50a6e145816b009e002424a840f034f0cac29f410fa36a0a6c0878793265205ac027840f09161192087c29b0ffa46d4152828b1236489c69d40538a0614dc8da93bd0556140c087806d0542103c18a81a706aa013402985391772066c24086fc834f46d49de82ab054209ec3dd83d9058d067613d87bb034e06740238111127a009c04d9042853706c40fb811105fe0d9c8e99037236a04041ae836b036a067c0368cd70db601646798481130a099c14d848325fe13d217fc19f058f140c29c42ad8bba1af41568cae84ef018c037841c849b104402b4233861e2d1a10ac0450d89082e0d9805684134d6ca318a82824304847ed42038fae38f426e8eea83e715dc06241eb9d3a40ca0edc32115f5072652385db068d06b617082d51cdd05fe3a5895682e70bf41ad921882bf01642a4916282bb47cc5bb414f80821e542b5414d802a00342b5414b818a0cc41928bb4829316e42168dcc8277026ca484109899e)) (q (ReplayFast.packedGroup 6 0x9607d811b0052016c0718b99202603fc01286b30ab6052c9a9840881ff046c07d80a301c601942b580410ae601cc02d80ff0272108c54d8119272a063209cc02900b6038c5cc87030f220a8407d811b202604e494586bb1ace0af209cc05b17321c0c3c890130272056c6ca4139953617b444b85590d5d03fe08d80fb0146038c032856b008215cc03980ff01ee016c3f285370a062a6c211813386da092c87240fb81c6016c01e80fb00e6120c0148b9902a2321c86b403d8052016c0718b9900e6505c07d801f01061c044418aaf007a23c41a1411b81c615cc014805b173201cc00f843b0236020c01e411b81f60942071c073063a527402d94170052220c9ad88730a6e4cdc32f866312a62eca039c02900b6404c1a880ff05fe038c0e9804501f650e490f83c7231a1c042d5847f1f7a01ca071c1d3008a487c38080730aa207aa014c13300b6038c07d814d2026505c01482990272462c08d9337035e069c0b4845f11fe0e841fe83fb01063c2a0d3c05b0052046c14c8139266e069a0d7c0ff00b6413c0218573095a1944a4e93ad293215642fe41a794ea1b9a08dc0290266016c00f8c7f0a7a069c08d819199020cf454e411b80b6381c14c81390936507c0a680e301fe016c8098573032212b408d81d6834f0a6409c831d0ae6507a014c01f077a016c014419b803e180c014419180b6010c2b988a90eda5272099c0450c3e016c0a6927d06a252743b6852d240d03e64d684a5161d039e07d80f880eb00ac3cf81dc803701d400d80e7056a070400486ed003601d42d280e7003e1e4c0fb947926e62d1c54982290d364d2a073c009118901d60e0800908261ac4100401b8036066c1b386e080370d9c0c8801b266e066c447401b8382066c0c883670012007c29c8c9b0dda006c21d81330626076421d8009003e196c07390bf0822389a00dc009033614e464d86ed03820d9c00f801b034e10442b980750012277c23e836121a9069e32d8009082e04f430f84cb13bd006e1b3801a833700246ab419183220d9c0e082a1051621cc2098492832307040c8801f0ffa15fc8f8827f06ce0f74004841707ae4d2c370419180c61e3c3a4417d9dae37dc1388f8882d737041388e9e824304846738a6e82bf0d2c0c8415d86a626220abc65b0012521a09fc00920dd04867b389df07ea23e2089ccb108023d9a03ac03f00e902163c58079803e00249654075856a223ca3c81aa80cf01042b540558c9a002603c807500ce0154004808508961d4a042c06700120b8a03cc06700aa002422c841880eb019c00485dd05c5019e157808500f2044c041816b024211ec09f87930c76190c32080090ffa196c8eb849300ce10ac0ec8074827f002410041218012044c2358d0280f3044c32090b1034e526c34a80788227002408990350cb6124c0e781d523ae116438f813e8227002432d801f0dba3e6c3fe83c30c7e1e2c38a85050ee501d6859891f0d2e463c942406f80a60502004c0750106055c004807500de17ec847801f0335002632d81570cf2002403a87fd02d623b42ee92252936116423381210c76527c44281d5039e07642e18113052e0c4c1ef834f17b637a20abc075081e05ac0ab800980ea1ff431f86430f1618e4004865b02ba05ac03792bf10c105760418074827f020c0b540e7a8da4baa040cb2100ad01d603a801f010204fc5b14081803e2d8c02a801f09fe039c1b380d102ba0204380805706a22c841eb843d191e507a073c05700aa020438083511642527c0739067087a2dca0aec075003e2d8c0abc929027f01540d740818cf219dc3fe80810bf64c540f290428103015c59080750ffa1d042a4863b0c2e13fc0af83670b322514479407580ae01943c5873d0be61d2c3a783a5003e190c2fc80810c7218fc33b885f027e1a4413083cd208e01d48318224827f1ff414a8a1e8267279c24e8bfe822b009c08a813f02ad04561b0893f0e45015633c8677022a190c32082e302660154a4a93290bf6407451082a280ab04cc33c8677022a0b8c02a888512be17dc0b5801f1e96012a02ac63b0c821ff4099805527a62d1a099c11505c619e433b8641003e04cc0b58413251a057444288b720460bf20aec01f0c8218ec08a86770cf204cc0b587fd05c6104c2a4815d251a190c4af85f31812408c17e834f165105761718413251a4cdc64d941e8267045417186790c76190c32087fd265217ec0378619203a170c35a83bf26fe527c0e981cd08d611bc217817d06e9045632185c5003e42c4280815d022a04cc433941f0b3623ca099c277022a15ac02b411587761162089c5c312ee17dc74b410d86de161a01bc0eb254a50dc09085dd050a1a5401b40eb8c9a11d4238942b0bba19249c488d10ffa2c8c0a4848d0506015a01bc8d10bba1934238810d08ea19249c487fd09220d0407582ef048e013c5628036821b193423885dd026e4e24468810d234a20aa086c5dd11a2422c326847108ea4e2408694390b462c8c3808c9b06ad043623880451a9100de03c886d022a1ff402785dd006e11642078467022500de03c85dd226a045408681bf08ce01e4380886d204e00dc32180a9028214c42af857d278104569528078821b01e403e92a480f301e422c40f18ffa432203cc46701e201e42ee811481e30484078810d026505164ee91fd02dd) (ReplayFast.packedGroup 6 0x6405b8299045e0f6c15a82d10182031c0618538816f009402b82a1262a0d7c1b480b701f5006606480e3004a001c05292ff01de03d407e805701ee0a8498a908f0e3e002c00c843b01f6336c82e8ccd0d320d348f282bb023a14fc2a883e51a92034c58f8249049e0cf41bd8e4509c6070a07dc025044d03de1038025053208bc1688375018e358c73284f081eb223c14c823481df081c2d385b30bf639d2071c0c9003e038680e831681a700940778d4b0496353469e84a71a85007e0648025000e02941038057003e034c8bb80e106ea0a8467f82b90462074c9de89170e361934016884a81c30a6466b931505da038a069c6db0192081c06981f905320e4c66b931501c20ddc0718305069e0d3424b40e391de1da4a4e40e18e72059447740d38db60de415090cb0e72054a064c025000e34ea061c2390dca243a05fc631014502ee1468d3a813f06b44514089804a0222046c94904fa25a203dc78b027d01b6004831080cb0a4402b405b80125102025ca9d00962a740c8879100b6320c1988bd30d72017202dca9d0026016c58781290af607bc15f88530f7e4484617806506b62f4a032c3311539016e54e801303ce320c02d836706ba2f4c1f98c2e80b72a74025c337188900f6254923a800f012c926803d000e009400f8219210e42c402b836927ae0d8c2d492b91d92407420c90f10a7d012e02581f900b600f412d405b809607e401e800706c63fec150404b804a427a01ec007004a00f414c83690432086c8178b25277a16ac0079184807b4aac003840500c9001e012803d000e4ef40e580d305ea0bdc174804b020207d41ba805b231e1ccc186405b804a001c025810103c200f400f820d00b6159c0368057086622d428b87870b3a214c3ef8ee504a609d4317831a80b7001c01e805b2162380c2418d9480db00f4150404b804a001c01e81cf230d001e01e8205009203d403680d3007a001c19f83750192012c02480f5040a02346ca404b803e012c24d816e8097081401e924d0092016c07a80fd24a2001c19f8375036e0684046809f009602fc012863300f621fc1f4827b04aa08847308d6b2796058c413407b813e012407a8205011a032401e8025063a030c5fe404b817e032405380251692303c025887f063a030c550404b803e0fa458c8fdf2169001e07a8049007a007c1068205000e03241b0808d009630d424d8c3c8097032405d80a7003e012c190807b167902ee00f8c290936309a03dc1ed06421df48aa862f17f1012e053801f00962a0453c8a2f0ef2208a003d24d014e00f400f820d06ea02ec0e980e300f603dc07d8007252e03843838f511182152c3bc862f04f21f8444d88090e6245642ba8a8e81f7016c053803d041a26f43008a5701fe03ec7938a1a81ff232c07040fb84a6029c012801f04e61f844049159152218bc6ae40f7803e2a545a48ac9144e29dc8b28323100a2b2c3ef8f51271609ca03dc0bb01c600f403d88b481c7074c024803d004a08146b188cf0d564a5c3b4946c80f700f403d80070c02295c465407b807a007c03d80e30b2205c462f83211841038e03d81bb05a64934053803d00b60094106877901c603dc09580fb023103de0838163025205c460180f70235038e03d80bb03a600f41ba9251249a016c01280e302e224b407bc62f16a60c845a140e381c604aa03dc0bb03a600f41ba82d324a24934053805b041a03fc166807b02561644071c8c10c5e3d4474f8359137a091472a40bb807a0dd4169925100924934053805b004a083410284f102da061c15980e301ee03fc16688b500f604ac498859080f7007c0f181930f821efc3f0880522b201ec59f8c050c5e09e203dc1e303261f043f087bd108e1f1400f807b0a96317c9ad8933084222e203dc77900f609e405d8b5280f71de41c0807b0ce20c0c73640ff81fe04940ed8b06824b04a413140ff82c6009410680ff0232049409481390b7e046a09cc01f058e2d4208dcd771b5a36c415b85c9042504661928af281ff059c0b0877d11ea04ac2c880fb8c5e455207bc29f0619038e00f80e315222b2451181c71581038e07080e3152a289c3c288a1199d038e3bc862f04f21f8444d880901c6286c9bd8a8e81c71de49d4901681c304ac51d8a31038e2902069c03d004a086415093bd01c1027e2f280c919c501b6174949706f2195c2d5808d25d900f604f802503f2421c10c836705d2015c0248299007a4674069939319a2026c132830f00da4eb201ec09f004a08641748057249a0a6410280e319ae00f482e89650a75038e04f802500b608641b392510726493414c889901c616544158d5881c7009414c88992522015c886841908564a44012805708f217bc071935b1171038e70e8498813f0094292405b803e177c04f805b0e8e1d2c03e802501c6087c88684070e0207ea071c05b0e8e1cf42ef807d040a0ba44a88a19293a22e428585f30c2e25ac48f819a80b7177c02d407385b606f49d84065804a015c15a82e92135016e01281f9210e427a025c1e7019207ca01ec0251ac60c32014cdcf03650096014805b2026505c07b807301c62e6403285730ad6010408d803d01f600949ad87010bce1bf4865879101fe012c2d9930d0cad03fe150827b003e0bf435787f31d92184480e830513c60fa2025c55b02960e4c20489150095))) (q (q (ReplayFast.packedGroup 6 0x3a5405e806f01022c8420880f903360a440f184bb1f4a3eb4076817305fa0e4c1c880e881db002474a85db035a1af206ac08f001207fc03080bd00de4bc428790cf195e015c5909473039102f6004806f06ce069a047c08103d60da4037c061010201bc0f5808100c201bc31e8645017a0f7c06a83e1011e00243c68109045102f68eb81b8811f002413e406f801209f405e40618012023c03080ed271204dc0378033001206cc85c406f80c2023c03740ed80c2023c2ed806e80c30184004808f0bbe192430b9043033503ae252816e80c3023c0048e9501e2023c075800901da03e41b3882b0b2a01846a440eb81e2023c00480f501d6105a07ac0f501e203b425a865901f2023c076800906ce16541e680ef80261c0441580e1094a03ba07ac08f01da03e42ed86bd06ce165441580092856213c02b90eb11e503c607684b5010603c402b808f031103c629b80f9011e03b4004836700461654263408f8012069c3a580f501e2023c04087470c8a18f43a7800906be19840cd91d710be148a047c009011d0426333819a81eb03d401940f181e214e40ff40f18102191431e810901e103d600480f386d2069a065c24f019503b6040800922de066a059c4a501e901be01980bd0012193412d840f00de0f5c74a819b22de410c25a846b163202ca037c033001201bc12d40bd8066002405e808322ea34ec00480ed0372475c4b08087034d03b629f8032817b176c38486c080ff129407b403383fe00cc00480f2806707fc02b80812086002403f8b2102fe081c23580bd051e0d24019874505b23bac78784d3068d02f65908009208601fc040846b02fe1c040548745254203b48b78667034e0e441c9824b017a109c0f04207801203e40cd820707220e4c128c15f0a45081e02b81e310e60e4c08b41ff80ae020e041822683ab4b940cd41c982e6069a0dcc009033506b63c88f9681770204235932a8103020404180550e9600240cd808108b2015405d8a1f0ec200240d382790e9e008c1c8836902822c6407681fe817700243098d750176066a040c08100a906966a3920081c3467c7fe86f11fdd020604081a50012069c3808225035a1d141078369040102be057863516da02b407041ab86d603e20d2c00912e1062600481c8818f1284063410980121acc39a825104b503e600481a680f301e40d3409d8312154412b402183b6037200ecfef09ba3ff200dc09d00121ac432d9489003a107c20b801b0ae6008405886e10012277c052941e816351b497340218012522404e80211935007604e800900421ac4376865b2882522485880b1008a006c2088379040e07d409e801d03564d2c57c40b180ae027600486b1291202c429c407780360b7404e8625242a0d740fb836b029a078c0ea81a50b16016444b802305fe099c11f8f671962133c1258076813b189490a835d06d60b7400d837d041e066c07c81a509e602745268109066606a2084c35d0c4a006c1b5819b013a07dc05581e3029a02241c98c9110262ebc4278a9304aa08fc65881090b61027604e828b074103e616e836b0c4a07dc0dc930f08ae03e20eac62506ba07dc1b5814d03c60b7455c81d525a24c3c07c836b0afa0cc419983190b823314538856d14ed03e690a81f706ba0dac135805915a100e6008917c803f00e400f4007800e03e203ac00700e9033600380cc821b001c0864145800e051201bc007006d04563fe8114800b001c00241498ffa0522142c007136504ee003813a8507001c28d4023800e008a13ec0070b4502ce00380b284f3001c1d84277800e1632139c007066902be00380ae8133001c04c4265800e1e7a131c0070b250986003876484b7001c9e84255800e188a128c7fd083509360038bb8848f001c3b74237800e1f6a11ac007050908ce3fe824683a3001c0e8422f8ffa0b22116c7fd053908a63fe88ea844f001c5b14225800e13d2111c007204508860038f9c8437001c4e94213800e25fa108c007070d082e00389f4840f1ff480142058ffa3682100c0070df507ee003886883f3001c72d41f5800e31420f9c0070a2507b63fe923683d7001c99141e58ffa42ca0f1c0071e950786003858283bb1ff473e41db800e3af20ebc00725dd07563fe8938839f001c3ad41cb8ffa1c620e3c7fd1245070e3fe891c83831ff448a41bf800e4c0a0dec0070f4506be00391cc835b001c8e340d58ffa0352045c0070115033e00380ce81a3001c06841a7800e0aaa0cdc0070549064e00388ae8323001c456418d800e26720b6c007134505a600389d682cb001c4e74163800e27820b0c00713a1054e00389cc82a3001c4ec414b800e2642013c7fd004d04e600389c6824b001c4dc411b800e263208cc0071389041e00389ba8203001c4e440ff800e269a07ec00713e503ee00389ea81ef001c4fc40f5800e2822077c007140d038e00389ec81c3001c4ff40db800e2772069c007133d032600389a4818f001c4da40c3800e262a060c007141902de0038a0e812b001c4cb407d800e276a012c0071341007e13680db0c6d006621084b0800f054406480e1003e00640648207004a015c370816926e60a641b49315000e009414c81f90a7e10fc29c85c71f62336c6a484b3012a486c2cc4019804a015c071801900fa14fa00cc0c9004a001c05280e300ae4bfc07e80ef01ea) (ReplayFast.packedGroup 6 0x24149b78855106e139a021d16f017500ee69a8d8509ca36ba017c1d90d6a0c4a00fc043011100760f684788013010c0dc800700120074101802f0142027400f402f803a06e420b83cb0012010c10180070e8a0f9401781c1002500be017820300760e1472380cd0ce204d42ea403b805e080c2e6803b013a3c6a01dc03b076a20443cd8815108a21c457086ad037a19fc34091bf0ce219bc3398a0302ce3364432810509f214ca017c2030b9a3c2c7738f171c8a3c641c58453140641e40b393eb1086040c33e92871e050076208804303720024003801d05a60a4c0508927003e19c40098f250629007e72282e51e31007600e8043037200243a28701003e39140178f18803f010c054800700e2007c723807f005f13740d3401f80860bf420881b90ce2004c18a8f25219e05cc0ac401d808606e40048745000e1c047868e411c1e3c2c0548671005e004a004c0430372001c1f28289003a216c0e280e3008a02d41258ff700ea10ec1dc801f034a1c740048fcb07923fba00fc43b0372001c0a3885b008a092c0558ff708e60384394801f1eba026405b836b016501d614481b9000e007442d81c507ca010c07180b50496051c02280ab00ea028a055c0ab1fee1c7422086a1194e389400f847303ae3d7205ac01d0de206e41f28043000e216c07182150169038e14480e30de21bcc1848fb922be09b405a80a51ed1038e12582890612047c7d5401d851206e4021800707ca0074071824b06123eac7fa811fa2be09b4a0f80a51eb9038e0dc8701034e007414481b90e0202a4017c411008a010c0dc8007005e04f44ef8130805f0bf413281d1037e097408f818f142e433c3908562803b010c00e802f042a0f02017c01d00860a2400383e5005e092c73d8e9f22be09b41e080a51cbd00be0dc802e803b06e40e4801d005f092c184401d8372001c03884dd00fe06c4144824b267200740e8802f1c661c747eb40ab9fee3f2c65384d1005e3f7204ec6710025017e071832501f1010e94f81cb0c3e06e400380b700be04dc02180d1034a091c0a786ef0611010e09b81b9039602dc021904f000e187c0a7814d03c60a441ad83910156027419e926e839707240dc861f026e09fc0a78309048a39420e4c1b90e02069a0e2c3850cf61bc474941b9882606e20e1c27b017507069638ee8837b0b9494c86ef290100b6016846900a506e68eb80ba821f043c3178154816702cc00941b381fe18bc08a40f781ee18bc02540bf817e004a07ac14b094a03d207bc0f7094a012a029d0430175006e00d80528097006c025410d803604320a2c01b0289001600d80048047006c01140138036004a0d7c01b0b6106a600d81a8835b006c13b405f8036017a0b7c01b02dd06ae00d8ae4834f006c11b419b803608d20ccc01b0449061600d822082ff006c10d416d803608420b0c01b0401057600d81fa82b7006c5e241598036152a0abc01b2621055600d9342827f006c6544137803606f2098c01b035d045600d816c8213006c57740fd80362efa07dc01b150103e600d8ac681b7006c06d40f580362982079c01b17cd03c600d8aba81df006c53940ed8036288a060c01b018103ae00d8bf281d3006c56040e38036308a06cc01b1521035600d8bd8818f006c56440bd80362faa05dc01b033502de00d81a68117072c21881e48037006c04540a18512121c78d408b82ae022a02ecda700b901ee008807a80131ca4173800881230294472400989c60022047c873022d0216042820a811714fc11340858f2604fa041c0110e010206213845d014500de3bb86cf07ee00dc1d5945b107619ac443407b800e07f203cc1f317860584252801b1795016e008878910f900fe02d803f0f1204fc10d406d81b204c474d8fe509a23ffa02dc0f306d2021201fc03f06d201e201fc5350a2e001c008878900f20dac03d835f00460804110894d00a601b401f805a80db076c0a8816500fa236438784ab10ae428202dc221015a12940418a6117ce05c42db91fa80a703ac092403f800e00443c485670ea201b438a82848067014c20c4011802200cc02b4011802200ce0478a7c8023220c02d86b70d6602043a686b92376070c36d82c321d6431c0089215006600fc022903108fe0a0c87a81d4807f23cc22f84d3283d004635c80330d6e070c008803f25ce022c888408f8d661adc0e0408380fa12945f54081810201e63c48078810301ec011405983560ac201cc03900b101fe0cc8db080df07340c24061800e435a020c007151500de3bb81c48013174c83482cb21b5001e030800904fa023c0048037008201840418007011e06247d18517017a0024037849f0942004c05b91250d42038c04380c080df127c0634007817a0024003808f0012012c03f80bd012201040c4851700c2189425281e921124d7c07e80fb0d42021c002404183fe02f4032808f00123a5403080d502b605540ec806f01024c24020908b0c92075402b4041890a00242ed80a100824d5c0d34081811e002474a806101aa056c0ac815503a602f40378081001a491407485a90bba176c2ef8cb323c24d5c08a80bb02b903a60ec81d30012422c93d864881ab02f413981ff00c2035404780091d2a02f403780e9209a17b42888caf0ece015c59084111d82113405d856101dd03a602b806101aa141c0ff808f0012)) (q (ReplayFast.packedGroup 6 0x6a49b0407f800e43ac97f407d8002045c16f407b80f60024044407b800e344497f4079827602dc1b3821880430084062406f80aa08641b581f700ca010c01186c10ca606dc0d08001005a01e481c868d00de2104662807b00fa44cc03f82d51cda0904725407f805a01f40c4809f1c7a391403f8e370486349c0dc83fd01ed01fe338816e80fb0b5c17084e11d9501ee03d82d705c23b5203dce6b05aa390a03cc1b7005a04ca02ac219036e06841b58001005a0194021829320722c6402a915700ca000410c81b7005a010c1499039163213f4009836b094a084a02ac055035e028203ac28b017501c66d28d2e80cb498c1b393b68087010c1ad8218809712dc58c80228087010c1ae804b06b60d7c00080d1017645bc821846d1a920cc4450404b8372039a021c04302f6025c97380568087015c03281f7034500f6086828918e900e6252816e806f0d6c0004025804a031c01b80ed00260084062810d017645bc95080e91ff203c201bc03700720a8406c9089021a0554093815680730094063803906ce000401e870d06ba03ea01ec013004a031c3538791003207c401b91b102aa149c648804a807303e4199801a806f009401b80c6804b004c012857b00710096012803983ce03b2012c021018a05bc0128011021a00e40748019031602b412c92af01b21ef41b4835f0fee00040a081ab01f641d41c24025821a00e4074801903e2004c07c838f10a61efc0f380ed015a096489f80d906be03ea010c49d0031006e1b380008033063403a8043012a01c401e80250032030c08a810d23924224405851703f22004010801b294901d6064804306720252021c043023501c601e8025003215bc061405b86d20002021c019018600f4012856f022a1e0c0f48171008606cc0c6805b11d2214c3df8071032d010e00c80c303d2010c07f803d004a04543c1818d00b623a442987bf0ade05c4958807186d2076a02dc10d022a07e4022d2a10175010e00c80c3007a00942b781150f0605c438587ef11c2035c262818c807b045402280430e2a063401e80070032030c02d83690192377404a40438032030c0c6857b007a045424d80c522de0a841ad81ac807b010c07f87150002001c08d8019018604540c681db028200f4064805b018a0344985404382360064061800103d20454317849b021a0314215818d03b6050435380dd07de00840fc40398b12001c8d38042803301c400c81e701fe001c02c8001022a046c0d9820f031a1a9c2bc80390b16011624d80c480733ffc789865300724b6a00cc01903ce03fa00cc0190e4a011200cc025031a15b43858071021a04543c1805900021a9ca2d889d1002006406981f9095635ec0dd869e80e301640008333019101661b380b6808b06cc08d403d8a521e0435282d30dd2062c09681e90af605041c284eb0d820e9c086874d1d2214e40dc8c1c8037108401e40018002006a01fc03f0105010e2158b89129a16243148181025e4a2a00dc0bb003645bc0b0401b816e010c02b801f0176199c022818b028a07a41c980bd003615bc3df885302fe4a8416780b101e62b0c3a4851f0151010e022818b028a145c0b08043017a05c495388f501d600fc05440458002036c24e80d5017645bc05d800101b602dc084836b01d60d7407e80bd0ada05d402285171aa22144423915d125d011600080b702120dac07580bd0ada02ec1ae80fd0e1a011402b82dd02fe01648d8869d001101660bf92a102b501160f781f1029500de2bc80128037051408492af0179000e0dc8088800312940b480010152001c001816300221e2401f807b02c225342c7878300fa061400d948302a1006e28c910f10aa214441f88470a3a052a001c00300fa05fc00080a902c210ac00d8021a0d607648b4401b82c2000c03e916f020219542bc842b02a2146401081650aae1b4c0c28f2503d23d14932801b10a2214c129862f0fce1f7c140827504820f4a010c00300fa05848b78579020205dc09240038ae21c2c0bf8001015203d415f8851108e000c00c815109ee44540c2835d02c9006629a906b294a0f5c0ec84a90032123a001c0f5066e01e2000c4a502fe058437481690a52008403e856900020e9c1dd83b90006058c385936f006e054436784ab0756139c13488390ce2223437a403782fe05841eb814925a608b425480f509ce0d1415f400383ce1ba40b48185120a214442380450842014a000c4a500e200040f38162800300042528169004201f42b4852902fe1ba49b780f5006e0afc194815110aa054c1eb883709d2336a000c053084201c40c584a5004201f40b4852902ba05b40b08007032606443bf86e900ea016436081630e164dbc03f86710cda18bc3158627000633dc70488890d960002001c12311b6133c85484b11032211c0018851057d01fe38585691f7609a4267889d100212c203ac05300e212940b4802100fa15a40b080070dd211b400d81e70d82058c317909480e312940b4802100fa15a40b080070dd20614482817103d2214442988470f7e0114210847d014e076c0ca404582e215a40bf90ff0a8e054425483d719b62d1a010c4a502d214a40b080070dd210ac022847d08f2162c2c4816304c61b4c11d8020808b05fc0b0842b0c3a1dac29480070dd20e9c1dd83b9038e08bc0ee820511ba06142b384a902c6) (q (ReplayFast.packedGroup 6 0x15a000c001001202ec13d80290041002600180b708760834016802b00ca092c69d8009003a004c007889e8057000c01580568043000c0488020805b000c02b802d005700ac12580158002005400e402180060834019401d903a008400e800100060a2400a8056805702ec13d82d30006083469d817907ba00ba00ec2d3003a000c10680070176015c13d802d00560294019c179005f000c12582491ad221e46d6402b8006239200ec01d05d60054015401d803a0086176868f23ca042c001820d1a7602dc1c88393065e0c1418381df0ca600ba00ec02b000e008401880bb016e083400683930332475c8218667039e22142f3801c806300140cd402980b20342010c007001200a41f2800305120084001889f22be0924286844f045635fa014c289005100ae00180568053001c002820d0bb200d43e687d30f9e1f6440b886b0052092412586cd0006092c01d8d5a8053000c01482491a2a116c6c340298492000c68a8d87047a09846a980a51ac100268d580038006085401482d3000e01441068acd1586092c11e85d3005641a438e87cd0f9e3cc43ec886b04c23c7483f80b68007002404480030445002601480890006001c1f280510062002412582d3041a0bb401980131f6605ac0be8b57101900ce44f915f1afa136c9984031849600a4169800700a2083422f8fb71c0a02947a681c310f100a616e800103c600a4018824b05aa0a2405b835d157239b2018c2e1000100a6000820f017200040f1820d04960b5405b83930782023c7364027800a003402b801f015a004c0c580bb0cce02c45614021801a015a00bc05f067a0c9c0774015816e005c0069373028249d44c280170372005436d8403009e00ca00ad143002e00340dc922702821e441ae91b706d649d400080151ea20824147901f0f5d005e29f92750282437436880b70f220d7429b910d05f60bcc82e80158ca608e469d400f893e05ba006c0b70017011429c800b008601140078007002606e43c8802306be0e441ad800d002a0d2c17883d0802b002c1af835b001e0114021879100460e4400686f7000e004c187829b24ca1654415917b04d500360a08001002e0a4c10f86fd1ea24d6c36a800d0b2a061c0208014801b2c6442e8a69001a0a1c5e040178282001c792834d069e005458c821f00d900562cc859508561592007c35d0017002c05d400d800e00541c282d91b6e39641378e6e8017004ca214005844e493c05b800b206e00140058065001e003400b80071962009c3c886fd1a1e3d9c5cc8820802f001c6878113024246d44ef400d801e002c0328391004e1e44002801705f200040af800d218e1c0c02b80210db2037a010c0071dba37ec16a827102fa3dfc1fa8f72801b0be437b8a930306003446a4017801e009c3c88005000e1bf49ad80870bce1b5436b90f500d20c72007c00b004e1e4402e400b801650dc044800e80170224005800f802634ea005c00b004e1e4400280070026007c92685e305ee32e40078017079e2ae49d8807307460d3c42785f32619005e00582f70002007c00284c305ae0ffa005c391004e1e440028f51010e1bf466b86d5001600843ab8a130639005617288288017007c01387910dfa1b5c043935b000a02ec005835b0f6e005400b9281002616a410b80e48017007c000902f00160f8c0384027800a127c25080c08023007c5664005800a004404486d1004d00460028013016e02ec01480112306148a008c0b700520da40088391049a02ec009830104a20082014c0f7011200a40038013012500a600f802781ee001c6ae80138026014a010c2fd05260002009c02100f202dc1c9802101760a3405b801f00ae004c8bd8fc1205e335c00781172135004e01080b706d20d9c00990b100c10086003802723e2009c00980b7017611b41458d11005207d402b839307220a34021846900423b9411880310bce022c025910d07ae29fa018c4691dca07d402b846d116e2ae482e85370a721064008837710960072014c04700ad009e68892ff1a22008411f800313be059c00c84a5004900860038013085e01d4013819f00d60082013c013085e4eec05b839100ea0444215814106b60da415d8027009e0182010c1b510f608cc3d381428027008405b804900264aac01080071a22000c97f4021804202ec145828d016e004c0038d1107120e4c02b88b700c651fc0188f670de6092c0148095015e1d346ec8dd5220202fa014c0b707220d741b380670002294403b809e80430934010805700c61d22010c03d016e004c00880bb051a001c6888029009209ac4a2836700020cc4010404981a2011e1b3806e807b4aac009c03d009202ec145828d016e42c400f8047009a40bc10e85a70b520e4481b839306d20d6c1748055002615540ef83c50616154a02ac875023a23dc0ef830b0789004e0038b19048e004c04086050195013600580bb051a02dc1c98439007a02dc1c980bb051a011c1c890b1003e015c026800f0a7214fc2dd805506d20ba42cc905d1632126202ac6c31f81012604d8049019d011e01e801f00ae02dc0fb80bb06ce0e4c7e08cd7010a1b0c29c403d816e01ec04d80cf008e0994068947f06ce000402a841f007901ee05b8d1100f6001c1c98391011a3d9c37780bb051a0a2c088807d06ce0da404a8cd7225e01fa04ac007015e) (ReplayFast.packedGroup 3 0xa000c000400580020ccc05b8005004e001c000831906620024565836b1449002605b8007000a00c4005884f010629da003c00700020cc40124007816e001431780310016001c009801100ad0016000803900070cc400c4001800202dc002800d00ae007c0098007283e2b34001800f0c5e016c004400f827e4cdc00b400984be4cdc0ce4003816e00fc3c88c91021d00060018009016e015c113879119220002001c0b700b6000a004c03902320cf400c4003807204e405b8517003604ac7a288530f7e16040f48019004604a48908037020d0006003801f02de25048df800700020b4c001824b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30691 : (runProg 6 (evenMask 217) (s30691,get4 s30691 0) p30691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h48 h76 h84 h86 h88 h92 h94 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s30691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7852 u116 116),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4883 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1832,(R Z5601 u106 106),Z1832,Z1832⟩,⟨(R u20 Z2656 20),Z6996,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3847,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R Z4999 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1975,Z5786,Z1975,Z1975⟩,⟨(R u49 Z2917 49),Z7140,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4172,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u28 Z1343 28),(R Z5141 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2223,Z6674,Z2223,Z2223⟩,⟨(R (R Z3121 u92 92) u116 116),Z7279,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z657 79),Z4700,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2364 48),Z6843,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7626,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z915 u86 86),(R Z4916 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1871,Z5644,Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z7026,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5020 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5846 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2977,(R Z7171 u116 116),Z2977,Z2977⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨(R u28 Z1400 28),(R Z5177 u106 106),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u48 Z2249 48),(R Z6728 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3166 127),(R Z7329 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4746 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6875 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7755,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R (R Z4951 u76 76) u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u40 Z1927 40),(R Z5710 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2791,Z7048,Z2791,Z2791⟩⟩,⟨⟨Z277,Z4044,Z277,Z277⟩,⟨Z1273,(R Z5048 u76 76),Z1273,Z1273⟩,⟨Z2138,Z6106,Z2138,Z2138⟩,⟨(R Z3014 u106 106),Z7197,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4444 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1465,(R Z5343 u86 86),Z1465,Z1465⟩,⟨Z2295,Z6755,Z2295,Z2295⟩,⟨Z3215,(R Z7396 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4792 u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1759 u106 106),Z5530,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6898 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,Z7793,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R Z4976 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,Z5745,Z1943,Z1943⟩,⟨(R u127 Z2847 127),Z7080,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4088 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1302 28),(R Z5086 u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2154,Z6242,Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z7251,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u28 Z577 28),(R Z4561 u106 106),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R u94 Z1532 94),(R Z5377 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2344 u111 111),Z6783,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3249 127),(R Z7483 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z758,Z4825,Z758,Z758⟩,⟨(R u103 Z1809 103),(R Z5569 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2575 113),Z6927,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,Z7836,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1836 40),Z5607,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2668,Z7000,Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3860,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R Z5003 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u103 Z2019 103),(R Z5799 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4280 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,Z5148,Z1383,Z1383⟩,⟨Z2230,(R Z6706 u116 116),Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z7283,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5429,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2382,Z6847,Z2382,Z2382⟩,⟨(R u127 Z3291 127),(R Z7630 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R u20 Z924 20),(R (R Z4937 u76 76) u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1896,Z5660,Z1896,Z1896⟩,⟨Z2762,Z7030,Z2762,Z2762⟩⟩,⟨⟨Z250,Z3886,Z250,Z250⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5026 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨Z2986,Z7178,Z2986,Z2986⟩⟩,⟨⟨Z472,Z4400,Z472,Z472⟩,⟨(R u28 Z1404 28),Z5192,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u48 Z2254 48),Z6732,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3194,(R Z7359 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z709 94),(R Z4752 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1723,(R Z5492 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2526 113),Z6879,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z7759,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z4957 u76 76),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1931,Z5716,Z1931,Z1931⟩,⟨(R Z2801 u86 86),Z7052,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z288,(R Z4062 u76 76),Z288,Z288⟩,⟨Z1282,(R Z5055 u76 76),Z1282,Z1282⟩,⟨Z2142,Z6182,Z2142,Z2142⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨(R Z1471 u30 30),(R Z5351 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2318 u47 47),Z6760,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3220,Z7422,Z3220,Z3220⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4799,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1763 u106 106),Z5536,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2543 49),Z6904,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z7803,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R Z4981 u76 76),Z1075,Z1075⟩,⟨Z1957,(R Z5754 u106 106),Z1957,Z1957⟩,⟨Z2859,Z7102,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z4100 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1319 94),Z5100,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2159,Z6290,Z2159,Z2159⟩,⟨Z3071,Z7255,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z585 28),(R Z4596 u106 106),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u94 Z1539 94),(R (R Z5383 u86 86) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u48 Z2349 48),(R Z6790 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3254 127),(R Z7487 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4842 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨Z2594,Z6937,Z2594,Z2594⟩,⟨Z3538,(R Z7840 u116 116),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z876 20),(R (R Z4905 u76 76) u86 86),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1848,(R Z5618 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2719 49),Z7008,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R Z5009 u76 76),Z1167,Z1167⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5810,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u113 Z2952 113),Z7163,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4316,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),Z5156,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2238 u111 111),Z6716,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3151 127),(R Z7287 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4737 u76 76),Z689,Z689⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5436 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6855,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7738 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R Z4941 u76 76) u86 86),Z961,Z961⟩,⟨Z1905,(R Z5673 u106 106),Z1905,Z1905⟩,⟨Z2769,(R Z7034 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z263,Z3996,Z263,Z263⟩,⟨Z1241,(R (R Z5037 u76 76) u106 106),Z1241,Z1241⟩,⟨Z2109,Z5990,Z2109,Z2109⟩,⟨Z2991,Z7184,Z2991,Z2991⟩⟩,⟨⟨Z482,Z4415,Z482,Z482⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5330 u86 86),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u48 Z2261 48),Z6742,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3201 u30 30),(R Z7374 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4761 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1734,Z5510,Z1734,Z1734⟩,⟨(R u113 Z2530 113),Z6883,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R Z7763 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4964 u76 76),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨(R u40 Z1935 40),Z5724,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2805 u86 86),Z7063,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4072 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1287,(R Z5076 u86 86),Z1287,Z1287⟩,⟨Z2146,Z6210,Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z7221,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1481 94),(R (R Z5366 u86 86) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2328,Z6764,Z2328,Z2328⟩,⟨Z3224,(R Z7458 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),Z4815,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u39 39),(R Z5544 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2547 49),Z6911,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7813,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1095,(R Z4986 u76 76),Z1095,Z1095⟩,⟨Z1967,Z5759,Z1967,Z1967⟩,⟨(R u40 Z2871 40),Z7106,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4120 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1323,Z5113,Z1323,Z1323⟩,⟨(R Z2210 u47 47),Z6430,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u28 Z3087 28),(R Z7262 u116 116),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4656 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5397 u86 86) u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2354,Z6813,Z2354,Z2354⟩,⟨(R u127 Z3261 127),Z7601,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4859,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1824 40),Z5584,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2610 49),(R Z6943 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7844,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4909 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5632 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2733 113),Z7015,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1216 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2043 40),(R Z5840 u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2958 113),(R Z7167 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5164,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R u48 Z2243 48),Z6723,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3162 127),(R Z7291 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4741 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6871 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3318,Z7744,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z4946 u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R Z5690 u106 106),Z1922,Z1922⟩,⟨Z2781,Z7038,Z2781,Z2781⟩⟩,⟨⟨Z271,Z4016,Z271,Z271⟩,⟨Z1262,(R Z5042 u76 76),Z1262,Z1262⟩,⟨(R Z2133 u106 106),Z6038,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3004,Z7189,Z3004,Z3004⟩⟩,⟨⟨Z491,Z4424,Z491,Z491⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5338 u86 86),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6747,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u94 Z3210 94),Z7391,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z719,(R Z4785 u86 86),Z719,Z719⟩,⟨Z1750,Z5515,Z1750,Z1750⟩,⟨(R u113 Z2534 113),Z6891,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7767 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,(R Z4969 u76 76),Z1046,Z1046⟩,⟨(R u40 Z1939 40),(R Z5736 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2837 127),Z7069,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4080 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1292 28),(R (R Z5081 u86 86) u106 106),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2150,Z6225,Z2150,Z2150⟩,⟨(R u127 Z3050 127),Z7225,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4516,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5372 u86 86),Z1499,Z1499⟩,⟨Z2339,Z6775,Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z7478,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4820,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u103 Z1797 103),Z5556,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2551 49),Z6915,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7817,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3830,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4991 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z1971 u104 104),(R Z5771 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u88 Z2900 88),Z7133,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z390,Z4136,Z390,Z390⟩,⟨(R u94 Z1333 94),Z5125,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2215 u47 47),Z6566,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3109,(R Z7269 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z646 79),(R Z4672 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5402 u86 86) u106 106),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u48 Z2360 48),Z6817,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3266 63),(R Z7620 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4867,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,Z5595,Z1828,Z1828⟩,⟨(R u113 Z2635 113),Z6970,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7848,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨(R u20 Z2665 20),Z6997,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R Z189 u76 76),Z3848,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1153 u24 24),(R Z5000 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1976 u104 104),Z5787,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2920 49),(R Z7142 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨(R u28 Z1345 28),Z5145,(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2224,(R Z6678 u116 116),Z2224,Z2224⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7280 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4708,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2365,Z6844,Z2365,Z2365⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7627 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z4918 u76 76),Z917,Z917⟩,⟨Z1880,Z5650,Z1880,Z1880⟩,⟨Z2750,Z7027,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5022 u76 76) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z2049 40),(R Z5850 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2978,Z7172,Z2978,Z2978⟩⟩,⟨⟨Z459,Z4370,Z459,Z459⟩,⟨(R u28 Z1401 28),Z5184,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2251,Z6729,Z2251,Z2251⟩,⟨Z3175,Z7331,Z3175,Z3175⟩⟩,⟨⟨Z706,(R Z4748 u76 76),Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),Z6876,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7756 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z4952 u76 76),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u40 Z1928 40),Z5711,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2793,Z7049,Z2793,Z2793⟩⟩,⟨⟨Z282,Z4048,Z282,Z282⟩,⟨Z1274,(R Z5049 u76 76),Z1274,Z1274⟩,⟨Z2139,Z6150,Z2139,Z2139⟩,⟨(R Z3015 u106 106),Z7198,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4446,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1468 u30 30),(R Z5347 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2300,Z6756,Z2300,Z2300⟩,⟨(R u94 Z3216 94),Z7397,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4796 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1760 u106 106),Z5532,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2540 113),Z6899,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7794 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R Z4977 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z5750,Z1944,Z1944⟩,⟨(R u127 (R u103 Z2849 103) 127),Z7081,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R (R Z4094 u76 76) u106 106),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u28 Z1303 28),(R Z5087 u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2155,Z6254,Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z7252,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u28 Z579 28),Z4582,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u94 Z1533 94),(R Z5379 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2345 u111 111),Z6784,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3250 127),Z7484,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4827,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1815,(R Z5570 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2576 113),(R Z6929 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3533,(R Z7837 u116 116),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4897,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1837 40),Z5608,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2706 49),Z7004,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3861,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u103 Z2022 103),(R Z5800 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2943 113),(R Z7160 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4288 u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,(R Z5150 u106 106),Z1387,Z1387⟩,⟨Z2235,Z6713,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z7284 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5431,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2383,Z6851,Z2383,Z2383⟩,⟨(R u127 Z3292 127),(R Z7631 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4938 u76 76) u86 86),Z934,Z934⟩,⟨(R u103 Z1899 103),Z5661,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2764,(R Z7031 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z259,Z3980,Z259,Z259⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5027 u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2084,Z5862,Z2084,Z2084⟩,⟨Z2988,Z7179,Z2988,Z2988⟩⟩,⟨⟨Z475,Z4404,Z475,Z475⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5320 u86 86) u106 106),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u48 Z2255 48),Z6733,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3198,Z7360,Z3198,Z3198⟩⟩,⟨⟨(R u94 Z711 94),Z4754,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1729,(R Z5493 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2527 113),Z6880,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7760 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z4959 u76 76) u106 106),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1932,(R Z5718 u106 106),Z1932,Z1932⟩,⟨(R Z2802 u86 86),Z7055,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4066 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1283,(R Z5056 u76 76),Z1283,Z1283⟩,⟨Z2143,Z6194,Z2143,Z2143⟩,⟨(R u63 Z3019 63),Z7217,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4468,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1478 94),(R Z5360 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2319 u47 47),(R Z6761 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u94 Z3221 94),Z7444,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4806 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5539,Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6907,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7809 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1082,(R Z4982 u76 76),Z1082,Z1082⟩,⟨Z1958,Z5755,Z1958,Z1958⟩,⟨Z2860,Z7103,Z2860,Z2860⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4104 u76 76),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u94 Z1320 94),Z5102,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2162,Z6314,Z2162,Z2162⟩,⟨(R u28 Z3080 28),Z7256,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z587,Z4604,Z587,Z587⟩,⟨(R u94 Z1542 94),(R Z5387 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u48 Z2350 48),Z6791,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3256 127),Z7488,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4849,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,Z5578,Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6940,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R Z7841 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z877 20),(R Z4906 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1853,Z5622,Z1853,Z1853⟩,⟨(R u113 Z2727 113),Z7012,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R Z5010 u76 76),Z1171,Z1171⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5814,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u113 Z2953 113),(R Z7164 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1392 u92 92),(R Z5158 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2240 u111 111),Z6718,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3152 127),Z7288,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4738 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5442,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6860 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3299 127),Z7739,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z4942 u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1906,Z5678,Z1906,Z1906⟩,⟨Z2773,(R Z7035 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z264,Z4000,Z264,Z264⟩,⟨Z1242,(R (R Z5039 u76 76) u106 106),Z1242,Z1242⟩,⟨Z2122,Z6010,Z2122,Z2122⟩,⟨Z2992,(R Z7185 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z483,Z4416,Z483,Z483⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5331 u86 86),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2266,Z6743,Z2266,Z2266⟩,⟨(R Z3203 u30 30),(R Z7385 u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z715,Z4763,Z715,Z715⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R u113 Z2531 113),Z6884,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z7764,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨Z1023,(R Z4966 u76 76),Z1023,Z1023⟩,⟨(R u40 Z1936 40),(R Z5732 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2806,(R Z7065 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R Z298 u86 86),(R Z4074 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1288,(R Z5077 u86 86),Z1288,Z1288⟩,⟨Z2147,Z6214,Z2147,Z2147⟩,⟨(R u63 Z3037 63),Z7222,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4504,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1482 94),(R Z5368 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2329,Z6769,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z7459,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4816,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u39 39),Z5548,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2548 49),Z6912,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7814,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3826,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4988 u76 76),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z1968,Z5760,Z1968,Z1968⟩,⟨(R u40 Z2876 40),Z7128,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4126 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1324,Z5116,Z1324,Z1324⟩,⟨(R Z2211 u47 47),Z6446,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u28 Z3091 28),Z7263,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4661 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1549 94),(R (R Z5398 u86 86) u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2355,Z6814,Z2355,Z2355⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7603,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4861 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1825 40),Z5585,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2632 113),Z6945,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,Z7845,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4910 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1868 u116 116),(R Z5635 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2738 113),Z7022,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1217 88),(R Z5015 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5841 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2961,Z7168,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R Z4344 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1397 28),(R Z5173 u106 106),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,⟨(R u127 Z3163 127),Z7292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4742 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5464,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6872,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3320,(R Z7745 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z4947 u76 76) u86 86),Z969,Z969⟩,⟨Z1924,Z5705,Z1924,Z1924⟩,⟨Z2782,Z7040,Z2782,Z2782⟩⟩,⟨⟨Z272,(R Z4024 u106 106),Z272,Z272⟩,⟨Z1264,(R Z5044 u76 76),Z1264,Z1264⟩,⟨(R Z2134 u106 106),Z6082,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3006,Z7192,Z3006,Z3006⟩⟩,⟨⟨Z502,Z4426,Z502,Z502⟩,⟨(R u28 Z1413 28),(R Z5339 u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6748,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3211,(R Z7392 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z726 15),(R Z4787 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1751,Z5518,Z1751,Z1751⟩,⟨(R u113 Z2535 113),Z6895,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z7768,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1048,(R Z4970 u76 76),Z1048,Z1048⟩,⟨(R u40 Z1940 40),(R Z5737 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 (R u103 Z2840 103) 127),Z7077,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4082 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1296,(R Z5082 u86 86),Z1296,Z1296⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨(R u127 Z3051 127),Z7226,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4530,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1527 94),(R Z5373 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2340,(R Z6776 u116 116),Z2340,Z2340⟩,⟨(R u63 Z3238 63),Z7479,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4821,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u103 Z1798 103),Z5557,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2572 113),Z6916,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3525,Z7833,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3831,Z163,Z163⟩,⟨Z1129,(R Z4993 u76 76),Z1129,Z1129⟩,⟨(R Z1972 u104 104),(R Z5772 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7134 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 Z391 88),Z4140,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1334,Z5126,Z1334,Z1334⟩,⟨Z2217,Z6582,Z2217,Z2217⟩,⟨(R Z3118 u116 116),Z7270,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,(R Z5405 u86 86),Z1553,Z1553⟩,⟨(R u48 Z2361 48),Z6839,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7622,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4869 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1829 40),Z5596,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2636 113),Z6992,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R Z7849 u116 116),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1834,Z5605,Z1834,Z1834⟩,⟨(R u20 Z2666 20),(R Z6998 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1156 88),(R Z5001 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u103 Z2015 103),(R Z5796 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2921 49),Z7144,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4260 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨Z2225,Z6682,Z2225,Z2225⟩,⟨(R (R Z3123 u92 92) u116 116),Z7281,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z659 79),Z4724,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5418,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2366,(R Z6845 u116 116),Z2366,Z2366⟩,⟨(R u63 Z3273 63),Z7628,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),(R Z4919 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1893 u39 39),Z5652,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2753,(R Z7028 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5023 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5851 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2981,Z7173,Z2981,Z2981⟩⟩,⟨⟨Z460,Z4372,Z460,Z460⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5186,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2252,Z6730,Z2252,Z2252⟩,⟨Z3177,Z7356,Z3177,Z3177⟩⟩,⟨⟨(R u94 Z707 94),(R Z4749 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6877,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7757,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4953 u76 76),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1929,Z5714,Z1929,Z1929⟩,⟨Z2796,(R Z7050 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z284,(R (R Z4058 u76 76) u86 86),Z284,Z284⟩,⟨Z1277,(R Z5050 u76 76),Z1277,Z1277⟩,⟨Z2140,Z6170,Z2140,Z2140⟩,⟨(R Z3016 u106 106),(R Z7199 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4448,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1469 u30 30),(R Z5349 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2316 u47 47),Z6758,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3217,(R Z7420 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z733 15),(R Z4797 u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨Z2541,Z6900,Z2541,Z2541⟩,⟨Z3458,(R Z7795 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R Z4978 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1955,Z5751,Z1955,Z1955⟩,⟨(R u127 Z2850 127),Z7097,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4096 u76 76) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1304 28),Z5093,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2156,(R Z6282 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z7253,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,Z4584,Z580,Z580⟩,⟨(R u94 Z1536 94),(R Z5380 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2347 u111 111),Z6787,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3252 127),Z7485,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4831 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R Z5571 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2577 113),Z6930,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3534,Z7838,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z4901,Z864,Z864⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨(R u49 Z2707 49),(R Z7006 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z5006 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5801 u106 106),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u113 Z2946 113),Z7161,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1388 u92 92),Z5152,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2236 u111 111),Z6714,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3128 63),Z7285,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,(R (R Z4735 u76 76) u86 86),Z676,Z676⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨Z2384,(R Z6853 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3294 127),Z7632,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R (R Z4939 u76 76) u86 86),Z936,Z936⟩,⟨(R u103 Z1900 103),Z5663,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2767,Z7032,Z2767,Z2767⟩⟩,⟨⟨Z261,Z3993,Z261,Z261⟩,⟨Z1235,(R Z5028 u76 76),Z1235,Z1235⟩,⟨Z2107,Z5872,Z2107,Z2107⟩,⟨Z2989,Z7182,Z2989,Z2989⟩⟩,⟨⟨Z478,Z4413,Z478,Z478⟩,⟨(R u28 Z1406 28),(R Z5327 u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u48 Z2259 48),Z6738,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3199 u30 30),Z7361,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z712,Z4758,Z712,Z712⟩,⟨Z1730,Z5506,Z1730,Z1730⟩,⟨(R u113 Z2528 113),(R Z6881 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7761,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R Z4960 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1933,Z5722,Z1933,Z1933⟩,⟨(R Z2803 u86 86),Z7058,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z295,(R Z4068 u76 76),Z295,Z295⟩,⟨Z1285,(R Z5074 u86 86),Z1285,Z1285⟩,⟨Z2144,Z6198,Z2144,Z2144⟩,⟨(R u63 Z3023 63),Z7218,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4480,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1479 94),(R Z5363 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2326,Z6762,Z2326,Z2326⟩,⟨(R u94 Z3222 94),(R Z7450 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4813,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,Z5540,Z1774,Z1774⟩,⟨(R u49 Z2545 49),Z6908,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,Z7811,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,(R (R Z4984 u76 76) u106 106),Z1083,Z1083⟩,⟨Z1959,Z5756,Z1959,Z1959⟩,⟨(R u40 Z2862 40),(R Z7104 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4114 u76 76),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u94 Z1321 94),(R Z5108 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨Z3085,Z7260,Z3085,Z3085⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u94 Z1545 94),(R Z5388 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u48 Z2351 48),Z6808,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3257 127),(R Z7594 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4856,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z6941,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,Z7842,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z889,(R Z4907 u76 76),Z889,Z889⟩,⟨Z1859,Z5623,Z1859,Z1859⟩,⟨(R u113 Z2731 113),(R Z7013 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R Z5011 u76 76),Z1174,Z1174⟩,⟨(R (R u103 Z2029 103) u111 111),Z5816,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2955 113),Z7165,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4320,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5162,Z1393,Z1393⟩,⟨(R Z2241 u111 111),Z6721,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3153 127),Z7289,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,(R Z4739 u76 76),Z693,Z693⟩,⟨Z1659,(R Z5447 u106 106),Z1659,Z1659⟩,⟨(R (R Z2397 u106 106) u112 112),Z6861,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3316 u112 112),Z7740,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R (R Z4943 u76 76) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u103 Z1912 103),Z5679,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨Z2776,Z7036,Z2776,Z2776⟩⟩,⟨⟨Z267,Z4004,Z267,Z267⟩,⟨Z1259,(R (R Z5040 u76 76) u106 106),Z1259,Z1259⟩,⟨(R Z2130 u106 106),(R Z6018 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2995,Z7186,Z2995,Z2995⟩⟩,⟨⟨Z484,Z4420,Z484,Z484⟩,⟨(R u28 Z1410 28),(R (R Z5333 u86 86) u106 106),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2276,(R Z6745 u116 116),Z2276,Z2276⟩,⟨Z3208,Z7387,Z3208,Z3208⟩⟩,⟨⟨(R u94 Z716 94),Z4765,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1736,Z5512,Z1736,Z1736⟩,⟨(R u113 Z2532 113),Z6886,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7765,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z1025,(R Z4967 u76 76),Z1025,Z1025⟩,⟨(R u40 Z1937 40),(R Z5733 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2815 63),Z7066,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4076 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u28 Z1290 28),(R Z5078 u86 86),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2148,Z6218,Z2148,Z2148⟩,⟨(R u127 Z3045 127),Z7223,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5370 u86 86),Z1490,Z1490⟩,⟨Z2330,Z6773,Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z7467,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4817,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5549,Z1789,Z1789⟩,⟨(R u49 Z2549 49),Z6913,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7815 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3827,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4989 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z1969,(R Z5768 u106 106),Z1969,Z1969⟩,⟨(R Z2881 u24 24),Z7131,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4128 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1331 94),Z5118,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2212 u47 47),(R Z6558 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3092,Z7264,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z634 15),(R Z4664 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5400 u86 86) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2358,(R Z6815 u116 116),Z2358,Z2358⟩,⟨Z3264,Z7604,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),Z4865,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1826,Z5586,Z1826,Z1826⟩,⟨(R u113 Z2633 113),Z6966,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R Z7846 u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4912 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5636 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2739 113),Z7023,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),(R Z5018 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5842 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2965,Z7169,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1398 28),(R Z5175 u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u48 Z2247 48),Z6726,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3164 127),(R Z7304 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,(R (R Z4744 u76 76) u106 106),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5466 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6873,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3321,Z7746,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z4949 u76 76) u86 86),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u40 Z1925 40),Z5706,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2787,Z7043,Z2787,Z2787⟩⟩,⟨⟨Z273,Z4028,Z273,Z273⟩,⟨Z1265,(R Z5045 u76 76),Z1265,Z1265⟩,⟨Z2135,(R Z6090 u116 116),Z2135,Z2135⟩,⟨(R Z3012 u106 106),Z7193,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4428,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5340 u86 86),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6749,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u94 Z3212 94),Z7394,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4789 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨(R u113 Z2536 113),Z6896,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z7787,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z4972 u76 76) u106 106),Z1063,Z1063⟩,⟨Z1941,Z5741,Z1941,Z1941⟩,⟨(R u127 Z2841 127),Z7078,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4084 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1297,(R Z5083 u86 86),Z1297,Z1297⟩,⟨Z2152,Z6230,Z2152,Z2152⟩,⟨(R u127 Z3056 127),Z7248,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4544,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1529 94),(R (R Z5375 u86 86) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2342 u111 111),Z6777,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7480 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4823,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,Z5558,Z1799,Z1799⟩,⟨(R u113 Z2573 113),Z6917,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3527,(R Z7834 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z174,Z3832,Z174,Z174⟩,⟨Z1141,(R (R Z4995 u76 76) u106 106),Z1141,Z1141⟩,⟨(R Z1973 u104 104),(R Z5773 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2912,Z7135,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z393 88),Z4154,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1338 u92 92),Z5136,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2218,Z6610,Z2218,Z2218⟩,⟨(R (R Z3119 u92 92) u116 116),Z7271,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4684,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5411 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2362 48),Z6840,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3268 63),(R Z7624 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4873,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1830 40),Z5598,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2645 u116 116),Z6993,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3595,(R Z7850 u116 116),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1835 40),Z5606,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u20 Z2667 20),Z6999,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3858,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R Z5002 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u103 Z2016 103),(R Z5797 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2932 49),Z7158,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4262 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,Z5147,Z1382,Z1382⟩,⟨Z2229,Z6686,Z2229,Z2229⟩,⟨Z3124,Z7282,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4728,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,Z6846,Z2367,Z2367⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7629,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z923 20),(R Z4920 u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1894 u39 39),Z5654,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2755,Z7029,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5024 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5852 u106 106),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2984,Z7175,Z2984,Z2984⟩⟩,⟨⟨Z471,(R Z4396 u106 106),Z471,Z471⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5190,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u48 Z2253 48),Z6731,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,Z7357,Z3182,Z3182⟩⟩,⟨⟨Z708,(R Z4750 u76 76),Z708,Z708⟩,⟨Z1712,(R Z5491 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R Z6878 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7758,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z4954 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1930,Z5715,Z1930,Z1930⟩,⟨Z2800,Z7051,Z2800,Z2800⟩⟩,⟨⟨Z286,(R (R Z4060 u76 76) u86 86),Z286,Z286⟩,⟨Z1280,(R Z5054 u76 76),Z1280,Z1280⟩,⟨Z2141,Z6174,Z2141,Z2141⟩,⟨(R Z3017 u106 106),Z7200,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4464,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5350 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2317 u47 47),Z6759,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u94 Z3218 94),Z7421,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4798 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1762 u106 106),(R Z5535 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2542 49),Z6901,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,Z7796,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R Z4980 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1956,Z5752,Z1956,Z1956⟩,⟨(R u127 (R u103 Z2852 103) 127),Z7101,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4098 u76 76),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1308,(R Z5095 u106 106),Z1308,Z1308⟩,⟨Z2157,Z6286,Z2157,Z2157⟩,⟨Z3068,(R Z7254 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u28 Z581 28),(R Z4593 u106 106),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u94 Z1538 94),(R Z5381 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2348,Z6788,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z7486 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4836,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1819 40),Z5574,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2593 u116 116),Z6936,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3536,Z7839,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z875 20),Z4902,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1846,Z5616,Z1846,Z1846⟩,⟨(R u49 Z2717 49),Z7007,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),(R Z5007 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5805,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u113 Z2947 113),Z7162,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4306 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1389 u92 92),Z5154,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2237 u111 111),Z6715,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3140 63),Z7286,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,(R Z4736 u76 76),Z682,Z682⟩,⟨(R (R Z1630 u24 24) u30 30),Z5434,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2394,Z6854,Z2394,Z2394⟩,⟨(R u127 Z3295 127),Z7736,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R (R Z4940 u76 76) u86 86),Z960,Z960⟩,⟨(R u103 Z1901 103),Z5669,(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨Z2768,Z7033,Z2768,Z2768⟩⟩,⟨⟨Z262,Z3995,Z262,Z262⟩,⟨Z1236,(R (R Z5036 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2108,Z5962,Z2108,Z2108⟩,⟨Z2990,Z7183,Z2990,Z2990⟩⟩,⟨⟨Z480,Z4414,Z480,Z480⟩,⟨(R u28 Z1407 28),(R Z5329 u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u48 Z2260 48),Z6739,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3200 u30 30),(R Z7367 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),Z4759,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1733,Z5509,Z1733,Z1733⟩,⟨(R u113 Z2529 113),(R Z6882 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,Z7762,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z4963 u76 76),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1934,Z5723,Z1934,Z1934⟩,⟨(R Z2804 u86 86),Z7062,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4070 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1286,(R Z5075 u86 86),Z1286,Z1286⟩,⟨Z2145,Z6202,Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z7219,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4490,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1480 94),(R Z5364 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2327,Z6763,Z2327,Z2327⟩,⟨(R u94 Z3223 94),Z7451,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4814,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u39 39),Z5542,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2546 49),Z6909,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7812 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,(R Z4985 u76 76),Z1086,Z1086⟩,⟨Z1960,Z5758,Z1960,Z1960⟩,⟨(R u40 Z2865 40),Z7105,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z353,(R Z4116 u76 76),Z353,Z353⟩,⟨Z1322,Z5112,Z1322,Z1322⟩,⟨Z2191,Z6410,Z2191,Z2191⟩,⟨(R u28 Z3086 28),Z7261,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4652 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5389 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u48 Z2352 48),Z6812,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),Z7596,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4857,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1823 40),Z5580,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2607 49),Z6942,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3542,(R Z7843 u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,(R Z4908 u76 76),Z910,Z910⟩,⟨(R (R Z1865 u104 104) u116 116),Z5624,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z7014,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R Z5012 u76 76),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5838 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2956 113),Z7166,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1395 28),Z5163,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2242,Z6722,Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z7290 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4740 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2399 u106 106),Z6862,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3317,Z7743,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u103 Z1913 103),(R Z5688 u106 106),(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨Z2778,Z7037,Z2778,Z2778⟩⟩,⟨⟨Z270,Z4008,Z270,Z270⟩,⟨Z1260,(R (R Z5041 u76 76) u106 106),Z1260,Z1260⟩,⟨(R Z2131 u106 106),Z6034,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,Z7187,Z3002,Z3002⟩⟩,⟨⟨Z485,Z4422,Z485,Z485⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z5337 u86 86),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6746,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3209,(R Z7389 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u94 Z717 94),Z4766,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1737,(R Z5514 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2533 113),Z6888,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7766 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,(R Z4968 u76 76),Z1027,Z1027⟩,⟨(R u40 Z1938 40),(R Z5735 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2834 127),Z7067,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,(R Z4078 u76 76),Z300,Z300⟩,⟨(R u28 Z1291 28),(R Z5079 u86 86),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2149,(R Z6222 u116 116),Z2149,Z2149⟩,⟨(R u127 Z3049 127),(R Z7224 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R Z5371 u86 86),Z1493,Z1493⟩,⟨Z2338,Z6774,Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7476 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4819 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u103 Z1796 103),(R Z5552 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2550 49),(R Z6914 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,(R Z7816 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3829,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4990 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1970,(R Z5769 u106 106),Z1970,Z1970⟩,⟨(R u88 Z2889 88),Z7132,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z385 88),Z4132,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1332 94),Z5124,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2214 u47 47),Z6565,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3100,Z7267,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z645 79),(R Z4668 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5401 u86 86) u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u48 Z2359 48),Z6816,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3265 63),Z7611,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4866,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1827,Z5589,Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R Z6968 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7847 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u84 84),(R (R Z4914 u76 76) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5637 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z7024 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),(R Z5019 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5844 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2971,(R Z7170 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z452 65),Z4362,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5176 u106 106),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u48 Z2248 48),Z6727,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3165 127),Z7328,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4745 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6874,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z7754,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R (R Z4950 u76 76) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u40 Z1926 40),Z5708,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2790,Z7047,Z2790,Z2790⟩⟩,⟨⟨Z275,Z4032,Z275,Z275⟩,⟨Z1268,(R Z5046 u76 76),Z1268,Z1268⟩,⟨Z2137,Z6102,Z2137,Z2137⟩,⟨Z3013,Z7196,Z3013,Z3013⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4442 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,(R Z5341 u86 86),Z1447,Z1447⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6751,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3214,(R Z7395 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),(R Z4790 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1757,Z5529,Z1757,Z1757⟩,⟨(R u113 Z2537 113),Z6897,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z7788 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R Z4973 u76 76),Z1064,Z1064⟩,⟨Z1942,Z5744,Z1942,Z1942⟩,⟨(R u127 (R u103 Z2846 103) 127),(R Z7079 u116 116),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4086 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,(R Z5085 u86 86),Z1298,Z1298⟩,⟨Z2153,Z6234,Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z7249,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u28 Z568 28),Z4548,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u94 Z1530 94),(R Z5376 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2343 u111 111),Z6778,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3248 127),Z7481,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4824,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u103 Z1808 103),(R Z5567 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2574 113),Z6922,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3528,Z7835,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z180,Z3842,Z180,Z180⟩,⟨(R Z1150 u24 24),(R Z4996 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1974 u104 104),Z5777,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2914 49),Z7136,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4164 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1341,Z5139,Z1341,Z1341⟩,⟨Z2219,Z6654,Z2219,Z2219⟩,⟨(R Z3120 u92 92),Z7278,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2363 48),Z6842,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3269 63),Z7625,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4874,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1831 40),Z5599,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u20 Z2654 20),Z6995,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3596,Z7851,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30691 ok30691)
