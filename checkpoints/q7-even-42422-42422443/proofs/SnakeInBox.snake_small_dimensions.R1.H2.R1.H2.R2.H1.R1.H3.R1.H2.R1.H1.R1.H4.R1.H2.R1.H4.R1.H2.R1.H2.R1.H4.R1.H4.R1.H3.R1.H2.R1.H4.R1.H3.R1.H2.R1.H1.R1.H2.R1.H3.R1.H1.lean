import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s28962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 57349) (lf 57349)) (node (lf 1008911880453062800) (lf 136349911810076) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99739700883462732043010058) (lf 9298167937122211463254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 8117369114535909539860) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3473761) (lf 5033517067) (lf 5033517067)) (node (lf 1581231) (lf 131953073193006) (lf 1581231) (lf 1581231)) (node (lf 12618104422856248573974) (lf 909817291058266148) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 828755793951522858) (lf 16712130803) (lf 16712130803))) (node (node (lf 82814444134824463330082835) (lf 10469531676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 123159664394326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585337444088922144) (lf 1062972121699680338) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719085) (lf 127556905664586) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569883) (lf 7379400270195359711248) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 963870381587398710) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044872) (lf 909801896486076424) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3285391))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 8855256896282189807644) (lf 12148056197) (lf 12148056197)) (node (lf 12249124504285601153036) (lf 1004413776705437704) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 8707809040083765051412) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 109963377180726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 1004411579963850794) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 1062947375842558002) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312389) (lf 12886237248) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 8264952088618760306734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 1099000919389798492) (lf 1990887) (lf 1990887)) (lf 974911)) (node (node (lf 720662262378037388) (lf 138548129792016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 70922862567457) (lf 963875879145537600) (lf 70922862567457) (lf 70922862567457)) (node (lf 7315742763) (lf 127552476479496) (lf 7315742763) (lf 7315742763)) (lf 3440913))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 7600959364060951412764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 1004413776973873164) (lf 15101190289) (lf 15101190289)) (node (lf 68727597867109) (lf 9002812838871671652388) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 136351925076026) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057741) (lf 14966784056) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056315) (lf 909828284765143096) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 16643981347) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 8264979113515059462196) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638241445) (lf 6124985639985762959368) (lf 15638241445) (lf 15638241445)) (lf 1958111)) (node (node (lf 1319067) (lf 900799095412162576) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 927851479636213832) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 8117396131735627300876) (lf 68727060930661) (lf 68727060930661)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 15906201765) (lf 8855401011470265925660) (lf 15906201765) (lf 15906201765)) (node (lf 14430134419) (lf 909808494965243924) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 127554355527716) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224996691971768328) (lf 3408255) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 131954818023496) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103322218653) (lf 1004423676470984774) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 1044946171204288572) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 1080963977066709046) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 1080962874132234292) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831)) (lf 17249050849)) (node (node (lf 270365) (lf 9298140877041540218896) (lf 270365) (lf 270365)) (node (lf 1035941177416278150) (lf 1135026961187029068) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211023) (lf 7453223277486374420500) (lf 7584211023) (lf 7584211023)) (lf 3326245)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 352291) (lf 9297942725255005323292) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 9298167939321234718810) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 828743699323617300) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 1974465) (lf 102266661453876) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 11006631972) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1044928579018129450) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 123159932829786) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 15570821224) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606975724) (lf 129756465823826) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51131384569877) (lf 98965710602256) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227950108) (lf 864793388137316410) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 136905372803301) (lf 7453376393276635529224) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199943) (lf 7379535384781250838556) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339945998) (lf 14966390792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 134150351650836) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 3408241) (lf 10537246859) (lf 10537246859)) (node (lf 102816485367955) (lf 119858981978166) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 14966669354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 9002902918560800620594) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 622627) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7600923345159537033262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 6051162634893771505672) (lf 1990819) (lf 1990819)) (lf 2105595)) (node (node (lf 990878240020267148) (lf 810727102864588816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601568) (lf 1116998268757835840) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 6051198665889813790732) (lf 15906726091) (lf 15906726091)) (lf 3490067))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 9298059818845317169180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159128375440) (lf 1004423672578670604) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724936103172250681396) (lf 909817289648865316) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706443) (lf 3506553) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 113262583201856) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861196) (lf 122609640030268) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8255332411) (lf 1062950674377441336) (lf 8255332411) (lf 8255332411))) (node (node (lf 2214764553) (lf 16912769148) (lf 2214764553) (lf 2214764553)) (node (lf 1116998273120780468) (lf 864790089602433076) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2007269) (lf 666607515668217864) (lf 2007269) (lf 2007269)) (lf 8658067577)) (node (node (lf 1826977) (lf 9150485859658302554128) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 8265105225299742343240) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590604) (lf 1044912086343712780) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3522845))) (node (node (node (lf 4899086345) (lf 3473755) (lf 4899086345) (lf 4899086345)) (node (lf 15906152589) (lf 9150593952646429409308) (lf 15906152589) (lf 15906152589)) (node (lf 1810643) (lf 12819005460) (lf 1810643) (lf 1810643)) (node (lf 16980549813) (lf 8707908128071660404772) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 14362001484) (lf 101716973740181) (lf 101716973740181)) (node (lf 778331) (lf 13556768842) (lf 778331) (lf 778331)) (node (lf 70926889558077) (lf 15838576700) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550643867) (lf 105564055633984) (lf 12550643867) (lf 12550643867)) (node (lf 855786745484361882) (lf 8855401024664405458996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927)) (lf 17249018049)) (node (node (lf 270353) (lf 95667980976156) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 1135039055815114828) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 9002749779680795328532) (lf 16175194347) (lf 16175194347)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 810733699934355484) (lf 1400995) (lf 1400995)) (node (lf 128657491845258) (lf 9298276029010826690656) (lf 128657491845258) (lf 128657491845258)) (node (lf 1974511) (lf 909808493555843092) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 3342691) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 113261777895476) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553853078) (lf 1062972118612672548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 134151828045866) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 15839256684) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 129757942218856) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736280084) (lf 109960827043856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 9298023806540972556346) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 111059801817096) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457287))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 864776895462899740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 738667311078342668) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 93469494558756) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 3506545) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 115460666966066) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 712727) (lf 14362632278) (lf 712727) (lf 712727)) (node (lf 66524279136309) (lf 9150512897748741242926) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 7305541231908302716936) (lf 7852597349) (lf 7852597349)) (lf 2105535)) (node (node (lf 778273) (lf 7379535378184181071888) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 9298122889031309770816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 81373255860236) (lf 16846250187) (lf 16846250187)) (lf 3293461))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 15772115115) (lf 1008892084881031196) (lf 15772115115) (lf 15772115115)) (node (lf 131956429357200) (lf 747678908379611156) (lf 131956429357200) (lf 131956429357200)) (node (lf 139104933028083) (lf 1062939679261163556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 131954281152576) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101305051) (lf 127550328922172) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 115461069619256) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038684136980500) (lf 98961147322420) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 136352328261812) (lf 8855301945472603127860) (lf 136352328261812) (lf 136352328261812)) (node (lf 7986815079) (lf 81372987424776) (lf 7986815079) (lf 7986815079)) (lf 8658034801)) (node (node (lf 1826971) (lf 1008885487811264528) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1008919572671742028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 120955675049996) (lf 139104396091621) (lf 139104396091621)) (lf 3473695))) (node (node (node (lf 109960827576454) (lf 3244381) (lf 109960827576454) (lf 109960827576454)) (node (lf 61026049810471) (lf 102266258800686) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400341) (lf 1004423673115541524) (lf 16443400341) (lf 16443400341)) (node (lf 8121147495) (lf 97867675353126) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 819744752043212816) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 16643981388) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 1062972121162809418) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 1062977062656868412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 1008911880586788928) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 8855446060660679245876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642343) (lf 93467615510536) (lf 66528037642343) (lf 66528037642343)) (lf 9482761497348356702400)) (node (node (lf 6509830161) (lf 105563585773596) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 8265123242996786741326) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 7453250299084138692628) (lf 16040943791) (lf 16040943791)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 1315106070263537698) (lf 8855247889082935050268) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 59928551710733) (lf 666607518017028104) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974509) (lf 9002902902068126203924) (lf 1974509) (lf 1974509))) (node (node (lf 15944059559947) (lf 3309929) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 131953475846196) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 14966636582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 9002839868166017318962) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 12080144436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 138554572243056) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 16375513183) (lf 1925349) (lf 1925349)) (lf 1007735)) (node (node (lf 121506572230797) (lf 119856431841296) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 9298167921729048674362) (lf 1564859) (lf 1564859)) (node (lf 1117024664621449416) (lf 8560235080896750436360) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 8265006121918684200988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101190345) (lf 828739303625916428) (lf 15101190345) (lf 15101190345)) (node (lf 9224480056519836713138) (lf 7453286336677250744356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 3228021) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 113262180548666) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 101161445589048) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 129754318340146) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 15033172035) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 9297978767246163886132) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564517) (lf 8117197971152999383048) (lf 7852564517) (lf 7852564517)) (lf 2056383)) (node (node (lf 778263) (lf 8265006115321614434320) (lf 778263) (lf 778263)) (node (lf 1876169) (lf 8855446067257749012544) (lf 1876169) (lf 1876169)) (node (lf 1941613) (lf 93467883945996) (lf 1941613) (lf 1941613)) (lf 3473689))) (node (node (node (lf 11208417415) (lf 3293523) (lf 11208417415) (lf 11208417415)) (node (lf 1400997) (lf 7896134290838605381660) (lf 1400997) (lf 1400997)) (node (lf 12470404365078690807826) (lf 828743701672427540) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662517) (lf 111061680865316) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 113263120072776) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853149) (lf 1004413780866187334) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 927840484519936052) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 9002677715489687502856) (lf 6912794663) (lf 6912794663)) (lf 8657969217)) (node (node (lf 1564815) (lf 8265105194513416765456) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 1135024762163740748) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399416036) (lf 6567779561946705330196) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195173))) (node (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 113261375242286) (lf 11745452199) (lf 11745452199)) (node (lf 2007189) (lf 765702102982148132) (lf 2007189) (lf 2007189)) (node (lf 7986896951) (lf 108862791794726) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570224147) (lf 927831143100301328) (lf 5570224147) (lf 5570224147)) (node (lf 134702322458773) (lf 131955220676686) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585337444088922204) (lf 990907373118521426) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792889672121417788) (lf 127556637229126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 1117024659922944112) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 9297996782744185028662) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751488355205487820872) (lf 9002812823478508863496) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3219847)) (node (node (lf 15100813469) (lf 117658213859356) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 7305712375291212873748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359023))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 138548935098396) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 9298239994716249522262) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662171752) (lf 8560090972305744085012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 136351119769646) (lf 1433745) (lf 1433745)) (node (lf 103367511432038389123694614) (lf 1004413778584485924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 101166478721066) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 131955757547606) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17248821469) (lf 14765514844) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653533) (lf 129755928952906) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 702640711807500304) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 8855401025763917086774) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860028488) (lf 945830694041911304) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 9150404801462079504412) (lf 15369412773) (lf 15369412773)) (node (lf 1495254456089550860) (lf 945830694914506760) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 7852679219) (lf 120956211920916) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 3342701) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 12214435894) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139035) (lf 909820589593149482) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259417144) (lf 1098976173398392882) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12147990677) (lf 12885450816) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 9297969756748374245422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 1062977062656868447) (lf 1892515) (lf 1892515)) (lf 909407)) (node (node (lf 8117288054694580748428) (lf 7379481334988652527632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 981890277923455040) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7181262891) (lf 129751499767816) (lf 7181262891) (lf 7181262891)) (lf 3457297))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 7896107269240841109532) (lf 1400875) (lf 1400875)) (node (lf 16175079625) (lf 12818939916) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867061) (lf 828752495416639524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 138550948364346) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555702301) (lf 990893079467360312) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615731) (lf 12348522552) (lf 8389615731) (lf 8389615731))) (node (node (lf 963870385950048390) (lf 16644333688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 8855274923874838855732) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443613413) (lf 6272559592575707807752) (lf 16443613413) (lf 16443613413)) (lf 1958079)) (node (node (lf 1319063) (lf 7600959357463881646096) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 1080973869248512072) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 8560117989505461846028) (lf 68727060930637) (lf 68727060930637)) (lf 3440925))) (node (node (node (lf 1140924423) (lf 3539287) (lf 1140924423) (lf 1140924423)) (node (lf 1351821) (lf 9298122869240100470812) (lf 1351821) (lf 1351821)) (node (lf 16309248211) (lf 1004413777510744084) (lf 16309248211) (lf 16309248211)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 136352864600136) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353181) (lf 1062972120894373958) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 14093533244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 1135006070465986612) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911047) (lf 738665109706276872) (lf 16040911047) (lf 16040911047)) (lf 17249050817)) (node (node (lf 2214830097) (lf 9150593946049359642640) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575462789254) (lf 1080987063388209228) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584210991) (lf 90169885884436) (lf 7584210991) (lf 7584210991)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 417827) (lf 6862999529118679597084) (lf 417827) (lf 417827)) (node (lf 128657491869899) (lf 9298276025712291807322) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507192107241) (lf 101165002326036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 1974417) (lf 105565196386356) (lf 1974417) (lf 1974417)) (node (lf 1108007568553951430) (lf 14966620196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 111062083518506) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 131956025983066) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 15570108511) (lf 843877) (lf 843877)) (node (lf 1153060609606975708) (lf 127558113624156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 100065222246416) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900736126696718364) (lf 8265006138411358617658) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 136904835899593) (lf 108860778528776) (lf 136904835899593) (lf 136904835899593)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 8855274910680699322396) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 1044909887320743944) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 111830139851395719213236274) (lf 9003056024455457079316) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86321394720901) (lf 3441009) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213615283) (lf 123157516910646) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191345281055680184474) (lf 990885382885965866) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 111062620389426) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 188435) (lf 1335372) (lf 188435) (lf 188435)) (node (lf 1515577) (lf 9150449847353957941294) (lf 1515577) (lf 1515577)) (node (lf 1089999768121016482) (lf 6272523563778688778248) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 2105591)) (node (node (lf 990879889489035404) (lf 8264952072126085890064) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11806492703664705568800) (lf 1135012667535753280) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726059) (lf 6272559594774731063308) (lf 15906726059) (lf 15906726059)) (lf 3178773))) (node (node (node (lf 79187223900077411688054791) (lf 3359055) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10994736881380117200906) (lf 927827290380402716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131955221397648) (lf 1062972117002059788) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724918087124272316468) (lf 11006345252) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839366271999406604316) (lf 1564732) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8255135803) (lf 1098979471933276216) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825377289) (lf 16912449603) (lf 3825377289) (lf 3825377289)) (node (lf 1116998273120780468) (lf 7600923348458071916596) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443547813) (lf 7305577260705321746440) (lf 16443547813) (lf 16443547813)) (lf 8658067569)) (node (node (lf 1269911) (lf 9298059812248247402512) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 9298276015816687157320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 108861046964236) (lf 139104396091627) (lf 139104396091627)) (lf 3359007))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129753781928076) (lf 9298167905236374257692) (lf 129753781928076) (lf 129753781928076)) (node (lf 14832787605) (lf 9932890132) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 9003056033251550101540) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187981) (lf 10939367491) (lf 1187981) (lf 1187981)) (node (lf 134702591025331) (lf 14630469708) (lf 134702591025331) (lf 134702591025331)) (node (lf 778327) (lf 14966931530) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 16375513148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998078634) (lf 8265123228703135580212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15503777959) (lf 8707601867903835865096) (lf 15503777959) (lf 15503777959)) (lf 17248952545)) (node (node (lf 532513) (lf 98966515908636) (lf 532513) (lf 532513)) (node (lf 1646791) (lf 8043744299713359953998) (lf 1646791) (lf 1646791)) (node (lf 16175194343) (lf 6567788569145960087572) (lf 16175194343) (lf 16175194343)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 7600869292068403839004) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212746) (lf 9298276037806919712880) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175177961) (lf 9932603412) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 63225610018867) (lf 117659824472116) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 1099000915631702052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 828760191998033970) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946329107) (lf 11677491246) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407757334) (lf 136354475212896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942115) (lf 15838576735) (lf 942115) (lf 942115)) (node (lf 1056887) (lf 134155988795496) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 9664299024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 1008908577555447866) (lf 516151) (lf 516151)) (node (lf 1080992019110461640) (lf 8560199052099731406856) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211529))) (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 100617059360903) (lf 7600923335263932383260) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 765688908842614796) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 6789203550022498926628) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 105565599039546) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 12819251250) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 8560235103986494619698) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691175955) (lf 14631067738) (lf 3691175955) (lf 3691175955)) (node (lf 4362543159) (lf 7084369478396991160372) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 7453115184498247565320) (lf 7047258149) (lf 7047258149)) (lf 2056439)) (node (node (lf 221207) (lf 7600923328666862616592) (lf 221207) (lf 221207)) (node (lf 581699) (lf 8265123235300205346880) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 90169349013516) (lf 16846250155) (lf 16846250155)) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3162451) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 1080949679992700956) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 1004393986301149204) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 1098968476816998436) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 136352327729216) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218715) (lf 129757338239036) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 120958627840056) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261038683465875464) (lf 1008905283517022260) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1531963) (lf 9150449850652492824628) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 8117233999950018412552) (lf 7047274567) (lf 7047274567)) (lf 8658034785)) (node (node (lf 1237135) (lf 1134986279256686608) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 1135020364117164108) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177957) (lf 127552744914956) (lf 16175177957) (lf 16175177957)) (lf 3490079))) (node (node (node (lf 109960827576452) (lf 3277149) (lf 109960827576452) (lf 109960827576452)) (node (lf 11142112669538808283150) (lf 105564793733166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2007261) (lf 1062930883168428052) (lf 2007261) (lf 2007261)) (node (lf 8121147479) (lf 101166210285606) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 16912449612) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827031) (lf 14094426194) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 111063962566726) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 1080969474624847936) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026805) (lf 9298167918430513791028) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642341) (lf 8707628889501600137224) (lf 66528037642341) (lf 66528037642341)) (lf 3162371)) (node (node (lf 6510092321) (lf 109961632350236) (lf 6510092321) (lf 6510092321)) (node (lf 1908937) (lf 9298140911126400680014) (lf 1908937) (lf 1908937)) (node (lf 16040911055) (lf 93468420816916) (lf 16040911055) (lf 16040911055)) (lf 3260715)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 1315106069256880132) (lf 9297969746852769595420) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625468941) (lf 1004384089891045384) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974505) (lf 111060607123476) (lf 1974505) (lf 1974505))) (node (node (lf 42333143932939) (lf 3178861) (lf 42333143932939) (lf 42333143932939)) (node (lf 92484965266054652776169490) (lf 136351522422836) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357895706) (lf 1004423674323501094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 909824986230259762) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 138555109113976) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 16376389748) (lf 1990885) (lf 1990885)) (lf 1007727)) (node (node (lf 88521223348365) (lf 123154966773776) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 900825483691229248) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 8707809033486695284744) (lf 1925227) (lf 1925227)) (lf 3326221))) (node (node (node (lf 1220741) (lf 3162443) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652258) (lf 8855301932278463594524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16174932169) (lf 76972189777932) (lf 16174932169) (lf 16174932169)) (node (lf 2007157) (lf 97867541135396) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (node (lf 68725718605901) (lf 12348547128) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531563521933496) (lf 134152364916786) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642899) (lf 16107044899) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 7084387492795500675124) (lf 8120639541) (lf 8120639541)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)) (lf 2023663)) (node (node (lf 516111) (lf 8855301925681393827856) (lf 516111) (lf 516111)) (node (lf 1646725) (lf 9150593972437638709312) (lf 1646725) (lf 1646725)) (node (lf 68727060930667) (lf 97865930522636) (lf 68727060930667) (lf 68727060930667)) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (node (lf 1400973) (lf 8855364982673246896156) (lf 1400973) (lf 1400973)) (node (lf 12470512451469747699730) (lf 122605479100436) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 9002920925262728740900) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766813) (lf 945864779774967878) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 13288128572) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 864791194952532022) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949035) (lf 963869282075770932) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463)) (lf 8657838145)) (node (node (lf 1826959) (lf 8855401004873196158992) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 1008926169741606988) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 6789140490831622602772) (lf 1957999) (lf 1957999)) (lf 3227941))) (node (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 117659421818926) (lf 16040452267) (lf 16040452267)) (node (lf 134155184259220) (lf 828752497765449764) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986798679) (lf 127554489745446) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422773267) (lf 981874338628845584) (lf 3422773267) (lf 3422773267)) (node (lf 828761849185206420) (lf 136353267253326) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1585320401457348640) (lf 1004423677276291154) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 114852675792886373586534460) (lf 129755660517446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944730714125) (lf 1135039058432458864) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 864791189114060854) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196226605860044900) (lf 101164197019656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227907)) (node (node (lf 12953329809) (lf 119857237147676) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 9298140915524447191126) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 7453286327881157722132) (lf 1974385) (lf 1974385)) (lf 3506479))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 155653) (lf 155653)) (node (lf 303139) (lf 6641611578635998052380) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 8855446081551400173658) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 8707664924895688933396) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 1974447) (lf 138550143057966) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 945846088077295652) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 891806189405831210) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 136353804124246) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101304993) (lf 14764728412) (lf 15101304993) (lf 15101304993)) (node (lf 139104664527069) (lf 134153975529546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 8855139796094808195088) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 8265123229802647207990) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803303) (lf 9127297032) (lf 136905372803303) (lf 136905372803303)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682161262724) (lf 9297978754052024352796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 9127321608) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 127553281785876) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887797112474035109892) (lf 3285391) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 113261912113206) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855819) (lf 1004418177033715754) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199416) (lf 108863597101106) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12147925125) (lf 13422362659) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 7084387489496965791790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 1099008066416705644) (lf 1990891) (lf 1990891)) (lf 909375)) (node (node (lf 990879889489084564) (lf 7084360451406527102992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601592) (lf 1008911876090331200) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 134149546344456) (lf 16040960235) (lf 16040960235)) (lf 3490065))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 8043681221830785957916) (lf 32438747488267) (lf 32438747488267)) (node (lf 15101141137) (lf 9396019212) (lf 15101141137) (lf 15101141137)) (node (lf 68727329300533) (lf 101166076067876) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 109964048269376) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057693) (lf 1044936275599810616) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 990893079265771576) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675913) (lf 16643981379) (lf 1543675913) (lf 1543675913)) (node (lf 136902151184565) (lf 9297996781644673400884) (lf 136902151184565) (lf 136902151184565)) (node (lf 1941733) (lf 6567707497755597504520) (lf 1941733) (lf 1941733)) (lf 9445859000902036996286)) (node (node (lf 1319055) (lf 7896107262643771342864) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 1135017065582264392) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792429645) (lf 8707691942095406694412) (lf 68726792429645) (lf 68726792429645)) (lf 3473693))) (node (node (node (lf 4899020807) (lf 3359067) (lf 4899020807) (lf 4899020807)) (node (lf 1941669) (lf 8265123215508996046876) (lf 1941669) (lf 1941669)) (node (lf 14698569875) (lf 945837291984273428) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 134151425392676) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187983) (lf 3473791) (lf 1187983) (lf 1187983)) (node (lf 93091568007182266614972436) (lf 138551887888456) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135030266232520860) (lf 945866978798223434) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084797) (lf 14764703804) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 8855364995867386429492) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 7305649318299359805448) (lf 16040911015) (lf 16040911015)) (lf 17249018097)) (node (node (lf 4362346525) (lf 9298167898639304491024) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442438) (lf 1117015860944044108) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449927727) (lf 8560027921910960783380) (lf 7449927727) (lf 7449927727)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 7084360458003596869660) (lf 1351843) (lf 1351843)) (node (lf 119860593516682) (lf 9150666047623862812768) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175194349) (lf 8117396136133673811988) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 131954281660560) (lf 109963242962996) (lf 131954281660560) (lf 131954281660560)) (node (lf 999917328870719638) (lf 990882084351082532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 120957688315946) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 136354072559706) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 15571083368) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 129757136912476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85835946946058649289785356) (lf 102264245534736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 8855301948771138011194) (lf 1564735) (lf 1564735)) (node (lf 136905372803273) (lf 8707754990291166740488) (lf 136905372803273) (lf 136905372803273)) (lf 3482023))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 56628003266567) (lf 9297996768450533867548) (lf 56628003266567) (lf 56628003266567)) (node (lf 13893198023) (lf 1062924286098661384) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 747687702123823140) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 3457393) (lf 10537279629) (lf 10537279629)) (node (lf 102816619585683) (lf 131953610063926) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 1062972119015325738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 8117477217419641045042) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 188423) (lf 622659) (lf 188423) (lf 188423)) (node (lf 35737953558581) (lf 900815588086579246) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 6567671468958578475016) (lf 1876069) (lf 1876069)) (lf 2105583)) (node (node (lf 270359) (lf 7084369458605781860368) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 7896134310629814681664) (lf 12953526433) (lf 12953526433)) (node (lf 16040943819) (lf 6567707499954620760076) (lf 16040943819) (lf 16040943819)) (lf 3195157))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9597689991) (lf 9597689991)) (node (lf 12550791339) (lf 963856087936237596) (lf 12550791339) (lf 12550791339)) (node (lf 131956429406352) (lf 738671709124853780) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724936101522781798452) (lf 990882084149493796) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 119859653066816) (lf 64324987412517) (lf 64324987412517)) (node (lf 12839492374438441861148) (lf 778300) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599027) (lf 108863999754296) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450144256008) (lf 864790095440904244) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 136351858475188) (lf 8043645206227906461748) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876133) (lf 7453151213295266594824) (lf 1876133) (lf 1876133)) (lf 8658067553)) (node (node (lf 1269903) (lf 963849490866470928) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 963883575726948428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177963) (lf 111060070252556) (lf 16175177963) (lf 16175177963)) (lf 3408159))) (node (node (node (lf 79174032212100) (lf 3539291) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 2007251) (lf 14966489108) (lf 2007251) (lf 2007251)) (node (lf 2023543) (lf 9003074047650059616292) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 734172510832263184) (lf 1187977) (lf 1187977)) (node (lf 99517816152213) (lf 15033172044) (lf 99517816152213) (lf 99517816152213)) (node (lf 778319) (lf 990902975072010314) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 1044956066809086012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 963875884313002048) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 8855419039062914973748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266164902) (lf 9002749773083725561864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17248952513)) (node (node (lf 794657) (lf 100066027552796) (lf 794657) (lf 794657)) (node (lf 15638012103) (lf 8855401038958056620110) (lf 15638012103) (lf 15638012103)) (node (lf 16175194319) (lf 91269397528596) (lf 16175194319) (lf 16175194319)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 1564767) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177961) (lf 1098959680723976212) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 119858847760436) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 909818390569893926) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 101167015591986) (lf 2039929) (lf 2039929))) (node (node (lf 3556941843) (lf 12080021539) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957927) (lf 138553498501216) (lf 101717107957927) (lf 101717107957927)) (node (lf 106994141370981130044981282) (lf 15839518828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 134156257230956) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 113259361976336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 1135009369000869946) (lf 516143) (lf 516143)) (node (lf 1117020816129425608) (lf 8707773004689676255240) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 7896071240443822080028) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165199) (lf 1004396184787566604) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 801730897652367396) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 3506547) (lf 1140973579) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 109963645616186) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555817037) (lf 1062972119552196658) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315284712) (lf 120958225186866) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838659591) (lf 15033172003) (lf 5838659591) (lf 5838659591)) (node (lf 8120639543) (lf 819754093328646196) (lf 8120639543) (lf 8120639543)) (node (lf 7852630117) (lf 7748263089678137262088) (lf 7852630117) (lf 7852630117)) (lf 2056431)) (node (node (lf 221199) (lf 7896071233846752313360) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9150566950839874437184) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 747674507984289804) (lf 15772246187) (lf 15772246187)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 1116978477548535836) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227757748243) (lf 765693306889125908) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549875) (lf 108862657576996) (lf 16980549875) (lf 16980549875))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524332597) (lf 138551351017536) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890977949) (lf 134155384815676) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 127555697705016) (lf 16846315739) (lf 16846315739))) (node (node (lf 1261038684136980488) (lf 1080962877555081268) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 33539064487979) (lf 9298023803242437673012) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 8559955857719852957704) (lf 7047274535) (lf 7047274535)) (lf 8658034753)) (node (node (lf 1564823) (lf 7896134284241535614992) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 981902372551442508) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980517101) (lf 129751768203276) (lf 16980517101) (lf 16980517101)) (lf 3522847))) (node (node (node (lf 1138699) (lf 3293533) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 109962840309806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810581) (lf 1062972117538930708) (lf 1810581) (lf 1810581)) (node (lf 8121147447) (lf 891803990382575654) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 119860592590926) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827023) (lf 14093639762) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 115462009143366) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 1116998271643877440) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 9298239976024551850036) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454227529) (lf 97865662087176) (lf 62129454227529) (lf 62129454227529)) (lf 3187075)) (node (node (lf 10805813393) (lf 10469605404) (lf 10805813393) (lf 10805813393)) (node (lf 1646729) (lf 9298167932724164952142) (lf 1646729) (lf 1646729)) (node (lf 16040911023) (lf 8560054943508725055508) (lf 16040911023) (lf 16040911023)) (lf 3309867)))) (node (node (node (node (lf 1335435) (lf 3178813) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 6863008536317934354460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495254456089550922) (lf 74773166522376) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 2105585) (lf 8560199058696801173524) (lf 2105585) (lf 2105585))) (node (node (lf 42332338626565) (lf 3244397) (lf 42332338626565) (lf 42332338626565)) (node (lf 92487031319406406334308386) (lf 138550545711156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733439179) (lf 1062972118746890278) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 11945869362) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312403) (lf 12483584058) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 7084360467899201519662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (lf 974959)) (node (node (lf 121506840682637) (lf 131951059927056) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 9298059838636526469184) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 9002956938666584981512) (lf 8255283307) (lf 8255283307)) (lf 3375377))) (node (node (node (lf 1351813) (lf 3260747) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 9298023790048298139676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893181585) (lf 122604942229516) (lf 13893181585) (lf 13893181585)) (node (lf 68727597867123) (lf 8117369123332002562084) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239495) (lf 3309941) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286643) (lf 123157785346106) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398229021) (lf 12819300408) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315186360) (lf 9003001997752602951730) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 16107462768) (lf 12282159239) (lf 12282159239)) (node (lf 8120705081) (lf 7379535397975390371892) (lf 8120705081) (lf 8120705081)) (node (lf 16443580645) (lf 9002641686692668473352) (lf 16443580645) (lf 16443580645)) (lf 2023647)) (node (node (lf 778255) (lf 9150449830861283524624) (lf 778255) (lf 778255)) (node (lf 1876101) (lf 9298167925027583557696) (lf 1876101) (lf 1876101)) (node (lf 62129722712141) (lf 828739301277106188) (lf 62129722712141) (lf 62129722712141)) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 1941675) (lf 8043744272225569259548) (lf 1941675) (lf 1941675)) (node (lf 12470512453668770955282) (lf 891794096455729172) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 115459727441956) (lf 16980582645) (lf 16980582645))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 119860189937736) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980386013) (lf 13288333382) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 990900775847247932) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 100066497495094) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 981883680853688372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 6272631650169745866760) (lf 16577798375) (lf 16577798375)) (lf 17249050873)) (node (node (lf 8191210140627507527822) (lf 9298122862643030704144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865450695) (lf 1080983764853276748) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584211051) (lf 738671706776043540) (lf 7584211051) (lf 7584211051)) (lf 3260709))) (node (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 119858445107246) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 90166329311268) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 134151559610406) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 1080953530431176720) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296319140) (lf 138552290541646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12987084341976450695200) (lf 1044950569250971730) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 134153707094086) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537051025429) (lf 85771570872336) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 7896071254737473241142) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040712) (lf 8117396129536604045320) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3252619)) (node (node (lf 15100813457) (lf 123155772080156) (lf 15100813457) (lf 15100813457)) (node (lf 50032947060747) (lf 8855446079352376918102) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129856946281) (lf 7748434233061047418900) (lf 62129856946281) (lf 62129856946281)) (lf 3522863))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 319523) (lf 7600842270470639566876) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 9002812830075578630164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 1581201) (lf 100067638165556) (lf 1581201) (lf 1581201)) (node (lf 118211661586583) (lf 12819136548) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 11408998442) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 89620667269148) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 138552827412566) (lf 1499191) (lf 1499191)) (node (lf 17248821409) (lf 14967079004) (lf 17248821409) (lf 17248821409)) (node (lf 9445872513900345131228) (lf 127557442535506) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 95667175669776) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696767540) (lf 7379562422871689527354) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 136904835915977) (lf 990866690986704904) (lf 136904835915977) (lf 136904835915977)) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 12322848423038629232654) (lf 9127583752) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255332403) (lf 129752305074196) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720907) (lf 3375473) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945179827) (lf 117659958689846) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 12819185706) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554793) (lf 8117459203021131530290) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810733704834072708) (lf 13422362691) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 864786791067549742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 5460866824533992112136) (lf 1925283) (lf 1925283)) (lf 115457138689183988937637950)) (node (node (lf 990879889489084556) (lf 7379508356586416799760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788228421268288241696) (lf 1080969471202000960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 9003001974662858768392) (lf 16846266603) (lf 16846266603)) (lf 3522833))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380318601250) (lf 8265042150715703230492) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131956429406408) (lf 14966423564) (lf 131956429406408) (lf 131956429406408)) (node (lf 112434676557187077582389300) (lf 9002839860469435924516) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 12885524544) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718491165) (lf 111057050353724) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 1044936275599523896) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825393685) (lf 16912449571) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897460) (lf 7379562419573154644020) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906676901) (lf 6789068426640514777096) (lf 15906676901) (lf 15906676901)) (lf 2105473)) (node (node (lf 1564833) (lf 8043681215233716191248) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 7896134315027861192776) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144652) (lf 9395732492) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490077))) (node (node (node (lf 1140924421) (lf 3391835) (lf 1140924421) (lf 1140924421)) (node (lf 1941645) (lf 9298140883638609985564) (lf 1941645) (lf 1941645)) (node (lf 1089990970954113170) (lf 1004418175557320724) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104664461493) (lf 9003001990056021557284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940489) (lf 3506559) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 13825065036) (lf 101716973740197) (lf 101716973740197)) (node (lf 794719) (lf 13557555274) (lf 794719) (lf 794719)) (node (lf 68727732019261) (lf 15570108476) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 9298086853637220974644) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 7453223270889304653832) (lf 16577781959) (lf 16577781959)) (lf 17249018081)) (node (node (lf 6509830173) (lf 9298239956233342550032) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 1135030259721961548) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 8707601874500905631764) (lf 7449731119) (lf 7449731119)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 7379508363183486566428) (lf 1368227) (lf 1368227)) (node (lf 128656686538890) (lf 9298240000213807661152) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194345) (lf 9002839851673342902292) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 12080218164) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1044925280483532836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 129753781469226) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 138553095848026) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 15838576703) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 134155183489116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127537679366701088780) (lf 105562780467216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 9150449853951027707962) (lf 532543) (lf 532543)) (node (lf 9150666052579048063176) (lf 7748542312855034740744) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 7379562406379015110684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 1004384090159480844) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 765702100633337892) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 3482023) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 136351656640566) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 1099000916034355242) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 9002920932959310135346) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 450583) (lf 13825761358) (lf 450583) (lf 450583)) (node (lf 3825655861) (lf 8265069182209072152622) (lf 3825655861) (lf 3825655861)) (node (lf 7315726437) (lf 630578718649188360) (lf 7315726437) (lf 7315726437)) (lf 2105567)) (node (node (lf 270351) (lf 7600878292670588829712) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 8043744292016778559552) (lf 17248559289) (lf 17248559289)) (node (lf 16040943787) (lf 6789068428839538032652) (lf 16040943787) (lf 16040943787)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3440975) (lf 10134560903) (lf 10134560903)) (node (lf 12550758539) (lf 981870486714155036) (lf 12550758539) (lf 12550758539)) (node (lf 1080987069697294480) (lf 1004392886789505044) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250566708) (lf 1044925280483246116) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892968591) (lf 3219847) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 123158187999296) (lf 64324987412501) (lf 64324987412501)) (node (lf 105181121531399715726917660) (lf 120952655151164) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980599019) (lf 111063023042616) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261025489326342152) (lf 98961147199523) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 136352328261814) (lf 8265006135112823734324) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 7748299118475156291592) (lf 1892455) (lf 1892455)) (lf 8658067521)) (node (node (lf 1564827) (lf 981863889644388368) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 981897974504865868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484331) (lf 115458116829196) (lf 16980484331) (lf 16980484331)) (lf 3440927))) (node (node (node (lf 900799099506311300) (lf 3178845) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728661) (lf 990873288258060308) (lf 1728661) (lf 1728661)) (node (lf 8121147507) (lf 801731997163995174) (lf 8121147507) (lf 8121147507))) (node (node (lf 1319057) (lf 10939924496) (lf 1319057) (lf 1319057)) (node (lf 134702322573477) (lf 16107044940) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843423) (lf 1062960569982378058) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 1098999263142838332) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 981890282822516800) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 9298140896832749518900) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908841) (lf 765686707470549000) (lf 1908841) (lf 1908841)) (lf 17248821441)) (node (node (lf 4362346513) (lf 102265050841116) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 9298122896727891165262) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 6567806583544469602324) (lf 16040943823) (lf 16040943823)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 1315079680977813508) (lf 8264952078723155656732) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 51132458688525) (lf 666607515869544456) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952557) (lf 108861583835156) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 123157382692916) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 12819152934) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 8117396152626348228658) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3557007381) (lf 12080930868) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957911) (lf 136355548954736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 16376127604) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 9003074085033454960744) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 117657408552976) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 9298140900131284402234) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465800) (lf 115457848393736) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3244301))) (node (node (node (lf 1155205) (lf 3293511) (lf 1155205) (lf 1155205)) (node (lf 127005875298439) (lf 8043645193033766928412) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 1004400582834143244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 7305712384087305895972) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 3178869) (lf 1140973575) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 12482871354) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725987057755) (lf 105015708975160) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 127555295051826) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 15033720928) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 9150404814656219037748) (lf 4362543157) (lf 4362543157)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605)) (lf 2056415)) (node (node (lf 188431) (lf 8043645186436697161744) (lf 188431) (lf 188431)) (node (lf 680003) (lf 9298140903429819285568) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1134992876326453276) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668972421186) (lf 1004396185324437524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664576181) (lf 9002902910864219226148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143082815497) (lf 3441021) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638464533) (lf 13422395464) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 909835982755938374) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 129754720993336) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261038684136964104) (lf 1135006070465912884) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 33539064422427) (lf 9298059832039456702516) (lf 33539064422427) (lf 33539064422427)) (node (lf 7449927751) (lf 8707529810309797806088) (lf 7449927751) (lf 7449927751)) (lf 8657969249)) (node (node (lf 1826967) (lf 8043744265628499492880) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 1008923970718318668) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484325) (lf 134149814779916) (lf 16980484325) (lf 16980484325)) (lf 3178789))) (node (node (node (lf 1812045835) (lf 3342685) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 11677564974) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482261) (lf 1099000914557960212) (lf 16443482261) (lf 16443482261)) (node (lf 7986896983) (lf 11140562982) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 89619861962768) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025301) (lf 123159127523406) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843297) (lf 14966997074) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 120959567364166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 7084387493895012302902) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642313) (lf 8707664918298619166728) (lf 66528037642313) (lf 66528037642313)) (lf 3195139)) (node (node (lf 12953329821) (lf 113260167282716) (lf 12953329821) (lf 12953329821)) (node (lf 15638012041) (lf 8265123247394833252438) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 801722101559345172) (lf 16040714415) (lf 16040714415)) (lf 3326251)))) (node (node (node (node (lf 729663413244969092) (lf 3277117) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10773348927598900822020) (lf 7084369465202851627036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495245658989871116) (lf 891787499385962504) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 8255348851) (lf 9002920916466635718676) (lf 8255348851) (lf 8255348851))) (node (node (lf 42333143965709) (lf 3260781) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 105565330604086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 828755796300333098) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 990889780730888242) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147925139) (lf 12885426211) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 7600869301964008489006) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 1062972122370768988) (lf 1925351) (lf 1925351)) (lf 974943)) (node (node (lf 121506572181645) (lf 136349106503696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 927847081589702720) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 120955406614536) (lf 7315742795) (lf 7315742795)) (lf 3408145))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 900805692481929244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 909804096918732812) (lf 16175079631) (lf 16175079631)) (node (lf 68727329415221) (lf 8560090981101837107236) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301985295) (lf 3342709) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 131953878499386) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605853) (lf 12348809272) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410180968632) (lf 9003056040948131495986) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642887) (lf 16107044931) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719541) (lf 837768491838160948) (lf 106115288719541) (lf 106115288719541)) (node (lf 1908965) (lf 6051198663690790535176) (lf 1908965) (lf 1908965)) (lf 2023615)) (node (node (lf 86441664369572614215221262) (lf 9298023783451228373008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15302459524) (lf 9298276011418640646208) (lf 15302459524) (lf 15302459524)) (node (lf 68726792478797) (lf 101164465455116) (lf 68726792478797) (lf 68726792478797)) (lf 3375389))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11476967565) (lf 8265105201110486532124) (lf 11476967565) (lf 11476967565)) (node (lf 14698602707) (lf 1004411578487455764) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028021) (lf 120957285662756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 123158724870216) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101304989) (lf 14966898758) (lf 15101304989) (lf 15101304989)) (node (lf 9298289549712696230074) (lf 13556596796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 1008905279020564532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 6567779555349635563528) (lf 15638257863) (lf 15638257863)) (lf 17249050865)) (node (node (lf 1318945) (lf 8265123208911926280208) (lf 1318945) (lf 1318945)) (node (lf 963883583378350214) (lf 1117012562409111628) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584211047) (lf 7305649324896429572116) (lf 7584211047) (lf 7584211047)) (lf 3309861))) (node (node (node (lf 2885902347) (lf 3440993) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 122606552842276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 97867943788586) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 10940022812) (lf 5570453523) (lf 5570453523)) (node (lf 1098979476296319124) (lf 119861129461846) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450695200) (lf 1062964968028889170) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 120959835799626) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069837) (lf 7084252365015470014480) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 9150449851752004452406) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196222757368004680) (lf 8560117987306438590472) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260675)) (node (node (lf 15101075617) (lf 131951865233436) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385855918146) (lf 9150593984532266614870) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926084186217) (lf 97866467393556) (lf 70926084186217) (lf 70926084186217)) (lf 3162419))))))
set_option maxRecDepth 524288 in
private def p28962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a643ed877d113a167c41885c9083236fc01b80eb008202c2418c54510611afe36987448d771afc39586ba90633b5c2a48f711db1121e0138f928483090428c848707663b343f1c42d081d143e3af8706890f09040288d7b0a5a14642a68e45081e3a643eb877510623e2c21683e91d9912167ca87da87df217446f87b2848301446bd80891b7e008c0498e830412005c2a48ed90a5a145c2a685451c8a3b5c2d08e990fae1f6c3ba877d1112227410d8ed308d23b441db86210a2a154c76683eb0f15086e375841b0b9101462a48ed90a3a146c28b8cbd00a2005c00d80750436143c28885130c42188c7688e950a9a15147228ed71f1a3b3c04980891d0636fc0158f870fae1dd43f187ef049609041a98e7305720c1c11880491d9a0fbc1f18487090a0c9a7c6c05100830ee4020421b9f1a086c7c9483b8dda172210dc05104360fd4020449d91362334444421b8a92014476c8ecf011236fc015821b1ce609043f787750fae3e1a120c0511d9e024c74185a1040a01d400b851d0a2e0924136823c843701440448dbf0056024c74185a1040a005c29685170aaa3a643eb8775111214541d98ecd07de1e2a028c5491db214b428e851900a2153472282051f2e15140198ed7003e3e6c705802d10760904739855504361f5c3ee87750f02222424e83b50b3e1452120c5491db2014428e8033003e20ec120449d893a3b3a41dc6210c463b440868e94848315347228f9b1c1600b42a48ed900a23e5c102852d043a1f5c3ba88890fde1f743c0851d0066007c2a28ed70a2e330441d8e830b423e7c76783b501021454124855304da3b3412083ef07c611847bf4f9f8a5a146424ec49d082120ee028851d0a2e20ea7cdc5491db201442a68e451f2e1474019801f020e3a54311852d0a8a3b5c7cd8219840a08627cec2050056087a7cdc7dd0f0222ec32686eb08ea3b4a7ccc59f0b8d3e5e28e82e3059a382c74a8031020e007a029c20505be087a028cec300a239cc10385491db214b42a68e4505be151476b805304313e56460889c8437081c296854d043639127c9c54d1c893e362a28ed680a7014c766855300a239cc3eb87750fc600fc1038231060e08543ee87811176152476c852d1f1a3b0c7c8c2df1f1f1bb43264f8d80323b6428e851b0c42188c7688e95056a11bc1824f8b884a10b47668553008a0f3224ec8571176127432686eb1da53e263c088bb0c993e1e102852d043e0b7c7614f798d2205041924f718dda3b0a41dc27904791ed62fd844a8f1710b41f040418a8a3b5c2a68e4500ea0104705878b1b7e10642a28ed70b3e0ed42a48ed90a5a11d42378ed31da21bac24b8f5f1e8610123c5c54d1c8a010470585451dae167c1da82050a5a01d43c58d7b004e11d4237821b1da63b443eb8415092e1dd441d84048083151476b859f076a152476c852d00ea081465d8cbf005a0b8c3da8dbf010e3a0c7c087d70fb61f743ba877d0f021dcc3f7883b113a1ebc45d824b1ee2105476984691ef23b440ae862101ee193437680409ee3167c1da84030b8e10942fd80eb08951ed62a28ed70b3e01d47b8478f907623343eb478b802e0044073806e8083046400681e1025a064c3df87c10f1e1e2c3e587b5037e01040aa4f858c6a1b7415b4f8381ee04627c0c53905c6087a7bfc6910282123a7bec1e7037e13f43e588df10f5127624a849d1da23dee1db862101ee11727bcc20508e611a476c8ed105c603dc10f8f7782321f747bac8a50f5d3dce0df886711aa1f327b8c537005608141da84191ee23b64171821f0fae1f6c3ba877d107622243cb889d0806101405280a30b92171c21284bf01a617ec769846908960fcc1f58ed11daa3b3431085530a293dc61da846d08e63b447698497030e105c20280a51edf20ec46687949edb1a9c35687449ed700dc1df4f69826219cc0aa8f678d463d963dd888511913d8e1c9812f0cea0c4c351880911be230a039c6d1095901c6039800f00e13d867ac81269ebf167c20a85c89ebb16d4049840e9eb71b6c1b54f59820a040c0ee4f4d8afe3c767a687e28fdb13d42fb84368e23065c0cd80a903ba040c3f6470f8e1e1ca438847ed841e02c400f819703363c723c4c7890fd93d5e3f5883790f220da7a0cf410fdd3d5646f88a69ea7233441d4f518eea20c27a7c8311e9b23344494847915e211a7a5c8cd0fdd3d263c08856912b154c1e647798ef22252401c781100520ce3bc88329e8f1e143fa4f458b923d0e41d8f41919a226a79fc74b0c0d1f9646787e4907f14fc1f983be8f0b1e1441f4f3d8ea21a7a79dc8cd0fc53ce644e877d11721932400c8011e6f23043f84f3581c23cce4408f31915e1e8a09fc13b027e007a797c13d0272007a796c6d102d612b2795c0b901bd3ca602e823e87530e3c1d4478d8bc61d5c27480b903e213fc43d88810f1e1e3443287a3115a126c06e84190c093c9e174810705692dfe19d8337065e2dfa792c1c30396069a790c16702d6104278fc1c5039a069a74cc20504350afe74c8f1f1e42394c15f8ea29e471cc4394824f06dd3a6674c82d5057a0b447204f2185860b6471a4f1f9e3e3a6674c82c905be38ca74cce47058a3a6278fce431d260b347654f1d80b2077278dcf1b1e3a008c0138da89e3b3c6c69f802b1a4d3c6e0128029005a34a278cc1f3074d) (ReplayFast.packedGroup 6 0x1f1e44287c6909322144244851910a2142410c88510d51e9644287a48f7722143dd400d904200323f0c8210fc11e6e410879a8f0721e43c1487590f221d23ccc8790f31216643c8858809722bc02548ad915e22b2403c8c7100d217e463885e914b2354469486791aa219a422c8d51089205646a88148fab237c3ea478791be1e1a432c8df10c9217646f885c9097237c425481391be204a404c8df1011224645288ba90e72294439481f914a207a438c8c110e11e5e46087968fa323343e84773919a1dca429c8cd10a51c9e4728726911f23a4393488d91c21c9a445c8e70e4d222647187268fab2374393462b916a18aa28ac88d0a291f4e44585148fa3222428a47cf912214523e5c88f0a2906fe3e981be8f831f440df47a98faa06fa3c8c7cf037d1e1e3e581be82031ea4080404b8f22012a006c78700191e0e3c1800c8eff1dfc006477b8ef600323bbc77700191dce3b9800c89ff079c27384ff10fa23543e0815d0322234c36386f710f6237c40982cf06bb0e441ae435f87220d7a24cc4e9093111fe275847e890713ac241448189d61202213c4ed084d10ae276842a88030ed42004405876a10121ffc3b507fd11761db845c89fb139c27e44f989ce13e227dc4e709f540562789014a02307cc8084ded873237b2039c4f100e50ec61cb83b09fd30e647f4502383e23f32418c75b10613f662d18fd89f6f18dc7db4f9d8a6e3e723c9c1f90f253e161098f848fdf0e443f7424187660902467c4f1119d3d6e1cc8f5a9e5b136c796427f873a09fa112c20d044910de27a8436895313c42544f2784263c9a191c39b06450c9e1cd832686530e6c194437187320dc21b5c39906d50da61cc8368847f083c11f423b841e08ea158c21305610ad610982b48473083c11c449389e6124a248c4f30921123e279848e86430e6c190432587360c9215cc21305710ace10982b2856f084c15b42578422095a245c4f309151236279848c8a1313bc28444b189e212c2256c4f1095912ae27884aa895f13c42574fb98a963ee27ebc20d1fad3dfe2798f7e8357084c0d54f7987363de2810c037107d407e0a8901d90fe1ede46387b6847b15ac11e47cd8f9a06fa430c88510c1202e463880aa03709341b4501982d2068280bc7b1117940560b98072a02701742b583e48197084c36986cd0571031e06580c7003d4046273875b09f9403e26e85089e4705c4791500d958a0ccc550500b8da2136c385500982ba0642803c53b0b2940160f3888703221f2641787c8a00707cc7f94ded8da60daa280c4e70a0136de6f68e77030a36da2f4c5eb0bd214aa800c87f118b231c4624fff867a0cd454f4d53815a06a2697cd2f1aa606240c58d269aa7354c0c28d389ffb15842c84d2f9a9234bc0c38d869ff71cac39987069ff3059c05481a09fef1d7c2ea87089feb13cc34683d709213fce273875b09fa22741d4436d87320db23fbc8210fed3fc65698333155d3fbe0b8836e9fdb15a42b287449fd709341b5429f84160a7a7f4c6d306d912762d0820909391ebe3af87ae87631d8c1d84f55841e158411d47f99eaa1fe27f3c0b904ed0dbe1cc836e9fcb0e64369836e9fc705a40d34fe18e92190c37b4fdf8bea17c42954b7f841201e41254b539b7e052c6d84b379e961e52599cb7f16a62ccc19e8b3696a70ccc19a8b529fbb1ccc39486bc97c72f745f484b717c53f6e3a586f69fb30824040824a9faf153401e822490af152c33547b190f21ec210ec539040a215c45287dd04393f5628f85210dbd3ca62b58f289fa714ec2b08fa48fe31ce439a8733046a0ca40e9827e8fcf0e5c3b781ff07611e8e3b1870c826707c43ab84e70bc60e5405c835310f6220446f88af0f961fe446e87a3115a3f4413b80dd01be181430382430aaa010c03c80230b4214bc12587f50fe221e44608783111a1f9c0068515046204cc33c81bf0e4e0564360836e9fa3178c1ca80b904e93f3e3a783a69f9b139c3ab84fe8e2302b4054871100aa007a7dcc20d05f23ee27e5c535004e014a41dc53510753f2629b85a1041201e47ce82491f8f3d2c3eb4fc58ffe1eaa7e1cfa50eba1d127e0c4f509e60f927dfc6ab0d661d127dec08104911ffe46687fe9f7708341798fb9807208927dbc10d08cd0c461c9831090630e3c418427d80ae033c1f2423d841e017413e823c9f6b02242064fb382d6059c2064fb190463ebe46f87f89f5b139c27f818f1f5721f47d4c8d50f813e9e7aa884a9f4b1b3c366852a9f47083c11e4fa18112103a794c20f1e513e7e1cb83b09f3714f435885909f2f06d406e4f938da2136c3864f8d82be126a7c5c5e30c0d3e1e0448410919f1b5423184ac913b20ac441c885110520c60f983aa8fdf1b2c0b1835c8f5f17a43a2479389de137c284478189e20e6436e87448efb00ec1df47758b0e1ad2296c65d0e1506ae31b810d056906a60d481c10355127628a849d0b91121e299821c8483156402483ce80d73a64028c06b0fb2233c3c94041808214fc76a404180a235ec2a68e45040a121c1208ecf0a923b64296851d0a36151476b859f1d321f5c3ed87dd0eea1df43c087ef113a1ebc41885c91ebe10647698dbf04b63a0c761808104960b7c1aa83531d2a01040bc819f1c160c147c182b7021a3b42020c0511af6121c1208ecf0a8a3b5c296854d1c8a)) (q (ReplayFast.packedGroup 6 0x2c428a7c189031636c28a6c5771635124e0a08492a2971b14836514983da05528a3c6730d3d45160979092a28705940d04a678982130c25a8a66a283117c245513f824606825c0c12f02622e02849c75303da424a89ec1eb07021d3c19b83a6a2771d3c36284bb213944e61cc816903b944de0b4836ea1b701a486d5111826e444289ac2bb22360afa899c8151049414e0f99052a1a3078c3a5809f21cd16663ea90d08b2f165c28b85989f2f078c3d287c71f2d3d8e04f81e31ec621a679980dc908f211c4345131826e19fc0df880f06211f063e080dca25f07c484680dea25b117c2474feb89ce04c47f58500a257150c3355129808608c2893c06902a9449608b81e10321448e0f38f62a2431b1437c47bb82aa1eec4074a69a24229a42638be4a24313142608a549f0b0adc7c28637095900c6018806ea23f059408e81a2a23b0a443f75117826e445a88dc107056144660a08490a05713f481586f6a22f13ac1c8867f052244561888811111d2cc605d80b9166141b63a6906ca22706dc06f51118cfe0c4284cc019024d213e84c884ea21f1f240c9507582ba1b1c83a8192a21b1edc3c8510b808615547e944ff898a13fa3e9c7790fa51e1621584290aa61e1420251098f621fd2883c45f1efd4416125804322071e0c3fa5101865e425287fc7390e1943f636d90fb84a20dba87cc7b7104e0eaa87bc56707c543d60b584d5034d43ce3b09040a1e3217c43f50ef90ce21f2876c3a9032643ae3e3882aa1d302ec06e50e78b86429a872c0390449438e42e887b0a01438611982ad003d437e1268fe48eff200c3bf435f82ba0d7a86ec16502ce007a1afc37d06bd436e0978154a1b318743c950d782d6069a3e0cf310f8143561138326a1a7219c42650d1914e1812867c76f0a1143360b48fe4a197059408e81a4a03b140480e8156a193025c853478d82c61b2c3c650c78e561ccc38648a38f36228a862c25704d5430e3b086d30e1943063a7837720f542fe2ea8f928d131a243a250bd87f642ee2f384288c6718cc3a250b98bce09d285bc7790fb142d641587cb910614023c2c7850f9542ce2d98256a1631b6c1b750af8da2134c38650ad89ba1c32855c1ff11a542a63b987d7043d234e3b088d2a14f02e42f18faca0d30e0c834467d86fa19f2852c0b901b9428e1478310a0e30e0c83850a184863f421afc6c706bd427e3a7909d87521be484dc8a51049426642f8480a12f01a406f503fa07e181284ac1f100d2424e280901d02a940b63ab902d204541e63ac90788f431edc3d05091836a41ea847c06901c242367998500a1173ebc3ce50898d960fec24d5087874e40ec0aa5085817e10aa838c1e520e1420e36e84b0a103089c18945d38ba614aa33ec6c702ba0e44262874d03ce139c43d887d10263ea4452835f06ba06440c986f90dee239403c85a10c4603d404f85c711363d2c3ff87d104920a7c33e85e50fa9413e2f0904ea0ff02e483d507d806a02c283dc3a920aa037283cd05b20ef41143024fab8b861d2c263815f0d8a0fec37c8fab09351f367d487cca0eb1be43e4c7c911b541ce0b186cb06bd1f160c987c501b941c62628ff2a0df058c24d506da05a13f27cbcf97032541ae0988154a0d31d3c1d4506782d612ba832c5e10851418e2b583e2a0c3057c25f905f8d8a126a7d5c82111b11c560f38faa8c1305d436e84ae8c07182438a8602a0bb079c27e505b83ca41663ac83a8a0af1be438d8604a0ab1e9441550538eb60ea27d5d0231f56064a828c8830ff5413e05d8428a09b3cc406f504b915a181a824c1931f5613f2823c6d1095d411641688b2a08707f4284504183fa234a81fd0370a0140f60fc8508a0771eec415503989fa40de44188b09f173e2c3d380dea06b03b403850338bce09da3e2cf310f8940c63628498a05f046400480a4a05b1be4815c8a510f940a681190279e66037a812c3a7203720ac44184fca01f15041124fff826205427f8c7d510f53fae3c3887a9fcf013402781dc9fa71e0c3e54fcf8a76164279acf3520453ef60df888a9f5b037430287a78f4e22ca7c8c01700d93e361e984909f031b1444a4f7d8176037a7b1c74d1e33131427e481b9036221a474c10d0c6e0ada473c8a50df5239637b85350df104ce1cc81328e2300d438848e389ce3df23c6c4b50f19087616c821c91c3079c7d6406b804e01aa46fc3351ec5237629c8f90843714d410d48d58732406a469c4ef201d1ebe36787ae919b0e547f348c7873a3faa460cfff1fe122ee1078fd2916b0e3c7e748af8b463ef244ac4e91f1922161d9889490f300b47c040538a72014a243c205090d1dd634187748a5b1d74296429b84160a6a10bc205042d0eae1c783aa84eb0e5413a42478412091a125c209049509261048248880f0ed4203486b83de3caa1e4c3b307910f3e1d983ce86270e4c1894231840e08c2117c207045d09de1ca827684e70e541394403876a100a187c393061d087e102821e8543082c150429d84160a72417c38f1e310e9e1c783a6874b0e3c1d243a3871e0e8a22dc3b708b50f2e1d983ca879b0ecc1e643d187660f4222bc3b708ad11661db8458893713a424d442989da10a23d4c82f0f5120b6417882c903720bc40d4811905e20423fec82f0ff91ef641787bc8f4f20bc3d341bf910a06fa080c8850201) (ReplayFast.packedGroup 6 0x36548038d928e4f0eec007851f08fa0f8c0198d8a8bcb01ec20b9206845b08141048d6b0b56357209ac033007a008429a88bd026a08146b141358a6a166c31083b7026a1f440108535117a012c28f8621077600cc01e800f076e3d4c429845b08fa0f8c1168773078e35946c485158a6a21e43ef87db0f321ed2116c07b1b0104d60108535117a00cc01e87d710f2358a025c033007a00ec01085a9009634fc6b58535117a358a025c135051e003c0098021007600f401983bd077614542da85a90b3618841db82050a72012c10f80f701fa1f5c3ee8c19182e355c6a18f4b0fa2224446e8fc916fe193432585e50d8e1d24338888d102a0d7209ac0330076350402580ff01ee3512025c539001e004c010803b007a00cc1de83bb0a2a18842d485b5043e1f74448864b0c9a1d24102859b076e1f5c3e888530a3e117422d84e908fa1b141f18d471ae219ec10280791f921dcc1ca85e5026a02f411683c700961c9a6a3cd731b1a01e41e387729a8300f40198d688a2b145442cc859059a0b3c69f48599a8a0b8c6af4515857616d42d485250a3e18841db82b7056a0d4c1cc85151a7e35ac6ae80f705b6082403c91af1ac21fd418a88590f06356c22d804908fa0f8c6b245158b6a16c42d685a90a3e166c10282e30a720b6460d8d571a86351c8d783151e6e350428a855524c63552932c0331b49498e7df8594a4c3144422e525f8c26176428f85a70b4a3efc80347b59f2a1ed27bbcf771f3949767c1845d10a61eaa6a5c3e31a95201642c8804a4b7477422b525985c206147c152578da212a292ac521047d494e16e81851eee087a928c5a9081d493e2da8410a49b42dc74c47b58b3e1064201924b0f6a171a925c07b0832028a924c3b701fa01dc3b9440380f6167c20152478aa60fa402283cc917b0b847c78185117a1ec47c1524587d23bea921c315047d49063698708a2531554894523f8aa60fa42bf523d88820f823f2c7e50eed100e20c8402a4770c5415a52398e661cac333c6670e11124e3488492a463146428b842d07c2005c2074f4580f6167c20c8f4508050a6e127817106d1002607f82c5054248c410f40038006143410c87d71e961ffc0044003853a000c40187dd042d002614e829b0a220024125523786fa193291ac755074e232c34f52338a72188c10f829f24631ffc3eb522fa0d21e1c411522d83ca43b2915c0ff0c521172914d1db1115489e64b820707320e7411582290f9e1dcc2cd807504ad489600482a0919720b44655223972e2e6425c8a2ca443224444f521f8eaa1a7c465882d07552de63aa83aa943b0e641cd839716ee2de41c18a1ca43b02e4860c1ef2181486e3b987aaa4330e641cd863105de0aca90bc39907360bb488d52158fc221e28e6c02f2399484e009801b016148461cc839b0c620bac159407d8c4203dc1db8c97040e0e343eb87df0fba214c3d8889108b611747c1864b0c9a19cc09886c5097e057c0f087490d463da44648043104206fc3b9807d09353e3e3108f8ea41f170c7d6520d8026006c905c0eb016148262d0821aa40f125c20252058fc20862242c4850b8d480e1ce839705194806449857ca3ff154c2be51fda3621fd43cc91b2a3f70e6c1cb834ea3a31bc48e851f98c760bfa7c4cf891069026e04d8772a3ef202c3c851f58a3e17628f9c399073647c608382b8a3df04c48a38f659eca05423fcd1950ff223328ccd199150d47b634d8a9aa3d7149433551e9a16e15ea8f3c5bf0fa1479603c80a2a3c7109444251d78b6a024c12b4c97992e475c1ce839b0a2e08ea3e9c7d30afd478685b857ca3bf16843e851d98a3e103a3e5c7cb101d475e64b873107361cfc1cb91d7077e0fcc8ec86bd118232f28eecf49106946e637791b8a3b31cc41cd873f072e47628edc4ed017e06fa8ecc34f068e198c35a51d787360e7400782388f6b109406987b4a3ab1f5c7a888849a1332f468b869b1a11474e2c686b49f0f16a47c351d18a6e087c2428f5ea39f0fcc3be51cd80de472e00b80b0a393186c22343c98aa60f228e3c0810b4610128e2c07b0149470e2f18888a38300cc1fa83bea37f0e641cd810d821a18dc15c51bd8b5217628ddc033077d46e67c487dc800b46b40514003800600141258801054146de45386068ffb1ff444751b586ea2d128d9c079014946c61aa91af8b422dfa8d6c7970fb546ae0d08185141728345058377143546a61f48553008a0f3a8d3c55f07c5469632588910fb9465e8cb8348a34700cc41f51a18a72188c8cfc64b233b22fc3f0821ea3373ccc8b3519986662a2a8cbc7310e7e1ad28cac5e30c09464e1c886c70fa946464048822a31f1d6483dc1ef20f518ce31a8632a31b1b1c37c518b805a085a8c4c5491ed5461e32a86651fbd46162d585d8a17702fc85d51838b86108a8c0c1ed22ff05443db887f0a0145f60ba86dd095945ee3ae865d0d7140ae3a6902aa2f31d9c35c501d83da01a480e517789be45d63b3903ca2e741541d5517182ba45be363835ca2db1a3c194516b8e9a12dc27e51698eb6459e0f88500a2cb19fc09b8312a2c704c4339847e902f202c40b5161898e41d28afc7e10f9d4576147863b060541d61be9074a2b71a8c38e8600a2b3204444351578bc218128aac1e702be12e48245145866a45128a9c335025e19d418951518aee))) (q (q (ReplayFast.packedGroup 6 0x33260f88cc8a1eb00ac74c404b8732012a876c02924b143961ca91daa17b02fc85e508982c64222852c1ef21493fce0f88ff2a1c70df48b8506983ca41a2867c1f921e922be10488ae90f3081443c482f8eb620ba85cc11104353cb62788f2ca13b01e42d08248a05b1a4488c50078ab615743a24fc9898a40b27e3c67506213f0612687b49e6b05ac2564ebf80b60f7a715c1cb0386068a70cc5a50a7614aa6c9c56307c1015e02b81dc884f02ec2134d819b0237fc1628de29b030b741638e3a9a4b0d0411d4d219a420b341658e189a4337e41718ea89a3f347c75f82e31c05347e16682cb1c55346e31982b69a0307ac0a84cfb841e15ac7d24ce3897213f2669c5ef0a55332605c8869204532d605d85e1085532c60ff90ce889f17ec2274caf8e5a1cd43834cad8eba1ad2654c1f71f3d329633186ba99431d4c8a34c9d805a0b8c6c94c918c460a7a63ac75303da438c8b14c71892e105c5274c6d89e613c46364a4d89de13cc2788a4d14ba12d452f4c6d898612e45ea4c5f8c6219aa2a5c54b05ea089262bc75322a9314e24b92610bc9312623686b4987b081443c8fc7115d30de0138ce2985f00b4929489789de13d430c85c68c9715147b545c781d611322bdc64b112e15ea10dc2630b8e086c23a8c2e986b07c479a4c1b841214bc8ef45c78e6e1cbc132870d04ca086c2e382631892312c3788c3c8b8f171c10d80390e6e13bc0e481d109e2098c12c8c4906de30d40d38c3d24460d5461b82ed820e0bb415b851b044922e619b815120760e9a2e3c21b04c630ba10dcc5f11ae31b42e38c8b1836086c62f44138aaa154c64c421b88f2346c2098ca90e6e1cbc23c84750e0e11bc2098d0d1fae1684104852f012e1cdc0e481d105760bb4179913f06de401c62983b70c42192c45b88b90fa23e5410d8c7098a713bc2788cc919f632c437683552445306e62f8c750b8e324404b841308ea347c65687370e5e13bc0e481d109e23ee47eb8d250e0e0bb41b78cd3034e32d41aa86ef24452dfe310864a8b8f317c68690b918ae171c63a8c1b16fe36046804c1b89e613d42aa855319392dfe60d8533040a13c427a8b7f0b36102a60dc02b0a661f5c74c4be58036049a5bfc3b71e961f445bf86290c420d4c65a8fc91a49171e62f8d0d0b8e2f94015853309de13c427a840d0816005c28f8c1b0bf60a2c22483e72139306e27784f5089a111c06980ed05060f9c7d18c1b18a6326e021806a8b8f315c62f802b1a1a14cc6c08ca119c6168427784f50fbe1f6c3cc8f9523ca326c2e34ca18b4200ac2998205083611e423a8d2118e233ec31083b722be338a62bcc5f0826315c2098d0d0a66081427884f51b0210342058ca5002e166c28f83b71f8232842a990e50fae1f443108479195d43960158ce2a173235c62f509da3c23a62848c107024d418e1bc9236853b1ffc14e504b8aaa010c1174ce38a663a6264ecce32026327262fcc5f08ea31b2641c2651905405e076844898c707cc3ad83ab113a404262fcc6318d92f9627984f50aaa154c629901318bd295652a84b917c93ffe3bb8833248d318e6318d0719d63ffc237872f0e7a1ad420b84f119ee125c5ef4fff9a0e318c675841708de343427984f1200e346c34c8cf7092e405c0f68bd50a0207b4195887f0f6e3ffa80bc4ef09e22f6a803cd1b0d36330264cc4f309ea32648098cde99c3041c15b4c9b81a617ec2264c7189e613d42aa85531936404c6704c67a06e1812631c47918c611b46388097039207440d1841709e2319c24b8c5b0316293a7e4c631020e0bc415b4fc58316029279bc8c51111365602485590799364e3108d5f1f05363680086a291c71d4c4714d8996be284425c8b5c9b0313cc27884f5081a102c00d852508cd104e27884f5012616d42094d738c620ada6b5d09b0de9359632e83509ac71cdc3978d618cd21c2a6afd0170c99357609181a49ab702fc85c4d5589e613c45ea84b717b1352e0f38d498ef613f26a3c0f70c423f4a3cbc7590bc207bc69f83aa8ef740dc30340a381461e5c3bd4d418eb20e9269fd04b1051309684d86f6982f0fa466f83df07ba003c28b83be912f224444b45478a8e439246ec28706a1235e27884f5102b16a420544e18ec2138481e47ef898e027c0f1874b0706424487647cf8ce604c43aa833d0756209c3db885f118a055424083e90d451ed636e817506dd1c9e3a786c521391afe1b982cf0fdd1456260869f200213f2116c05d20c5060e800869e826b1d9435e404b8ebe1afa023cfc5054100ce6a0804b24ca04d4116804705c618841dd8033004200447ce87d710a6117424a841105c63e743eb8f53040a14546c84047804204d49328539045a494c17182050c4200cc1db88790fae1f7c3ee88530f62224422e845b1f06193432584e90262060c0bd81870e921b1433986f911ae236442f88210902126c03d8783008e30940df422d807600cc6a84135807600cc09a404b806600ec025813581ee3542025d265009618841dd8033007a00ec010800f026a34fc6a682050a7201ec11687d7043e0b7c6a4422d8a3e166c1db88530fa21dcc22d847d078e352a09ad265006600f409a822d1a8248546a0853905c600f40198135045a012c2cd8621077600841db885b117e1f3c22d864b0d2a1c9c2a983c710f2147c3eb877300f6) (ReplayFast.packedGroup 6 0x1d5c81f532f83e61d6c280889d20a54bf632f86b6a53f093489b46f98d8e057437c44998d8a057c25f84988df34a7c37c4a238666288a40dc2b906050d7e891881b06bd476e0b792fc98bf150c62f41838ea6060a650c75323b6328297ac5ad085e102a045c7430e8216bc12b92f5011607727e3cfc703660d72996c4d70e0d232e0f888caa0eb375c20c8f04a0930dec5c446a18c861a8489e48cb813e130c82446a191961a82118c09f20e901260248230a65701a40a95329824606a278cc7491e314ab619d92aca64f1344658532589ba1c2a991c65706054c861bc837b14792cbe05d80b9165d4c7e01780b08f930e143e44195822e0652968d2d117554c764659146a5474a8c931531b8e6a1cb426e8d6092ff07ac0f0897ea63316942ec4e939c123a4c1658e42a62f07cc28053158bae14aa961c8a50de540963ad902482af1cd496185d502ae17a2989c4d30e0d4c469888337067626f2988ca9b067a2692970c2a325c20db24c2c38313090f4602483d080df00bc037510f8ea601a484a81b7221d4c3e00a801d0161472e00791caa61b01e4985c5a11fa54c266e583e91ba54c1e08d81a0a60b0e0c42c46a580561a925c3c379170d4c0e151829aa603093c04a52f5811e4bd297fc755074d3fc61c88ff0861f04bc18752fd88ca12c25c6c5c320d928ee31882b4945728ac5a88b8d06f228ea5dcc7530eaa2ee2934c75524d14bee061805ea5f3008c0128db0a5ef118424752f58b5e095a979c56307b94bc6061813d00bd4bae28b92eaa5df3b2c70482cf1d254bb677b8f0b07d2367a961c6571fed28b61b9837f070228b2875c5551cf128e60f08a38832b0dfc96190eb03294bae28c85f898231d3c60852e9898e12fc5ed4a2b945628641ba8b4294570dfc1b98a2aa5cf16b420748578c62215a972c0850106077293ec673078649f42405223a446218a971c2a31fd24b860e58324a5bf1a6c78752b1a562256a96ec74925b7130427e52d982be06fa7f8c4e71fe2338a3e4c6c5097e057c3e452d7898212dc5ae52d5a2e21a82969c86110553d9633981311eca1a8a968c4bf1745118e26c8462a59f19a438452cd84260ca2965c4e30a594b2685e92c790a220aa962c55b0b254b0e0f2837f074d49ce29085250bf13f8608b837f03c20e9c413882b0f6e1f1c93947c983221f247f052c1866e2a6a872c15d21c9233e26b88cea51f19a494752bf864a0c8c09e8fa2a55b1d3408b84c525594af6236848aa577114c8b152b987a6122a95bc035024d4ad60b492b385460db2958c20f04260c8a957d0010d414ab60f084fd10fe21f43db8fa924e749cc0a84cd38be6334a1f7c1e907dd4a1e155836c88c7118c79a47138e264a1a31bc2130c6e14aa955c2e11cc94aa602d8328a54f1b2c0b184988e2719cc42e88c30d451a9629b8e988d431a9438986a0a54b03440ee502583e60dfc81252a38e323f8280fd08921a642f2427c1ed025e407a09bc0bf026e213a950c6c502be1bdc94fc7c903214a760988e56a5370cf4919484f878619fc42748e78e9244f41c0864311cd40ae3a484c103da40ac38c8514a53304c40a7501b8eb607ac260901b22794a3626d906687df01a41f7517f8ea6140280fd01f09f5348608b833b0ea64a348bf4d1f82820ca2333cd1f1a420fa43335297826e11fa802c72d0e761ad271fd00509f92a9e0978131154d377e0f681e9133535b63a98b169a3f347c6ef8e3f1cd5199e3338d6ca52b045c0a84e3f859e0b8c71f529385460c0a948c1c10959213e427842a87df04c494383ef02a920be2628383105d4a3e271870aa35f1d448d7528782624a1a946c1b311c14a2e1518fe903960ca2944c12f1f8d409626190248f971d4c3e5528787864a1633984808f9707b43e552838eae1402940c12f02a137963ab84f89bbf347c6f24d219a42377a93fc80b062549f60db842a8f971f2c8a9527b9eb2050a93cc675066a1a8a473c8e710491b8e37187d48c3f187c3e843d18ab20f4293bc027186e0fa40228050a4eb0504193510f83e2140479980d89af307941c188b49ab3219c412485982be443c8904667842a21646ac82cb1af1055e39a872d0ccd054e0ab81ad02a549ce0d9819089ff1d3427f527180b208fa843cad106662ab272bc1eb210d377e72b8ddf059e38da937c8e9065149b608b89f29b1b1d4c6c6526b80ba3e8a929c05924a53d9e33a8f6721b53c7678e857c9adb21646b65269874e232c35151e58e6a1cb48f24b83826204bc5c141838c86060c28052678c86451a932c1ed24c944060979100a4cb19d4097875324c9481e588920715a14996280887f0f6e202c4628fc702a20b3c34f52638e92190c34f52618cea04bc7de52598ea607b428042418fd620dc1205253863608fa91bc419085148ce0f59206a44720b41d3521587861202808c107056920be808889d105d481e3ad90b5105d479626e8706a3bf1a6c78a4ff18d963fc26c6cd8d0a01476e80085009e6f3cdc35151af8c021a8c8b8c8c5115545560fa81a0a29703d46484711841e1c42004c62900113dde0158f76a26313ac8984feb83da3faa870c21321c1423e0f4908e9f8b01e47e24f8f85c23e3a89fc2cd246522f629a88bca23312dc8a547f98bc61fe286dc1e921b541fe0f7907e89ff0dec27f4e198ab63862671c1e719c5)) (q (ReplayFast.packedGroup 6 0x1a1c35e541d8bc61dee3ab877b275d4b0619e92c0a1f3054c0f590f8853f03fc14f42198a660862975d2eb2631506e2d4841096f72dec1978b48a4f749ec0ee51ad8422083413540a18056087c8d680a08b2314ec2ec851f0a321642a0cc5270a3a17629cac2112729505e816926b24e950563438324a82714fc2af83ed0b29504686e81a08fcb00f42a683be845f1f94117422984521dcaa07c39913dd503601481850149502e1cc839b05d20ac209bc5e7026d502615d8fd6a80f14e48ce935088bb188422e54058a8a46f2931c037016142de2998c37216e48fa461c9ff022e2a62404c331052219d436388091186498a7e3c1f70349202640488131f8d22769d7889d2671500e0b581f909aa0692a00c0b90f814ffe342848aa7d7186c35e46618cc2194c29553d383ea02b40d3417382e64faa017c02f27a54ff646d86f4a7f70bbc1b653f98daa4f7425753f784b61ed29fac5430bb14fce1a18ca8a7e30cfc3f353ef82ea1b741b648db91b620b41d44195866e06529f6c6851f194f762a193dca7d705bc00f4f67866a3d9a9d2d3a50a554fa60e684b0a10705d484146d58daa1b6429553e788be2f6a9f2c5390dde0b7c9a853e397fa0a2c4ec53e1850649aa9efc5a70b5212a29eec5a90a5530c6132826718614f2e0158052880f13b427480810b46101a1ffc3ff279613229edc76527654f663b393b2a7a34f443eb53d785c64dd222bc62109d213ac22b44c989d2139c26453d590b61f8443c53d18c4213a427593d0a7a7022400f53d190a6115a264c6eb099111667a48458a79f477422c43ff89da13a42cf83fe879313b427583c88997061c265445989d213ac07b8458a79b10049e5cf5310dd43c60e1848c879701141e5407f9e9601fc12581610ee50a7e314829e880b167c2024511885a0fac2b5429da50643c424040038612085c00187d70a220a729e4c6510cb6334a9e3c39b0d0e1d122e9c5cd0ba5493e049924e8ad701742b545898b1216142954c71830e31c29e2c069131115ae2b583e089231a3424853c38c660aca8cfc539233d4c7626384bb142918be2a283be8c5b18bc3168744a06707bc3aa931d0755330605f9032997b330465e81dca77f1d6c9df53c18eb24efe0f990b4a77b1a0c340852aa7770eac0db88270f6e449a9dcc1ef066643e486d53158b9e4c529dbc769068a32a28b9c1ef22e54ed633986a2a7671a1435a53b18b1a04d28b9d17301bd4a160989284a24f07a4893503ba0764ce29d6c58727594ebe3ab9166a75b162c7d253ab8eba1c1a34ec75122ce21fc44088c5115a1a749d4c71d0c0d4e9e19e8830a74b007420853a38ca232b29d0c68509214e7e1ee92f3273b159c3a2539ba00e163a9ccc7670a114e5e2bb8a98a72b083c13f533b83de4cda96ac57725aa4cea9c9c1ef07514cee3a8933a8ffb13b41ca85e70ffa09da93ec5e10ea215dc30388ab1162217c93e5391a2e6037293ec85124f94e3e2f09336a71b17841d24c2587021d3c612913ca71716c420553898e521ccc35c538789c61c3a937c141205a3dfc935926ea70b19a43874f7986a23de29c1c65d195941de2c485851f490e963ac907707494e0629d851f0b4e3efc2c84d4b8eae352a300c3fb0bc21d2c2e184bb0d8a1804458882110a2126c9bfc1b508514df678983e91df94dee0e581d301294de61bb89eea6ef15142ec4fef93e22b541be8ab2993b14e464e4f8f8a6a3e3a45ec0291179093e1278fee92ff07a44bf485785de215a5dcc75117714a2619a9288a10b179c8425375804e121a231c6d508c54a36368928ca4eb1a4493a526b8ad649aa28ac7490a29497e29d925ea6834d049414d938866364a9a7c60b269d4dce3a984fc8ab7156c29f8592a6e327d455b8375158d17e62ad85f8a6df0f4c816536d82aa40ec1d1536b839612b27cdc28b26363e6a9b4c1e5208937960af815d1575319e3ab8c671bc94d7e13283048acb159411d50398eae40e4302534783d64112967c2650e114a3e53990bb15913e6e39a872d259e09947cd5207958a0cf45714f9b8cd23e6a822d04526713e6e39687351f360c1423a870a9f371cd439692cf1f361cec9a7934704ba16e4143832b0bb60d3c945928f240d4a2e1518deca40f28e4903935f26d24d24261933113fd3e6e39a872d2516156c7cd87090b4a0a0c21e85f8a5171cd439692cf0e764d1c14185a5050e1d0c39a87410e5a10f42fc8fed251e19a42dc87350e5a1c2c259832b0bb61cec1a78a3925164da690393492662318c5685367a6962b429b2cac518c62b7a9b1c53307d201140285361958e0ccc551535d958e318c5765337a08a4162903d35d240d1f3e0f587cea08b411499b5015a02a49429afcaef26622bb29aed35d266227f29aed33120f22b3a0fdc1fb07614d6e119834ea6ab4d541a7535995e20cf45635357860a4d5618a83029e2f14cc78b53538c4619329a8c6210c994d3e2ad934d8a76164a9a5cabf06ea27fa99fc375267d4d2656789fd06ea2af26a4c7571a914d1e32f8caca68b010c9a1c53700a3009c028821e947307ac51c53418eae1dea69fc7591a7e416a99fc15d2459288e19e8a22a67b07ac19e9338947307b451c533b8aee181a99cc75907554cde3ac8604a51f1cd4396928ea06f40dc301533583d6053a85ad0b510614cce0918304a663) (ReplayFast.packedGroup 6 0x116a3f1c83f1d651e2e1d985531d62144629a862123ce4d42232c45d08e63aea1dec41b08ca3ac43f183bd0b3600a420c841b076e03dc28880450f161f9445f8eb51d5614bc2a984730b6a3aec73f8621041201e47e9478b88363ad471d847301363aea288cea5077a106c20c8a050fc614443c54a058a32147c50283eb077e003c1f0842d1d55281675384731d511e2e28c851f07d61f941df8e39001e1e2a3f1c3bd0a321f8a1dec3bd08ba11a4758445d88363ad21dec41b1d6a0ef422e87e3a38235d222ec7e307ce11cc07b8419140a011475d8eab117e10442078553092a10941e691dd08b928163f1895787d63a923f1c4730fca0ef41df803312ae106450285111d5e1f8c75445118832026c0218e711d5614447524a059c721f8c71b4957808a255c75d43bd8a923aec20d83bd1d6211962348eb4877b0ef428e8465003e00fc2a689579c76026e07b83b70052081417188791eee026c3eb44658a92153420c841b08ca3aac0788411092a38ec75d88790fae214c22e8eb088cb11a423284111d5922fe1f98eb690b30b3416f82e31bed1bee37d82cb05ba3a8a37dce15058a381a202c0bb03ca0e3c27693390f2e20ac96c8829115a20ac42887a50eb207bc8ab85e1017614bc21480dd0b3e02642e48f4308091b9682a80da871b04bc8fb92888613078c04f90a685f30e1432186fa85e30ccc82242298b923d047ec407d897e2162001cccb038e073c03e8c6904520bc4001818908e6340a178c4730349000e17c82f100061ce41cc8731038e0e741cb8a05141a0c24284870d142e16e42ea81f30eb628ac2f1903e861311cc11442f9845201f463482dd058e321c90c8cb285e308a4239807d18d2000c1cc81c7039e0e5c68181a5031209865058a2d2642289a114c07d18d2000c1cc839b073a345c17082f9190e00b429c8229043e1f5c3ee87e111220bc468886ed1f1e2d144ab8b39164633cc8df8cb301ea188c1aa826085e301f46348d1705c208a413382f084530be4643807d18d2345c17087390e621b84385822908d233ca17ccd170e721cc4967807d18d20b8413182f180fa31a40018399038e073c1cb91ab188501f623a839900060e6c88d8cb308f2345c164807d190e1ce439881c7039e0e5c681870b0dde2d145aa835506ea329c50d825f034d01f623c807d286d09869138ca680fb345c1cc80030736446c65982c505f211d468140038576000c65991bf19e601f46818ccb04c231a490b82f1190e345c17cd3e50a72481445f426180fa000c65991bf02220984643921908f509860018cb3237e33cc03e8d031996062407b82bb005a04647ba87dd231501f666584731a2e000c65991bf19e60aec0ea81d90e62071c0e7839b0e7e0e5c03e8d110dda11d463482610453188417c407d88e60c241148003196646fc6798d170c420aec60a8c9707320e341ce839708ea192c63483e701ee09a464383050a7200b417c805306561ba437287df0fba1f6403e919f0f6222443bc85550d2e4a2408c90630afa202c1c191c316490c262398d17000632cc8df8cf303aa076439881c7039e0e6c39f8397188611d4634802921da3dd43ee805304c3321c1739432845311cc13086e103aa076439881c7039e0e6c39f839708ea31a41848c430342061450f8229197a1ae451143099a2e000c65991bf19e61ce4398870908ea31a431086e105760be41348c8685f314e4016919d0c9909860018cb3237e33cc1db82bb192e081c60a81d503b2071c0e7826105f232f490882e705d2345c6438c690c421bb429c802d01ee3444617854518863dac10f83e70fae1f6403e87790aaa15f43e885fb0b364dda17cc2610732071c0e7839b072e0cac17c8b7706fa287c2398d170dda344423a81a104d20c1217cc1c7039e0ddc50e84731a2e1bb4688847504ce0682130c39b156108a60018cb3237e33cc90882e705d2345c6438c9d18d1000e1148475192e071c0e781d503b2000c643822905e632f4184873105f2345c66587390736340c38586ef156108a60018c871996325c103873907321cc40e381cf07360e7463480f521f2340c0d281892372329c8eb826104be339c688870d18860ed403d86f1005202945128a0904521e528dcc355281d43e60018c8704c631a466581c7039e310c0d0818508e6000c64382651a2e332c39c87311a221c243768a0280070a3c10a94390006340c0e38ccb23a2329c1aa81cf18d206940c4940e800711e400180270222340c0e387310a12332c8e88ca706aa0854147873907320e5c68b82fd0e161bbc1958b9117321d6c87c40039a06071c66591d1194e0d5415d8c9703aa07640e78003197a0bdc68b862300a614e48dc51d1a3a200ac12d8c42a3a30e741cc91d719ce09748e88d10814b01ec0c584170149474610a8ccb051e0aec8e88d03287311cc23a8302a86f11bc679543581a60a32a19ccbd0d722302a18c08924151a262798688a85f18cc15c525d8e96483a0d7c51b0bb1038607b8c2f05ba143492e40db81b606bc07053a98ea2209c41488c5115a4ea4351542d872604bc3d446418c821704379542b83960db2916c74f02be12fc91654298176463a877c4fd21de126a943c6d7250d509e36987a2a06f40dc811480986f620229f9c76927e550960b584db1f26099c0d35423867e49d2a10c343283f)))) (q (q (q (ReplayFast.packedGroup 6 0x3ebc44188a72046338c30284b3126616e436887a292230a1c10682111221513e186820d003a084400a9449120a25c40f3943f12e625a42f184c3289a40e2a24d21d28920dd447f544d8b72512e905826aa893511c49b51a1859a4682a23c8ff286e24aaa1fc211041a50fc4a454418bc6255a90ec213042225246f6891ca35b19a417e519d897e44924a4d19d061a08341089441235a18644a4891d051609ac4778097243946b68d6830d04da083428e852704220a342ec80eb04d551068d68920a873048c1a8519d842208348ce826b042608441b48169272b007400a920aa33b1474293919ca61f079484f51ad850e46b286bc1f721ad46b614491ad126e0c34106821111de24f44a481f10bc64e54664930f20714e56260892aa61f16e404b826aa35b0a243b78793041a147429382110bb22446987826a861b2444141830c92f7084c106834512f53ef6142844c91f30cac109820d05fa197c460435b8cba1aea186c8f912225104226828512210c2e1ad830b061a3ef24bdc66305f925de05d917291e723d4479837511d924260f7933891f32444495828505020a0ca2082130a3a149c10889770b7217646f684e112f623e447f809f11fa23d447985e106ea41e247cc8f9013e24224bdc5b90426084428e85270bb237b449e88ef124223fc48e8375272925de1408283288246b404b930f28721384a2388fd12ee25cc4b3897b01764302a23c09728822524a2385e1125d511e2e1874b125e23bc49080bb03de3eb2a22d17706a141be36384bb07f641ba9c7c1ef271d4e560f7918f01664cdc2ed9394a8870ddc9c95441819e17dc9ca4f4387f63d0aa1fc5d504d60a2c9874f4189663d02777c75f0baa1b443864e9f9dde39341668e9ea87b1b44385543b897e46e2a1cc2130422467aa1bc4c3200550ce3b78792a857070c7cf5421842608446f645f18be209faa07d1d30d761a1c1a3522f867e32a281fc7330e5640fc1b652158786212c42e842b0e3a48528b4d22f22d14f9632e84e30e1e048c994834104d214b40658302a2bb19d409787b7101623140a892890d3e04448ae537f8cba1ccc9d68caca6a3022483e530b8702295a982c6d70db61622980c37d16a94bf60f381e503c626e297bc61904d503860c280e0a5bb07ac1d152d98a761762967c1eb20763402961c1f1214d474e3b291d2a55b1d7482052a58eba4bf2845c86b2116233292dc7350e1548c63b48ca8a45f3ccc435522d8b86319a914c38f02be48ba913c687064d4896113917ea4331b4c7fb51f784b644da886c7330e15436e27691f69ecf1d442bb8f669f1304bc19a910d21b53d3e0f59338911f3d3c91f4811911e2044944448187d21202442c5311f12221290bc1ed25b9409e0f890268edb1db4654505f90a220841fd937f20bd48463ce80d8a40b0a8c17f500986fa40228fbc5e7245147ae961887ca3cf07943ac930490030e0c91646298c5220028efc38320054776223845123b7031421b51d98e9e45ca8e8c3c32109470e3ac8606a323464418851bf813e33227c0c3fb1f0106460f2815f032146e6362874f0ded44ce89990e2a36b07443a2480181fe0d5415088011fb146ae12c8e8ea33f05a41b450a9840a00ac03d90a8a2bf081429b859f22be087a2f2c7951ea617928cec6190bb1390616f82dd1c5128b67208a2ca31716346524e99804e14dc2428e98a2ff0a8c19183210e6650aa024c559009145263998708a23b12d480f511b82d24f4a87cc0b910d307c406e484d87f62134422842090b307c443484fc8df7216437d50d39e62220427e5063863a08fa82ac1f120711f3609783930f9a449281fc1c11f3d3f4e0f893309f7707dc1d84f77868a1f9a68bc6c71a2d3dd62f093309e87419486988949e831dac81e4f1985460bf2759c37d231930d604f8c349d5f072c0e181a48fdb033c3f64ead85465052755c2df1c75046e0b2811b03493aa62c693da9d4f170c81c4e7183da3c648ac9288905f20bc5764e4187060982516c261145a46d271cce3905be1bea71cce391bd20b246ec4e39858e0b847204e378e061bfc3a24e07885a4942417c9f5105e2bca6bac1712601347e1bb918c9a2f13140f3906c9a230cdc1978a9e9a0716942d3874499e704bc19a914899cf4b949524ccb8f6a1392659c33b1515329e1c292ac993b0b641688eea990f2b4c5608377163531a6343917a98871d7435e4c158a3247aa5c8c13b14092dde34292f68cb71cec39686bc8ca3194432d852a968b398434d8e64964b477c7884a2b8ed25082513cb1706762a62512c3851721288e09d848e943b1a14348834c941b1d8c92043e58ace1a141f24a0ba3b61392125c355244a092a504c70527e92816342848e92af130c81c48bf83e245fa41fc6911a3d205e1bd8291223a205c88847e3808a0edc7a8877308aa46a23c5d25b235114462a08fba889311241458446893f0234218840c88cb127c9c5445d8c36165a03ac0751bfe106c23a8eb4877b48c421683bf001e00448ec83e080eb01d44ab8419077a004403a83bf1d5648c4752409b8c42467a03ac3bd0052106422e846908ca026c71d87e5117e3ac42a98535076601d407b86211d560fd40498d751cfe0114104930a8137119422e846907660ef4008820505c621e43eb87dd10a622443c587e301ee188404d8511078e) (ReplayFast.packedGroup 6 0x1bb42d0864d116e3d2c3ff824a911f223c8d44caf8f6a0ae2516d2d716be12ec5b5497b8e9e4cfa4bcc5e30b0125d6260900292e71d2c2e1919492e31e548d9496f8d0a1ae245cc131117125b60af919c92d71d5c303492f817224ba4b4c5c3208924de25f893692cf130c8df4965825e04c4120405780b6015a4b1c58b0b0e14aa4b0c75720b9257e04f8f968deb1d2c32183390dea426c6a0495d82ea1b74959495b8ec63582051d2b505463cbc05149599f0e10442d8870c92af0adc15f4955910e20b49d349538b1a503a4a6ce53059e38d2066c0cd003d25269bf852c92874c5412892390a5524f605780a9027d24ce499917a926f057c8188d591af124ce9c1865d1f7e3864657493182be079c877492f83e240a2495c28523ad248625d85e120bd247605d813100d24854908458389a214240e1912c8b031304753424184820122285c5830a1616022b1c5632739246e25d85e10b861d2c362905f11b21bca488c68724dd24367b685b30cc1242e01691a0920f07ac9b64905839e46d2481c74b21cd23f60f783aa91f71d3ca2148f9870650ea47bc4bb1f0123d63a78d1e91e7178c8e148f1873e28b2477c6d1265922760f9889c91db0d0475648eb8eb64c5a471c08924c5206634093a2877b0fac1de430d820e502a063c26d061a031a37cc39324c114a61be86f88a2b079c71f44db897e4a821abc1ed1a410cb60f68514832b07ac0ca430b866e3f82178c393226109c61b99320841b0594983416386764992051c733065100760518271003a10fc49b40a3929209c43af80a30baa3e4c106821104d6025c144828b02c60cb449584b504e20a240b1900312410076138816301462524186820d003a149c108840f251a0a2c2ea828904d6025c178832d06ae23dc185896886af48740b1830d223a12d4801896a865b0c344b788fb06171d6c83f42f184e225242ea80a30a4e0074207928d125624bc49980a312920fec271816304263a6c1068e4904e2252428e80150e1e0efc23c84430cd23844165895284e3136c138921d01462524186839504260834107821105e202b4185826b251a16e4490893d123624cc2f18759107e0cb427486cb12620d5c4a1432d81462524109820f0d0e0ca42718f2485e3028c13880ad041a084413585b909b6058c1868921127a178c1d2832d05e2245a26dc28704e10d5e33985988617252405185290a3a149c2918f21274a136c9e941638146058c0568949041a084413585b905160a1c1098ded061a24f448e89210bc60dcc48b934705e3028c4a48213041a083c19582fd0e0a23e4792832082c725241868395041a0844138921d11de02e417881ef061613a40b185d504d6025c3e08213041e04bc098891b107e24c2185c94904e21d7c05190bf12650bc6490828904e3487449e88ef04e2028c4a4876303ee50941868949014624cc495878d09c224da14ac757258502f692c833522ba21fa051c30d04da028ca1f80bd0519028e4a490f3014509c6186826d0519080e3b090ae817b252485580a3926e080ca2d84e7289e0a1ca1f80bd0146338c1098211129237b4186839512ce243447e835706aa0de405c895512f60e344bc420384062444a2742038eae0c342f1945b289e0e7c05185b9207209c410189070316429a138d45b061a178c2dc9039098623fa137c5e305e1091641587a5214902f60518213042225246f6830d072a083ca248245017a0a242ea828b12b624144b1945711ea20fc1bc80b912da2534a2a826f068225d409888e284df2524109820d25620bec17e8477218d0916a2480a3042608444a48ded12ca242c4af897106f209144a940bda892028c1098211129237b447f80bd12ce25844b9837912aa091619f91ac817b51240518213042225246f6820d003a005405e826f11e65134122426f861a09b4a1a40bd8146338c1098211129237b4143891b0426083c41f88ef0eae0c341ca80b9123a24c41ab8fea8147514449b80a3120602f44ad943712b902f61098211129237b44ac890302ba0a1c14488f112c21d5c465895c8147084c10889491bda247418680a30bc650fc49e40a38426083c1378e6f19c60d64186893728b6139c1ca80a3017a09dc3fd812f037d02f649b945b12920c3405c80bd0b721754101824511da255c47e4245850e5102101c969050e23da05ec20d04224e5413540a38426083c1378e6f052a338c1868245126e083400e8211002a09c405c80bd2896083c1068e2d1292080c2dc85d504ce514c6da802b286e23ac0514271a0a63ec413b426f99c60c3449b945b04e209bc1859447061a516c4a483950ec60a1c14488ff127a23bc0ae812f10310c2e186826f04e2139c1ca835905220c2c3ad945905122482a2dc1f303e2079c482828711d951663ad87530eae25cc4bc897b12a95146a288936a8af258c0ae8904a8a707cca29830ca8a35144a23545592920c3413682130a4612cc863870f257e35963348d64a8a724342f19336a8830c34482897312d2079ca205447a88e2482a28c213041e20fc10889491bda0c341ca82870512247447f8937127a24c4477815d0eae02e47f551ad9292084c10691ac912b12e444a48198eae139c3c381bf10f6229c40c90230c0a0d7425985b90d821c32671d44f0512513c4a4830d11fe24dc49e82870bc61d5c4778fd10ff6)) (q (ReplayFast.packedGroup 6 0x368c7888e6326c63bea8dfcaed15e2253456351b78c5a18cc18151b58d0a050a8d6c97d00d227ca8d0c99f00d22b8a8cec5b70a551186230848c92c71b6c36b8962a07f2af43638b148d471d443514c0f8ea61d24607437186e21b5c81f44918abe12428a5c11f003d43de39990f6a27312343495131a77a1ad287bc5b7206143be316912a8f93045c3e450e799ee08e285fc1f5034542e681884eea15f27d408b8a8e89b7136c575509b8d0e0d0495250998eba293a84ac333156141fe388823ea0c7079c0f1899a908712f4421505f8b4e1b5c29546898d121a34295505d898a2842198c6750662060a829d3091a6d223e34d888ea07f1b6c295427d873a158c13e4fc39f86368a5a9cb531a6d40c6347868b0a5512be0b984aea05f16c427750298d521abc27750179f7e3612244c05b0911401e7618ee70d363baa7fec42d1f65357e6af81189fdb4ef435b4fe78ada3e927f0c6870d6d3f1e2b490629f87052c7134fbf8296384a7dacd71029637ca18fc227192e18cc18f8c930a553ec61a086ba9f3b197c7c9c75d0e113e460e681c503493e1e39987290d6d3e060ce819903b93dce9aa83509edb0aa400f4f618aaa39d27accecb05c638227a9c54523750abe157852a9e431c043164ead886e1132729c2db1ca503a609a86bb0a864ef2071c0e901c60772753c1f502d2068a2aecd73056604e42ae4e9b9f4a1c1a71bce370fbd392612885b69c7f1b542544e3780521ec43cc902e8abb489c193855d0b1d38b609f848c9c3318848d244978cc2125a708c2e31dd537b631982b48c1f183c96242298b4208a26b1c6d5095d0d9e1b382569abb0e6498284ee97bf03dc0c3802917be1eac08c400580f600126aac1711a3705b400f4489891243da4aac0910821043e09c810e929b255492c46fb8df625346ee4d15a42a46da204c4090db24fa421b432585460c92686c76109a61422683cfdf1a07031c13f4cf780b201540ee4cf1850e0d3a675c2cf2295339e369870a99bf07dc80c4cd9881e10342d884ac99ab077486e84f280af1a1435e40438086015a2b1c0430ac524ce0218932921b010c4864cbd80864f0a64cc04319cd324e0218d029917010c71b4c7f808649ea63bc043285d313e0218d1a9853010c9cd4c1780864b92316c0430c592f8e021939e94cf010c9c04a4f80864f1a3d7c043200d012e021804a8e8b010c92f4633808618ca39ec04322711cde0218fe68e5f010c3d7471180863fb22e9c0430e2115060218fbe8a23010c7e144f580863db2279c0431ec113c60218f5889df010c3a241dd8086077224bd3bd0d71113e02181971ec1104e021805707c1086e5338a4e82f703cc0bd81188087010c27784f507ea405a0edc185014100167ce802b0009075e1f3845c8393148428d859280a315643e840438086075c61481c9191601445f184ef09ea174c1f98d0d089a4dd429985fb03a31f643bc91fe80a3010c61481c919162f8c06985d307e64d8c686404383ae30a40e48c8b09de13d40e88be309de13d4209804326ea14cc02887d901a61de4227857c83af30a427984f507ce075c60b8d0c83af0f9c27784f5239107468e48d0c8393125c10d81d103b6075c0e48cbc84371cf424b872f189e1ae40eb81c904360c9c278421b892e313c614821b0a821cf439786b90c363ff210dc14b043513c67cf88c0892f3f5c17a8511092e341c39b872f09de07240e884f104c60684132870909c9316e926857e97c72f8c627c49708e6341a5f1cc4f2812324c66a82dd17c631da627cc4f281231fc1718be318b5313ea0482df05c22f8c6274c53801e42625f1c49708ea341a5efcf5310a6314a5edc6150b2d29562b085928a23144485c4a4d8d62117245cc27f0519225e29c82cd26a5171e2bb8a008a4f07ac45c44978966149c64c88970e6e1cbc385863b0e1a13c427a881517b613bc0e481d10a5a2f7c24b81a5149a171c5f08a5497bf13cc2788bd517be2d7244bcc990a4e12cc27781c903a213c45278d55034a04440f68131112e05443db887f25062f8c14488eb1745225e27885271932293c5ed88970e5e0cac19b8ca91745326629384ef15d92f6e25981c903a2358c6ae8bda97bf18ec32e8be117bd320e9608ba906762d2224bc47119d6125c67b4c6d82463f1a623c9d3096e273a5d1cba3096e2eaa620caf3096e2baa610c13123012f860f6833b19412f6e29384ef09e2293c5f38bdb097e2942527c8d714ae12dc52748d7897213145f048978a4e13bc2788741945a2d8a2e3c52709de13c46c445278a4e13bc27a844707e6171c46b8741082e225c62345c78b8e235e46b8c6c8e83149c27784f50e82111a2e3c52709de13d42e38c408e83343429384ef09ea11341f583f519b21d040758c408e83308406992771905149e27884f50a4e102c3a08cea8087010c0228c988e83186420a8d148ba70fac66f45278e82147c29285270ba5312e58a864316251d063a0873718da16dc12d8c419882312c20b8cf09883106c20a8c4098db13c427a8fb51a2a106c6234a4d98da2932421c15f07f6107c421884b10ca10a438d849a923b07a448e4db58982318a350c33b0d4135e63a690949a83057c27480bb1ee623da690c67f252d0c9619f903f25c20c94394942a9a3f00447c84ce3a4d640b22f2c5a30bca0292125c6230a6a) (ReplayFast.packedGroup 6 0x12262448436921b12e45754211842224322f4c7330d0217a2809c3d900bd19f633e912284fb404c13e85f0a4eb1ebc2955031a0620c9a75fd27507ba3afc2b38326a91b17dca46548f8d0a0f8a922cf11248a368a72acd6907d23952a46c0cf04fd51be4cf833d131d095612a946ea9170ec40e08fe4a91340c41914f55a57e3d522d7c5af0b6613d2a43c1cd04fd0d869d382b882ef0d840bb548588ea0c12327c10d08f51926327850d0c913e9e8ab8fa71969452e092914a9f7f11e47df432f86760cbaa41c6191dad352e2f18d4aa4e33ca493893a09e573cc479545699efe3ca4245848d0ad249c2a40c687026951fe2f19330a8fb157c2c94c9d993a392c16a8e649eb33d64721547b9c8a3b0c16f8ed8a8f34e9c15b41ab9bda06ac083847aa8ef31dc15c851b2631303699c83ab17723032824d0491755346e5a0837716e52e561b9838117292e769818d1b06d129265248b9d070a28baa3ac0f501ee3ac2a15c61923ea50ac146547381da51c61fa8070a2a33d74135465f8cbe50ec7ce42cb9d6a388c1658e5e947f2f145cd8383147d3bc68a88b129dc32b945628377156929261c0837f1491393e065870a97172e2c1bd8bbc9b933bc47708dc9000a393a5c9cba517260ddc5f3546f818e17c2985c18b0141281e2f185e1140d28469858b4914220e0c5b1544b8b9e512a37dce390df54c2e9858bab070a28c2985c37f26154c8e1539322a8db1c0437e90b8a8d71dc4649530f83964c3a87bc73b21ed2a1e54d8335150d49ce15b9273189d4e9e08493a6a83f1d9ca0f546986a20d1c3b394678d0e1ad2a32ca151436284c50c8601142142fe0b584d9217d316e2998c5aa8c7324ca2e546195164efc54b528d8216042494682b2a72f2a6c9cb8a8ca8bf2b5c577857715e130562d68410865f0cbc55747a79efa1e9c8ab4a0994121c1460a49778eb225da35bc75d0d6d4c863b19320a8bb19749fa502fa4e618b22d6c5ad205d054e08b8152a8b730549fa545983ea4062659d2c119662b4a84cd099068d41fe527907e903320647ef933ea8af0e6c3438c92a3eb145c8fa54098d5e5022a2ac4df26513fb62eb8feca8a750fc96c540fa81e2b4284fc71b213d51463b386b4a89f1d74385544d838a10da85cc39b2171512e2eb933ea8934b9c207840d0db240a2a23cdd1030a388a7cdcf9b263151162e790311f36322aa21c7510611425684a8ad4a8832adc563837715e55046a088ad0a87f147c28c8592a8771ccc39486b4a86b493c9f791d68c731cec39a863919a550be1bb8abca85700749ee87ed08994cfe3ae933e8b8f171c4ff542593fe2c64588936d157d504619e8b16a81f15dc569540b9faa1c4294ec75525392e9e5298be907062e9a0d7c525035d471e3a789769e8f22bc7a391c6a8131aa46498660a74b0a8c1b5530f838606826aec7651ab9076e16e81da926312e4498529d867a4a72125c2c9049549be09194448fc707943f1426f83d609ba46bc01d282105ee014817a85db130c46b403980720bb236bc6d72749303e3a88c0e881317bc2044ce78ec6339a5bbc3f51ea504ee09d8b768ba317442e5801d0a551c461138710a45715a427747cd83c21f32117c207045d48a61c1930ea1530ed485450db872a436a3f1c4e924510e361c9838c8a27144c3f1407f841201fa8f3c4bf23cd19063a8864081c300b40704d4b8986352a17cc74905f11a46348926e94cf16945334e0f85ba0b7c70742af82da0aba2f4c01d0bd11f260f087c8a24b05748924e3d85be0b2471e4805959e0cdc54b43c395960f0c564429fa456201414f53e9867a27c29e3c40b081a147c00b8fa2a7872b3c19e8b12a0eb1d4c5df4b4da0ea3c525a5c4b108d2358a59dcb1d16762d345a7911d16954eae5769233158d0abe00e82af06dd4b5e96b81dca74f042c0ee53a585560daa9d1c7650d6d4de6547838115e53fbe9bc8fef07060dd4561537994064de44f8480995562c5454b8b1310122af29cfcd811c26392c1658e9ca6033b9c7258d8526c63b6a6b5cdb3083239621b6c74f1ad622d2157c251055e0db2512d301167509c61388a24a72b4e546c3539d827e123a8cecf0b1cbe3bdc93b8d9e8bd317a48ce40058832001283bd0770d623fda9cdc08f04ad2d5e5078b4707062d5a9caceed1c9a42dc76e51eb8e9a47ac27e46898d1213ba9c0d0770a814db61be8d16a6a74ef49c153478ebe1c3299fd3bd22621bf427740ab81221032053c0a70156007a996c66906a14c8636884eea42b1cd438647b38262055490a87b28e23325c38853179d7e4c5a954d26b0abe4aa41f15317a4d645b41ee515f876a457a984cae515be13144f9530782e612aa5efce131dca3a747718dc71dbe392c1658bdea60b12d426189faa543130495052e586de05b46f6836aa5c30e6c797801f03ba042c19452d782e62552962c7490ce61ff605f87fca5870c0c80c82b8a3d347a424352b5959e0ccc55552b3959e2c4c55e89fd25631d5499f52a5961212f44fe52a1898e27f294bc68d0ad9118609d84609ab7356c548482f905e2b1a946c39903b949ee152810ea4cb00743288708a4c319749d54f1d8aaa3c74894525f9e5e0d3a91ccac5277e2b7a8e4c7650d6a1cfc8e452278a920efa90ecb15265e2b52908caed265e2b1a8e4c7650d6a4f6c3998be2a387))) (q (q (ReplayFast.packedGroup 6 0x3844159436fa80a09742d383eb1d5a07340e981d906de324c0869138a9b7169c1cc8f5b1c224b92a6cc03b023e12aa708c39b0632324a1a4c34905191a263448d88942b384c7088e4a903308d46814363a95e2bc21a4c39d0b9e09741328267003a151422683f307d63ca42fb881906920d8a344c4b5098628521a4c54508ea322c18e868906912d565ba8b55271a2d9a6a0c3931a81535e7f794cf13fe27c49c789f69d5b3ab422846d78dae2e7411b852a926f114c49b54d58b8e131c8a6546b897a131c5db51b79b8e3b7c20b8ee4946f12ec51b46ffa8d61762344c227192e1bfc3818c8b0e2246dc3448692a9a71d847d29324a9830fac81644ab803a0faca60844c82e738fc255823702e54df69be8da49d5b0fac75654d1a26e33827d5cfab1529465e1cd9196902f2bcc5758ae915462adc40b8a8ea62f0e641584e6782e612c2017c01d242600ba604c7011ccd20fe41f9316838f071c2844be797ce12f46044c298dfa1c0461454cfa99e25f2118ca9b131227ac54c8a9d151207a43a88cb1151e12cc11854cf932a26844ce89931f56266268bc9eb152e2a7468b8a88a84b1c6c81c4a6994d22c6a05ec1ed01794db66ef94bb284a51fc53894bb26da27a2a66c9e9013e29da167d4cd05c20b3c74e54cd9bfe0b2470954cb9cca5252a63d4c7133d53260088224a8872a6c5908a1716e22d7ca2189aaa98f1d4c05e898aa98b1d4c34f54bba9762bb2498c9991336267c4be898d0d961d4c49854af9402027c4cf540995de178c53b535b96b22d844d4938f169135060978d40a56f0ba49f751d58ece44c28a5c50319261762718ce311c9504162eb935323aa0d3c082831506064d6c8a54b47a8fe2d4259ecb1515aa253458d4a258152195e057801e820b1bf438086572961040e0d791f51449038e95b94a1020604140714b3b96762d22507cb3d168e0dd450751d5844e325c40c8350a2e301148ea437386e627ba744c4e303513a160e681c5034138be2bb860322e21a8a5d3c4df24de06a21b2c31706320d9448281dc944b502489548f195ce2e9c2f094ae84e30a045454261944a098447882709adf38bc7448d6f216e3a12a61d457068d28964788a2504c153060668436a5870f6c8165211a5864842a5fc5e311154b0e950921c841b08349614c0f981e1d343ab8c12819b03240664363889a00741468351069e3ca41ce87ed26524d5c092831b046608041b14a2986e628a292dccb106a145b6396925a99ab00740d48f251e3e04848b6823719a952eea5d89fca54b4c14952525da77e2dc492e8b20a97b2bb46338aeea977266c5888a7f28862c4aa5cc72d0ad94436395910ca96f112c8218446a96b318c2e65015a02a205294bc3db252d52ce2f185e114f152c63889314a8fb178c1d254458a7651f285cc39b0bae511209fc095027d0fc61f8805e9e530a34a46844c847b3ca411e90b8a95f27d4563936915dd52b600e85d71f4a1c2a31ac635226d3f9e00e85d71fcd0d960ee836528f152ae79783289fcf1c2c39a8fe6a8c7178c58e53a9a7523d3aa05d40b1f4509be5508ae1158a09bc53a47f18a7632c400e825d0ec21c2c3f888bb20863e941a794010b0e112aa17c36b06d21ca40e085088fe332c400e825d0bae1d8438590431f4a1fc4146540188824e96a46828ca5a74b4c942514da29a2c625ccd2d705192e5e1b98b9697174e945c5838106e62e629d2cd1b169d4b6658a942f159d0e1e6e88e8d1cbe3c3c6318eb527960d543ee881f070d49762f190449fa728b45b94f5782d612aa683c2a91a0d3a7e0d48fe319c10b161628e9e9d7b2a6454b898914da178c7e94e5d872a500272cc09f01b538ee2f0925c9c6339747188e590c5238ea755cf570091399e32a86fd0ac64c52732ca99152e2624536896713d5299e53392d89c7b1aa4a3142c59c7a399c1628ebc859b0b3473282c91d55399675d82c51cc90b367758e9d059a392a4aac5a912a94a3694682b4a5af523479487ec86c716a421892d68127024c1b1825699332b1c5768a7715ce23ac8288cc098171b6c9d245b18b623e82595c4c1096a2edc19e8c0a833b2c7419d8b2a833306740cc8c989d472a244f58375151512c636a84b09bef27c404f898e85b741a456442c39d460b6c1618df69d4738541608ea28827010c0ee84130192007a287c6690a1d034600c80d1274d523e341948ea9532b3c1c08b14a94f18844424f618aa63d829fec74f27f93afe1b18ebe8bd31a0c2f44b578eca00746ae8c4e949329245ab54a5931e25f41c189a0a93313048f54ff78cd23fdca529498a6f34de4563408d811a07729b6d36d15092efe5df8b549777529c19d83371775529e54d833d169d2efe19d8bbea94b1ccc2b645cd95162acc1bd8ad481d318542e680e8997b3a4c65b8cbc9edb093c7b6836aa947093c1b582a906de007c0e581cd00bd528690992b6a93f1954332852a94470ae40868a22a10b27dc84289e8a93b13749c24245848a23f2a4dcaed158e27d457584b918c502c660b80b0a93300747d28ff6890b14dc242821ea92f094c0585495951e2adc4fa8af309fe2bb28f8c2fd23e20c12197c32f150d094e04482530b6d466605c82f09d333b5c74c8e449a2334448cc549384c60c12a48c47319613afe2d986de8ad715ac75f547b89ba1c3a64ecc9d28f5) (ReplayFast.packedGroup 6 0xd4c210424f9cca2a3a063c265018d08c6541833d14e5031e0658349018e06ae64e830502db32cca3040ff898630d2063c28d0196031c1ce803b040213cc067844c818f032c1a4801d05fa041c07f82a70a8a00ec1468fdf018e05b48fa87710bb2097418f85f082db175c98a8fdf046a097468140ff851a2304065834905fa041c00e839d0a8a00ec23780ff23ea06bc2ec86ff04ba169c0b640ff85761b8413380fe82e30b5c16882d91c2905b615c8693049e3db41ec8e2c81ff39146df8ed91da200aca0340cb8b72032c07f876f0fce032412e82650a8a176498c816d069a536c70886fb046105b63b783970fce15142ec8c930b4e099412e8281019206bc8fa801d067e0c0c349823b16ee0fac23083bb294651da07fc26504aa032c2c880ff012a09740d580cb01fe0954146826d04ba05b465980950a8a50142ec93190586098485881cd02e209fc1dd90e08587390c7048e811d9630f4760416d84aa032c2c880ff012a09740b681ab83564dda0b6c25d02d9095607f809526bd06ae7ad8261200e2a6c16192ee82db06bc15a82b302da42c49bb4125856a0abc15940ff8196164423a80ff0a8e049401d9090824b025415f825d153650bc09240ff88ea0254065826505fa03fc151859123ea16e400e8545280a11bc71f8fef200e2bc458d8ad314022c5ca5791e7161903fe12e80cb035e099404a91f10f6a11d413381ab28362e6446082fd020e0a3c146859123ea16e400e8545007603fc2ec905f21f609540ac82270b36401c1b18dbc8b3723046df830f91e252946fb81eb061d06ae79187b50a12071421c88151ae904961309006819742ac0d580950bae1d8400e825d04ca0c1417e8107051a534c98d9325024a206406541ab812a175c3b0801d04ba0994146839d0b360afc46994d309ba07142fa827f046a06aa2cdc761003a2a6c46994d3264a07142fa86d304fe22ec7519006833b0cf40ce43d7867a2d421c3c265070e03242dc83d70b333af4211ca151c824aac6f143d7850202521c3c095215603241c38265012a339c19f864f06050e1e132809505020cfc25985b92976377c1c3940929790e1e27d94c710fa21142118353813e5334a3f89fe819302542a28475007632c40648123023a04140fb839722da1d8c67394ad04ce0d346278cd4838f4ba45f34105a80a4c6425540c9812a0a041d7825d08ea32c42a285b90192501498c85d9020a536c9b6410599625362064c09505020974132826708ea32c401d83970b720cac370910d22da4c840649091020a0b34a2186891dc9041684882cd28861a241c340c988de11d48868095075e52b4082870b072e45b499085cf075a32c401d833f023e12ac208938b002e03240488c7e820b0f5c24540b38efa02ca04ac349012a099c5d340b389be06a204ac0950a8a0efc3be834904ba09940e3876701664c642ec91f5035e515c1a3800f060604141469243290e42c2059c545077e004c3be8349003a173c26e80b30fe24d4a0e3c3510a8a0d2404a877d04ca09740e342f19b2e00cc69b41c7a6aa500422540b3803a1d8499284dd29a61b44065847b08964b0c7db4095812a15142ec80b30692071c3b394c2848f2d5498e935a838f02cc1a84105802600ec40d40b3812a50141a4825d04ca099c00e85450bb247d40d783bb016603fc181810506821a14938813b051a0954511410584ca0074133825d06920254a0280b301fe0c0c1dd85452632041207fc3bb08ea11bc07f872b273a4dec24740ff8a120fac87840b38776151404a85d90b4e166c0d791f526320aec1a4825d04ca099c2dc832b01660d4c1cc87b5181642c47ad82af1f6e3c9c0ac828f08f603fc34a94730ece10e42a0828d04fa324c1368d030cda089c0e38d6f048e3d2c3eb8e131dd621e472541c79e3616640e3897f061e1f1417881851bae36cc04d8dce8f8b2e845d68b7d176228d46a08bae861f0c3c3e28c0307062982187d339208a209c2f0880b061e2a92178ca3305e2287a3e2c7c507062c623e2ca2114b60bc605d82f08b3325fc3e289bb136626b44db89bf09da17841c986c50e9616623e2c7c5130a279a3e2d339208a209c2f0880b135e44444ea41c79bc638946a890b71c2d03fe2ec81af18160e648fa8693229502ce2a280950bb2169c0d793190692097413285b9065603fc181828f038e0d043b38439051a0ae4327839d003212cc268907f0be202cc7f794d7299e37940f187c5013e2a8c1788ae8838f099407f8303077602542a2931904ba04169aa94dc81ff0254a0282bb04ba0994133846f05d204141cd947314ce0fac7f78e311d3a36147718dc71dbe3b9c76d853301fe0114854410588de151404a85d908ea4f7c08f83bb0b4e4c641a4825d04ca16e4195834f0d2a51cc3b38439051a09f4284810507e6340c0ef866d044e3fbc9ca81c71306273c05d89d3271e2e045f48a530fc62f724e9d2d11461273e5e98a4b097e2f3a4c1c9d3130612fc4e741c7946e4b74413880b038e2e0c1898aac838f071c51bd46b146e28f20e3c75907564e344138aa5154e49fa082c1c7192502561a487610b9e09741328267003a4c9426e88d30e661b441f983eb087207040e28fe7102a0254082828c86930d2422854e18a8a1df47444349869250141f5844d29bf1fb414654dd851a0d3c1528d02a273)) (q (ReplayFast.packedGroup 6 0x1f165459003152d1eb626c81a88e832e5482446f38e9a1402187c30f17791b060f48e5c8d7b20cc3d64659824641f2328c0b910b10b565d184c105a9193e98b8dec85570aac7e9463597562e845cf8b8917522c9c36392c48acb43445414529898e14a2279c689142d03660f480d8892f1caca5c43af8e921bca187cbb309762e9216acba3096a2eda155c741145a12d45b742a9a9522a5a09fd2a1027e280a10dc1c70436294453584bb14c909fe11d85651faa48aa127c6c11b8d031e06389df049e2742063c0c7188d093e25d89e483bf13042638a16827f130c58a4103823a077a063c4c1096a278202bc05704ce097400e827f072e0a241d78545018e093c1dd846d02060cfc32c866927ea47d48de8c930d260fac09f410384fe015c14480c708e632c41d7824f072e00740818655003a040c2e78545089a334ca36834c849f0e5c71e40c780ae09fc1448545075e0074063824f0b9e0fcc898424f80ae09fc14480c706860d142a283af075a0a041cb832b04ca099c12e81af14ce4c642ec86b529b644e434282a90df60eec2a291bd263216e4547824f22ee2a6454e8a6d13d626243a58308849f12ac8a1824e855347d42a291bd003a11bc23a8cb11c7e11d41dd8545237a4c64255811d049e0b14952881684ff186413f80571aca099c13f805708f211cc0d4828d073a11b42a1801d27ea46f408185a727be0bac4638fef0c9d09fe02b8619012909f63639228848f13649944057848e015c13282670b7209f414082890fce031c2a18669237a4c641dd847908e60bec0d484ab05524db213ec619048e015c132826704ba031c14685430cd209f4a2a83bb08f211cc23682fb051e17649ef91bd0b7200745bb83eb087204fc13f82a321620aac0ac822711823b0c1878b5284ff0b547f794d7299e027c5a9427d848e031c02b86690cb22052123c057033b0fcc6524105a77a1af42c3849680af04142a1826504ba16e400e805704fa516c12385cf07620a043f381c308f218d432a9031065e067475e8d811d2509f630b85d50c1a095600190ee848f015c082825d003a2824a2d828d0e02091c28481c50c6a461c13f424780ae0414a2d825d003a18d47944057820a150c00e80e900ae0e5c3b487e71f3e071412385cf0dfa19449de87af1885091e2a1825480af041432e828d073a04142a1826504ba4fd40d79319237a169c27a82470f8a13cc02b94571a224b9465e8b9904c209f48bb942a89e704143b38818848f04142a19319051a0e749fa85a709ea06bc8fa826704ba16e400e87c50fe206a440c8767283e10e42848d1125ca070413084f3048e3b1240cc1af102b0faca1547f188e604123e2c479020b186408286ff87e61aea37aca89153a0ddc54546c19b7636e46e786291b9904fe09f848c8c9f06a47728dc71dc63b7c6388e12890f121c29991e08c6b195437e87012961113e2e787031fd9073e0e7844e85db44d4157402fa39600ba0e3c2ed038d17d61458f9a8b6b17cc94b40938b6a024a2f8c4f7181d174e05694588abb18c42ae459b8bc234522ccc33522b915ee298857a863f1b545a5421384260c7a227c1c1089d164604489588a8f0e0437a44fba842250a279c54327f1134e3ae9264870f17742ef87d086df2c3425c8b12827f072c0e9813e86c70b640c581891b5d0d4e9b18d8685570aac683434980f246cc59b8248864300445f241218242047400f42d99c123b140c38dbc820f041c808863505610b569b88ac715ce2bbc9c78992854f1d84992419d856a0acc0858fe481931d84269943c811b2554046941a818f099c132819d0192031c082809503ee0cfc1068e89035d06760ce81050246031a0ced35f020b031c0ce80952866031c082819d0a8a4c64a0280c904ce3a14756419d84ca06720efc227192e174a0cec1df0b7206743f382811d79067613381df033a031c15384df219e07e40d389551b7e3b4c7678417151d0a9e0b681df818e04140d782a7057e33848fa801d04ba44dc2a2905e833b0a9c08280c705aa06741408cb2833b099c12e81af23ea16e416c81df03f2137c7928e9f03390b66654872b0e522a1ca6892be83bf2a6c64181df177613044a68bbe85ab031c08281af054e0afc670825d226e1ca46548cb2854f031c13381a909be0a9a161cb6316920ddc59f419d95362ccc98883d706421d4411387f903390ae692e8b1d168e2d3a157c2af02e20ae47298ddc85730b541698de8855f3d647078e4705c2376a153c545018e099c742810504ab46f498c8eac83bf2a6c5dd931107ae320c0f8903720aa1a6c38d85e329322c8a082c0c7020a0324065410584ca031c27080c71f7632740b640cb84ce3a22063c1df04ca097406382810196151415381af0bb24c6408280c9075e536c89c86fb299504162a282a70bb2169c0d791f503be09940638281019616e42cc8255055e0412153c1df04ca031c14080cb0b720e1c2cc803b21220afc75e4255a92a338415f8e6483bf032c0ef8387035e031c19f91f5075e15142ec931904ca03241b7830283bf077c13282fd060a041c06581058a8a00ec08241df818e0ec40e081df04ba522c13282fd060a041c14080cb0b7200ec23a846f12b645b403986c109560fe4a5d893104aa4a9448689f484ab52ec27d887b10ca09544fa889515d5095627d887d108a) (ReplayFast.packedGroup 6 0x27ac1c089f0871346c41aa87f3103e0e222c8c3e708a1126e3728908857341447e840cb963a0074270849b0b72175c2e78aa700ae02b414380cb08ea11e4994935306a20a0c7eb8cb3193a0ae2065c0cb09374e1c5a885491ed60fac5aa938716a211b47968b4b08e63abc863848f0cba19a4056863b09c226141fc85910e8e1d8c04b89b903da140443d887d1102221c43288451e6220b44da8869036a126c6598830893726f424d8cb31941126e5c78bb517521b2c25a849a937b2e845d784b5083d26d698893bf134a26d45f089bc93732d1c4f189d9145e26e25a3cacf17762c4c8198b00930b2d449c38b4b08e63e44863865d0cd226142ec80ad163a00742708437168e3ab4144872f293e15b46598351044e3b5c7678ed3082a32625aacb5104b643325a8ce89169711e49c34b478fda3ef259fd2af24b12cde06e8869103122e612d88b8966b1cac8a44b2780ae1472591c01d275a3e7258ed0210a7e473c7444aa78c96538208ec11d019905de0bb935c954b01a44c94a0989d613a45ea4167834e059c5044a878aee28a2510c5e1144129ae2c4943a8913074c2444a6786a2296ea33834694a71cc439c870a86cb0d94946460b9c1638a471286bb23d9172e3af853d0dfa172c3058f2124e9294652791b49497112486c844a947b0fec8274a338e9a28cc6bc4a37910206dc8264a358c4603d46af4a33836e44ba518c131224d28be0f58673067a487a3d9c0bb0f6528b63a585c322ad25a62f0896894530cf49d44a2383d201a43aa833d277645ca510c0bb03d20cf499e8a1fa08a20ac3d28851246e037247ed2c911f928560f480691f1526ee1f985929263048c1a648d791ae1d5c6b648d796221d445894895958e0cdc547477fa26641a236bc1ed03d62e9231ac66911dd18a619983371669176639692148b573ccc06d458389a2117c2c185090e664a42223c057045b18642238397012a08b422845659c9e0c0a2acc55921d63be2223c057088e18642284447888e08b62a1847308da19a430c8cb100ae112c2ec91bd0b5650041468569045a1fb2223c2670c32015c223832b0b7202542a28451067e07fc1a28cb10ede18bc3f280b311a6004c18184d105024ddc8a5947721fa19b40ac8565133a2ab44ff8b0b15de2a0409781e1013e13a472e45658aca264c5518ad71ece2bc22b2c629133e28042b28b1a8c5338bc3a8899114ea0c244f9431d863a08ea05ec753017900ee01d862e888f186402b809508a211d4658436783c6027c0c7435399ee3f1a110cad118c62c42047c6eb0c9248847af408b811e07d414580ad050606a42e99155261e0a1c1a7822105ce0c64135808b06ce140c27187708443023c05681a909c6023c05681f50606088446b825904460a1c1a791551ff24c3c00e81a90ba60a0c15d832b051651543b884470652089c935862909661f94a608469087a0d4c5c98c630c6918a618384690efd111e0b58ffd182a0c7497841778c522af457b8a7f203e2c22047c0eb02ee10f4222801d07d633c4183833f05060394077808f04420b9c12c86d7088e1c3c23484d7112a1dfa1a9cb4d049e0d4c03a841904963a2a44ac32b11291dfe6e38edb1d3a384c6c28eeb1d0e0ecc022820b19d60094a3a80790efd22569b893490c534efc5598a7315924474566444786560a2c498408f99e20c0c9ab826b062e0c640ee808f077626ea1a9ce8f1d723c0c3148f0882ef0aec14587e506060a0c075826b01ca03bc14393a7069e4a4c18b831923ae022c0ee817706ce4e6c28f8519077e003c1a989cf0ee2135c38743538516476c223947b09a23fbc069889506a5283e3e78b02907f49ac41f42b985160ae40f681eb169d282600e812093cf178c96a4329a1ee0ca24f2c9e5229e511a4f2ce131b8e061c77249e18a7e0efa4e9c9d31cb60b846f049d385be0b7470f40059e2200146e949cf888a48f24dfc6331d7e13ba2acc5530ab239ea4dbcd2d00ea35da28ec597287e147429d934f28a64ef46454943928648e239ac72d0e6a1c224d6c54b04d500160028e608acf1d8482145638ac60f8a1eec3dd25e6159c1b34005800a3c02482ca0f136e0dfc514436f86de2802351c537135916ce80086a2885f16cc56b4091885e02444df8904889f1c1422745b395e22bbc574927d15cd04de09b8a768b3702fc2cd4367811e24142d983669287250ca0745238b8e27ca28ec5230a3a164a1a9cedd1dda0d4c72649bba5f626ea09bcae7154604dc57449bf894e10424ddd2cd25c126de5c38a2e930b1cc487f41df936e077c4c249b796c641745af481ba77a45ea250c81b200627c45398ad11a962b1a055c4a1015526ce9bf8f92935f318c59d406b8a7201aa4d6c9ad1cd214d473549ad8a6614c42978e6c930b286c2618b7293072d446318b708d132bdc9c68b1089e71a242798d8882ef023c0bb481b93fa29fc567881b162122ee5458a9d070622ea498cfef12623ba24acc01d250e3f9487e91f50a55255620d8a5692874efc7784931902a4eac90e92330b862b42486cae10b862b92478c5c315a922ee5488a8f153a3eac54c48958516034c6e4945f29aa2b9426389f29037178c69f44f389e612f45b546e38bfa1b8a40cc1eb03d226e236bc369039a072c7ad8223173a1b5c02f481596222bb42e18b148fe3264c4ce85c31341))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99475c807508b5123e1738eb505ce0bd475d82650e1e003417986ef031226e452b445b84c636ea1aac59f00f620ec451940c8637453457240bf817e371a172cd851b4a1bb46d1408f9dca3ba47758edf0a6a023a114c1f7034102fe6eb86ed1ba9011e0c2802901ea188c1aa80470231014607a8029030a46c48848118801b099400682f31c4d0036179800d04c60bd471482e505ce36b412582591b55003637282f505e638a417282e7001a351412582591a85003600682f505e638a4172824b04b237ca006c051001a0bd41798e2905ca0b9c15d80750dda14d41de87e51bf20f9c1f983b3008a380c4428553084a12747ae8dee80a30bd41798e2905ce188c6ff400d84c60bd41798e2905ca1bb429a82bb001a188c12580510b3e09646d584191e721722028c2f505e638a4172800d049609646f8400d84b20bcc17382e504c636b46fd807505ea38a429a86ed0b3e172439b889b1e963d141da82bb065637bc114909d04da179c05f831b00a237aca39926b1a8a37e40118553001a306a028c2e505e60b9c1318dad00ea0bd471485350dda172444d889f112222843cc82bb00a2116c7008fc5004651cc6a2445b8c4211a46fe405184121bb429a849d0c8e01442aa86951bf2504c701431b9c0638746fa835504510b961798e1280a30ecc02842778636439a0ecc65d136507562f1827683a70b9408881a08393165c00e85cf0a76206c2e7845b03aa278400980110a761df44da85970d561d74307859303921474277847b0da2119ca0d84910386074c2848437089107564f08011001e1cfc39c81d514a60a9c23484d7091e506c8d381d90891116ea2e859687fb1df418243c79ff632b2036c52b1f4a324c386403f81ce01b2016c6e9005a11d4712402d8dd211cc789802d08d23c1a016c6991e0218e41fe862101ee0b8c0168205076a21e48af87d70a9e214c3b9845b007e11f41e38ef907d60f8a374cf01082a3c2a026c0e707ea013234cc6991e011b2607591ca8d3310646e982631cc1020630884508063039c1fa8031239a048c04046499a3e4c7a31cd3d51ef518ae00e8b46839f1c1438140818102073a1a9c73f06a511563b0845484d31cec13444898e761222312c1ed103117e600e94a28abb20c4606453d8a7a15720b9c20f02e508f6107823c8b4700747b6439987324b92059cf6b0165038e04080e28af3111402b42c38e820b0a289ceab1b29143636992ca890f07f4242c4d1273111563689312874306d4465439d805612121cdca3721250e5e3a8874b17950d8e3658ad5153a0dfc50142d986c60b646e081851c190e2e56b83f307162b5c02b80cb050e03b406985d70b9e0974132801d26a60d441a782bb25164dc41f5930087172b5c1c58057050e0e5c13380cb088a2b1c4fa8aed18c63b0c0c58dbe872f22549ac909b26c10e2e1f98ad682f703cc90d817a861b07c48468b3685fb466c43442ed8b4201fa14cc8d303fe025214bcef51b2e0fa478341d983b21d0c21b406f8832386a02cc3db27fd013e2aa8486809b01bc8e6804d009e3e0202ac227192e472c02a80591f0109263398ff082931f9c22841018c7210da07cd3e91401020607592030c361cc439c826708f21c241cb826307320e6c39f86b5010203e48cb8b3305da1bd465b40f98e621cfc35a839b072e0d3c17e40818e621cfc23c82670d6a1ce4384839d072e0a2c1cc809723e60c3428d8d091ed62b044cf8ad3163610ec59890c080db472c036400d801a168c04084ed07221b2414c80f90202052412487f50fe620dc44891a90cee18ac44586e90d3219220a4c7fb07d214342a982970cde19e40a48cc0852f0e44364850d09da18ac1c591a910723d443c48893052e17e21c5c4ed11161a6440783e90aa644442fc81499e9a44a2080c00d01f204ac0b08299072213b40a4810081f30584364839107d21434040855309da144c07c84550c4a207444991a910721fdc3c488af052e17e40df8b230ffa0e841c587490e9615e22fcc7fb198100361f480450a1a020410483b309da1e0c00687eb0fea226441c8fd9235219dc14b91ff0766020410480450f061fd47ec88af0a1a003441c91a90cee1b243fe88990ea248fa0a4c149037d0a5e364839107d214342a991290afe15f414b87511021172e2a185cb185116be067828c861f0b54187443383de0e8c41587a501ba02ec21985af17a212ec5f845af92ea12dc5e7443397a62fcc25a8bf484f709ec58a84bb15d909ee25a8c40820f05a408383688423186c2d78211086609ec2fc468985162c7499793c30d112c761458b1c8e071c0c2eb801d0b9e2d7c082828709ba0994a42816d08ea0aba5afc3f316ab175c2e78287003a1c0c533913121720d3a4a4c68518924ffa319c01d12910d96319836496a3196c99f4b4b855e2a6a5a3cd551fc92c8e0f090e4963b2b445678ac903da3dd2553cca51a210c76399872b0e220c722b2c989152e2a646648a6c84d31cac18c864e8237138c3b181f702464e14334922f2652046c134856493c70a0c02b49d99646197a4dec01d26fd26ee3be847a9373098c0d443ed8abe0fb42c949b58c2a51124c2c861037e492423f41d18a6630dc1f481d0903f1a1c35b47478a7626ea39bc3f30fc91b962a691c0839f314c026800f039e066c39b46cb8d960e141c18a8a8d97) (ReplayFast.packedGroup 6 0x292029cd190b4a346427484e70802105c66380530dde062c266c7df10ea1332200cd190802331c630805313a6062c71b440189da13a403d840110821e6c3f080a510f2384a2d4c0570b5116d63f088768b5315141df80112836186422880c9280916966768cab199e0b7e3c7805285a72a4c2d48265050e09741458545077e1df407780e5001e0b4c234851d05be2d549bb91f5035e4c6429585a5068e51a47bf844907c6476a2d2c4ed09d213ac1b090fd0ba61ed40e584e5140a11045f5452b85160d441a782ff0632384440e877085bf0a2c18282af0d764e5c6598cc485a73464133826501de15143be85a905060a1c12e80d309ce354c169830505be20149cc8cb285a70a2c2dc872309da13ac19582d30a5611042d28a5917da4da45d645a58a8a0efc007828b21e64f648fa834f07c240b2295c32b0a8a0efc007877d003a0a2c2dc84490a56147c2d291db07c616d422f8e3e8b6b1c8c27484e7180a29949b48bb28a570b4c2a2828b0b7213a427584e726ee45b48ed926b0a561d74a2793b30da22fda295c32b003a0a2c38f84eb09ce0d441a793230a5616d45fe8bc91c5e2ffa2d4cd1904ce0074132828704ba0a2c06984e70b521514a028a93077a0efc3be81c90022506c06486d109ae513c38593c305be0d447b9834f092e4c8c29542df993e31ec61c8cb9198601e429c82df26152a4e27684e7088a10f457b496f8ece25ba3c7c78f080d295e30d83ec94a713b420188410fc21a921b0c2ff060a0d041b047a1887a015a0a7c0690e121e840a7429385261b0c88a4a379a2250546594a3580f201ec7454a1f9b1e36746cd8d4f1a6a00346c149bf92124b1c65a49b983de4e424dac04307bd25de03481e910fe22043db8f3102aa06dc38449558aa20c4a499c74b22c122be1bc91248b9700742e548a38d9e43122b6d0c70ada01b2450ca9b151628bc549414995a64efc589404d8c32112c12e93a505120522001c003009909de00182768117000c045406d800601b21b0c00306c1084600182109137000c5a845cb8006172a442c003164d158e001856286cb000c1b2451d8006147241dc003137d0236001808c84ff000c13f40b1800602c241bc00318112076001914a9037000ca254819800638f2408c00316ad06660018198901f000c7c044138006104a3fec00328f11fee0018c148fef000c9d345ad800616b23fac003205d1fce00194488f5f000c9c04789800640a23a2c00321cd010e00180428e87000c49947418006324a39fc00318ed1ce60018c4e8e63000c60b462d800618b2397c00317c51c4600187ae8def000c397454180061502288c0030a2113d600184f489e3000c27844ef800613ba0eec00303b91bce02b826a847b33ec11e45f1a25a117c9b5429595be2b9457087110e6226440f88295156a17c439c8fcc8be3130456b42958dee2b7c398899103e21c4457285f1052a025c3798ae315be21f4452887b1f5e220c363899103e22b84273873f0e823f6c8f5837b0bfa2a348c986730cea2b6c5509423044e0a044668a748e8312cc25b90d715b91cfe3638ae10d2e116c1408a748def1cc44c8871115c62b845728adf0be2139c2919309224621ec43e88a50e722ad41c886c706fa463437b86970dc51ce64938925050204cc53a4737851e18ec08882fe8e630a1c388cac515c6253456f429595c62b9456f8295158a1c361bb929a852b2b941408a7515c22b7ca2f85c3052a0a1c4c840d1800649cc00d80d08e1307a484b470583de178405d8a1f12111c0e86887ef14e51c069b28ae515ae130456f46e9a6c21a665638657a77e2bb2323d40f158918a60f092808c2b0cf497f460f8c522dea2e4c1f909be3fe4865865703511586342912c8aab07a47c4420f8a86083c3188c5f0a561bf438087108a9b2d245b08b5912ee26a2181c54d1ed50bfe181800105fd0fb629f83ec85a7000c30a81c90e890b463319332857b0b4415e82d31bb1127619d9266892307a481d9126891f12f47a1445b872a52fa1fbcb451c890fc6001803701610ede1fb83f086ab0fcc2ad42f584d603ac14642f384c23b0a173c69b1c5100f601e900f0cc6165a125c6752989082e2b08f5480a300047eb4047872619d479b400184c60002006c41906a9000615d800d05ce0144023853500021bb41db824b04b236e2023c0510002003417382650576375402391aa80a30bd4105800105ce003415d825904c63a440288dd68417099417a8f1480030bd477582651dd214d439b854d007a0efc22d82e70c460034000802501ea082c1f582f31db60ecc0228259261a3a1a22dc2631b8d0bce76d85531dcd000600087e481170a2c2cb808a8003099437280011b45097e20c8f98800300043728d8480030b9c3728265001a0bd417982bb04be116c13186ed0a6a188c1f384690e1e34bc0d4824b0c9a0edc51a8a57116e34ac69c8001082a3d4469983f307d63d7469d91e31a61116e12f800d0dca099417a82f304c634f40c284691a7a1c3c6d381a90de2255212fc2e70dca003417a8da51b2e22f41258d3704be35c21dbc029030a28d2173c73705ce099475c854d007a0efc1f5848f08d20b9c2488eb71d620b9c17a8ebb0dda14d400683b70c4222f4752845b1b76154c24e825f1cfd14ee8fd808a891f123c248c2e71d39123e247845b85ce)) (q (ReplayFast.packedGroup 6 0x11561448346882b0a14343801d1aba161434892a907c6006440844138ba21c1a203cda91bce10646f044039ad6398a200ced71da6106c6df43ff93d629b454c84f712ce0ffc4c4828702d90ffe54b8401152a100c2038a9d09820ffa203c75d0cba402a201c401152a2a5c54c8a6d122e27ac261896112ce21ec44089891f5e22b42018a9d0da21d741438a8b28c21f141b988f3065634442b78a4f0f6a207c12193c91ab5100e54c8a9714da178c4f581e70b01100654b8a990eae12d427c8881115a29b42f183ff153a1d7432e8c6712d616e42b78b3524821adc544832b0f1a5184143898887ff2a6453685e324590dce751837313e20de4559437386fe0dca1edc65d11b90f463b090ac87971c442c943c99e664eba1c6c0b9061909164d5824516410a4e34285108007000c14943238006116a181c0030aa9011e001804685bf000c4c242d380061b0210ec0030dc5084600187cc83af000c1c641bf800650b20dec0030df106e600191928363000c3e0414f80062222073c0030f21038600181be814b000c3c3405b80061ea202cc0031119014e001888a805f000c3ea400d9f0e513a001c0030a9200bc0068cdd07d63daa01ec05b003200d40cb819b082500c62e586fd09e900be001802f08da33d2017c00d0006114c2a484791ed631ac8e083e70062309a015c61d09dd00862c1872b00410036015800d188a000c2a483e708e646ec23c8c6b184e3414685805307d233a41de8cdc8057000c2a4800d07ce13ac273802b08da27842398011002a00bc33186b10d5a1a9c329865d0ff616b48be86610b12103c52a853d00b20c8c5808003292245d46888261197100be0eb800c8057000c23c8c45234600ac239802f18e633bc0298d1c805f000c00683e708e611e462284e90fca3c6c236825d007a00bc6308cc719020384672403d89d232346378ccf01c233e2017c05318aa384c2f28c648057003462280030a920f9c23c84730c3600ac01e802e8057186c52a800318c233b46638c950052062420d802b10de21dc7a8879b07a246cc66b8ca30abe08442c7402f94a631340298c8c80431ca42f8400d8042000c23981a90006152462291c1005e0fac1f9846d014a306460f8c23279e0032052cc6b19ba00c610e883508b233d2017c0030a9211cc1df846d002a00bc0188c6f0316384a018c1871a0900be00184730a9213b427484eb09ce29045238a43148a06c41ed83bd1c7d00ae27484e703161bc4267402188f2000a006c3c9043a30aa001c00d188a00ac0108d1909d2139c0018469037231ac6898d05029e1bac67480a5184e1b94073802f00623222052c3bd19ba00ac6358d1909da491c41c87e127ae02920dcd0211a1500c60bc84cd10f1000e81080031a1600ac68c84e909d631ac67a862108ae1e2c42d8cdd0fc20fac9eb83031911000e015847b0062000c61140319a32115c42988b7000634640158021185a30647c78c1c805700c481080211a3206e461381bd1a4600ac22b885b0fc23f2c66841bd806206e46138d190c4213a427581bd0f1633720dec0211a320ef423a8ce91a0a053c68941b983723d4423781bc843b13b427583ca837b00c481080211a3213ac6118cff19fa46a466d83bd08ea33940a78cf88373098c01890210fae11bc6118cfd186e32120a7c41507fd02961318c888057098c647400d805610041698d190fca11a4237800d189a31bc16f88770fc24f2c709400d9a32100400682d30fca00ac234846f029e341420080211a3213ac375841b05be21dc43987e1113e21e490480a518f1053e6408ced18c20b7c2da88788057003420082d31a3200ac672845710b621543f0887105be33b423a87e518c221e4640402b88020b4c68c84eb09ce0ef4249802b029e06e45eb841b1a0a13ac27384d909ae100a0dcc7e519ea123424584c903961ccc256847518d5053e1de814f036345043958582829f008422a82d30fca100468c84ed09d206c40dc81bd09d608745e68bef178e106c2e184d117da33e4646828b0c72053c4ea421d8fca13ac21f8441043a101c4e689dd0b86276a203c4eb080e2f6437584d119f232349e886a4880f027c53185c314c1087626a81f91e6a1ca4284402b89da13a427584e7005628245fb8beb087e11045fc89d70b86027c5fd80cb14b900ae1de840719ea1f9422b848d0916070c395868d0a1211d42648c4d18ba00ac10e83d118b2494c62844c988ae216c3f088791911124e3f284c8880f124c3f284e909ce2e149ff8c0719ba101c264c839106a1f847a486a508ae3212203c335036206e438b84eb07a2237c8a991a90f75100e6008a5f0b86027c9f140a5814a493c22a845f17b1003668c840105a60032052c4e909d6139c9f38bd6801b13b4201883d1e92115c42087e1001a1a943f280a4801b10642768403107a21cc2648f4908ae33e42378c6f001a333a1e8c4ed09d60f42029c07b09da13a420b93cd00a50b4e16984018042344a169c3e71a320fac1f983f505a50b7e20d84c885a714d42758cdd1a16309c44783c9197e20e43f08c3700a23222052c4691909014e27484e7082e132a010c26505a6099c68c802108d231146448ccd27961f5c429845719e9008612e805704ce34642d48545077e1df40108053186630c461d82df187d014e0298c7918fa323464084071ede) (ReplayFast.packedGroup 6 0xcc6938d3d1a5a242c69442078f02095c141828108a2081c26884a51375039607780e5090e0774224809123b9081ea6f844a83bf0fcc29f83bf002a003c0ef855f1b26469c149859483bf0fcc52681c907e614fc1df80150022081c22e875d0a82077c47786cf0821081e0e483f3021e479404041df8f5e477495688d3289a112a0b8c2e302e23b620e7c14b1da507261f9861328a60fcc30981c883570a144d1419d89523cd4471408f95e2288c563406584f62bac0478b0e804b0814012821f0fae01943b9416f840e442a053d09906a102860b7824f033a099412783e502de015c05091f5283206bc12e80ed039e15e405383f30d76150c9fa93dd0356086c0ef93df0f6a358c238826111d2072c51b8e9283570d8c0d540a780ae07d405682831aa63c7c74f8f25282a08ec13e83b7014d09f623c86ba849f0f940b78057014206bc0e78579049e516c132826701de09f474f82bf02d909f66598c9d03be3b4a127c26500ae03944f1826702de03b42bc83e501421dc48fa81af04ba1e840e78b3d237e093c2a193f50b4e1d0499492a103563fbc605895904761a4c0e583bb2026168a127c5b9060a048c8df8b3d2542093c78c8fef0d11093e4608ed283573b147df8d8682df015c14380570142151414183eb07e646f49bb941901da034c0e7857902de1dc4127847928b611b46a9800127be06aa127c7410b4e0fac1f9805701da034c2bc8a6700a20d3c18e824f25e20eec25781ab843646720b7c05701da02842a2931926ee169c3c480510d2a0a0c1f583f3237a47d4a0c81af04ba073c2bc81ab1a4a0d040b7824f04364e547f783bb0bf1093e056932882df4f7c6b1816f195e11bc17f41ab80ae03b4050854526324ddc2d3878900a21a5414183eb07e646f419591f5283209743d081cf0af20d1c0d583151f460dac127827d18a61bec0ef427da0ce0b34155424fa72a0b141308b8b20ce26ba0d5c05701da15e497880a7077612bc09a40a18356015c050866907b502860d583eb07e6015c2bc80cb050e173c2eb83e7071603b406987a1039e099c028801d26a60d4415d919d04fa4c04127846f202a0282127c35108f63dcc17f84970c6d028615d825d01a60ba4237824f1c62105c51a818b014214e4782427d8e161b4495241ab856e00742e78057050e175c1f3838b01da1e840e7857907e60fac44d827d04ca06aa13ec0cb01a619a423690151fae09f215bc26500ae15e406583e7071603b406987a1039e0fcc1f5846f202a09f692b92a52339073e23a81ce841b0aec4ab41cf88e6015c2bc820d04fa0a1c12e85b904ca0abc18281cf09ca1ed47f78d16839f073c02b427d841a015c07685790a8a0fac23a81cf08e60eec23484e526ee50648fa91bd1cce420c25884a31416014406181c10396017c1438a39018606bc19584b30b7214ac1b08347056e08cc37d8983082a2d045a78a1704fa2dca20acc6328c640e2106c415041a11cc37f441588e615e4106805701960a1c21e828323ea02b40fa84b304ca3f3c23a85d303420abc182816b153632cc59d900718c6346a106c057087a1514065847526ee083423982870a55083606593770b4e06bc14192eb08ea07d40569019065612cc2bc85b90f120144143820d06823a140d087fd02d61bec59d898318c6346ca3e8b20841b02b40fa820d068d09fe3a2816b04fd0ff631d847a87cb0a1c02b42fd867a2b5216ac75b0e9a41d20b3c7e507f9029e0fa90cb003a029c0b381a8858743644fa42ad83c20cec94a4273848609ca0aac13103d60ccc33f8f4f104e1edc42f848102a90a6e1dc8e9a84a73dd44fb4199888e0d42087c28b0ab502c60f79234815f16ac45f408f89822c2201ec765011e186c14480b114b602c4144826304b6184430d808f007a1d9434a828b0cba18b43c491890876110c2d881990656025c236847908e60fd47ab80af272a031c219830e815f0d1c7c88eaf06560074057801900be48ec8cf8252815f02bc1958a2521ba043c156825397160b0ca5a82ab05aa12d42608b96833300748e58649006e11b42399307026b086c1b19394823f2a345728381158902c6058843b0c361aec09a86831fba1844133828b003a00dc23684730772198417e949704a604267d98cd88163186c8c486ba811f186c33186bb0162023c30d87650cc6099c142834528e60d0419582bb007a197c35a943b04b60c7417f8109006e17e2084d0050eca099c142803d0d2a0a2c00e85fb0e7e043400c9213021217244078199086210ec374870126fa0a5c92285590c4215ec01640b1811e198c30d834101620bfca1d847b04b644dc08640b18eca0a2c8e592130cc64ecc00e86b5287611ec340803711c612bc233408f8c361d9433193b304ce0d141a082bb0d2a0a2c01a812305d2047c8e5935120fa050c14d80b10402197c2828fef011d0bf609a825b0bd10bde3aa89b880871d4c17e403d8516105401a803d0876010c8e5921307ca474c9d882f7024d010e20a819b032e010c00e80a9024100f630d87650516105401e801d0d6a04d417b84772942066c0cb91750086112421a84f1144900f600e868308ae00f48e544158eca0a2c30d861107d6462412d86bb0d6a50eca3391c908ae10fc00c91cb0512105489b873f05fd10564a98765051602041a3841528cd115e39986850ac5))) (q (q (ReplayFast.packedGroup 6 0x148c1f2940f20b207243848185036e4cd21f2c5770797235c589916711023cc41e543db8ede15dc85587930636148ca2f90d1076d0f2e38480b9076f0a0454143b5933a01a457043b3a78a2a321ccc16b09664f4a1aac643075d0d2e40988a504d604448718fdb00020a3c8fc41c78c761d2c2b781c7043908b60b482a311a9071e33686b4826f048c2e941058d0e198c9d1408f826e110c56b828b13260414144808e826f0a248df810581ca041435d847304b60d6c652865b1fba04dc6588769145632a41cc9494826f22549bc8ec2820b039465280e5020a507c35d847908e645d46588136820b041414380e5194a08b2082c0e5194a0414144822c820b113400e80e505b20fac65286bb08da11cc23c8549045a32941ad8769035204144fa8409038e42bc71142f18576193c33342d981ca1aec23c918908e609a60d4834a845b22540124137845a27d2059c54501ca0d542bc8f6b0efa02cc8bb89f5026e1aeca0f8ca508e65244116c60f05b104de1aa85450af20efc7b58b77026e0a1ca488cb103be11a4178413786560d5405987670a8a15e48bb83bf002a03942dc8619103244c404a85cf08820a0c09b8b9b178628fca3e8b2c826f0d5407280b30ece4ecca33813681670d542bc854504d202cc30c83bf001e0e2c1a891f5045a11044e78041205a10ba134c0b30c3215141aa8579077e004c3f2877d050e0eb4a488cb1088e234c40e82690df62a3a059c54506aa15e430c877d1ed60394a2f80b30fce27d49ac8e0b1b860614763438b89ba159c0ccccb103310d560c5835486d70a1c8df43558c3211442dc8283050e1b5c5778a7728fe2bb21a5c9e513e90bce2e1893285df04cc811408d811a0bb6927826a84a309441b542dfa00a17bc2f9866085af51cc78d42cd83de0e8c41587a51efa21ac58f42ab83de0aaa160c97722cd0ade3a981c5039a443c80e809705c20b1c16e81d285571d3c46d91b885272a345708ae513e62ad493681e105250a6e4868ad685271d2c2e1852884af1d049bb4171860a401c35d8b4a81af386443c40619c263a4c16b82c11c6901061a6834f050e111a006c65d001900960128d7b00824702012c02501ca3b52012ccbb02e23b5c01280610bfe17f41f58ecd052636fc01180d71c8a09647418ec304ae3f5c7dc82bb05de382c74a81850712170c8fe40d78046154c02283b30a5e081461b9277216e1f5c06a80d71ea246a4339813105be232402991470b3a187a149c02507d63b3402283b302e23b5c65d809704c6096c7228e83004e30dc93b85a10fae07a47a8807f248e46a413ec0bb026206c2030c02502e23b5c1f58ecd076601140e88e4504c609646df8e831d86095c7eb8023041201e47dc82ef1c163a548d880f5220500963f2856f00c205c40128ed68317186405041718b7215bc030826702e236fa012ced51af632ec7228027186e1f5c7a8802507d63b341d9804524ee491c8d480bb03d204c40c5809704b606c41768e828317391476a8d7b004a0fac7668c370fae3d448d48131216e19cc93b81e9248e02ec0e88045004e081465d8dbf04ae0b7c31d88c91e7900962dc802500823dac12b847308022b5a0b8ced5004a35ec0208ed703160efc3f28171002239147678e0724a230dc766842522e1062e0c5805682e339140208ed704fa105c76984751c160094239817102ce2a3213ec0250c32028456b42578b723b646df8f7104ae10042dc870f15e5095e76c847508d209f4705402581ca095c012948304ae00942fd8ed51af60fa476683bd1d9e0a4c6df83e70b7210642cf87e51d31095e12b82931b7e35ec76a83e91d9a0ef476783e708e63b4c20b81de804b0a4c6df8d7b1daa0fa476683bd1d9e01ec1da83e70d763b64298829b1dae00ec3f2945f1c16391420b81711da6009423480f71da10a6e76a86bb052636fc6bd83e91d9a0ef476783e70832517a149c3e700823daa12bc3e70082095c7b58dbe84af35ec01180d307ce1f9472280e51daa0fa461b8ecd0fbe0ef43cc8ecf24963b5c12e8e8300f20f9c3f28e4500821df470580d301ca3b5429981db1d85062e76a80eb1b7e062c12b8e451fae0a4c994418b9b7e0a2c050829308023b4c4fa818b1d850a4e14580a108ea11cc2348ed71c163b6413eced1117a3b0a12bc0ed1af60f9c069853324ee326c76693e11ce508ee46981c31fea00742bc823b0cca3e941e8424f96660d2c705423b803a13743b0857905350086268802083bf2a9456b41c98eb6423a087c1ed0ea6140443f885f250a1edc339906b07d23632072c61b03be0fcc29f823b01ca1d9c087949127120f2a087c1df07e614fc11d80e50ece45dc1df8015287e29549de917922f611cc3319399208652dc0e1828d206252341268d1105e5039611d81df03920fcc29f83bf002a004c008800f204215bc2288449021e0fb4a1f8a5523b64ef42088283050e093c239846d09ea1ab4331914122fa129c0728f852912050a127c77d08a242fc13d8257049e128213dc75d11dd095e908824f82ce0d8a11dc3f30b2d081e3aa874f1825077e1f9845d14ae1acc35586b103be07241f9853f077e00443f291bb0efa40842b7861b06aa50fc2c9854104d6081c7ea8411107609348ee82ff0df645dc11d828723b622eca32423b8df60bfc34a828d19622a3423493c5143e) (ReplayFast.packedGroup 6 0x15c3d141fb84a627f40fd90f3215605241e389f312fa288c4f843c7888642ac222843913fe27c44be8a2113ed07ee12989fd11fe07ec4f9937f07b507ee12989fd09664e640e090ab255a25f432e81fb07ce01a403883c707de27e407293d887df197423e8fb707de4984072943a87df19748868d851fd245ec223837283f71b44296814903f60cf419d89f103e627aa0fdc495074205240fd897d081227cc1f7840113ee10fc4ff44098ec242ac01285790c6a0d42200c7510bf607a403485c71ed107ee24a83a10516121c22289ff088205244f985230ea227dc0fd871284a712cc26193050da2094c20041fb86560cf40fd89f0880307b49a389ff2506221c416926102924cf43d189f084a717542dc81ed0da227fc2048253250614b444088ad0801094e4f989ff0b7207b421e82528813102402b89f2881313dc2c844018b8e180c4ff43a193f200844fd4353961e008458342dba0d2356483042c595fa0b6c4fb4275919a441413a41ad8e9a0e847b1419f8dee1b4c02585eb09a506763438663068245e20a7c8c5029d066e3418412832f21843d2847f036e06b406e411d91820d3c012410381d6040c08e8289287104760cf811d196249ba08ec1031262065c0cd80a9006a113400e8f2f023a0772081c2630336065c0cf809722ea00f4226810308f21ccc39d80cb0d021a1c1a98f27023a22e414093b708de067403282c50ac9047600e80350239040e810819f22ea00f42268479200a1ad43b485af020622e21f9c44d26de11421f4c25906090c4e117831287cb2c9401243c789ba11ec072803b078d0f6e26e857924c10ede36d8e4881430a2c0504397870a25b21b7c001194909de0e5827683b300740ec42518db60942103c759040d09ee32e827a86bf07ac30a434b895611420bdc07702f509ce52884ee843b17fc10e423185462e72048c5ad0121079e570829b132227cc56b8397061229d20e4c9731206229c04b8faf214209aa0a4c1c903ce2a0c0a4835e83cf0a040e44149846228040f38b1b02922c4c139844315e2434458b427383920dbc57180b903ce2c6c0e48149162617ec3a583db142908c60a48b13286607220f3c149162642ac0e4caf1076e0d2c4cf8ad302922c4c1398231162e2c6c2e181c9271e079a1dbc273046207245698149162607ac58b8b1b0b861d646438381153610e457d896922ae2304458895d12422c321a5c149162611140e4423183920524589844502922c4c2708a0104622b4c0e4805706fe527454d423195a6052458984e1039209cc58b834b133e52bca1481e788722bea0e4c1c9076e052458981c909c228043b08ad306fe0dd454d8ac10da635840f381c984e62b4c0a48b13163608c40e48c8707022a6c26f8149162605a40fc8fe3034a4f4c05486588797427c99b43b795e22b4c1398b1702922c4c2708a0120b620ac3d2834b133e468472c434b829243cc58941c995c62b4c1398b170eb205245898b1b046207ac1d48829115a2bc42e193370c0617840e48afb0882267a139cad302922c4c1398a0109c22c6c1428a830516267c1a583811536321c05c8443087e468457d91d90bce0cac460922521150d2e145899f0172052458984e116361d3c0f783a910561e94221870915c509ce57881491626110c569827315f60a2c4cf8179295e0524589876b15c60a1454190a50f3a212c8e890bd160a160c5864273829210fc58941e7829213745894149829213dc0f38a69163628041398ac1076e0f2c58b834b06bf0a1c4cf434b8d8e05741be874d0e2a3f2427f9023012e16e454d835f0a2a21ec43e824306950f2e14483b795a6052427b81e714d22c6c8ef8a0084e7052427b81e714d22c6c500827323be2b4a139c2731506052427b81e714d225144a08287133e0bbc1b7c289162d09ce0f3814905020a1411841e78292280427b83b707962b4c0f38fc1049a0dbc631900306fe2a6c94588c083cf0f2c13981e705190f2e0f3899f04e62c5c0a48a0105022a0c4b38af083cf0a1c5698273029228040f384f7076e0f2c2ae882b110623aa1e5c287065632cc46092e325161a3c34584fa876f2b045788273162e0f2c5698287133e05245008967076d0f2e0a48a0106ea50dc578427382922804145899f05122b4c3ad827315820dd40ae88cb15e109ce1448ad30eb61754145899f0292280490c86d30cd24d1c54d84d706fe2c34578815f119507ce36884d712b505260658b1b02922c5c0f982870502267c54181f104e507ce0658b1b15a607cc54d838112ea2bc20f9c14903e60a3456980cb16362bc46da8975190e08b446041f395a607cc0a48b1701962c6c1418a8304e7178c2c08af0844f13045c641498516267c0f880cb16362bc40d9887b1f5e0a245698149050a36d44ba8a83190e0e0405c8a9b118245fc151822704e6467a0a4c4f706560a240a441b38e9a4b6a0a8c87f10fa1edc7d481510366063a118cb1716362b4c500838303ca2bc426385c3213e41e20e4c57703920f6ca0784e106361d64069807100d24ee4557823106564b041e5917f045a089c54185e321150f2e2708c871b0908c603491d9036e12420e4c5770796072446b85771626459c443882d03d201a4a0793bf20b245a496080cb118208c41168c868393235c2bb8b1322ce221c41688811e6221fc3db81e900d2)) (q (ReplayFast.packedGroup 6 0x2c60ba87e680cb12cc0588cb100e602c406c84c1096601940b58c6d152e0324195833b2462052206fc33b029103260b581f7034a032486b81030eda20541338ec8819305ac6368a9706f6435c9fb8abc8163036426080c9003a01cc25980b100ca266c0b58181031a048c0eb820d01be4b6412386dd23ed037e0708acf0e9e07bc45a88271056217c40580de81c304a409885611601037e42887a50cc61d94567838f03de24e4129843b0b1a1dd423d8ea915ee474ca3383b9063e114c58080bb0cda2aac1fc848301c2037c214911122ca41ec85d8557078a01dc07d8067045d094e56f80691cad0836331876506564ad430d8fe083af036426080b103ae03244cd8adf029207ee5118ace83af01cc0c684b30192036426080b100ca0604567874f13364f0c21d8af701764ca404b89b8831b02c406c84c1055212cc03980c900ca0604567874f13364e4c41587a510a20a1453f90a510d6105c85d8af700d210ec56f4181959e1d3c4cd81ef127224d440a8b1103022a5c1549393266e20a438d85dd0bbe22b42a393fd0c0618fc32285910fa5060658888151336048c0c081490cc6063456781ef2676411496c832b240a4ad20c6cb110bc629fc0c68fc125b1063658885e314fe266c40a812303020524331818d1f822af20c6c99b159e2c443a793931046204c091932905fe025c147918f036a45ba0c0c695159e07bc9e18f4f208a209c38d885f071645f496c83fd06d902c606c84bb019201cc8bb8181031a065c56680b10361065e0c69177032e06c61a88024832f048c0cb94031615065e0918197280626620cbc18d0e0a45dc0a48a2301622b7421c8af4831b45dc659812302920cf4a018acc83033d0403940d9819201cc25989a101b245dc0a48cb115aa0bf40c090d9163106068bb814914461c14572810588722bf206cc07300ca12cc06480d9020a05d60fb816b21ae040c0d2410581b205ac6368a9d03ee118c86b8f9f034a432c131825b0e521ed42568471041903664d08b1515aa036458c817515aa0cac19e861b066e42540a48105153905d60f8875b2169036658a8ad513422cf444e832b066e2a741688263048d03260648065073201ca064c287051601cc22291770292032458c8ad5063628a2064c07322ee05242598445051612ec0ba80c901b22b720bad17702920a1c14580c9161628a456640c982d64f4a058c123280501ce039813f01620a2c1438445019212ec26389fb13fe27c44f984870b8e28a40a440c980e604fc0588445050e0a2c5018b1915aa12f43ac81e1161e0d4c24381490ce60bf418d926903123d92058c0730192280c25d80b113f5032603984c7097a2c3c058c073027e12cc0588cb113e203240ba8337066627ac0ce89ec82eb25f40f78495074205d44ff8f4f0e0a209c4fb87b7087228c44f94175892a0e844be8443087e27cc8d687b313ed032624a83a112fa052406489ff08861f3c4f940c9867a288c38289f3016f10e44fb40b180e604fc25984c71342027c0588a9d19620d8c56a849506a6268419b818115fa2474a148ae508862c62058c073027e4c9c03984c71342027c09f8ad51342078c24a835309660324058817502ba2b0c30487b512ba06347ae40b195aa0aec4d080bb15fa0634058819d029102c605b80bb067a0d7c339929d104e20ac058926900d2217c0cb94a72509063684a818182622b544d08439087e2b942488b1882eb04c41c781e301c20294073882b0f7e217c1af818d02920444331819d08f62ac42298d208193078c7f781811f824fbc4ae8a85051e2ac484a919880e712cc12981fb01924a9436880731336418c0ba8acf03624d240c0837f0a5a3f049f78a97029229fc14782a30172075c55541b1959e01cc4cd809f20c63bbc588918f20b606d441587c70f4a063472c811700d22a5c56f866900ae1c3a0bac1fb04a6032425992a500e6266c04f81f3152e05d48be8abd06f207cc54b86d102ea12b41ba81490676056408b9063133606343e187b726560f1c56f417583e62a5c368852d02e901ce143807282eb117c580813102920e2c43187bd055901ce0f086d1036214b412e85b905162c44567875902924f0c039817507de4d241d388271052231445687a115be15dc8ad4073959e01cc7f2838b2692488a0d8cacf03c209ec0a493c3036210f41f78073208e0e2c7ae88631fca20b49a4835e87df2bdc1458b11159e1d640ba9349074e209c415885f10a20e2c92b83f921760a0c53f438b88a6117c8b18b00836305241458b11159e2a1c56f40c9a1e603220cdc28b141e2b4206cc577161503262598cb103f606c425984bd03360364064837502920cf43b0802506a20e2c31a43758da214b2064c6d10a5a2b140108acb131e01a4568897f0292191c3a88f69196619a4064419b81b2066c4c78ac51bee0084565891d087e2b220cdc0d90da200743b08d0d0382233c1ba865d03361d0a1bac149067a00941a884470a1d03664cc809f13322b7406c843f16160dd48558acc86eb01a4511849b02920cac1998c69155103664cc8add00d2007457a844b0176247406c8aff1e6242ac4148acd06ea0d7c0a4865d12de41dc9ed437586ea2aec2ea90c2836312f41ed81e1088642ac11d844516162b3457f843913320e3c0988af5013e02eca14818103610f6e2bc8202878f) (ReplayFast.packedGroup 6 0x2c643868abf12ba2c2c25b8220818702bc0a480c11622013c58c874d015a26740fb80c31532048c5778065242e21fc40588c501c22afc1c88121155a48bc19f872b05022a0405c8859012e4c3c0d0832702b249ac7f5902d1605048633a9289066a5314147863b05fd03860618a9902462bbc03280c1015a2c440278b190e9a26741408cdf1502025c32840c381822c44057814903ee013c58c80ad133a07c449f893b0c860cec0618abf02d22bbc032921720560cb41988b3f17c221fc38c86710cde2ab4581880723d605042df85c503ba1f4415b9200818702bc0a4833b009e2c6432180c116220dec8158aee817b03048388b10815f013c58c80ad133a030458881f115de06cc44088871e6220b405789ff013e02f48348ad0817b02b44ce828121f22a02057c0af15a202b44ce80c1162207c40278b1915de06cc4408f3101c24294540801d0186406c54c812302522c2c09080bd127a04ec9d083d9144904a6331812305fe13647e0824708f640847d8810c81c302bc56880c115de013c58c8b11012e038458584d92652406c54c40e1812e02f4061c0c1018502f60578ad1015a26740608b1103e2013c58c8aef0366221c416887b1096038454c8123261e04849f680bd27410486056899d01822c440f8804f16322bbc0d9887f10162c0c09882d101cf039465240e1809e44f458c40af815a26740608b1103e2013c58c8aef03662204798887b1096221c3a68769276e07dc54c93f319520a04556832b15020e4c880812f0172016c570886902b2025c0d381a109b204442358b0b184242f45818af9143a4ae2027c0c1015a02bc027863308a102be060804f0cba02b400e80af13661142057c8850a8a173c9a9404f818202b422880c1015a0524588804f1532058c556899d117e21ec4258aef015e2c0c883902d26de2c2c05ec3c103022be2057c04f144e030458888d71842032c461404f815a26740608b11029222fc57780650dc207c415d8669015e0cac00080c307ce039c033844d088e013c72f84e309ae27fc585809f18ae054408880e1166a02f417f8b031f1a0c5c556404f95de019406080ad162226740f88121167e3c3c650804f08d22c0c2b48e7c824302b44ce80c1162222fc43f880b0a72501c10f8c750fba2c0c44883f3112e4a2455640e7865602b44ce8b11117e21fc3db81f1228a41ac55683f31605030e0568450815f0094056899d01822c440a488bf10fa3ea4577806503e2032ca0889ff03e6027c58580af02be052c0c740c182fa02b44ce8aef01ce030c1da8cb115a203044ff84e122ee1e4c58c9411040e1ca421c819715f223f4540929f157e42246ac88fa8183039c05680c3076a32c4568838f133a07a457780c1013e0f6c11d843916162c0c57c815f04f9039e26f84dd01cd030e06180ad28e1039e06089fe818732c457780ad133a030c4ff80c1013e34e4133938521860dcc6c340c3815a32c4146801d22ee50446be926f069e1e4c0d48f910b9208cc39688b881832c6406080e701862c2a073c0ad133a2bbc04f8ad110022c62061c0ad15de0304568899d01862afc7e0828c8187027c4bd40c183fe02b44ce87e705022a0405c80c11eee0d0c54c8aad21562c641c2939909661344108815f161503060608a990fce02b40618b1909ba111c9c240c381822a649f88aad05022a0406193271615030e0a487490cea04bc056899d01720e540f1815f0d8a0c0c86d8ae108722be2060c2bb03fe234c54c8117163202b44ce81e30292289c3a486430f9247bc5858021160502b60d680ad13fe0e7c0608189088a0524a088ae101ce066c879802116322c2c49b8f7e818302b44ff8b11018241c458c40c19622030405680c302fa400a061c39f26ce1b4c296941115de019411040c1815a27fc0f5839f09660304588875b0442400c185832b2822421c9b38383153245fc34382a305062c641058c42818313742688aef16322c2c1c182db1002106489d40ad95de01941cf80cb0182421c05684df044102b65778065073e032c0609087155a07d488d8abf015a4ca488f8a99068e0ac41488e9681832c643a781eb026e2afc1bb801d055a0ea44118813104e1edc36381f5015a4ca454c82830182030c08890bf16161afc0be8c2481872a6419b8abf073e030c0ee815906ba0a3c2938b0312223de2061c1291a0103060fa81cd0182030c09081a2855b2c641bb84b309be400c5884137826e06240a44137826e032c58c4137826e0cf454c8381227a209c41288c5114a2bbc03292a28313062454c828715a20cdc1568024831306240d6c28715a1062633182ad01ca1aea0bec06515dd039e1a7859703590386461800113fe0784088814902620cac0c4817d05e62b4419f8aad050e26740738b190cd20bfc14780e121562c42073c39303c21d242cc828101ce02e454042f3800227fc1cf934b07060d3c58c866925250b4619583410cc62ab417f867f21450ab619582d108822be457782ad10da1d9c8bb9041090e27fc58c88f716150b4619593bf16210ab60f5882d075620c43a78b11255a2c62129c1eb25a62de2021c0b9008508be35d8148841b14dc78b41d7a02e3b0a0d6c11d154e00920d2c4c712bd06368698e5883030fec21340fb866a18a2070d11122b24dca06cc385035903260f1809f05e5019603980cb00c9)))) (q (q (q (ReplayFast.packedGroup 6 0x246002843d050e0284145828300e6014417a8f5d001e11e41f580e508da2374175847301d60a1c04580ed01a646745ef821b27de3fba039c283050e022c0078a3901d611e42a4800507d610f405080e501da0a2c03987710fea19ac15d847304d2024412c8857004a2794a0893c31f863ed4503858103ae030c5a94091850e03b400a40738a9200141f5843d0142039404580ed05161a547ee83bb08e611b4331822505ea3d742548134802b034c8ce802500e64d62007c47908e6354a002c0e5011611243f280c5020200c4143800502a2462435484730a9211e4331865d0d5e0efc0078011002a0b7c3c480ef06ca04fc0d18ea71c5642fc048828321660d1ca058328827f022c22482df0d5e031407783650cba0a1c195808b28c20b2c09f882e82a3040414380e5000a50ec8028181014e00c4195808b0516013c3f29461033201940a88e631e2a3c3417184751c4d0606080828b009e03943f280050302022c15d8695050e00c41959239033201940a88f0d1e22398c78a84750aea389c06b84691e11066657693c1158d0606018865e800b0404143803106561f9407280ed03020d4415d853b05d203ac045828b01a609ac141894300090606080828700621f94072828b01a64624239847906a20aec175932913ca0a0c1358523000b50d40024151809e170c40a8c6315a9040607680e502a20b6435d806508e611e40808e2282a3022c1b5802500ca0a1c145804f01ca03b4903819b1b423c2c23a814b1c49022e07281990302022c1418445050e11041458151023a505ca0881490ad6066c77c833d0785066e2bb814882a3022c3b381508333022c01241818302022c2228287032f481c012418981ca507a0c0c767011603940a8c1810d75022e0fe808b273205440aac0e508e64f620a8c1fd01164e6423481fd01164e643b38695006203ac2228287088203b414580d3255a121c07280ab03121f94239946928ce0aec0aa815105360a0c2228287051609ba0a8d37d052e470c002862102a235aa0aac28301ca022c3b381fd27321114239828728ce11040aa418981ca022c3b38031050603ac0fe844508821cbc4da83df28760f7400789ac81571194055840d25ea127c0ee8017003609ca0aac28b1702013c5638ae714ee2ba456b8aa30eb205542cd408b83120a1c22280eb06a2000415d828b0b2e00c422080d304d63d74002864728be148c879808b08ea46dc1c1831a811703ac2208287088a00c41a8800104d60a2c2cb82bb01a63d7400281890a46022c23989e483130a1c075945506a1060623990428117111414380ed0062022c1a8417d8b860f2a0a8c531234a08620a0c4750e1d04ee03c9103213904de4c78069158904a626383ca824304345c882b08203073c6cf40fb84a20982070c06526c902ce0008350812b178404a409b81760c3204ac7510c0d01c62618858808319d419a94c480674aec79a40318062038430c8033053200cc30c80e10ec22064a48932c8067038407d87670d2a00c4020861900a200742a2864b280a45dca29937723ea095c98c877d230a02cc1df88190b4e515c34282d7001e004c04a856319620d1422584690c9e04040e683710526004c03882f120a6026c1d980331b3103ee07d84730062066407040fb8062111c07d80e106a21dbc1a68619008200c4028801d0a8a192c12b862f280a06bc8fa931908961ccc50e8319001e004c2b18437039a0c7c23386fb0b2e01c49cb83b31b3200cc69d40fb808200ea070c6190062062c2284057875a0802020c057006302842a28031077e005402080e101420a2c22480e505be476c40d940481c3038402080a10a8a0a2c1df800f0efa00c4028864b050e097419583ed291e4e0c8fa937707c6169c2f8828b01a6354c10d9365009e3b947468dd11c463c2c72f80790aea076a070c0410142151414583bf002a003c3be803100a20a1c12e847308d21474802881b035e47d48de80e1068e03ec1f183e1086a28140e581c312b20d8207dc0a105164772070c0a10a8a0a2c1df800f08e6010428e9005002a206c8fa91bd08d200c47bf80e0808302842a2828b077e00540078031050e0d441a785f5008211a485c8f7f23ea46f4070c3e323b90106050828b050e00c42cb80b3065601944a18f0a80630a1c0fe803127320d440fe8031273200c42b385b906560a2c05082870062013c3258283088252cc059806504ba01041a7932926ee302c7f740418b2e0e943238eec80630a2c2a284dd103a0a2c050872b09ba4ddc2a283bf001e0a1ca39864b050647d422083e108e61474a3482bb09be134402884751e3602cc23484b3065616e417f8e1100821a543428031009e09bc04d8603116222cc4288849105a107416283fb23a22bfa04dd37d1caa026c14b4031809e29cc4f494b326d1002e3ff8c910c46002c3e8400d8eba00349a6934f0d0600c435c400d803a113c00640c3871201d2060c24d291902f6297857e815f062c4ec40ad98c627f2040ca971312010c536402b88a20204015404f81822c440278b190186448c43f88c50f6e02f405781490e9a02b44ce893f1276329c54c867d157e0c9455686751ce20cd407d87370d3d02f6061804f163202f456840c393fe030c057812101c20472090c0af02922b4419e81b081c302bc0a480c315a20cf40608b11009e) (ReplayFast.packedGroup 6 0x9f6018818917b508d611a81ae84f3409c9d742739da64b7c785426f8c32062c0b841b591c206d442c426998962a5a125d25910fe23144058753066a04bc944824b0e6e46020a7c7490ce6053c24e426185620acc00c925484bb0b9c70542338332094c0d640eb8bb208ca016c02d1e21001600280ea8137001404d4137800a04da12bc00524c5095600283b2805700140154251800a0fca0f3c00503cd007600e8a24848b001432c4241800a1bca11dc00507190136002804c846700742b640d1800a0342118c00512fd08be002854c844b00141f8406d803a01b202ac00500a90886002830c843f001445c4219803a52aa10bc0051495084600e8a6a841b0014312420b800a1fc2063c005018d081e0028eac840b00141a540cd803a0332101c01d23a908060028df683bf00140ef41fd800a51ba0fac01d046107ce00e925e83bb00744b140a3803a028a0edc01d1279075e00e9314839b007436a4157803a055a0d9c0051bbd06be002828c803f007400f41ad800a265a0d5c005130d06a60028992834f00144c441a1800a262a0cfc00512f90666002898e832f00144c64193800a26520c0c005132105d600289d082a300144cd40fd800a2682077c0050899035e0028998812713640ba409185c6035a040c2790639015e04994348087024426e8091008619a402b84752925015e04880ef0cd20a2c144803d069e015c23a82ff062e0fc2021c09109ae0a2c144803d050a025c07e808102a22b3c021898e82a30ce40a4408181022a6a07ec28b051200f414280910966025c07e8a9b02a2318c3aa824482a32d3c02189a481fb0a2c14480ef012212cc04b80fd131e0a2c04b80ef007a0a2404884b3050a03f456780438292010c53940fd98c627f463192fd06fe0e8c41587c71f2e064c0af89de81df138c048c619007a03bc144870f0cd20242077c03d05120662024c3951f5e21746608241009225948b187eb014a03f43c1404b8512012a053c39b24b1012e562818115be0e7c00281a912fe065c195843f0096029c0d680ef1e6220a41d18b7914920d040a440ef834227ca053c04b087e0e7c00281a912fe065c19580a70d0e0d044f980ef074620ac3d281510342077a0a8ce59034d03be30c819f1209029e30c8197073e52741a8404b887e0e7c00281a912fe065c1958619130227044e180ef009627245bc882b10a2080c4e390bd0355012e195839f0d0e0d044d3837f074620ac3e38611014e012c36889b1138e12f445740ef938226043b58307139641a4263882b02a21f1c4e380ef0d0e0d044d388af136218443c040ef938e26044e59069104e217c1cf835113920aec2c184d1138a458c229829f22fa03ba0d4c181035106b600281df1782471c5e241a9a1b22b7a0d3cf7d1781068607d8ad8832f06841cf8695032d068e8bb8148834305240d0876527d506861cf8687032d06060c093be833318649c2835083030e7c19592070c3652020b9c5330a5e39420b8c00508a105460f2880105b60e0c20c8726827f00142254135806200140c5804c825b04bc33c802f0c4e0c42094d007045d040614486110c3a32cc6888fdd149d03ee04f90e881df272c4d8877f130103b629991e881d303bc0c580e50c961b8401880e9060203b47a98f1b06b62a6c1fb80250c16085c3ee889101f61a6c0a58da481f73c4c44b8eb681df1864018818b01f64ddc00280e90602039422885050a06137c7cf80ee81f700140c5864b006203a4072937708a232c418081a901df03ec0b840e9831603bc00e803105f6183430b85d501d20952077c0ef0caa1bf42368005003a11cc2a2862f08a2112c00888d319a607040e284ad283620dc21b40ef800a1514018940504ba4ddc228844b0a4a524417d866b03122e62076c0ed00620182076c47901d9018603082bd1c160b741638e3281db00c415f40d78a72035a075c9a9059a2d22069c5390419030e095812d0f0502bea1291ea81430cac35d8cb2812332cc012408b8816103428c94c880d70cdc812400f87fe2a5a005c69b0291001e1c18128800b03b4072800501420fac0078091015e03bc34a843d0116001c14380eb237e45446b54007800a003c07280ed07d60f9c06980071b423c4c77c804500d5001e10280050142003c072809101da0fac05780ef0d461a54045828b000e362c6d285530d360094061804f050e03ac1a78351237e34dc183853b0b7a43d417487d7001626da003c0ed01ca001405083eb001e024405780ef0d2a0f9c04580d3004e04049a2936326863bf473c80070d36009414380eb069e46fc6e58307062a44fc03a4101815e1a54061833b004903be34a80d307ca470c061c2bb11b902be048800507d6028407280ed015e3c446d18efb216e398a057c0e5000a003c0a4943b200a0a1c061802501160a2c02780af102a4efc062c8f1158d02be05780a681870cac11740918122003c02880e5045d02460758287000a003c0288283004a039435d843d01420f949ac80911bae1a6c6e940918832106c045828705162ee4039884b10f613e49e14073867a4a3a00ac11713e9003e00283eb014203940768287001e032c23981d90cd23f5c46e8014801f024434a8005087a0a1c050828b050601cc02882f51eba0074007854907d6039404580ed077611cc2368663068e04d4983817325e1)) (q (ReplayFast.packedGroup 6 0x97c779402780ba009c00581490656112414480732471017614282890c3200ac00580510022001430e94730096110c3c9861b087e00b402b8c370fae3cec013814900ca17ec0e8832b023a04dc1a88231060e2de4894882b10a2421402e82e908ea20fc77b405d9b6e27942398134804f0a2400280110016009c81a804b00ca01bc195805d00d20382013c0050c361864008802d0016014402b85330d2a17ec1f383f50096009c926850a80df110c1448005002200ac30c806f00ca021a037c011000a40d4025861b0c3200b4005802b00a2015c21f86950bf611d4239806f25f251a48e48b4d057603b4048855308d23bd202bc02b0c32100a002c057000a0b0a02bc28900160cac34c40058116002c0028001057651cc008805681170a24563800b0656022a002c289158e002c19580050117077c2218656800b0a240bc808f000a00345084005850a0a2456381e100160cac96e808b104e10fc3db81530009023e144800b06560044a3980b306a22b1c15d93bf00ae077c2218aec80af00ac30c85fb1b4634dc6c88d690b3e0e72005c08f004a015c051856f002200ac30c800b08f2052c03740a38c320044072802c810f3bfc6e884191e19002e0158619169a1aec0054057802251cc025c02b0c320992008c0e5002210ec0438057004a0a24025900c810f015c047801108761f9481a802b0c320094043826b020211d423983e8810f019421692ec80af00ac30c8057000209ac02b802b1256493c95b87ad010e186c00880a3087640d421680570056414c30c865f068a10fc195805f105d028e043861b00ae0d14008843f065610ec30c865f0e01015e00885ed010e1d9421d802b0c320a1422a8a4f00ae1f94135408b874620ac3d293bf120e444c0ba408780220a2421d834f00960524039c289087e0cac21d808b010e01cc9df813681172b1c9df8a2302e9021e144843f06560194039820d014e0172039c1fb02a1017e032805d0402027c056401180563d7497b828900be000404580730022103c36c92e706a20d1c3b285410fe6519a039c05f0002152c807828906a20d1c3b2946680bf186c02f8285278e022c111828907f21f940478221077a110c106810b004a4f0c16a8b2b09fa21ec42580730291017e7ae802b05121ed430d80251fae023c1b7805f048e07f407c8fef013e371a02fc6190ebe18d202ec19918c6054202ac4c3031900aea39861b0055010e39f833f0e7100f60819091042100ae01e8129010e059401b8289069e0a14054804306a2028c0f9801d005610ec86c810306560fac02f8f91096613640bb4043810e04a40b2801d015200ac21d90d90512040c028832b0bf6017402a803d026a0a1423681091eae010c1438f0a8087010c063827d061d00ae0668729051204a401e834f06a200dc913808702060bfc18c90d90055033601b8129010e059486c8449019a0a2401e834f244e040c1a882ff062e0a8c18c85ed077e146c28c81350656010c30c84ef0dbe0074025910700be0f040a48b3d046601a41724165851200f40b28103069e0d44152927b08da0bfa043c1290512021c01e834e810f010c01b86c9025201441448257010e0a140bd830702e60d8c0fa8fee82e70f9c30c85fb1b0a3b9c7258c3702e6074478e87d90ef215f42a78fa307d639d20bdc12900a20a1414482570d9200dc02183bf007a145c1a783511f460c1c98182bb1fde36147738e4b26ea1f5c79d91291ced04a601e8289042e186c0128263050a04a4054810102f60914182417b806e010c04b817a8253023c10b80370c360094144828504b6010c04b812902f7489c21d817a8253052409480651fde332c1394217806e186c01282890c3210fc221808f244e3dac90385170a32085c7d086c907c24df4005802c84ef0d8c3e2417b83fa4f0c16a817b0136075c13b8b28850f3bdc6cf81d11cbd0a0e69484191acd01be6d8806f1c4d09f69df8b2f012e010c01e82f7182226e213bcb31129a2cba13ac7e7051205c2132cd911a6e10646d1415b95ca27cc3f78ac480ff178c05c839503e24a0c13c947f283a00ec43d888700c6019c7d78fd1119a168403c80c300fe056c4b840c3837e029489480c30fd5056e05c815a828b051408b80290149056e0ae815b04e909862a887d284a71dec941871d0b6508fe05d848e843302ec71d4211864208620ecc1df1b0900360ec865d001a3e4c36686cf047e08440b8423f8cba51ec006c0310c32003211dc33718c508e6a6681aa81f7078c07d4235867a094a110c0012315084e2dc86a28163135405841c3838609da0ecc18b03b1083e02687a283af13dc11d417b89ee0882001c6790005055e37e88a2826b02cc7b9410b82ae3fda014c02902f503a63828404814301a4519403b879221a200cc18b04ca006401d80e8809b0284137401984ca013400c82b50a4228ec30c803102161d1c35d410b809a00c41978024803304d40858019009a1864130823f0472437c8fa40a183fe0a0a026c18b0c3209bc02680a103fe075c11a85452632141c10941d784de09f40268031283e083c0eb86cd054d075e137804d014207fc30c823503ad083e318912b041e147c0eb40a184de00c413e941f0506028431888d322550a0e018876f1f3d028601d803104de40d413e941f0c3202841578255272e35fa026c0310099) (ReplayFast.packedGroup 6 0x43444f5400b8056008c3ac81a700160e7c002801906c64e4a015c0230016069c0198a9b006a27d4510802a806b20ac053803500664b0454d8829115a2144413885f1046069c011800b010207bc1c7839f0fde253c4a8803716b2020c05d938f285232d404a806700c617042dd80990782154c0a2809116b653041dd8461024e093a01bc0050872020201ac03315360e7c00280190016069c0118a11144200ac1c18a9c8057002c040802b000900ce1cf80050032002c1b1882b0f4a069c0058081000a006401a8a1b16c603ec01940358102001441488ad0046002c01a89f5145a00aa01ac0050ece1a5441288a51056208441180230eb2069c1c787ef129e254401a8b5d0d8a12fc1559121093223940e3862116fe34fc1c388b6806b008c0d387ef010207bc1c78005004210e45ad8b59026202eca14808d02fe0292017c697005d00ce21c8b66805710e450940238016069c0028019006a010c1c1906910560694015400b8102001421c800a803f07bc1d58827118a217c3db813120d64ed411a9163259e01140338571079a1af47c1400b800a006400580bf16cd002e548803d15361d3c056817901020f9c0d381ef071e02ec005938f28524e4c2e1882b104620a43d28851115a3df48328cb5012a008c02291c50aa61e547a883cf0ce60874517400b805602b43a781a703de0e7c002803d1536015c1d3882b1042209c42f800b007e41bc00f84d5000a1e4c0108729006600da01ec0ad000a45d4259803d009e023634a81a703de0e7c1e5808d0b86225201ec1a703de00f40be8b58815b2a440028019015a02fe5b18005003200d40d38a210e0a2a6c195833303122ce2056c37700162a22046c1a701020f9c48487050f2e253c4a880aa801700140fc879309be1ca40054081814e013c0d3808113d61fbc5474081811a020454d40ab817617843ac81ef071e20ac41188290f4a21444568f7d0856455c03185530b8216ec3e9857f0d86224c0178f510cee0f3a053c00500322a72046c1a714462a32040d1770009002e8fb8fe2800b069c002808115390016046804f00162a5c48c891500fe032c002408d801629b2040c00b14da2a5c0f8804f0bc61604547400b850205b4006800b152e2a742608a8e8017013c54b9023110e20b41408a8b121232cc54b804f05022a2c7f99023110e20b4040890906561bd47e0808d253e002a046c0e51fb9020654b804f2046221c4168281151624240068cb280831f2c33a8393204621f4452887f118a202c3db887b0eae0cd49448cf3109e010493c862301ea019c2b9904b0fd61fa43d888911006046432682a1043a3aca038c09f00e1014636884d7041d00c6377869c805b24244158851209e167c01189bf008a02ec09d83491e8e04ac3f180e880131f9c0ff848527321dbc0168439015600241a1834500620cac00c80e508e60ee49ec900504060edc40b400980120394016834303fe1dbc1f5894922ee0332004c02d196210e41a1834500621a540ff876f01ca45dc242847308ea11a41dc80ab0eea5144802943b04061a042db808107ea3f5c78d83eb07ce00247258ee71ec2316a004cfd707ea00640048051024a38e2028c01913d62a740c280be80133c6c2038e291c82034c4f58a9d06fa1bb40928008805b07fc9cc805108e611d41a28031011a00b42118254811b108c81a82551b4500b60ff802d206a031c9cc80e51b0a12148bb8031015a11d4239846900a20554a288213019a03440468a1f014e0a0c07b8c2f1a6d034601882ed09110336364920d02860892063c1df068a02b40639177215d031e19581a9154607a4097814d05021ee47958a76815b0d0c0c440a98bc22b9a004ce131c42002470240a79a4e353420c8d5680330064334865d215632cc00c865d215619a40d84019a8f6175c0c5803102ce0062051c7570581024619e8131145e458c6a392ce811f013c2f0874b033227c456380bb03c6027c907400f8336013a002c005001d013e002804e811700141284089800a079a043c005053502160028294810700141174073800a235a037c0050c8d01b6002881480c30014105405d800a081a02bc00507ad012e00281ae8087001450c403f800a2d0a01ec00516c900de0028b68806b00145ba402d800a04fa015c00516c1007e0028b6c80371bb47734013806e004a00bc00502e1004e00b8473002e138c9069431002609bc39a80050409005e002802b002609bc006870f0bb2431c9c286650caa039400b8351069a0a043b19427075a01b400f80eb007a006c02187f7086a034200dc00504c6006c1ea80ee803f0d341a883ad0502070c11b8731003e432c905401b800a4e7c12a93971b41005e00280cb002609bc387938504b600341318097005a005c00d808501120c8431590471ae6018454d84f3009e2a3c4f581a715122a5c4b392b104e229b2016c0cb241500ae065803e8027099c26e800d04c651eca4e90c3005a004c01a8d7324b600ac0e288d2805b51ec26e90c3293a13840068263241a482c0718d730106496c015c00528f60f4436786650c76137486385d9293a1d8400687e700c2087c11e92bd1141009e00280ee802327f463189f08017086c13b4005800a186c00580110c3217ec028802d00ae51cc299804b03a230dc3ed8f9500560fac013402b805618642fd8dcb1df6))) (q (q (ReplayFast.packedGroup 6 0x340a4833d0032012c4a6805f25661b4c15188c680ef338ca11406f850200ea02ec1330075016e0f480692531014e48d86971a1e014a02bc0ab1a7d001e2e181e5000d015600c826f08f20502020c26304b2041c66f403b809600ec53f8041286627a2020c03b14fe010401380090356078c0bc8019150a013c53b8239043229e4007843914e901060d5804f007629fc00c8a850fde29da01dc04b0356015c4f4803b000a010454280d914ed010602b89e900a229f425c803b000a01540a4823906ad00ee02a814900ae27a427b826f009e1d5c0d58041150a4e1453b82390966092c01d81b514de052c19f802480830aec02a814900ae27a40d581f1009e13140158a71064a0104537405780aa015c01a805b01962a1202dc00500aa05240d581f1009e060c38e858114ed015e0d5804f00aa052492c887d114a13dc13781f1121e244c09180cb04962a1453b8a6f00ca16042e1833f0e3652cc2ee85df206e526413a864120da4dbc31d869b0c7a29eca49825d1b8a1f4463a87ab21d9015602580572462024c02a4057801a2a1402789e9098a448c43e884514ee08e48c14055809629f40278757035613dc0f4800d150a1b148b584b710fe21f44058fa900aa27a40af839714ee08e4272818f000a00ec1a281ce80ab003454287690356013c0f493b7195200149f9832b14de04bc53b85810b86089c38e91eb05920c4200dcae5009e021481b801b0d39011e00781808087013c49481a900fe29da007c03f07ce1174021800f009e066c0a48047004e0524027819b1452013a023c04f0ea2006414087e71dce4fc4195806901fa06840d586750bc6011c37391ae801f052400783e7206a11746d0404387ce40d422e80430292003c6d04043800a00fc00c804f03360524021802700d21a8407e40438292013c0218005007e00641408069035603f432189e6808700fc19587e7196500fe1f3801680671d2c2e184c70065007609c813d003a4c3a01dc1f100a900a62f08f3e804f2b1c0278027159e006456a85c3005200ec01f818b09be3c32014c027159e006456a8043007d009e01d84f70052015c56a8027009e0664811887f10be09bc01f8ac700b6170c9428acb07a63bea02bc057019627c202dc3c1158e009c027819920462204456887d108a2b542e1897314e61fb41fc841c804f13dc0134057958e013c0cc902311023cc402b80fb1591015e0278199204621f44b38a7302f20804422805707f2107a02bc5f7019e13dc02e403f80521a54037845d026e00fa014c05b002e06640f4804f158e019402d8acf1f9a21ec432805715aa170c81b80af0a6218ec2b7802915661b1c11385cd0b02177c2ee80c913e2052448f892307ce1f4c31092a70246329456682ff28760d0426c816b021a12b202dc04f00ae2b540cc802915662b1c06481a313e1015e00681488053012c7e08acd0292066402780291592015c567801922ee2b544f886c5047e2b1a02bc04f00522b240cc80bb0eae015c4f88071158d015e027819900522b242f081e90292143402b4029833207a40a4804f158e019402d8acf1f9a2204456802913e2143456a85c312e640dc0578a730ade18eca1d929e805306640f4804f00ca3f3443e8fa90eae057c07f807106ce052c0db80290049016e0cc804f158e01940f48149003245dc56a89f104021d2c2e1870300fa1b2c126819d25ae0fe4210884720c1010e21c808f159100fe81a8da080770194563402980520664034813700c6019c48f892303da0cac3ab84f72302010c01d809b016a2b2401f8005068e04549b787830eee2b2c44c883300b60a7492383cd0aae1dea02dc71d0cf64d0405e9330807f010c0a48199275e2204456887f101621ec1958757230207b41a08a9f007e03c408980f513e20c449f2871d00ad010e0cc802906561d5c8c0813700c6019c48f892303da13dc34a834f0076026c12980b515924dbc565867318ea0a7407b8ffe8053066406a813700c6019c48f892303da0cac3ab93af230221ec44088870086204c456856f283a180c3bd82530e4a176c0a4805b0a82162c2c380f3005207744de81cd02760aec55985cd20e62b3202bcad50b022b1a021c0d500d204dc0318067123e248c0f893af10fe21ec4408887101622b4021871d0e4a17842ef805b159203cc03b803f0eee4dbc4198acb079a0a72021d3af10fe2314443887b01aa018c0f8805701e604540df8005153e0d04021814880af4ebc44088ad0eae181443f88c5101621ec06a806303e200fc02181490d0e4e0c06240438222247c491832b0d2a02cc1a882bb0052029439083911e7a2acc31d9292807f018c033891f124607c4195834f153e1a541c9805701aa029403b87830fd62264021941d007e1dea021c39300c6019c7d78757058207c402185e3007a51fc0ea812d0b4214bc0b74043807e010a02bc06300ce1d5c16081f10076075c05a87830fd6226401f934100871814297904b12aa15fa01fc71d0bbe0c4a01ec2b9275d00de50683b10da607049fd400f8d2a003a01ac0df000900ce0d288b111b2415a015d12310fa22947d4887b10261314363837d09fe438c8048fdb0e6e0012011c04f0ea2078c3218023070a005426d4023870a257c2e188d905f1002e0278a7121a22ada002c04f151e029c0058a8b034e00141408a6d2866) (ReplayFast.packedGroup 6 0x33244978fd1119a352403c80670185005e02780fd128e252c00a8ac315e601bc0ac9023110222b443d8faf0eae33247e89195012e090c1ac822904d600e403a401585de01ba009c00d00ca2bca005c00d0016002407e804f162a001c140803b12ce2bca007c281000d002e00481b3000e013c0078aed035224a4496912300560a0402e800a801f013c3a585c3000e00240d98017009e05441408979007500260008007001a013c00481490ea2003c25984df09a2013421c801303c2005403080190b86008c5758ae7000a1b140af85e1017606f49f88aa280332bcc5878afd013e02ec4214015801a001c0048149001e137c00084d1009a10e400984b3009e005407e8af3161e2bf404f884d1479005600680070012052400784df00021344026843900260784027875107ce00540d48929125a2bac57391570f4e3e9c05d86c502be1784453806300ce0a047d681bd007602640244015809e1d4400c801b002a246a00dc04f002e035a00cc04f0326005e184806e802b1b143a885e111ee180424788670d2e06ec02c4013809e1d444fa8a0313f627dc2e186c50bc2248402986008023072401d400f9962001a000c007002e0024000800d001e0a0404440018002004401f8180802300040d99035000e003402780e500223614773806915be2b944928927010a1d5c34a8281276e48c49f9803b000a0cac55083950bc6024c097800315ba45ac362911911060c8c2dd85c104c100460038001001a013c0088281246200ec19585e3002600540518b14802b02e402787090f4a22c4050897315d9004e00081b3001a013c56f8ae50b022b5a008c0e5001a013c0a4800f15be2b94042803100350006003800d009e00240a4801103d2003c57282810fce02c4026803b15ba2b5c0438973039212ec36288a9000222941aa8004802300240234007802200548bb8007004e07ac006804f0026416441580191406007c5794019804e07ac0038013004a27d44968929009e416441587c71046012c1c780191f2e0084014806301aa05140c8900915d63f0455b4029804e07ac0038025009e416441587a500223df421c8ae68043004c81a81d88033009c0f58015000e004c01289f5009e416441587a5104e1edc0088695097e2bac0108ae900322b5c0ef80db030e016a00cc1eb004a24a4027843901520062012c04f00ca05f2009c04b002a009c0f5800d009e0d8c7f7824d002600941c189f513da170c199812f208a4ce44b4871d104e27dc40590810181009600a800d06c63fbc025824d0026001c0088027009e280c5799095013e1c1424d8afd00d210e4572401f80ca257a00cc04f006624b41f381eb20b210e402b8ae6800f003400c819f009e009c07e80070351006600a91770021005600a8047002a003407e802702920cf400881eb009e06a44b484390325005600a801109be013c00880270292005400c800d207a1ca421c804b04da4a7c00f8af314422bf200fc027009e4cf441488ad104a229441588510f4a208c19e81eb003e019451085c311ea2ae200fc813009e009c3ac892d12522b9ca208ab7017617848278f7d0052455ca1481b900f6167c2b9802d0cde41cc3c24019802a0524027802714460034572801103f205e499e8829115a0cf40f58759010e2b5c8ca915700ca00ec56c83cb11ce033c770811f003e1cf4a2a81db15b500560278149004e288c006801502b62b5a00ac00d004e00440a4804f002a2bcc5108104802b009c00881490032013c99e8829115a20ac42887a5104e217c0f587590fde0e0c4968929004a2b9c2f0904f196a3df401491572852005403d859f0aa60114033857315d602440108ae8804b10e40084019809e288c4fa89f3144202da00ac825114a208c1c786c5005e23e2009c2a311da072c1b44011804e0034008800500260054579869920e24d844fa801928824cba00cc22d007900560098011000a009c0f5801506560cf40738148802b013c0328fcd110e20b499c802680270044002802703d60034027806d15da2c540a880650fde012c1e589fd25b205a4116824d06d24ad4555828f208a2424097871d2321004601381eb001a013c15d83370d320194008806d162a0aa41e540118476009a006c01904de00dc002800d004e032c19b8011237e09eca4d4011804e0cdc027875900ca00440ca806b013e0542006c037001a00d40a480cb000a006402780510026005408b89fd033e27ec92c887b109628f408b89fd24b221fc42f816313da04440d98025011627e40878ca1250a0b841678513062a39da009c013006e003401a8149003201cc06581b304de00941a680430c7647bc02a832108ee3ee4140942702ae1e8a02acdb1011627e40d6809f15d1010e01b800500aa3f5c211403d80862bb201bc05f0236017c0068149003201cc3b181b304de013c01b9259049621ec44088871e620a0401d85e3008600f40cf81a1064a065c31a807701ae09240d6403d80ca013c2f183951f5e00f405c90f9283a2334104807900e209e404e91291202018c3f582ef01861e0c0b089ee808724b40214037803227f4009801902a22bb404f806500be06cc137804f0502005c01d80b901ba1e743cf8faf1f523f441218241000200dc55e815d06ce0b4c0a3802480bf009c0068149067a009400c800d237e032c1a78065004e)) (q (ReplayFast.packedGroup 3 0x1b400e872b21aa1fe200bc04f0076178c55e8391000a053c3488b00802b07dc0a8804f0e9606cc137816905020c940368aed007600141348035232a429c0e488ab012e085412c880703a60a3c8cf401380120034003800f001627f40a48151036609bc027801310120a04008c04100222bb2009c1f702a2013c3a581b3024601b400982812032432401d401395da019403681231556013c3a58abd207e004c1d7863b05fe0a3c944880d115a465403740138cea013c3a588d10372178c037400f801a001c004826f162a002c5018013002e03f4027902310f63ebc4438947129606cc00a8ac30722003c01d85e30172) (q (ReplayFast.packedGroup 2 0x27f40fb8013276e1da4140923101ca4fcc002803b06562aac1ca85e3025e000c008804f0076178c55580050d2a24d449c874b04de0f9c55e903f04fe0dec14891171dce2c040908ea11cde16ec2e0822b0fa5004e003800b001227f4007800d0292004c00a8281207e0544027874b0076005c091833f245e) (ReplayFast.packedGroup 1 0x38281009e003c00481b3000200ec2f1858100790006027800f0e96002c00481b304de0004003800d02a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28962 : (runProg 6 (evenMask 217) (s28962,get4 s28962 0) p28962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h44 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R (R Z5071 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1893,Z5859,Z1893,Z1893⟩,⟨(R Z2880 u40 40),Z7103,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5219 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2214 u44 44),Z6203,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R Z7423 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z429,(R (R Z4123 u20 20) u84 84),Z429,Z429⟩,⟨Z1338,(R (R Z5299 u20 20) u84 84),Z1338,Z1338⟩,⟨(R (R Z2479 u40 40) u44 44),Z6668,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3214,(R (R Z7809 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨Z681,Z4758,Z681,Z681⟩,⟨Z1513,(R Z5619 u102 102),Z1513,Z1513⟩,⟨(R Z2672 u20 20),(R Z6831 u94 94),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3324⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u86 Z907 86),Z5124,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1948 u40 40),Z6000,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),Z7161,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3816,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1260,(R (R Z5237 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2330,Z6316,Z2330,Z2330⟩,⟨(R Z3095 u44 44),(R Z7586 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4210 u20 20) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1388,Z5427,Z1388,Z1388⟩,⟨(R u113 Z2531 113),Z6700,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3243 63)⟩,⟨⟨(R Z718 u94 94),(R (R Z4783 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1622,(R Z5719 u102 102),Z1622,Z1622⟩,⟨(R u49 Z2707 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,Z5149,Z969,Z969⟩,⟨(R u104 Z2065 104),Z6072,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2976,Z7226,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,(R (R Z5256 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2362,(R (R Z6476 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3124,(R Z7635 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4245 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,Z5528,Z1424,Z1424⟩,⟨(R u113 Z2571 113),Z6732,(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z742 79),(R Z4859 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5753 u102 102),Z1765,Z1765⟩,⟨Z2764,Z6978,Z2764,Z2764⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R u86 Z1109 86),Z5180,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u106 Z2113 106),Z6139,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),(R (R Z7284 u44 44) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3882,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5274 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2390,Z6588,Z2390,Z2390⟩,⟨Z3177,(R Z7709 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z630 15),Z4458,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R Z5556 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2624 113),Z6752,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4897,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1814 u97 97),(R Z5810 u102 102),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2814 63),Z7045,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5101,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z5865,Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7107 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5223 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2235,(R (R Z6215 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z7441 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5303 u20 20) u84 84),Z1343,Z1343⟩,⟨(R Z2503 u108 108),(R (R Z6678 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3225 u94 94),(R (R Z7835 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z690,(R (R Z4770 u20 20) u84 84),Z690,Z690⟩,⟨(R Z1525 u22 22),(R Z5654 u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2684,Z6848,Z2684,Z2684⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z5128,Z934,Z934⟩,⟨(R Z2001 u40 40),(R (R Z6012 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3827,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1267,(R (R Z5242 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2342,(R (R Z6332 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3101,Z7604,Z3101,Z3101⟩⟩,⟨⟨Z512,(R (R (R Z4217 u20 20) u84 84) u102 102),Z512,Z512⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z6714,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z722 u94 94),(R Z4817 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5723 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2732 113),Z6884,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z5156,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6088,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2988 u42 42),(R Z7240 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R (R Z5260 u20 20) u84 84),Z1295,Z1295⟩,⟨(R Z2369 u42 42),(R Z6512 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3137 63),(R Z7641 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z4250 u20 20) u84 84),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1442 u84 84),(R Z5533 u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6737 u94 94),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z746 79),Z4866,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,Z5775,Z1786,Z1786⟩,⟨(R Z2778 u22 22),(R Z6989 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3458⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3738,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u86 Z1121 86),Z5188,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R (R Z6150 u44 44) u108 108),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u106 Z3010 106),Z7290,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3886,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6611 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3190,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z647 79),(R Z4518 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1494 u94 94),Z5574,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2635 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5058 u20 20) u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1828,(R Z5815 u102 102),Z1828,Z1828⟩,⟨(R u127 Z2834 127),Z7052,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5871,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7120 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,(R (R Z5227 u20 20) u84 84),Z1236,Z1236⟩,⟨(R Z2240 u108 108),Z6228,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R (R Z4194 u20 20) u84 84),Z459,Z459⟩,⟨Z1364,(R (R Z5307 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),(R (R Z7846 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z694,(R (R Z4774 u20 20) u84 84),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5662,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2695 u84 84),(R (R Z6858 u44 44) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3345⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u20 20),(R Z5139 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),Z6035,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),(R (R Z7197 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1282,(R (R Z5246 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨Z3112,(R (R Z7618 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4230 u20 20) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1398,Z5486,Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z6722,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z730 15),Z4839,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u94 94),Z5742,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1058 86),(R Z5161 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6107,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2992,(R Z7246 u94 94),Z2992,Z2992⟩⟩,⟨⟨Z349,Z3873,Z349,Z349⟩,⟨Z1299,(R (R Z5265 u20 20) u84 84),Z1299,Z1299⟩,⟨(R u106 Z2375 106),(R Z6523 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3153 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R Z4387 u102 102),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5539,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2596 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z750 79),(R Z4872 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z5792 u102 102),Z1791,Z1791⟩,⟨Z2790,(R (R Z7027 u44 44) u108 108),Z2790,Z2790⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3745,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1142,(R (R Z5210 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u106 Z2172 106),Z6156,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3023 63),(R (R Z7327 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,⟨Z1324,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6624,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,(R Z7730 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4538,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z5581,Z1499,Z1499⟩,⟨Z2652,(R (R Z6788 u44 44) u108 108),Z2652,Z2652⟩,Z3316⟩,⟨⟨(R u15 Z767 15),(R (R Z5062 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1850 104),Z5828,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2847 127),Z7074,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z5112,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1934,Z5959,Z1934,Z1934⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7144,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z249,Z3799,Z249,Z249⟩,⟨Z1254,(R (R Z5232 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2318,(R (R Z6276 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3082,Z7577,Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4199 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1371,(R (R Z5311 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u113 Z2526 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3237 63)⟩,⟨⟨Z706,(R (R Z4779 u20 20) u84 84),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5704,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2699 u84 84),Z6871,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),Z5144,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2061 104),Z6055,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2961,Z7219,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z3845,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5250 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2352,(R Z6451 u94 94),Z2352,Z2352⟩,⟨(R Z3120 u108 108),(R (R Z7625 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4239 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,Z5520,Z1407,Z1407⟩,⟨(R u49 Z2550 49),Z6727,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z737 15),Z4855,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5747,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2753,(R (R Z6941 u44 44) u108 108),Z2753,Z2753⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5166,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2105 u42 42),Z6123,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3001 106),(R (R Z7267 u44 44) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z375 u40 40),Z3878,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1303,(R (R Z5269 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u106 Z2381 106),Z6572,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3164 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨Z1464,(R Z5551 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2610 49),Z6747,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z754 79),Z4890,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R Z5806 u102 102),Z1800,Z1800⟩,⟨(R Z2800 u102 102),Z7040,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R (R Z5214 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6175,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u63 Z3031 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1334,(R (R Z5289 u20 20) u84 84),Z1334,Z1334⟩,⟨(R (R Z2475 u40 40) u44 44),Z6659,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3201,(R (R Z7788 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4722,Z671,Z671⟩,⟨Z1506,Z5597,Z1506,Z1506⟩,⟨Z2668,Z6817,Z2668,Z2668⟩,Z3320⟩,⟨⟨(R u79 Z788 79),(R (R Z5067 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨Z2855,Z7098,Z2855,Z2855⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5072 u20 20) u84 84),Z811,Z811⟩,⟨Z1894,Z5861,Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u40 40),Z7104,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5220 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2215,Z6204,Z2215,Z2215⟩,⟨(R u127 Z3049 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1339 u94 94),(R (R Z5300 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u104 Z2494 104),(R (R Z6674 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3217,(R (R Z7810 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z682,(R Z4759 u102 102),Z682,Z682⟩,⟨Z1516,Z5640,Z1516,Z1516⟩,⟨(R Z2673 u20 20),(R Z6833 u94 94),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z908 86),Z5125,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1950 u34 34) u40 40),Z6007,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3817,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1262,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1262,Z1262⟩,⟨Z2331,Z6319,Z2331,Z2331⟩,⟨(R Z3096 u44 44),(R Z7587 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4211 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1389,Z5430,Z1389,Z1389⟩,⟨(R u113 Z2533 113),Z6703,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3244 63)⟩,⟨⟨Z719,Z4803,Z719,Z719⟩,⟨(R Z1627 u24 24),(R Z5720 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z5151,Z1023,Z1023⟩,⟨(R u104 Z2073 104),(R (R Z6082 u44 44) u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2978,(R Z7227 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,(R (R Z5257 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2363,Z6479,Z2363,Z2363⟩,⟨(R u63 Z3125 63),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4246 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1427,Z5529,Z1427,Z1427⟩,⟨(R u113 Z2572 113),Z6733,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z743 79),Z4860,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5758 u102 102),Z1770,Z1770⟩,⟨Z2767,Z6979,Z2767,Z2767⟩,Z3454⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3724,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5182,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u106 Z2115 106),Z6140,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3007 106),(R (R Z7285 u44 44) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u88 Z382 88),Z3883,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1308,(R (R Z5275 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u106 Z2393 106),Z6596,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3182,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R Z5558 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2632 113),(R Z6753 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z760 15),Z4899,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u97 97),(R Z5811 u102 102),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u63 Z2815 63),(R (R Z7048 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5103,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5868,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2886,(R (R Z7113 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5224 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2236 u108 108),(R (R Z6216 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R (R Z5304 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u49 Z2509 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3226 u94 94),(R (R Z7843 u44 44) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z691,(R (R Z4771 u20 20) u84 84),Z691,Z691⟩,⟨(R Z1526 u22 22),Z5659,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2687,(R (R Z6851 u44 44) u108 108),Z2687,Z2687⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,Z5135,Z935,Z935⟩,⟨(R Z2002 u40 40),Z6019,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2935,Z7171,Z2935,Z2935⟩⟩,⟨⟨Z284,Z3828,Z284,Z284⟩,⟨Z1268,(R (R Z5243 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2343,Z6335,Z2343,Z2343⟩,⟨Z3106,(R (R Z7607 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R (R Z4218 u20 20) u84 84) u102 102),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6716,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z723 u94 94),Z4822,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5724 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2733 113),Z6886,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3412⟩⟩,⟨⟨⟨Z113,Z3680,Z113,Z113⟩,⟨(R Z1048 u22 22),(R Z5157 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6096,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2989 u42 42),(R (R (R Z7243 u44 44) u94 94) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z5262 u20 20) u84 84),Z1296,Z1296⟩,⟨(R Z2370 u42 42),(R (R (R Z6514 u44 44) u94 94) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3140 63),(R Z7642 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4251 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1443 u76 76),Z5534,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2576 113),Z6739,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z747 79),Z4867,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z5788,Z1787,Z1787⟩,⟨Z2781,(R (R Z7004 u44 44) u108 108),Z2781,Z2781⟩,Z3460⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3739,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5189,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u106 Z2169 106),(R (R Z6151 u44 44) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,Z7291,Z3013,Z3013⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z3939 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1318,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6612 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1495 u94 94),Z5577,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2636 113),Z6762,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5059 u20 20) u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5823,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u127 Z2837 127),Z7055,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5107,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1923 u97 97),Z5872,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u104 Z2897 104),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1239,(R (R Z5229 u20 20) u84 84),Z1239,Z1239⟩,⟨Z2241,Z6232,Z2241,Z2241⟩,⟨Z3068,(R Z7567 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4195 u20 20) u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1366,(R (R Z5308 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u49 Z2522 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3233 63),(R (R Z7847 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,(R (R (R Z4775 u20 20) u84 84) u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5676 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2696 u84 84),Z6860,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3352⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3644,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z960,Z5140,Z960,Z960⟩,⟨(R u104 Z2009 104),Z6043,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),Z7215,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨Z1283,(R (R Z5247 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2348,(R (R Z6430 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3115,Z7620,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4234 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u12 Z1400 12),Z5510,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2545 49),Z6723,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z731 15),Z4851,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5743,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1059 86),(R Z5162 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨(R u106 Z2994 106),(R Z7247 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1300,(R (R Z5266 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2377,(R Z6528 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4406,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨(R u49 Z2597 49),Z6744,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z751 79),(R Z4875 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R Z5795 u102 102),Z1796,Z1796⟩,⟨(R u86 Z2792 86),(R (R Z7028 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3746,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),(R (R Z5211 u20 20) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6163,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u63 Z3024 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4002,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1328,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1328,Z1328⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6654 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R (R Z7771 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4542,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1501,Z5583,Z1501,Z1501⟩,⟨Z2658,Z6791,Z2658,Z2658⟩,Z3317⟩,⟨⟨(R u15 Z768 15),(R (R Z5063 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u98 Z1856 98) 104),Z5831,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u127 Z2849 127),(R (R Z7077 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z5114,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1944,Z5960,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7147 u44 44) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z256,Z3810,Z256,Z256⟩,⟨Z1256,(R (R Z5233 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2319,Z6280,Z2319,Z2319⟩,⟨Z3086,(R Z7580 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z491,(R (R Z4202 u20 20) u84 84),Z491,Z491⟩,⟨Z1375,(R (R Z5312 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u113 Z2527 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3238 63)⟩,⟨⟨Z708,(R (R Z4780 u20 20) u84 84),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5708 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z6872,Z2700,Z2700⟩,Z3380⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3661,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z965 u84 84),Z5145,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2062 104),(R Z6059 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2965,(R (R Z7222 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1288,(R (R Z5253 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2356,(R (R Z6473 u44 44) u108 108),Z2356,Z2356⟩,⟨(R Z3121 u108 108),(R (R Z7626 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4241 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1410 12),Z5521,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u113 Z2568 113),Z6728,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z738 15),Z4856,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5748,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2755,(R (R Z6966 u44 44) u108 108),Z2755,Z2755⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5169,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2107 u42 42),(R Z6128 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,Z7271,Z3002,Z3002⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3879,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,(R (R Z5271 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2384,Z6579,Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R (R (R Z7700 u44 44) u94 94) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4426,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1465,(R Z5553 u102 102),Z1465,Z1465⟩,⟨(R u113 Z2621 113),Z6748,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z755 79),Z4891,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z5807 u102 102),Z1808,Z1808⟩,⟨Z2806,Z7041,Z2806,Z2806⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R (R Z5216 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6187,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3035 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4030,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1335 u94 94),(R (R Z5290 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6660,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3203,(R (R Z7789 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z676,Z4726,Z676,Z676⟩,⟨Z1507,(R Z5599 u102 102),Z1507,Z1507⟩,⟨(R Z2669 u20 20),(R (R Z6824 u44 44) u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3321⟩,⟨⟨(R u79 Z792 79),(R (R Z5068 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,Z5856,Z1873,Z1873⟩,⟨Z2859,Z7099,Z2859,Z2859⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5088,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,Z5863,Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u40 40),Z7105,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5221 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2229,Z6211,Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R Z7435 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1340 u94 94),(R (R Z5301 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2495 104),(R (R Z6675 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3220,(R (R Z7811 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z688,Z4765,Z688,Z688⟩,⟨Z1519,Z5643,Z1519,Z1519⟩,⟨Z2678,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2678,Z2678⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z914 u84 84),Z5126,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,(R (R Z6009 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u49 Z2926 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3823,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1264,(R (R Z5239 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2338,Z6328,Z2338,Z2338⟩,⟨(R Z3097 u44 44),(R (R Z7600 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4213 u20 20) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6712,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3245 63)⟩,⟨⟨(R Z720 u94 94),Z4815,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5721 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2727 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,Z5152,Z1037,Z1037⟩,⟨(R u104 Z2074 104),(R (R Z6083 u44 44) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2983,(R (R Z7233 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,(R (R Z5258 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2364,Z6483,Z2364,Z2364⟩,⟨(R u63 Z3127 63),(R Z7639 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4247 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1433,Z5531,Z1433,Z1433⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6735,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z744 79),Z4862,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5760 u102 102),Z1783,Z1783⟩,⟨Z2770,Z6980,Z2770,Z2770⟩,Z3455⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3733,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5183,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u106 Z2116 106),Z6147,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),(R (R Z7286 u44 44) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3884,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1312,(R (R Z5276 u20 20) u84 84),Z1312,Z1312⟩,⟨(R Z2398 u102 102),Z6607,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3184,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,Z5563,Z1492,Z1492⟩,⟨(R u113 Z2633 113),Z6755,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z761 15),Z4900,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1817 u97 97),(R Z5812 u102 102),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2824 63),Z7050,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5104,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5869,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u88 Z2889 88),Z7114,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5225 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2237 u108 108),Z6219,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4178,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5305 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u49 Z2511 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),(R (R Z7844 u44 44) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z692,(R (R Z4772 u20 20) u84 84),Z692,Z692⟩,⟨Z1553,Z5660,Z1553,Z1553⟩,⟨Z2690,Z6854,Z2690,Z2690⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z5137,Z936,Z936⟩,⟨(R u104 Z2004 104),Z6023,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R Z7177 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3829,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1273,(R (R Z5244 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2344,Z6344,Z2344,Z2344⟩,⟨Z3108,Z7608,Z3108,Z3108⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R (R Z4219 u20 20) u84 84) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1395,(R Z5464 u102 102),Z1395,Z1395⟩,⟨Z2541,Z6718,Z2541,Z2541⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z727 15),Z4827,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),Z5726,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2738 113),Z6888,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R Z5159 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6103,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2990 u42 42),(R Z7244 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,(R (R Z5263 u20 20) u84 84),Z1297,Z1297⟩,⟨(R Z2371 u42 42),(R (R (R Z6515 u44 44) u94 94) u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z586 12),Z4378,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5537,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6740,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z748 79),(R Z4870 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R Z5790 u102 102),Z1788,Z1788⟩,⟨(R u86 Z2783 86),(R (R Z7011 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3741,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5208 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z6152 u44 44) u108 108),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3018,Z7292,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3978,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1322,(R (R (R Z5281 u20 20) u84 84) u102 102),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6615,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,(R Z7727 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4530,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1496 u94 94),Z5578,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2645,Z6763,Z2645,Z2645⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5060 u20 20) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u98 Z1847 98),Z5825,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u127 Z2840 127),(R (R Z7063 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5110,Z864,Z864⟩,⟨Z1932,(R (R Z5935 u44 44) u108 108),Z1932,Z1932⟩,⟨(R u88 Z2898 88),(R Z7127 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨Z1247,(R (R Z5230 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2295,Z6263,Z2295,Z2295⟩,⟨Z3071,(R (R Z7573 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4197 u20 20) u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1369,(R (R Z5309 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u49 Z2524 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R (R Z7848 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,(R (R Z4776 u20 20) u84 84),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5679 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2697 u84 84),Z6861,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z5142,Z961,Z961⟩,⟨(R u104 Z2010 104),Z6044,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z7216 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3840,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1285,(R (R Z5248 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2350,Z6444,Z2350,Z2350⟩,⟨(R Z3118 u108 108),(R (R Z7623 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4237 u20 20) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u12 Z1404 12),(R Z5512 u102 102),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2546 49),Z6725,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z732 15),Z4853,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5745,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6921 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,(R Z5163 u102 102),Z1064,Z1064⟩,⟨Z2099,Z6111,Z2099,Z2099⟩,⟨(R u106 Z2997 106),(R (R Z7260 u44 44) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1301,(R (R Z5267 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2378,(R Z6532 u94 94),Z2378,Z2378⟩,⟨(R u127 Z3162 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z4410,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1452,Z5541,Z1452,Z1452⟩,⟨(R u49 Z2598 49),Z6745,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z752 79),Z4877,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R Z5802 u102 102),Z1797,Z1797⟩,⟨(R u86 Z2794 86),(R (R Z7029 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3467⟩⟩,⟨⟨⟨Z194,Z3747,Z194,Z194⟩,⟨(R Z1153 u24 24),(R (R Z5212 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6164,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u63 Z3025 63),(R Z7344 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1329,(R (R Z5287 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6655 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,(R (R Z7782 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),Z4546,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,Z5585,Z1503,Z1503⟩,⟨Z2659,(R (R Z6813 u44 44) u108 108),Z2659,Z2659⟩,Z3318⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5834,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u127 Z2850 127),Z7079,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3598,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z5115,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5987 u94 94),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7149,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z260,Z3813,Z260,Z260⟩,⟨Z1257,(R (R Z5234 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2326,Z6288,Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R (R (R Z7583 u44 44) u94 94) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4206 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1376,Z5420,Z1376,Z1376⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3241 63)⟩,⟨⟨Z712,(R (R Z4781 u20 20) u84 84),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5716,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),Z6873,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3666,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z966 u84 84),Z5147,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2063 104),(R Z6060 u94 94),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2966,Z7223,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z317 15),Z3848,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1289,(R (R Z5254 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2357,(R (R Z6474 u44 44) u108 108),Z2357,Z2357⟩,⟨(R Z3122 u108 108),Z7629,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4242 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1413 12),Z5522,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2569 113),Z6730,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z739 15),Z4857,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5749,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2756,(R Z6971 u94 94),Z2756,Z2756⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5178,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2108 u42 42),Z6135,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),(R (R Z7278 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R (R Z5272 u20 20) u84 84),Z1305,Z1305⟩,⟨(R u106 Z2386 106),(R (R Z6583 u44 44) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3166 127),(R Z7701 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4434 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R Z5554 u102 102),Z1470,Z1470⟩,⟨(R u113 Z2622 113),Z6749,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z757 79),Z4893,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u97 97),(R Z5808 u102 102),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2808 63),(R Z7042 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3759,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),(R (R Z5217 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,(R Z6191 u94 94),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1336 u94 94),(R (R Z5291 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2477 u44 44),Z6663,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3208,(R (R Z7790 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z677,(R (R Z4751 u20 20) u84 84),Z677,Z677⟩,⟨Z1510,Z5602,Z1510,Z1510⟩,⟨(R Z2670 u20 20),Z6825,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3322⟩,⟨⟨(R u79 Z793 79),(R (R Z5069 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1880,Z5857,Z1880,Z1880⟩,⟨Z2860,Z7101,Z2860,Z2860⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5094,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5864,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),Z7106,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5222 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2230,(R (R Z6214 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4154 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5302 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u104 Z2500 104),(R (R Z6676 u44 44) u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3224,(R (R Z7834 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z689,(R (R Z4769 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1522 u22 22),Z5653,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2681,(R Z6835 u94 94),Z2681,Z2681⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5127,Z917,Z917⟩,⟨(R Z1999 u40 40),(R (R Z6011 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2930 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z275,Z3826,Z275,Z275⟩,⟨Z1265,(R (R Z5241 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2341,(R (R Z6330 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3099,Z7601,Z3099,Z3099⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4215 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1392,(R Z5455 u102 102),Z1392,Z1392⟩,⟨(R u113 Z2536 113),Z6713,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z721 u94 94),Z4816,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1629,(R Z5722 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2731 113),Z6880,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1045 u22 22),Z5153,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6084 u44 44) u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2987,Z7237,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1294,Z1294⟩,⟨Z2368,(R Z6503 u94 94),Z2368,Z2368⟩,⟨(R u63 Z3128 63),(R Z7640 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4249 u20 20) u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5532,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2574 113),Z6736,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3264⟩,⟨⟨(R u79 Z745 79),Z4863,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,Z5762,Z1785,Z1785⟩,⟨(R Z2776 u22 22),(R (R (R Z6987 u44 44) u94 94) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3456⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3735,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5186,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2135 u97 97),Z6148,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3009,Z7289,Z3009,Z3009⟩⟩,⟨⟨(R u104 Z392 104),Z3885,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1316,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1316,Z1316⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6610 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3186,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z646 79),Z4502,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,Z5565,Z1493,Z1493⟩,⟨(R u113 Z2634 113),Z6756,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z762 15),Z4902,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R Z5813 u102 102),Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z7051,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5105,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5870,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u88 Z2892 88),Z7117,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1235,Z1235⟩,⟨(R Z2238 u108 108),Z6223,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R (R Z4193 u20 20) u84 84),Z455,Z455⟩,⟨Z1362,(R (R Z5306 u20 20) u84 84),Z1362,Z1362⟩,⟨(R u49 Z2515 49),(R (R Z6681 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u94 94),(R (R Z7845 u44 44) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z693,(R (R Z4773 u20 20) u84 84),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5661,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2694,Z6857,Z2694,Z2694⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5138,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),Z6032,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),(R Z7191 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3830,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1280,(R (R Z5245 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2345,Z6348,Z2345,Z2345⟩,⟨Z3110,Z7611,Z3110,Z3110⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4222 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1397 12),Z5484,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2542 49),(R Z6720 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z728 15),Z4830,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),Z5738,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2739 113),Z6889,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),(R Z5160 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2081 104),Z6104,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2991 u42 42),(R Z7245 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R (R Z5264 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2372,(R Z6519 u94 94),Z2372,Z2372⟩,⟨(R u127 Z3152 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R Z4385 u102 102),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5538,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2594,Z6742,Z2594,Z2594⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z749 79),(R Z4871 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z5791 u102 102),Z1789,Z1789⟩,⟨(R u86 Z2788 86),(R (R Z7022 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3463⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3742,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1141,(R (R Z5209 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6155,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3019 63),(R Z7321 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z3982 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1323,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1323,Z1323⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6623,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,(R Z7729 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4534,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1497 u94 94),Z5580,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2647,(R Z6782 u94 94),Z2647,Z2647⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z766 15),(R (R Z5061 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u98 Z1848 98),Z5827,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2846 127),Z7069,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z5111,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1933,Z5957,Z1933,Z1933⟩,⟨(R u88 Z2900 88),(R (R Z7140 u44 44) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z247,Z3797,Z247,Z247⟩,⟨Z1248,(R (R Z5231 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2300,(R (R Z6274 u44 44) u108 108),Z2300,Z2300⟩,⟨Z3073,Z7574,Z3073,Z3073⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4198 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1370,(R (R Z5310 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z7852,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R (R Z4778 u20 20) u84 84),Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5701,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2698 u84 84),(R (R Z6869 u44 44) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3375⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z963,Z5143,Z963,Z963⟩,⟨Z2029,Z6052,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z7218,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3842,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1286,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1286,Z1286⟩,⟨Z2351,(R Z6450 u94 94),Z2351,Z2351⟩,⟨Z3119,(R (R Z7624 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4238 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1406 12),Z5519,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2548 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z735 15),Z4854,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R (R Z6927 u44 44) u108 108),Z2750,Z2750⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R Z5164 u102 102),Z1075,Z1075⟩,⟨(R Z2104 u42 42),Z6112,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2998,Z7264,Z2998,Z2998⟩⟩,⟨⟨Z364,Z3876,Z364,Z364⟩,⟨Z1302,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1302,Z1302⟩,⟨(R u106 Z2380 106),Z6571,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3163 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z4419,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1455,Z5550,Z1455,Z1455⟩,⟨(R u49 Z2606 49),Z6746,(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z753 79),Z4889,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5803 u102 102),Z1799,Z1799⟩,⟨(R u86 Z2797 86),(R (R Z7030 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3749,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5213 u20 20) u84 84) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2181 106),Z6168,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3030 63),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4014 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z5288 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2454,(R (R Z6656 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3200,(R (R Z7787 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨Z1504,Z5587,Z1504,Z1504⟩,⟨Z2664,Z6816,Z2664,Z2664⟩,Z3319⟩,⟨⟨(R u79 Z787 79),(R (R Z5065 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1863 104),Z5853,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),(R Z7096 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3602,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z889 u22 22),Z5116,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1946 u34 34) u40 40),Z5995,(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u49 Z2917 49),Z7151,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z262,Z3814,Z262,Z262⟩,⟨Z1259,(R (R Z5236 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2329,Z6303,Z2329,Z2329⟩,⟨(R Z3094 u44 44),(R Z7584 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4209 u20 20) u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1382,Z5423,Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z6696,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3242 63)⟩,⟨⟨Z715,(R (R Z4782 u20 20) u84 84),Z715,Z715⟩,⟨Z1606,(R Z5717 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3393⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,⟨(R Z967 u84 84),(R Z5148 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),Z6071,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2972,Z7224,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1290,(R (R Z5255 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2358,(R (R Z6475 u44 44) u108 108),Z2358,Z2358⟩,⟨(R Z3123 u108 108),Z7631,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4243 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1421,(R Z5523 u102 102),Z1421,Z1421⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6731,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z741 15),Z4858,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5752,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2761,(R (R Z6977 u44 44) u108 108),Z2761,Z2761⟩,Z3451⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨(R u86 Z1108 86),Z5179,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2110 106),Z6136,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3004,(R (R Z7283 u44 44) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5273 u20 20) u84 84),Z1306,Z1306⟩,⟨(R u106 Z2387 106),(R (R Z6584 u44 44) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3175,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z5555 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2623 113),Z6751,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z758,Z4894,Z758,Z758⟩,⟨(R Z1813 u97 97),(R Z5809 u102 102),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2811 63),Z7044,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3760,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1181,(R (R Z5218 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z2212 u44 44),(R Z6192 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z7418 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4122 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1337 u94 94),(R (R Z5298 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2478 u40 40),Z6667,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3211,(R (R Z7808 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z680,Z4757,Z680,Z680⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨(R Z2671 u20 20),Z6826,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3323⟩,⟨⟨(R u79 Z794 79),(R (R Z5070 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1892,Z5858,Z1892,Z1892⟩,⟨Z2870,(R (R Z7102 u44 44) u108 108),Z2870,Z2870⟩,Z3553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28962 ok28962)
