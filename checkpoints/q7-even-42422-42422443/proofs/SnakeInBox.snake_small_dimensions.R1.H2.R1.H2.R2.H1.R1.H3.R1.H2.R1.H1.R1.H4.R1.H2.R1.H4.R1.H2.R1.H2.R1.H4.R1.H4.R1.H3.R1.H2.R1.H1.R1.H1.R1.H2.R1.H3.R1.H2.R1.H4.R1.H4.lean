import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s36930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 846770195413827626) (lf 57349)) (node (lf 319523) (lf 92362466754600) (lf 319523) (lf 319523)) (node (lf 14430101703) (lf 8855446078252865290324) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033385995) (lf 85766403620892) (lf 9003074055346641010738) (lf 5033385995)) (node (lf 90673421238059478307651596) (lf 837765192095219756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102157552558725185994768402) (lf 860288693293219852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 909801896485978120) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 783705503489703952) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299797) (lf 9150404811357684154414) (lf 64325524299797) (lf 64325524299797)) (node (lf 794711) (lf 860290894061338662) (lf 794711) (lf 794711)) (node (lf 2105535) (lf 7231925394598193938444) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 8855193845887406506012) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 1117015860944044084) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1062954527366152242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 828743702276407316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3408225) (lf 846777889042399280) (lf 1597587)) (node (lf 127005338443943) (lf 8264925063722461151272) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 860268901815189512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510992432) (lf 1099000918718709842) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3020136461) (lf 878307492130979886) (lf 909828286778523704) (lf 3020136461)) (node (lf 1071961176664227982) (lf 864791188308672556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 1004418175020449804) (lf 7852433491) (lf 7852433491)) (node (lf 140754200461496) (lf 9002839845076273135624) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117108525670547) (lf 1080943082922737680) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 8265096203806836424750) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 860285396771553322) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 7453367388276404027404) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 7084333436405832597532) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 8043645209526441345082) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 105015709335608) (lf 16443613413) (lf 16443613413)) (node (lf 3309873) (lf 9002893894868871446548) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 1062957271447273520) (lf 13221666949)) (node (lf 57728186064937) (lf 8043618178033072422952) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315431437) (lf 891817738707189768) (lf 7315431437) (lf 7315431437)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 702640709660016656) (lf 8707773033276978577468) (lf 5301723143)) (node (lf 62126769446957) (lf 1116998268757737516) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327672045589) (lf 105013292957716) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846266557) (lf 6936642381429482881036) (lf 16846266557) (lf 16846266557))) (node (node (lf 14429642887) (lf 8265006115321614434320) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 1080963973643681844) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839366271999406669852) (lf 105015306240048) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3285391) (lf 747678908983590932) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 9150404801462079504412) (lf 1319063) (lf 1319063)) (node (lf 35738222010417) (lf 8043735284817523802176) (lf 35738222010417) (lf 35738222010417)) (node (lf 66528037642281) (lf 891820484734795844) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 8707628905994274553894) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8707691962986127622194) (lf 1122313)) (node (lf 128655344124075) (lf 8043735271623384268840) (lf 128655344124075) (lf 128655344124075)) (node (lf 131405532717199) (lf 1098983321566609416) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205973) (lf 8117233999950018412552) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035172900632860393480) (lf 8043537100045640073232) (lf 1098986069003403332) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 1117012562409111596) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 1004418175557320724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1126034063100707004) (lf 6567806579146423091212) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10537361555) (lf 8855419019271705673744) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261814) (lf 981897974504865844) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 129755190755376) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 909808493555744788) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 8855364982673246896156) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 8265096221399022469198) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 1098986069003329604) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 9003074048749571244070) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 8707746001783609655338) (lf 155655)) (node (lf 1376388) (lf 927833887449907240) (lf 1376388) (lf 1376388)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 1062960575552520266) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 92363473387560) (lf 846777891995222072) (lf 11476770955)) (node (lf 26941189316623) (lf 1008901980485435436) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605092925651) (lf 846753702135431180) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131113) (lf 7231925392399170682888) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161207443) (lf 7822203192758487072784) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950966136852) (lf 8855274920576303972398) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 991317) (lf 1004411579695415334) (lf 991317) (lf 991317)) (node (lf 2056383) (lf 7231952416195958210572) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 819740897712635932) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 8265006136212335362102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 7305757411287486660628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 101162049536048) (lf 1409359877)) (node (lf 127005875364007) (lf 837761893560385576) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1004393985495842824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 1062970465587028060) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 136347495333923) (lf 9002956965054864048184) (lf 702640716170477700)) (node (lf 26941189365777) (lf 1116992771199516716) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132995624981) (lf 76972794044428) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056427) (lf 882780300735184904) (lf 2056427) (lf 2056427))) (node (node (lf 116558702747794) (lf 8264961079325340647440) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 8265105211006091182126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1004406082405629994) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105569) (lf 9002893890470824935436) (lf 2105569) (lf 2105569))) (node (node (lf 8117288054694580748428) (lf 8855220867485170778140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 8265096210403906191418) (lf 12685107357) (lf 12685107357)) (node (lf 2007269) (lf 1099000916973879352) (lf 2007269) (lf 2007269)) (node (lf 3309875) (lf 909808495569223700) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 111057654333488) (lf 4764803079)) (node (lf 11342766217) (lf 7600923341861002149928) (lf 11342766217) (lf 11342766217)) (node (lf 1495254456089477132) (lf 1004413776705437704) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 9224480056519836713138) (lf 6567671468958578475016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 7600761199080276983824) (lf 891820485338775620) (lf 11745239183)) (node (lf 62125695639569) (lf 1008919572671741996) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785941) (lf 860288693830090772) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248985277) (lf 666609717644263436) (lf 17248985277) (lf 17248985277))) (node (node (lf 188425) (lf 7896134284241535614992) (lf 188425) (lf 188425)) (node (lf 66524279119913) (lf 963872580610506804) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853205) (lf 122608163455024) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 6789167512429386874900) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 8264979100320919928860) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288176160) (lf 8043744292016778559552) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196222757368004648) (lf 1004413780731969604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440961) (lf 7231925408891845099558) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751602697) (lf 3359103) (lf 7453367409167124955186) (lf 2751602697)) (node (lf 33538393350187) (lf 8043744278822639026216) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695889) (lf 666609717040283660) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035244966473436856328) (lf 783705503087034384) (lf 990902975675990090) (lf 10035244966473436856328)) (node (lf 133053122240658) (lf 819750793317351470) (lf 133053122240658) (lf 133053122240658)) (node (lf 103367511432038389123694614) (lf 81370840555540) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056879) (lf 765688909446594572) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 9150666003643397701648) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 963886874261880884) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 860288695843356722) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 1062930883168043028) (lf 3375389) (lf 3375389))) (node (node (lf 532513) (lf 8265096193911231774748) (lf 532513) (lf 532513)) (node (lf 1663171) (lf 8265105228598277226574) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 1062942977795948586) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 828760191729549360) (lf 1106053)) (node (lf 1368103) (lf 1008898681950535720) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 8855446081551400173658) (lf 1630345) (lf 1630345)) (node (lf 16040911023) (lf 1099000918181838922) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 107215269134380) (lf 7748515317645549535288) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 102258474123308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 1004410478438940684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 6936804508817045258248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 8855220860888101011472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 105014501376038) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958111) (lf 828739304229896204) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 954848888547016732) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 8265096208204882935862) (lf 35738222026805) (lf 35738222026805)) (node (lf 1089999768121016514) (lf 1004410481391730744) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326251) (lf 846758100785922068) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 909830483788398640) (lf 4630683653)) (node (lf 1035927981128999046) (lf 1008898681950601256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6241738821) (lf 860285394489851912) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 129755190755432) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771370446980) (lf 954868679756505152) (lf 9003074058645175894072) (lf 85771370446980)) (node (lf 62125695688745) (lf 1080966172666970156) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820741) (lf 1062972117002059788) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 8707773004689676255240) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 7822257235954015617040) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855446057362144362542) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 909820589593149482) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018049) (lf 9002920912068589207564) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615890572) (lf 864776894657495068) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516155) (lf 9150593969139103825978) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1004411581171810364) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 9002956945263654748180) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 1098993765584617520) (lf 11208302727)) (node (lf 1400875) (lf 8855301938875533361192) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 990896930509520904) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434528969722038816768052) (lf 7453115184498247565320) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 8855139796094808195088) (lf 9002920942854914785348) (lf 11745222791)) (node (lf 91882494649641645356941328) (lf 1008922871206674476) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134705007206597) (lf 1004410478975811604) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443613405) (lf 747674507178983436) (lf 16443613405) (lf 16443613405))) (node (node (lf 466953) (lf 8043735258429244735504) (lf 466953) (lf 466953)) (node (lf 8120705081) (lf 954868679756480564) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 111057050353712) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178765) (lf 8117333085738890510356) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 7822284264148849655836) (lf 1237135) (lf 1237135)) (node (lf 141300197728417) (lf 8265123235300205346880) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742763) (lf 990899676537126980) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454789) (lf 878287698908119056) (lf 8707746006181656166450) (lf 92918464454789)) (node (lf 59927477723179) (lf 8265123222106065813544) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843345) (lf 860280996711710732) (lf 1843345) (lf 1843345)) (node (lf 16712130803) (lf 6789167505832317108232) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715085) (lf 864770297587662864) (lf 9003074068540780544074) (lf 10805715085)) (node (lf 31339638579221) (lf 963865983540690990) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 1098983322371915796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007711) (lf 846753699786522636) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 6715371533333206204444) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 1117009263874179124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 882810542271004722) (lf 17248821469) (lf 17248821469)) (node (lf 3490077) (lf 7231925398996240449556) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 8265105201110486532124) (lf 6510092321) (lf 6510092321)) (node (lf 15369674949) (lf 8855446074954330406990) (lf 15369674949) (lf 15369674949)) (node (lf 7584194605) (lf 108858631249990) (lf 7584194605) (lf 7584194605)) (node (lf 3391821) (lf 8707664936990316838954) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 990889780730806320) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 6715398561528040243240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 14966128703) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913457) (lf 122609640210514) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 123151745310764) (lf 9002893914660080746552) (lf 1155085)) (node (lf 131403384938639) (lf 119852807651372) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 909804096918732812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 7748461248061741924360) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704491029) (lf 927820693310439440) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957911) (lf 8265069182209072152622) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1098983323579875366) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034801) (lf 7453331359479384997900) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 1080949679992438812) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 9150593966940080570422) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 1004413779926663224) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 7748515297854340235284) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 1098981670956531760) (lf 10000375941)) (node (lf 57727649128487) (lf 8264961092519480180776) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241738765) (lf 860290892048072712) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 134148204068959) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 1117010363385823267) (lf 8707746011679214305340) (lf 1140973575)) (node (lf 35737416605737) (lf 963875879145439276) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 860278798225293332) (lf 5704818709) (lf 5704818709)) (node (lf 16846332141) (lf 6124985642184786214924) (lf 16846332141) (lf 16846332141))) (node (node (lf 5838921751) (lf 7600923328666862616592) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 954863182198259764) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 93465468461098) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 1098955282677825548) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 1080949679992504348) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 8265069192104676802624) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 105015977771068) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1062930883168501780) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 134148204068912) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 8265069178910537269288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 74773770788872) (lf 16040714439) (lf 16040714439)) (node (lf 136905641320661) (lf 9002641686692668473352) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1187857) (lf 756683905725431824) (lf 990899677141106756) (lf 1187857)) (node (lf 63225610018867) (lf 1080981565829988396) (lf 63225610018867) (lf 63225610018867)) (node (lf 1098999269653364932) (lf 909808494965243924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058959936815324) (lf 747674510937079820) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 3959660571) (lf 8265105194513416765456) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297257) (lf 1080969471201902644) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 120959097602096) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 828743699055116308) (lf 3408145) (lf 3408145))) (node (node (lf 1826959) (lf 9150449837458353291292) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151776) (lf 9150593972437638709312) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726091) (lf 1062957277017636932) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 909818391173873702) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 107212047810576) (lf 9002920932959310135346) (lf 1138699)) (node (lf 59926672416781) (lf 9150593959243499175976) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033618231379) (lf 76972189679628) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 801715503818473480) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 981863889644126224) (lf 1099008059235991656) (lf 3422724115)) (node (lf 64324987412501) (lf 7084369475098456277038) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 860285396503117862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 990868890009862156) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 7822176177757792567324) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 1117010363385823284) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 7305739396888977145876) (lf 3440927) (lf 3440927))) (node (node (lf 12953329809) (lf 8855446047466539712540) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504854511682) (lf 8265105231896812109908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957302051044) (lf 1099000917913403462) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440975) (lf 8117396148228301717546) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 8707709972986590625834) (lf 155653)) (node (lf 352291) (lf 819747494782402600) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 9150593983432754987092) (lf 15503843527) (lf 15503843527)) (node (lf 16175194347) (lf 111063493050442) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 1080949679992365084) (lf 7231970454783723536440) (lf 5033517067)) (node (lf 11068532865974057410572) (lf 864786790262095916) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 102158438002440724053245970) (lf 828739303625916428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 74773770403848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 6715398548333900709904) (lf 12013707411) (lf 12013707411)) (node (lf 11363464596172608782356) (lf 7084387489496965791790) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 991319) (lf 882810541465698342) (lf 991319) (lf 991319)) (node (lf 2056439) (lf 801717706465624076) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 9150341751067296202780) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 1117024657037197364) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1062947375842844722) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 8707691946493453205524) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873778601320824964) (lf 3440993) (lf 882806686598234160) (lf 873778601320824964)) (node (lf 100616656707719) (lf 8855220874082240544808) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 666607518017028104) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242032) (lf 120959097700444) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 80999653353768227677749252) (lf 954858784151683107) (lf 8707773031077955321912) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 954863182198259756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933397) (lf 990868890211549196) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 7231970428395444469768) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670533) (lf 1116971880478572560) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 8855392014166615818286) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1004400584847409194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 8117450174931155845132) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730837) (lf 7600842270470639566876) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 8265006138411358617658) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676933) (lf 1062954527768805432) (lf 15906676933) (lf 15906676933)) (node (lf 3326257) (lf 9002902902068126203924) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1613957) (lf 3342697) (lf 1098986069003108400) (lf 1613957)) (node (lf 57727649128457) (lf 8264979106917989695528) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628045) (lf 891787499385962504) (lf 7315628045) (lf 7315628045)) (node (lf 16846315731) (lf 6124949611188743929864) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 6420169578360718196752) (lf 8707854098070271393852) (lf 5301985295)) (node (lf 62125695672337) (lf 954876376337989676) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135043605) (lf 860285395295158292) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846135485) (lf 7231790286609372577804) (lf 16846135485) (lf 16846135485))) (node (node (lf 14429905047) (lf 8855301925681393827856) (lf 14429905047) (lf 14429905047)) (node (lf 4362543157) (lf 1116992771199516724) (lf 4362543157) (lf 4362543157)) (node (lf 123709890978005) (lf 122607492284464) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293443) (lf 8707610881700160389140) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 7084387479601361141788) (lf 1319055) (lf 1319055)) (node (lf 96716463925156082222497824) (lf 8265096213702441074752) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196226605860044900) (lf 1004411581708681284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 846767993437683750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3187075) (lf 9002839868166017318962) (lf 1140924423)) (node (lf 128654538793098) (lf 8265096200508301541416) (lf 128654538793098) (lf 128654538793098)) (node (lf 8781650092016033906830) (lf 1098953083654496264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 666607518621007880) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035244958226898321416) (lf 8264898028930557345808) (lf 9003074065242245660740) (lf 10035244958226898321416)) (node (lf 133603213598867) (lf 1080987063388209196) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653250196) (lf 990873288258060308) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153055660864929980) (lf 6789167508031340363788) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10537361547) (lf 9150566924451595370512) (lf 10537361547) (lf 10537361547)) (node (lf 136351858475176) (lf 1008919572671742004) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 134153237332016) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 945837291111579668) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 9150512887853136592924) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 8855392031758801862734) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 1099000917779185732) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 828755793683021866) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3178841) (lf 9002893906963499352106) (lf 286727)) (node (lf 1867944) (lf 954855485616783400) (lf 1867944) (lf 1867944)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 1062960569982378058) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 107213658357800) (lf 8707709980683172020280) (lf 13624254603)) (node (lf 25841409253391) (lf 1080959575597105196) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 1004406080392364044) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077753) (lf 801715507442368520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 7895990169053459496976) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150422825756193669166) (lf 1499191) (lf 1499191)) (node (lf 991329) (lf 1004413778718703654) (lf 991329) (lf 991329)) (node (lf 2023663) (lf 7305739392490930634764) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 837755296490553372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 8855301946572114755638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 860290895269298232) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 7453331363877431509012) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 1062950674377408560) (lf 4630585349)) (node (lf 819750800968704134) (lf 864783491727261736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1053955576127045770) (lf 1004396184519131144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952557) (lf 1062972122370768988) (lf 17248952557) (lf 17248952557))) (node (node (lf 702640716170477700) (lf 136347495456820) (lf 8707854095871248138296) (lf 702640716170477700)) (node (lf 62125695688749) (lf 864793387331960876) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158341) (lf 122604942589964) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056411) (lf 8707745983091911983112) (lf 2056411) (lf 2056411))) (node (node (lf 116558232961156) (lf 8855256889685120040976) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 8855401021365870575662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 882810541734133802) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 8117477196528920117260) (lf 2105537) (lf 2105537))) (node (node (lf 8117414157133615939732) (lf 9150368772665060474908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 8855392020763685584954) (lf 12953559197) (lf 12953559197)) (node (lf 1876165) (lf 882810542942093372) (lf 1876165) (lf 1876165)) (node (lf 3375413) (lf 8707773011286746021908) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 1062960569982206000) (lf 4765048839)) (node (lf 101716168335497) (lf 7822284270745919422504) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 945860934235734024) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 6789032397843495747592) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 7822122127965194256400) (lf 8117477227315245695044) (lf 13892722831)) (node (lf 62126769446929) (lf 1080977167783411756) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319301) (lf 1004406080929234964) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248919773) (lf 8707529812508821061644) (lf 17248919773) (lf 17248919773))) (node (node (lf 3825377289) (lf 8265069165716397735952) (lf 3825377289) (lf 3825377289)) (node (lf 8120639541) (lf 1080966172666970164) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 107764957872176) (lf 121510733455517) (lf 121510733455517)) (node (lf 3211529) (lf 6936741465019331723284) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268019740704) (lf 8265105220901695832128) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044840) (lf 945863686705791044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473729) (lf 801732000116785190) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 7748515314347014651954) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 8265105207707556298792) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 1004384090159480844) (lf 16175079631) (lf 16175079631)) (node (lf 7986896951) (lf 8707610875103090622472) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956877) (lf 79168327221264) (lf 8707854105766852788298) (lf 9731956877)) (node (lf 133053390676114) (lf 837765192095268910) (lf 133053390676114) (lf 133053390676114)) (node (lf 135804116164807) (lf 122605479460884) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056831) (lf 8707628891700623392780) (lf 1056831) (lf 1056831))) (node (node (lf 14698111123) (lf 756690502258327580) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487979) (lf 981901273039798324) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1004403883919212594) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773))) (node (node (lf 794657) (lf 8855392004271011168284) (lf 794657) (lf 794657)) (node (lf 1728707) (lf 9150548944137946316878) (lf 1728707) (lf 1728707)) (node (lf 62129722712109) (lf 1004418178912763974) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162443) (lf 1098971775351783466) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 846774590507466800) (lf 1138821)) (node (lf 30239724216359) (lf 1080956277062205480) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613961) (lf 9150593986731289870426) (lf 1613961) (lf 1613961)) (node (lf 16040714415) (lf 1004423677276291154) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 116561319460908) (lf 8117450199120411656248) (lf 13624369291)) (node (lf 96218744414351) (lf 105557411659820) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 891789698409218060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554745) (lf 7231952413996934955016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 9150368766067990708240) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 8855301942174068244526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 122606687420454) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958079) (lf 8707691942095406694412) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186381) (lf 963856087935975452) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 8855392018564662329398) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 891817741928415288) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8707709960891962720276) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 990895278289027120) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1080956277062271016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315480645) (lf 1004400582565707784) (lf 7315480645) (lf 7315480645)) (node (lf 7852679219) (lf 129749620686943) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798148) (lf 1008913531800387648) (lf 7453367414664683094076) (lf 85771571798148)) (node (lf 35737416622097) (lf 1116994970222805036) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852499029) (lf 1098983321835044876) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 1062924286098735112) (lf 16846250203) (lf 16846250203))) (node (node (lf 450583) (lf 8264979093723850162192) (lf 450583) (lf 450583)) (node (lf 35737953558581) (lf 9150593962542034059310) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869909) (lf 1004413778987139114) (lf 6241869909) (lf 6241869909)) (node (lf 17248952545) (lf 990868890815528972) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 927827290380206108) (lf 270363) (lf 270363)) (node (lf 516151) (lf 9150666026733141884986) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 909830485197799484) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 990873288862040084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3539313) (lf 1062970465587003440) (lf 13355786375)) (node (lf 32438747504683) (lf 9150449844055423057960) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 990866691188293640) (lf 13893198023) (lf 13893198023)) (node (lf 13724904574675183108148) (lf 8117197971152999383048) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892706439) (lf 9150287701274697891856) (lf 8117513256112264724548) (lf 13892706439)) (node (lf 1466419) (lf 1080980466318344236) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 891817739512496148) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443613373) (lf 6567788564747913576460) (lf 16443613373) (lf 16443613373))) (node (node (lf 10330428900450144256008) (lf 8265096187314162008080) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 8120639529) (lf 963875879145439284) (lf 8120639529) (lf 8120639529)) (node (lf 15101304989) (lf 122609103093808) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 8707628896098669903892) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 8043645193033766928412) (lf 1564823) (lf 1564823)) (node (lf 869299194305118368) (lf 8855419045659984740416) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181262891) (lf 1004423676336767044) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 8707709970787567370278) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520453) (lf 878294295977984016) (lf 9002893911361545863218) (lf 11342520453)) (node (lf 59926403964941) (lf 8855419032465845207080) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974417) (lf 765688908842614796) (lf 1974417) (lf 1974417)) (node (lf 16712130791) (lf 6936741458422261956616) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 927820693310373904) (lf 9003002015344788996178) (lf 10805715081)) (node (lf 64325255864371) (lf 1008901980485484590) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 1099000914557960212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974959) (lf 882782497342357516) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 6862945485923151052828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 981902372551442484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 1004410480989077554) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 9002812830075578630164) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 8855401011470265925660) (lf 10805813393) (lf 10805813393)) (node (lf 14295801989) (lf 9150593980134220103758) (lf 14295801989) (lf 14295801989)) (node (lf 13429734148749317144620) (lf 1062958370959122502) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457357) (lf 9002812842170206535722) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 97863514603568) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6862972514117985091624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181295691) (lf 860264503768612872) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695729) (lf 1062964968028889170) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 24740957921293) (lf 123158389325868) (lf 891813888269008952) (lf 24740957921293)) (node (lf 855780147877691534) (lf 123151745187884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 1004413776973873164) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 8117396129536604045320) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704687637) (lf 954842291477315600) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669491) (lf 9150512897748741242926) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 1098969576328912934) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034785) (lf 8117414146134136815628) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638221) (lf 1116978477548273692) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064438813) (lf 9150666024534118629430) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 945860937456959544) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 8117450179329202356244) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155205) (lf 3211625) (lf 909834881834975280) (lf 1155205)) (node (lf 57728185999399) (lf 9150404808059149271080) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315480589) (lf 1004406080123928584) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 1099008064269221996) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1080987068958376032) (lf 9002893916859104002108) (lf 3154255887)) (node (lf 26941055115281) (lf 981890277923356716) (lf 26941055115281) (lf 26941055115281)) (node (lf 7852433429) (lf 1004393986301149204) (lf 7852433429) (lf 7852433429)) (node (lf 16846332125) (lf 6272559594774731063308) (lf 16846332125) (lf 16846332125))) (node (node (lf 12282159251) (lf 7822284257551779889168) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 963870381587218484) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767837) (lf 1062954526829281322) (lf 53332555767837) (lf 53332555767837)) (node (lf 3187075) (lf 9003074034455920082956) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1116978477548339228) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 8855365002464456196160) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 122608163815484) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 1098959680724336660) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 1099008059235991600) (lf 13355901063)) (node (lf 102816082649227) (lf 8855364989270316662824) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 122604674154504) (lf 13893165199) (lf 13893165199)) (node (lf 16443662549) (lf 666607514862911496) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854093) (lf 7084306408210998558736) (lf 8707854102468317904964) (lf 26939175854093)) (node (lf 92487031301390908245950482) (lf 1117010363385823276) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 1004413777510744084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058959936815292) (lf 8707610877302113878028) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 6107144219) (lf 8855401004873196158992) (lf 6107144219) (lf 6107144219)) (node (lf 136902151184553) (lf 1116998268757737524) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 122610311200816) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 846758097833033748) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627507527822) (lf 7822347314543632957468) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 9150666030031676768320) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 1062957271447494724) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 9003001991155533185062) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885787659) (lf 878307490117713936) (lf 9003001997752602951730) (lf 2885787659)) (node (lf 59927477723149) (lf 9150666016837537234984) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026200147) (lf 122604942131212) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880247) (lf 828737101985349640) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1008885487811002384) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 7822239238048180518958) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120885333) (lf 1004400584578973734) (lf 8120885333) (lf 8120885333)) (node (lf 2105591) (lf 76972793659404) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 7895963154052764991516) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 1080983764853276724) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 1004423675128807474) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 7453313349478921994260) (lf 3473695) (lf 3473695))) (node (node (lf 15100813457) (lf 9150593952646429409308) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 8855401042256591503444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 945866985240674378) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 8707691958588081111082) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3277139) (lf 7453367404769078444074) (lf 548869)) (node (lf 417827) (lf 837761893560320040) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 9150666041026793046100) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 111057654505546) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 1080949679992627228) (lf 7453331383668640809016) (lf 9597722763)) (node (lf 1433647) (lf 927837185984806956) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 1004403881369075724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 1062924286098276360) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 6862972500923845558288) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950966136882) (lf 7822257252446690033710) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967253) (lf 1004410480183771174) (lf 8120967253) (lf 8120967253)) (node (lf 2056431) (lf 9002812825677532119052) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 783712100156801052) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 7822257256844736544822) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 1062972119552196658) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 9002839851673342902292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3473761) (lf 909828284765110320) (lf 1089541)) (node (lf 127005875314855) (lf 9150368779262130241576) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 1004384089891045384) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323209264) (lf 120953259155548) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 86321394720907) (lf 1008913530592428078) (lf 8117513249515194957880) (lf 86321394720907)) (node (lf 26941189365801) (lf 1008906378532012076) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 1004423672578670604) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 8707709954294892953608) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 7084369458605781860368) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 9150539919346505515054) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 860288695306485802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 882782499758440460) (lf 2105593) (lf 2105593))) (node (node (lf 121508719730829) (lf 7822203199355556839452) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 8855301948771138011194) (lf 106115557187741) (lf 106115557187741)) (node (lf 1941733) (lf 1062972119954849848) (lf 1941733) (lf 1941733)) (node (lf 3162419) (lf 7748542319452104507412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1062958370958917680) (lf 1105927)) (node (lf 57728185999369) (lf 8855274917277769089064) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495245658788495372) (lf 1004411577682149384) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16846315699) (lf 6272523563778688778248) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 702640710196887568) (lf 1062952873401057340) (lf 9731956875)) (node (lf 35737416572945) (lf 963883575726948396) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785989) (lf 801722103908155412) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248985325) (lf 7453151215494289850380) (lf 17248985325) (lf 17248985325))) (node (node (lf 963870385950048390) (lf 9150449830861283524624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023605) (lf 864793387331960884) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101305051) (lf 105015708942384) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 7600896313666168111132) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241712) (lf 8855392024062220468288) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751488355205487820840) (lf 909834889686761540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 882796790993518630) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1140924421) (lf 3219847) (lf 9002857882564526833714) (lf 1140924421)) (node (lf 128655344099466) (lf 8855392010868080934952) (lf 128655344099466) (lf 128655344099466)) (node (lf 1843407) (lf 1099000913752653832) (lf 1843407) (lf 1843407)) (node (lf 1117027414004498644) (lf 8707529810309797806088) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035244966473436872716) (lf 8855193839290336739344) (lf 909835983359918150) (lf 10035244966473436872716)) (node (lf 102266796662930) (lf 1117015860944044076) (lf 102266796662930) (lf 102266796662930)) (node (lf 1761367) (lf 1004423673115541524) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 6936741460621285212172) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 8855446040869469945872) (lf 12550643867) (lf 12550643867)) (node (lf 1116998273120780456) (lf 1080977167783411764) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 134148203995184) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 990873288056373268) (lf 3424537) (lf 3424537))) (node (node (lf 6509830173) (lf 7896161312436369653788) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 9150539936938691559502) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 909835982755938374) (lf 15772246187) (lf 15772246187)) (node (lf 3260743) (lf 846770192460939306) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 909820590197129258) (lf 155659)) (node (lf 15302197380) (lf 963862685005742120) (lf 15302197380) (lf 15302197380)) (node (lf 1630405) (lf 9150593984532266614870) (lf 1630405) (lf 1630405)) (node (lf 16040943791) (lf 1062972121162809418) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1116999921246863400) (lf 9002857885863061717048) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1116988373152940076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361361107) (lf 882810539720867852) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131065) (lf 8707664918298619166728) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161240211) (lf 8043564121643404345360) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 7822284274044454305838) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956272724) (lf 1004418176765280294) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023647) (lf 7453313345080875483148) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 864776894657429532) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 9150449851752004452406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004406083345154104) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 7748479269057321205780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1098979471933243440) (lf 1409392645)) (node (lf 1035927981531660455) (lf 954855485616848936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1053962173196812426) (lf 105012487651336) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541484) (lf 1098999263142862940) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79174300680324) (lf 136352529055796) (lf 1062950674377801784) (lf 79174300680324)) (node (lf 35737416622121) (lf 954865381221548076) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 1062954524816015372) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 9002893888271801679880) (lf 2056379) (lf 2056379))) (node (node (lf 954848892909928580) (lf 9150404794865009737744) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 9150548926545760272430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 882798991828877354) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018097) (lf 909804097522712588) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939724) (lf 819740897712701468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105565801365660) (lf 8265123232001670463546) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892455) (lf 882808887433527356) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 9002920916466635718676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1098989367538040880) (lf 9597689991)) (node (lf 12416524425) (lf 8043645199630836695080) (lf 12416524425) (lf 12416524425)) (node (lf 12322920488879339946054) (lf 945830694914506760) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 66528305913909) (lf 6936606350433440595976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 8043483056850111528976) (lf 909834883848290372) (lf 11745222795)) (node (lf 91882494649641645491191848) (lf 1117005965339246636) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 117112149942421) (lf 882810540257738772) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248919741) (lf 9002677717688710758412) (lf 17248919741) (lf 17248919741))) (node (node (lf 172041) (lf 9150512881256066826256) (lf 172041) (lf 172041)) (node (lf 4362543145) (lf 1116994970222805044) (lf 4362543145) (lf 4362543145)) (node (lf 14832853149) (lf 107758515421232) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 9150422815860589019164) (lf 1564827) (lf 1564827)) (node (lf 106115557171361) (lf 8855401031261475225664) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605860028456) (lf 945863680263340100) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506497) (lf 9002812839971183280166) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 8117450195821876772914) (lf 92918464454791)) (node (lf 59926672416811) (lf 8855401018067335692328) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101190289) (lf 860278797688422412) (lf 15101190289) (lf 15101190289)) (node (lf 7986798647) (lf 9002758780282980319240) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956873) (lf 819734300642869264) (lf 1062960569982451786) (lf 9731956873)) (node (lf 1089973376620322962) (lf 864786790262145070) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 118211661586583) (lf 1062930883168428052) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 801717702841729036) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 6420223628153316507676) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949019) (lf 1008922871206674484) (lf 67623924949019) (lf 67623924949019)) (node (lf 8657838173) (lf 1004406082942500914) (lf 8657838173) (lf 8657838173)) (node (lf 3440925) (lf 6789203541226405904404) (lf 3440925) (lf 3440925))) (node (node (lf 4362346513) (lf 9150539909450900865052) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 8265123242996786741326) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 990900776048754758) (lf 7584194661) (lf 7584194661)) (node (lf 3244363) (lf 6936777505910978658346) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 882803388063301680) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1116985074618040360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13289160840) (lf 9150666044325327929434) (lf 13289160840) (lf 13289160840)) (node (lf 8855513644349823500462) (lf 115461539561554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 117660831105068) (lf 882806689014251576) (lf 13624500363)) (node (lf 131403384971431) (lf 113254932578348) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1004411577950584844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303956283577) (lf 7305739390291907379208) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329107) (lf 819734300642934800) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730988573316399126) (lf 9150449847353957941294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 1062954526560845862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 9002839847275296391180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230797) (lf 981870486713892892) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 9150539923744552026166) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 891813887665029176) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 9002857866071852417044) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 103361072824368) (lf 10000343173)) (node (lf 1384489) (lf 1116985074618105896) (lf 1384489) (lf 1384489)) (node (lf 5033730061) (lf 860288693024784392) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 129757338239080) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 1080971125838446656) (lf 8117450201319434911804) (lf 1171471)) (node (lf 62126769446959) (lf 927847081589604396) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820693) (lf 1098955282677751820) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 1098953083654569992) (lf 16846250171) (lf 16846250171))) (node (node (lf 712727) (lf 8855274904083629555728) (lf 712727) (lf 712727)) (node (lf 3825655861) (lf 9150666020136072118318) (lf 3825655861) (lf 3825655861)) (node (lf 51133398294557) (lf 1004423674591936554) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 8707854071681992327180) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 954848888547082268) (lf 270351) (lf 270351)) (node (lf 516143) (lf 7822347334334842257472) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1004413780195098684) (lf 16040911047) (lf 16040911047)) (node (lf 3408183) (lf 8707854076080038838292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 1098999263142838320) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 7822347321140702724136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1004423672310235144) (lf 16040714443) (lf 16040714443)) (node (lf 13724918087123332661300) (lf 630578721601978376) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 13892968591) (lf 756683905188560912) (lf 945863680867319876) (lf 13892968591)) (node (lf 32439284441139) (lf 1117009263874179116) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206549) (lf 891794096455729172) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443482301) (lf 6789149493632830849036) (lf 16443482301) (lf 16443482301))) (node (node (lf 1269787) (lf 8855391997673941401616) (lf 1269787) (lf 1269787)) (node (lf 106115288719529) (lf 981890277923356724) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832803997) (lf 115461539381296) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 9002776801278559600660) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 8265006121918684200988) (lf 1826967) (lf 1826967)) (node (lf 1153027620231151800) (lf 9150566950839874437184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 107759119622212) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 882796793409601574) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11342585993) (lf 107212047745040) (lf 909824988243640370) (lf 11342585993)) (node (lf 33538393350157) (lf 9150566937645734903848) (lf 33538393350157) (lf 33538393350157)) (node (lf 131956429406352) (lf 1004396184787566604) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130775) (lf 7453250292487068925960) (lf 16712130775) (lf 16712130775))) (node (node (lf 720655664502898824) (lf 954842291477250064) (lf 1098999263142936668) (lf 720655664502898824)) (node (lf 33538661834773) (lf 1080959575597154350) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 1004396186532397094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 909407) (lf 891789696731316236) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 7084306414808068325404) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 1008923970718318644) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 891810589130145842) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 6936804515414115024916) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 8265123215508996046876) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 9150666037728258162766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 1062972120894373958) (lf 16175177963) (lf 16175177963)) (node (lf 3359055) (lf 6936804527508742930474) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1062947375842476080) (lf 1204363)) (node (lf 100617059377319) (lf 7084333443002902364200) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181393995) (lf 630578720997998600) (lf 7181393995) (lf 7181393995)) (node (lf 70926084186161) (lf 1062972121699680338) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946296333) (lf 131954482479148) (lf 9002902921859335503928) (lf 1946296333)) (node (lf 1071961176664260774) (lf 131948911951916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 945860934504169484) (lf 6241820755) (lf 6241820755)) (node (lf 136905708437688) (lf 828737105206640648) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 981863889644191760) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 7896161322331974303790) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 1099000915765919782) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034753) (lf 846753702739410956) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682637) (lf 783712100559470620) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 7600923351756606799930) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693637) (lf 1004418177973239864) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 882786897804951572) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 990899676335603760) (lf 13221601413)) (node (lf 57727112241161) (lf 7084387486198430908456) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628101) (lf 882780300131205128) (lf 7315628101) (lf 7315628101)) (node (lf 16443662515) (lf 1099008059235991647) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 1117024662070427760) (lf 8117477222917199183932) (lf 5301739535)) (node (lf 62125695672361) (lf 1008911876090232876) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327672045637) (lf 765693306889125908) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332093) (lf 666609713886167052) (lf 16846332093) (lf 16846332093))) (node (node (lf 14429642899) (lf 7896071233846752313360) (lf 14429642899) (lf 14429642899)) (node (lf 3825655849) (lf 981884780365135924) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 1098971775352168490) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 747678905225494548) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614215221262) (lf 7084369465202851627036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 9150512907644345892928) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1062972120223285308) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 9003074038853966594068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 6936804531906789441586) (lf 13356032135)) (node (lf 129205167055019) (lf 9150512894450206359592) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714383) (lf 1062924286098661384) (lf 16040714383) (lf 16040714383)) (node (lf 16712114405) (lf 6789068426640514777096) (lf 16712114405) (lf 16712114405))) (node (node (lf 26939175854089) (lf 7822176171160722800656) (lf 9003002007648207601732) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 1008926169741606956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269653364884) (lf 945860935041040404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058959936684220) (lf 9002758782482003574796) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 3959644179) (lf 9150548910053085855760) (lf 3959644179) (lf 3959644179)) (node (lf 105565532897448) (lf 954876376337989684) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 12818645040) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 882786895388868628) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 7896134290838605381660) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 7896161339924160348238) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1062972120760156228) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 1062940778773151782) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 1080971122617221136) (lf 1062947375842918450) (lf 5033271307)) (node (lf 11068532865974057410602) (lf 95661001654316) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 50033618214931) (lf 801717705861644300) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 846751500763267080) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 1080943082922672144) (lf 5570453523) (lf 5570453523)) (node (lf 64325524332597) (lf 8264961095818015064110) (lf 64325524332597) (lf 64325524332597)) (node (lf 712789) (lf 860288695038050342) (lf 712789) (lf 712789)) (node (lf 2105583) (lf 1062926485121531916) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 8043537106642709839900) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 1117012562409111604) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 105015306682418) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 7748461254658811691028) (lf 3490079) (lf 3490079))) (node (node (lf 15101075617) (lf 9150666010240467468316) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 9150548947436481200212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 1004418179181199434) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 7231970447087142141994) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3293523) (lf 882798992432857130) (lf 90119)) (node (lf 15369314437) (lf 864783491727196200) (lf 15369314437) (lf 15369314437)) (node (lf 14430036103) (lf 8265123247394833252438) (lf 14430036103) (lf 14430036103)) (node (lf 16175194319) (lf 122609103339594) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 92361929850915) (lf 8117414170323392626744) (lf 10403029131)) (node (lf 26941189349415) (lf 954858784151683116) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 860290892316508172) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621122665) (lf 1098953083654111240) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 7084333429808762830864) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 8264979110216524578862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794709) (lf 891803992060379174) (lf 794709) (lf 794709)) (node (lf 2056415) (lf 6936804511016068513804) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 85765396987932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 7822284278442500816950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 1098983324385181746) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 7231970434992514236436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3490145) (lf 990893079265738800) (lf 872488965)) (node (lf 100617059360903) (lf 819747494782468136) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 860278797419986952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132188991536) (lf 122610311299164) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 86321394720901) (lf 1116999921649516590) (lf 8707809059874974351416) (lf 86321394720901)) (node (lf 35737416622125) (lf 1080963973643681836) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045651) (lf 105012756545548) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056435) (lf 7453367386077380771848) (lf 2056435) (lf 2056435))) (node (node (lf 954848892909928580) (lf 7822239221555506102288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 8043744282121173909550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 860290894329774122) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 8707745985290935238668) (lf 2105585) (lf 2105585))) (node (node (lf 6936696433977169445004) (lf 8264925057125391384604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 9150449853951027707962) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 1098983324787834936) (lf 16443547845) (lf 16443547845)) (node (lf 3227955) (lf 8117477200926966628372) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 990902974870536240) (lf 2617319431)) (node (lf 12416524455) (lf 9150422822457658785832) (lf 12416524455) (lf 12416524455)) (node (lf 1495254456089526284) (lf 909832137216704520) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16309182643) (lf 630578717843881992) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 7084252365015470014480) (lf 1098981670956892220) (lf 9731956871)) (node (lf 62126769446953) (lf 981897974504865836) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206611) (lf 1004400583371014164) (lf 134705007206611) (lf 134705007206611)) (node (lf 17248985309) (lf 8117234002149041668108) (lf 17248985309) (lf 17248985309))) (node (node (lf 188437) (lf 7822347307946563190800) (lf 188437) (lf 188437)) (node (lf 3825639465) (lf 954865381221548084) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 105015977410608) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326211) (lf 765693303735009300) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 7822257242551085383708) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 9150539929242110165056) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 909834883244310596) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408193) (lf 1062940778772693030) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 7305793456577180106802) (lf 22541129293829)) (node (lf 1053944579064422538) (lf 9150539916047970631720) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1974479) (lf 860268902083624972) (lf 1974479) (lf 1974479)) (node (lf 2023543) (lf 9002677715489687502856) (lf 2023543) (lf 2023543))) (node (node (lf 10035244966473436872712) (lf 9150341744470226436112) (lf 945866979402203210) (lf 10035244966473436872712)) (node (lf 133053390700723) (lf 1117024657037197356) (lf 133053390700723) (lf 133053390700723)) (node (lf 5839151175) (lf 105013293416468) (lf 5839151175) (lf 5839151175)) (node (lf 1056887) (lf 7231889365801174908940) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 9150593946049359642640) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261800) (lf 1117005965339246644) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827031) (lf 134155384815664) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 81370840170516) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 8043735265026314502172) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 8043744299713359953998) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1004413780866187334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 93465468076074) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 1062942977796407338) (lf 77978150488493595035746308)) (node (lf 1867908) (lf 981877083783659560) (lf 1867908) (lf 1867908)) (node (lf 13356277897) (lf 9150666042126304673878) (lf 13356277897) (lf 13356277897)) (node (lf 16040911055) (lf 1098989367538212938) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 107214061027372) (lf 7453367412465659838520) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 100059182432300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 882782499154460684) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121032761) (lf 9002812823478508863496) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 8264925050528321617936) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 7896071250339426730030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 1004423674323501094) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 8117396131735627300876) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186389) (lf 927827290380140572) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 7896161326730020814902) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 882806688410271800) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 8117414150532183326740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 882808885621522480) (lf 4630618117)) (node (lf 1035923583082487942) (lf 963862685005807656) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058124478159274122) (lf 122604673695752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 1099000919389798492) (lf 1990771) (lf 1990771))) (node (node (lf 85771571798154) (lf 954868679756480547) (lf 1098979471933636664) (lf 85771571798154)) (node (lf 26941189333009) (lf 1008908577555300396) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158293) (lf 1062926485121916940) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 909801898499457032) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747780) (lf 7084387473004291375120) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 8855419035764380090414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1004410480452206634) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 8707773006888699510796) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 837755296490618908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 8855446063959214129210) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1004410481660166204) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 8117513229723985657876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1062964968028782640) (lf 10134560903)) (node (lf 101166412513416) (lf 8265006128515753967656) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322920488879339945998) (lf 1004418174752014344) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316500) (lf 7231754255613330292744) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706443) (lf 8264843985735028801552) (lf 8707773037675025088580) (lf 13892706443)) (node (lf 91882494582086001678942224) (lf 963886874261880876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704470319253) (lf 882786897200971796) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248788669) (lf 6272640659568023879692) (lf 17248788669) (lf 17248788669))) (node (node (lf 466965) (lf 7896161305839299887120) (lf 466965) (lf 466965)) (node (lf 66524816023593) (lf 927847081589604404) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 122608700391472) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 7600923335263932383260) (lf 1826971) (lf 1826971)) (node (lf 141300197728441) (lf 9150548936441364922432) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742795) (lf 1004418178778546244) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 828753597881057318) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907719) (lf 3473791) (lf 882803390479368242) (lf 9731907719)) (node (lf 33538124898317) (lf 9150548923247225389096) (lf 33538124898317) (lf 33538124898317)) (node (lf 1974497) (lf 1004393985764278284) (lf 1974497) (lf 1974497)) (node (lf 7986667575) (lf 765686706665242632) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 837748699420786704) (lf 1098989367538286666) (lf 9731940489)) (node (lf 33538930286643) (lf 954858784151732270) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 1062972117538930708) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 828739301008605196) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 756690502795198492) (lf 14698111115) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 1080980466318344244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695200) (lf 882803388063408178) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473693) (lf 6936777493816350752788) (lf 3473693) (lf 3473693))) (node (node (lf 6509830161) (lf 8043744272225569259548) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 9150566958536455831630) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722662957) (lf 1004423676470984774) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342667) (lf 7231925411090868355114) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 891810587452260400) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 783718697629237288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 115455701016658) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 123151745122339) (lf 8707746009480191049784) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 116553870114860) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206032956583854226) (lf 909832137485139980) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477940) (lf 7453313342881852227592) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3557007381) (lf 864770297587728400) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 7822347324439237607470) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1062972118746890278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 7231970430594467725324) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 1008892084880769052) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504365) (lf 8855446061760190873654) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 1004411580903374904) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122437) (lf 3342691) (lf 1062952873400696880) (lf 1122437)) (node (lf 26940786663433) (lf 7084369471799921393704) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628107) (lf 1004403881100640264) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 134153237332072) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 963886874261880867) (lf 882808888037507132) (lf 1140973579)) (node (lf 62125695688721) (lf 954868679756480556) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433477) (lf 1099000914021089292) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 9003074032256896827400) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691175955) (lf 9150422809263519252496) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 864791188308672564) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 105014769811498) (lf 6241869853) (lf 6241869853)) (node (lf 17248821441) (lf 1062926485121990668) (lf 17248821441) (lf 17248821441))) (node (node (lf 221207) (lf 1008892084880834588) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 7896134310629814681664) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 1004418178241675324) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 9003001981259928535060) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 129749620686896) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 8043708250025619996712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 105012488110088) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 8707493781512778776584) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 6420223621556246741008) (lf 9002956971651933814852) (lf 7600842263877932630150)) (node (lf 30240126951443) (lf 1008923970718318636) (lf 30240126951443) (lf 30240126951443)) (node (lf 134704470204565) (lf 1004411578487455764) (lf 134704470204565) (lf 134704470204565)) (node (lf 15906611389) (lf 6936723446222775697420) (lf 15906611389) (lf 15906611389))) (node (node (lf 1946378259) (lf 9150539902853831098384) (lf 1946378259) (lf 1946378259)) (node (lf 136902151184567) (lf 1008911876090232884) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927827197329564) (lf 122609640030256) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375377) (lf 801722100888240148) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 8855301932278463594524) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 8855446067257749012544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846266603) (lf 122608700686404) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 9002893904764476096550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756683911430455428) (lf 878297594512916496) (lf 8707773027779420438578) (lf 756683911430455428)) (node (lf 59927477755949) (lf 8855446054063609479208) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728595) (lf 105012756086796) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8707628889501600137224) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 963849490866208784) (lf 9003074078436385194076) (lf 1204243)) (node (lf 64325524299827) (lf 1116988373152989230) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 105014500917286) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138689183988937637950) (lf 909804095509233676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569883) (lf 7600815248872875294748) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399648923) (lf 1080981565829988404) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 7231952420594004721684) (lf 3408159) (lf 3408159))) (node (node (lf 15100813469) (lf 8855419025868775440412) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 8043744303011894837332) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 1098987168514957382) (lf 16175177957) (lf 16175177957)) (node (lf 3408207) (lf 7231952432688632627242) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1098976173398310960) (lf 1597579)) (node (lf 96218610196615) (lf 7822203205952626606120) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 1004379691844468744) (lf 58829979639883) (lf 58829979639883)) (node (lf 70926084153393) (lf 1098993770618060882) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3020038157) (lf 136352529055788) (lf 8117477220718175928376) (lf 3020038157)) (node (lf 1071961176664260750) (lf 136347495333932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 945832893937762316) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 8707691939896383438856) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83418980840616371454885892) (lf 1008885487811067920) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 8043735274921919152174) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 105014769352746) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969249) (lf 8707709956493916209164) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386137229) (lf 6862972507520915324956) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 7822284280641524072506) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 1004423675531460664) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 8707745989688981749780) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3260777) (lf 107759119401008) (lf 1220741)) (node (lf 31339370061833) (lf 7822257249148155150376) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241689613) (lf 1004410478170505224) (lf 6241689613) (lf 6241689613)) (node (lf 16577880275) (lf 1099008066416705644) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 6198808649475800924176) (lf 909830485801779260) (lf 5301723147)) (node (lf 35737416605713) (lf 1080969471201902636) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995510293) (lf 1004396185324437524) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846266589) (lf 6789068428839538032652) (lf 16846266589) (lf 16846266589))) (node (node (lf 12282159239) (lf 8043645186436697161744) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 1008906378532012084) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 1099000916034355242) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 6936723450620822208532) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 7822239228152575868956) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 1099000917242314812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 6936741474914936373286) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7231952437086679138354) (lf 7305658333200028598407)) (node (lf 102266259726474) (lf 7896161319033439420456) (lf 102266259726474) (lf 102266259726474)) (node (lf 131405532717255) (lf 1062972116733624328) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114389) (lf 6936642379230459625480) (lf 16712114389) (lf 16712114389))) (node (node (lf 26939175837705) (lf 7895963147455695224848) (lf 1062957271447568452) (lf 26939175837705)) (node (lf 102816619585683) (lf 1080983764853276716) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 945837291984273428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058959399813308) (lf 765688905688498188) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 6107389979) (lf 8265123208911926280208) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120780456) (lf 963883575726948404) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 6980100144) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 891794094777827348) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 8265069172313467502620) (lf 270365) (lf 270365)) (node (lf 581699) (lf 8043735292514105196622) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1098986074036666436) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 1098969576328986662) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885902347) (lf 1116999919636250640) (lf 1098976173398753330) (lf 2885902347)) (node (lf 11068532859376786292748) (lf 819750793317302316) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102158438020456222141603906) (lf 1004400582834143244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 882780298319101960) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1116971880478507024) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 8855256906177794457646) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967255) (lf 1004403883113906214) (lf 8120967255) (lf 8120967255)) (node (lf 2105567) (lf 1098955282677366796) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 8264898035527627112476) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 1080987063388209204) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 122607492726834) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 8117396136133673811988) (lf 3522847) (lf 3522847))) (node (node (lf 1008911880453062800) (lf 783718697226567720) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736550504384708614) (lf 8265123246295321624660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 7453331375972059414570) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p36930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbe1ee83eea457153c2ba522985760af44a15227894212ec25b8f98892b0fac24a5225806e47ec2c1820ca447078c1ca81590309488625790d2a43f079441581850ee71f443b9521d8d5a0e1a90dc25d070d486628284fb14d5485e30286030b2128de1a98351067e28da90ac09d01d1484e5e28bcd08f22f4a798c43308823cc2418c5ab106148467d084a321ad483e7db90dd095a43ca8f9c6fb0e061b6224ac647092927368f989d9139a0e4c4cd520d8ace19f420284f6a417159c3c691fb0cfa13da904ccf31c4212b46f15051a0863dac2569050892b043c24a52078a7e14e44fd5205882a114c20551f3a3e62b041ca8ab287130ee41c452038ba201ec2c08257106e1e463e18790971b2e341a6833914752e36529833d1719480602183f4a3ff041424b51fd806a049c00d8076a3f7014411851f98aca159c24851f78b7616dc38a42db840a0b6a8fac2b7162947ce1cd83a1174d47c61f58105092947be3568388a2fb1c9c8be51ed87d612523a6c841103a1d328f5c0bb051d0e2e1dc838aa3d30ee4356838aa3cf179404a826485430ef415051e5876e07d41e951e38b52083a76fcedf23c23b941368f1ea3c343f41348eea9dbf3b7c77882711df9446613a9118a3bf16642e44255840601ec12a51dd853a3cd6308860d0b213cae20a845908153c8e0a8814d1d7d0f6e39b83da9e433c847958f2308663cd2795cf211e5610c479351db8b320fba8ecc247065608ca795c4371e433cbc795843d1e4139ee7ac814d1cf5475e738814d1e91475688d91d5166e0d445a151d586720cfc5ad51d3807e04928e8c7030df21a7a8e7c243046e3b628e6ce6b1d0a08e47594fc59f8a08f481f51cb877218e431e838ca39310e421a90daa38f080c04182588fb720743ed4763903a1d8a8e2c03b0411447e01d820e9063010c1064797887a10fc72b478d8b7a447a3aec11d03090da61db873703fa0f5a09bc1ef0e3e156c2ff83b501760da440f882510d6213c3ba879710d21d7442691c1051e039407386230c4a09442d8804700f6009c2e8859504b21e3c3c6881d10ba1d0c4188785001e160410d81370cd606f437b81550d460e2a8e1c73703fa0f628e0c5ff076a0adc05d828ca37f0eac8dec72b07b146ee2ad871f0add46e68cb87250e2946de1f385690ace102a8dac2a3011e035421551b38106095a3d2c8630f4946c60a68f5ca35f00fc10651ad829a3e7a8d5c10f09310c461d983108e971d2c3ea5181875e46028d4c3e700ae035420551a7807608328d2c08b0851468e0b38163085146862b39125004605840ed519f8f8a46764358796a337156c2b78183233320843b5c8670ed5465e35486a70b2102ce2ee8614815f02bc00980b2a32b022c2155193876e1cc41ab83daa3230edc1ed518f837203928c6c6ab0a9a1b7a8c5c15b0a2d46262ff82b10c49461e045842ca30b1abc2468524a307156c0f891810ade1f34413c829104d46060f883caa2ff1a940af8370a2fb180c38a517b8ac615442ba51798aca0ee435b8714a2ef197c36e517583fa0f6a8b9c647021e0ba20d8c0c903f203d20d7c1af037e06c208fc2f9098603e408f51718b66012c1ff474b90ca1d2a8b7c039024945b601c916b833e0492350c6ad0e291a7635086fb0d3945a639386d8a2cf1cec3e9516581de02b2422c85d1089458e3408143065545862c3915f86ea0baa8aec4af01f6047a8adc681028613d28acc1c303820a84385832ca2af1824150412f8d561492094c12f002a04a28aac089015145461f49150a2a7452c09251518bca0254215514f8d6a0e1a8a5c10101fe076a41dc2470411001606e8005107544fe0cf81a10dc120ee41d802b004a410489ec5a5041d20163d2886310a91e068a58780800b037406c8805000944ee1de829e8dc715a430984628dc31b8437c86e2900b20ec4024ef590721722402c02b00523d740158025016602b40d0808b0fd740f421b903a8fcf16a487047df903a1f9a002c0dd017a0012033c8630fd500160138029004a001489f83e50b5644ec1fa400580ce009489f83e50b560fd489e849b0b36009c00280010d12103477a88050b5e0ff439dc73b0fbd45363ef914b90c620e23f9c76f109e1fca89bc3e5226d1e2643187888e8b1f9c2e487451081452621b903c900b20e442a91448e831d0440251478b5e0ff241dc5ab004a083a39fc73f107545162e4857d0c9d1f8639f87e0a2871a2477f51418b56083a89fc02b004e3bca89ec0271df544ee75e84d71dfd1e0e4328782a27316ac2d290dea26f169c26b83f485370ef414d51358f0621943c5513390c61e023d3c7a710ba1e32898c5b10b9144be2d58f24a25b07ac2ad80690ade44ae0749129904a449e427875ca24b04f40a08022a24704fc09d802287b30edc1ec51218d56059c292511f80ba08c288ec3a503ea0f621e4c3af079101c608182e880db01b40388022a2370d2c1a183351719446613c826b2005445e1cb8b9ea22b040c889c63d05d144468889093086a427a888c439087e423a887d10f21461104847510f887610d484b510d888242ca885c4bd094a42a278dcf1b1e3e10fc8614f1b888210f478d5109862e0d82883c58d05c208ca882c05500b2076a881c2b50596244a880c03d07e943fe24f84b11f5d43f613d827704e23b7a87dc1f1078d) (ReplayFast.packedGroup 6 0x28d454f82b925222e040f8872307921f2c42487c70f261f343af83a9169a09f45c184731246027c0729295817a119c5b342838ace121c890427d8be20a0c13e8623013e094412985fb12462bdc949c0c922754a462a9926ca51f0f24946c2830f2a1f2a945c72307914a2601b820ca50f198c36c5285a4a646640c3524f8e4648f41e4523f817a113a90ac9bb242a2e0429e8a35137648545c0923f1246493c03481e5071e027489680e90e461d645ad876b074e061c0ac8b4ca50721243125281874e2a7c5a680a124f705640c3523fa42a2e044dd853d137648545c081e524f648fc51a527f811602c293ec187233215ba93dc47308d22e0c5b3871f0bfa15bc41288490c4617c454f523fa4e648fa93bc6ab0a4d49c63e78852a42b26ec51a838f24e249dc491924f242949be39c87d2a42b01a40ef927903fa2d6c93787cd0ebe485293cc86d0a7e2dc293bc52b24eb07ec2ba5273857a2a7a938c471124628d493881fd16b60d9c1a682c5204e1b542a78831205a2dc425b9022a4e326ec238886d02522dc408c89231376027454f80af05763af2937c34d058a0f0a936c1f70ae949ae23c8514a4d315bc933c82710a14996304913aa4c7184c89d52618c020a3a828d22720a1481607392050c49497e074925da24e1dba92dc7410fb10f6e1db83daa4b302f45b35257878e48f63e688270add48be3ed877ca45740ac81184411ddd48a60b38b7c809f01a404d80e8809b013402781daa4371d0c3be512ba256494a908c0e50c4648163b08852a407006403b51eb8b3e48f28f0c40109ed477605e80e6a3b71a048ad8489065e043c1754e6f9c8e3a141398e6e9fcf3bec82b82731fcd47668aa80a92393033414d51b5806e08228d9c6090539466e1288372a317043c32382ea826f0ee409b5183877a48ba8bec3e9240945de1019202a2eb476411751458b2e45128acc3bd23b9451e0f2919aa1f70fa48da4b8da44e484251bc27523c121be1d7918290db158c915486b857248a2434c3bd2435219e21d91c890cb00ac8ed48638d5245f2430c3b523d5217651b8b8c90b3174c8d9484f8aba462a426c1c522b11cce399917490530f7c8a3411f8062047a40ec6730d2d1ff6392917687970ebc1e5428d876a0a3212cc20304b1095e101825688430f84210456f8ab615ba1fcc3df07f10ffe1ef83fe86270ecc189421b8402086a10bc201042d08661008218842b080410a428f876a0a3a18ac3b306290c3e1d9830e85230ed414842dd840a0b723e8c3af21f50f1e1d783c6878b0ebc1e243c3875e0f0a241c3e309050fee1ef83fa87fb0f7c1fe447f87c611fa242c3e3090912061f184808a27157428945178aba145a227c561089d1de63e887788f9f1f443e747618fa21d820dec82903791dc641487708f8720a43fe475f90521d7a3b3c8290ecd003e3e1800e8f471f0c3d147558f861d523a7c7c30e9d1d0e40e87428ea720743a94807903a201a424c84f10991fee42787fa8f33213c3cc4795909e1e523d7c8610f5d202643088089027219c40947f190ce1fc23dec8670f791eb643387ac8f27219c3c9483390d620ca3a3c86b0e8d204643588108feb21ac3fa47bb90d61eea3d9c86b0f6520de42488589037212440d480f9092203a3f6c85d0fd91e7e42e879e901b2194406479d90ca1e72416c86310591ce643187389003218c40046f790de1bda41ac86d0ded20ce43486f68b0320cc2c0482f905e1602416c82d0b011dfe41b85808efb20d42c041bd8efa06f23bdc77b03791de63bf81bc8eeb1de40de47478eea06f2007c747001d1d0e3a1800e8e7b1cf400747398e72003a92ac04109a60fd21b7c3b106dd0dc61d8837086e70ec41b945158aba1452274c55f09d111362b0844c88a3158422850ff897243fa91ac3e5246905be2b2816ea44b0924912521d87724872097c565025d0f6e0fe83daa2030f94880520187ca48028f7c3b923dd47fe1f591fea4a707bc8dd51818e4646028e3c5d3238d468e1f491a2a34b0fa48d251ab8c8e46aa8c3c3e9230d45ee0fb917aa2ff0ec48bf519587d246528b8c3df22e146162b29184a2af0ef48ab514f8772453a890c54d22411f9e2d587e6907700fc41d429d877a0a72151c3bd0545118e2b484628a47159429143f587ca0fd2217c3e9085d10a61f48428884f0fa4213432987760ca2196c3bb06590cbe1dd832e89230fac248438d87720e321c3c3b9070d0e161dc838489330fac24c449387d6124a27cc56709f113de2b384f689eb159c27a432787760c9a195c3bb065544761dc911c88170f9c205442b87d210aa216c3e90859125e1f5849689e3159c27844f38ace13ca1eac3b707a90f5e1db83d687a70edc1e945758ac615d2294c5650a5114962b285248a4f1594293522d87ce48b2928c5a5234d47e61f591f8a35f16a48d751bf83ea46fa8adc56722b5458e1dd9162a26f010489b524f85762a7a3b2c8610ec949362388b80a49706e40c0429f845608c42db829ea4931e3420a5247820a04b23bbc777037949162808b78a48700c41f747b790c21eda920c6090c5948fe2398b82a47b194491dc3ef0fb6216a91cc1f507b11d8e3b1885aa46f16ec34c52358b460fd2919c5f50bee16420b7c16f025d48c6028805d082948be38a829903b548b602e85bd0815034606880cd0045)) (q (ReplayFast.packedGroup 6 0x2df42b2912102ce1aac8c68527091a17d48ca923301aa47dc8ab4b43877a1c9c13e8b7916b61c8c8ed88ad1ab640cc2b78393104a2d3489381650d5a47bc07286df0dba02d431e915723ee48ca57bc727153e09f457b92b307262d340b286ad23d21b7c04485f504c522ae4918a9f062a09f45bc8b5b0e46476c29581950ade493c4128393224e2d3407288ab07721ab48f7872723d202d405e8af70112455c5b38609015a15a438a8015064a1904174431584fa2de45ad872323b631ec63b8ef107262d3439381650d5a47bc169929f0a5615bc41188250f6e449c07288ab016a06ec57b91570c12084438a8667064a0c545a152d1886a4102967c6790e294b3620c92cb8c02113a914c6410e292de60fa873507b11e4e300828c84ff2e0449191db0bda2e0c5bc9295153e11d42b4861301aa44ec12892290be2494c410879304fd4b262ed92c58b4a17e294fd2291df14a56491809f153d4a4601f820ea45314e42978b7125222df28edc27d03da07bc5ad91c317012de64918af701762e0c13e8b7923862d6c3908a9f23b6039437492b30eae09c48ce91c0a3b7027c491519fa33e10fc21c903aa33f40f421a9046a25b1ad41c54b799706248c05d85ed17021c7c8df8b5b16f2039437492b30eae46748e08271153d2de68df8b5b0e3e17fc54f8b790c46212c429919d0f9e4704137928a96f309ec139928b233e470251ac4870a4a1c0c27a48a9a45206b2379c6ab0a8a1b7a374c0bb0bfe48422f6c923137617b4374846f17051ba6374827d23861bcc5ad46e984fa470c94f8b5a8bdb26ec5c0853d124617b451a86e916b60b1494a46e9915217b451a89bb170214f4491809d03c209f41db873507b20f540df81c10386071c1b186e915ee18248ab8229063e1c5445686a724664902374c06904fa0abc05d912d01d21ba43ab919d051a218412882110a0e14048f48b7123b62de2454c5ed146a26ec5c0853d124602745c182c90e3e44b22f6c9bb170214f449185ed11522d6c962929583c24916379924e915702ec15980e49153248c13e88ad076e1cd41ec81c3038e22a44558af70c12455c11092410bee48cc8cb87150cf24912455c2a9153d22a639a827d07aa0d545a1813306620f640df89bb0a7a248c04e92950766156c0f0827d01ca1d6c3ab91270f6e1d1c41281590ade2d3437391ef05a60c422f6c9bb170214f449181e1170611d42f68b5b256e1bce1d08a9e8bdb08d413e872b07b20f540e1833106aa2d0c95181330a7a494c4128849224e208c3db871f013a078445588a9225603940328063037202dc05d914715ee04543098739054220e410883130de619b431186250bda17228c4c8251092449c40f919d059202ec2ff918910c208f40734137856e04da92cc705071549362ed826084fb4934239925904f94ab60f682bf25594966237924c84fb248c5c0925904fa4b1e5ad92c5857e2a7a956c09f255d4a361298372a4b30e3c0f7827d16b61c8c9268a9f013e119c92c92ae84fb0eac13e519ba3362d6a926d28d124611c4926528d97064a8c5c1827d071e0eac5ad8a9f03da17c404f928d25354a8e1618a9ea49b2e0c13e838f17021c7c1d583a916b62a7c0f882c12536493c3e5852b109217c4297862316fa17ec2fe85ff0d56059c9518526a3370b0454f427d84fa49348cd8b8308e609f28cdc9bb03ca2a7c1c7871f23360b045ad83a7169a056429e80a124f94a0614d82a10c1a09928cdc71f250226ea13ed19b170609f42378b80a33709f45c08a9f12460e3c2f892ad0dae466c961c72903fa15d295dc7650eb5466e95d8b5a84fb248c9618b830e4e26ec54f809b03c209f41c7853d23360afc1548b5b15ee0e9c3048b4d02b2061c3b4876b0f7620842b786e506e6094489d829d0386091c8c8519b937614f49618b83153e026c0f0838f25024b1492786e5016a06e405e80bb16b6061c5b38af7074e1da4303919b16994b162ad89bb153e026c0f0838f01ca1d5c3ac91270ed61f2c9458b5b074e2d341d881590e8e051c0c052c393762a7c161871f25014b068ce8756a57f15142ba45178d4a106428b52bd8186114295dc9bb253f0b2c39081e3013a4abc05e929ea5731adc294528583ca0b0c04d9253250a20940dc912701c94ade165924ea47f17f491f52b5802a0ba2959c2b301764aba958c03901554abe1e4921501c94ab64dd8a9f0142248c05782c31df94aae9388622a5531dac3bb4717830e4974072427d8e2e1c9c13e52a782be145a952c2df064d463e8c78186a5431694105527982ce149a939c5fd089d1c5e93c86fd0df21c5c5c18a35071e4a845c092730d9e1cac9408b5b137607c492783a9079214bc54f87cb16fa17c442481670c46149c2fe85ff2547479c5b38af701aa44ea8cdd13b0f76466a950c72924f14a7e2328b66a53b121c097528583ca4a12313c1710d6e149a310c6270dd2188294cc1e50add4a5e0f1929aa4f32e0c51a838f24f22e0438f9273250226ec1d58b5b03e2493c297853916fa2dc42b29291a242121c9225281871e079429e856f249e20845ad876b250149e65c18a35252e49e494889baa4f30e3c238892303c2027494c8759224e1dac3e5929b16b60e9c0fe8b4d24f249ea94dc72107914a6603480e8a52f28d41648471124548563af87cc84fb0e3c90a83ab16b6) (q (ReplayFast.packedGroup 6 0x30342978c08a707364c2738d9aa70330345e78c0902a21c8c297886e8e8b01242d784e70b2e1a243a283fe9b430d846d0537f8a06142c4ac537d92ba14044b3537b846a20c29bcc561018606f29bbc63326c14dd638481cd099613442924e3787760ef46d3c5bd00ba08ca6d0cda10d1e1a3471b4da19b421a246d3537387760ef4213842926e3162c00c8232a6df17648c3536d803202aa9b5c45322a14da62d783f8a6c714648c353618d1212ec3284d198b4e3462926c33f15f1346626891009a2b0ee41dd8d11821e191c1764d01908a17ca67ecbdb067e2e2a67cc94505522c5267bc3b9077a4d3a65ccac106722aa2636c3b9077a4932613c19f0759289e389870126c232e49b18d15144e340468c8cf704ee3444316861b1539289e9b09363144e1c241dc8701076e447c1d685a9034a1b62513ccf726c6345465c8a270e26075c38081c518da09e49b48cf919fa093461380f51a2218b406f861b11f94da69b1936919fa33dc68a87130e020eec1db8d110c5a186c5a0833916b14da66368cf71a2a289c38981d70e0207141268c2701ea344431680df0c36248267cc3b907760bc417f8cf89a330ee41dd8d18a6c732e41dc83bb26aa34049b18d1986020bd467ccd1919f24d9e31e82e6a6c74d946368cb926aa34040bc81c5039a069c1db936313614d569b283b9038a07341db86d726a94d8e9b283b9038a07346809363034e26bc1c98986a6cb169488f536387720e541d08a90a6c300fc9b0913d1a294d869af87090e0217a436d936107720edc1d65361a6be00fc3848701041e169468a936103461b629b0c5e90e121c0436d535f807e478a9aec1a102514d6e00e812aa6b30eec9abc3b706c14d560d483aca6a71a5c9a8c68902c54d3e044825ea69b1a141b0534b8b5e01241ff53498b5e477a9a1c68d02c54cfe07e8482a67b133c99dc1050255340e380870f0d35289e99f83bb077a0edc513933319f220c4681934b267e0eec1db8d19267a32e49a484c326862cdc31982db0f4a2154328835126754d0e99982f919f14cf668c83b907760edc96f934319f20bcc67e9339a6820d7a513d33d166e289c99c8ae8a69734442cc88311a054cfe1dd83b706ba4cfa9a4c3b9077603dc07c82e519f14d1e31d91fea67f4cfc1db8cfd067a0ce4515534587760edc1ae53439a320eec1db8d112682058c1af868b19f94d06380870f0d2d4cfe38083bb0e1e0edc9998cf9267a34641798cfd0d2e0d7a99ed33319f20eec1db91af19720bc499dc35d19f94ce61568cf6a66f00dc99ac5a904194cce1dc83bb26630b9c1728587002a0832997c3bb077a014411552eb8bfe4baa996c72103da0b2c95752298e5a18b2322c64524514cae04e81e1030d4ca632d86631e694b2e06192caa64f1d042c053258df61c2c316532382e21adc29253218e4a197c34d531f818a031c011531d8aa24c6e397926ca42b48541e553198cfe0cba98bc1ef10a54c560fc930f86b64c3a989c7b70f7d4c463de8834a61f1cc48c8530d9d3e05347c14313867e04cc3348312a6174c2c856868d21f14c2e344868f216143ae281850917f1432e0a184f8821b3c8443390cb088243aa084c10d0212076a984c48709e14c1e008801901614c161dd83550e654c0e1dc816503b5441e0b2838a9687441c5a15301843a0a8a963c139258d4bfe04492fd8bb6098a455c3a911554a9e35292a6a5f705948f751c183da4704390919d0f8a0f2a3aec15b0a6a1d728c7c1e10ebe1dc48c752f9a252039213fc71f03de09fa57bcaf701c94bde0f7855b01ce1d5c0a38746a5eb00cc054525f890e13d23bad25f0301036e0ac83b103c24bd40c080db01be1dd43b28152a5eb1db43b487650e8e03740a952f3808e086a969c61325a54bc62f18264a5df16ac92a52ed822e077c0c252eb856e188a974c29b04b6448a973c2df01a14b963fd8824a5c70b548bf52e185aa0dc296fc10305c94b760a184f6a5b70b241618a14a5b302f405d8b1aa5af034415052d58a023022969c0d505414b1e3378310a567006c09252a38ef21ffa94fd2bb02a54a561aa91910df61bf4927528b82b61452931c73f105d491610e829d05361c2c922524f843a0a84922c1d10659476e243915aa3430354931519b8e7e1f528c6c03d246940ce02680769ab71dac0c34b8382ce151c0d64b8183e2493a5bec10302552d9e2c2858f0cc92d6e2d4820a969b16141314a9f806e44f24ddc3c9115b061c454c7710f99214e05e80e484ff17f413ec0bd2421058e13f847302c5089e11382df0045058e13f847104f905860b0816300d909f65c1827d1ab6466a428c0a7234109f65c081eb04fe2e0c5c090331376356c5ad871f153e17c45b3827f03e609f4456885110a6209c3e7856f251614bc454839316fa029405380eb169a15940b391210d560ee40ed8389224645ca454c27d115140ce6ad8b5b0a7a4912454c52b0a5e22a26adcd5b04fd2d9e31185fd08d22d9a6adc27d16e307e48de4b4386460ba257bd1270ef5248e40987f6915705948f445ed8df61c0c36f427f84fe248c2f6827d11562de496348ab84fe248c9518b8284ff09fc2f6831583ee154c18a448d9df23bcc2188ef6862b1ca42ba427f9246476c2f6827d115a2e0413f8b7916b61c8c94a8a9f062a22ac3938af7077a2d0c29c852f16e2) (ReplayFast.packedGroup 6 0x389ca1a8c5aa86f2f942818bdca86750cc0a6850f19d6508c70c543589a6053467554338dfe158c2b3870d0aca1a5c70a9431a716302270ac5630ace15942818e14a85f1614132405380a646daa16c7070dfe158c2b28557034a1b6aa15c4cb27e150a611a91aea84f168c92a54258ac6071c0e785650aae1b5c0d35423899a4fdaa10c5670aca15a42148427003a163c24c541f803245d2a0ec5650ad202542f2842ea83718f417554198ac615942ab8e350e0e1bfc0608dd7282e381c21d8cab034a346436d54178aca15a42148427002616141fa40c1a80610cc70340bf817e030439c528385964a0aa0ad3df26ca06a2a09c5a9223d50462b3856527d5503e1ba83aca81b0cbc1b0540ba6be1b623b1c7630ca550268c8911aa80f500c703479381861e4aa02c7110dfe18b2a01c5650ad246949ee8cab088238d2941c7210bfa07b494183caa6231a9498892e2a8031c841e25283a5061f2a9f0c5db074e09929ecd3e127ba4f643688ca4a7c332ac65b84b70d124f829ffc5670aca18bc3188ca127fb041424c53e18b324f9c9a488410fb64f841f753fb862e0d729fcc50316e94fde2b3856527d94fd608191d2a7e7126c26184ad196e32849f8c63b23f14fbe0d38556a7db041424953eb87d646aa9f4c5a525114f9e11a92a0a7cb0c2c16d4e3b8b8e38ec035427d8faa1cfc3ee874f0fa61cec2d793af0092171c03585fd0586079c13e53e3992a48b463753e1806231ac9efc5a525214f762b2856927b7176421353498b32159c2b49349192a48b48988c6ea7b310c421f8c9aa7af1adc0b8838aa33f15dc1f7448da33e12329eacebd1ec210d47ae46a18e4e1a829e9c59927a31a3c11d85c8a79f090c62053cda6fe4df29e5c59726c14f260258218a78f1ef41b853c589064f0e00483fea7831a2428653bf8d56148a9dec5db0bf14eee2ec842aa7731a242e153b784c64ed62c5822ea767179421653b1a2b60ba29d7c5af00920ff29d6c31704614eae35686daa75316c497953a78b5e17229d2c7830e79432e18b82e88f3f1a04865478584320b3c3cf8784a747007405853a18a3247fa9cfc6d3273b1b5c2714cad886632b29c2c7470f8926ee0f189baa6670c346d1400d801a0b7271dc2b7043132ce32f8360993b14642144c4b80be008a60dc3b9077637ec1738587270a0ee41dd82e505ce161c2c783bd003a099c9c680451836312c88f8c7118ee0a1c17f83bb077a0edc633cae906722bb260dc3b907760b9c2c3938d1836312e88f8c6698370ee41dd82e505ce161c2c783bd003a099c3179333193a312c60d911f1919306e261911f07ba01141008c8118e209342e88c1b194e21942d8922e993b37ec6598e3b193a32b41dc83bb05ce161c88f4c9d87ba4e3468a804518da4d9464e8c7109564e746409333046a093460d8ca718ee011c43285b1050e1f4c8998218a73b4d5463382ff18da31c402283bd076e321c63b828707822bb29cdc5551309312e625859f0b3638ee64693651bb1312e1dc83bb189616749b38cb399664d9471d5399802a00740565397802a4e5600e80aaa727496c2415391808e1d2a9c7c4af0c62194a625c2d318954e361dc83bb25bd0b3614382cca7131a2c328538380d61d342e353778d1e17229bac2a9057e2c4a673c5af0b8d289e31d91ec8e9700ac1f7874b00d501160228ce7144d4dce3ef877ca6e30cfc1a88aa0a68b08cc99fc011041d4cbe1dc83bb077a09849b8825e99cf339c124932ea4c727fc1598a069c3f068c0934d9b8bb246526c9c68b02c5339e71b84148ea3037c39c87510145330e31d8105099e47b262bc4e707fd3146008801b0255312e1dc83bb1bbe4d9c6b84c478bca02541334c418c36171a022c5ab008930d693185c8905317444164045944e38dc1dc870107761c3c1de83b72402104c414822b045a4d14022801b0b1a16b434f82ed10ba35a46c98c35188e366c9c186351881311e266814d1991310624d83ff0fca1d040a68cc9099a4cfc6cd4829944e4804209870f1c6e074c27b849b0e02071411a88291882330c6108c5719ce318426584d126ea312c2ba8e1f184203ec2738c510b5e37ec61886350906200c3f083f908964dcc623850f181238562858c069bf70ee41dd936699cf16bc2cb86890b9220e441f8801106e33746188d151896139c07d8631090533762cb82f926ed330e9008829046a126c0248dfb029a339c67885af0b2e1a242e488390e760ffc2738cdd1a2a330c3198e14a70b447c6594dfba70a1c040e284cb09a24dd42ba814d009208d43878e3703a613dc1dd83b719ce33742d784e707fe1cec41c8dfb0d1e0d8466453858e021c3c70f538187fe120c669c7410fc931065138e3719a6310270fc2470d3d334e5138e37029a334a414d201082638dc89b9255099a4e244148e37048e05446c94e158b2e172441f8da1906e193a414c1c50e0215d40e687090a4a1c3c34b8e3703a613dc4148e231c2a139c9c287010e1e1a5c1dd83b71b4120a602487010e1e1a5c11a8e3703a613dc1dd83b70b5e20a470f84e707fe1cec41c8da11bf70ef41db85cb165a2f3c15a9380905316bc2cb86890b9220e439d882907fe112c27393731bf610649c5c50118254e260e287010aea073438485250e1e1a5c0e984f71882315c6308c5118961a249c3c4e7270b)))) (q (q (ReplayFast.packedGroup 6 0x31bc2ca8cd719420f8c9ff84a118ae21546e1c6890c9d33962ca8cd719420f8c24d84d5196e1a249ff8c5718eb21543274c578b6208042ca8c74967b02fc65f8cb10b2a335c65083e303aa1bfc3868c8518ae0cb463782010b6208ec59e8699196e1a2c9ff8ce509a632449a4883918eb20b441485cf18ea507464d4ce5967a32dc66b8ca1007e12845ca830d18fe040c096816303460bf46454b3d99ae32842b3856509aa1b5488a8c8b18fe0bbc1868b3d167611e459c48b983de44aa328c5af19ae32841f185670936139c2e188b910721cec40086511059315e2b48567245a32546428cbf196202fc38886ff0e1a31ec120862d0c36315c12491af0d3232dc3458a7a98af31ec2d7859519ae328460f8049279e20e439d8c56997f4f64a138c909053080c2ca8828905f1c1c37f882f281632fa670c2e9071932fe41780010aca15a46358cef19ca469421b8cda905f00049ef936518d5000600093dd105e4e1c00080bf1b86507465f85d1040616549c09177098a33841f1937b1bcd4e06a0b917788823342875c4c727e1370e2218ce4905f02fc9c38595000250742b2856921d64e0466b93a9278a34bc23e8dcf040609cc2e883e3105e45dc3f082850852109c00c858b236e370c27383ff22e201246828c3f049208ba9e2c441270d4ea6a0e844119ae1c1c0e78dcf0c6218d46f18d730daa0e2c6dd538ba336477a9c0d38121d7026437f87110c5a07642b181c70ad2104c8755387800233bc2b28569084e16149485385803a04929c0c4410886374a951ca110a022832675c103024932ee2d5920092c3159c2b28960800332ec00092a31c1a00fc10785ab19d54a8e9ef8cba800332ec00080bf0e221bfc2f4862d25464e0426a843b1c214e0621d8cd70132076437f8567038e15946fe8d531c22186c36a91af07b236d490983c11b32093407a8c4901be2582951c7110dfe17a431680bf000232ec66b92a3270210ec6fe8d53007e186c9c28dc909562b4a9c2c5ab07e94e069518cbb0002158c2b2827904f635240d185569c3338643ea52a3800232ec269843b08823722713c5b1008e08f410c496192aa258423c895a9baf176c1324cd789924fda65dc00119b6335c65d8099017e1bfc386817f19e610ec67794250d2e1a24262800309ce33820bfc4d10daa05fa66bccd71bae10346684de7883e134467986310d1230d26ebc43519b532ee21a8cd080030004713441f8ace15a42d885af197648b466b40018002375c20f8439017e384495186891bcd4a8e37f870d0d2d379ea118dfd0ac6159c2b2840d270e379a8c6d2a3089d19462bf857b278911f62b385690b6216bc682922d1b85107e0008dd7017e1bfc3868697231a37246f186890ca24e2c68293810b620804344859707c2143c6e7847d083e18bc2c39384a717378c344859707c2159c2b28569245a370c2d793810a1e373c1f591ab08fa35cc20f862f0b0e08149c2c82f0e7e172411a9288a703158c2b385652861194605f8de3096601f41f0870d0dfe1a5c2b38569187e009c3288d0513cb48b420a46519bc61a242cb85670aca08042d8823d008e172441c883f22661ce441b93a913ca13641f591ab08fa35cc31782d70ca1463621f80009c0f11cc2fc4beb8ace15a468e922d1bf1107e2b185670ad2107c5f9850117d511f62b3856527f900066eb80bf1c0238bc03e918d0002381c05f8e2f0b2e1bfc38694231c261a5c3448e3507c2158c2b385650ad2000c2738def245a103c6878c550402011c11e85c910721ce423e938a8007159c2b28569181210645f54001893638d40008003005e009c6e98c552846103c7098def0c62139c9c0518d9c0246347039235808248d28c6c43b1c5538d62b385690b6216bc687922d1bdd375e71391371bae38d4703515f8ace15a49168d0f0822011c62a50eb81ea11d271ac4391baf375c7004e2799ca10e466d4e198e7e170a703c4351ba5375e21f8dc89b7718f46bfc10305d533ae21a8ddc995716a460c4c5b8c7a457a60cc037041d2fde2b285692349030639d8801090612042be841907f102fe5fb8e27017e375c62d86d1018238d25fbc0bf1bae10c4a0340bf817e316c26b943c93cb15b42b18567116f2ff42808c028adb158c2b381ad8a1643aa0bfcd190ac6071c0e78565226e4fba05fcc5b017e375c0bf913719d505fe05f943b1bad02fe62d93f11c32127c62d817f017e00c49af8cea82ff316c2b18567038e073c2ce8e3526ca32ac3698dbb0da2389c0d6817f0ab3279428089e88a23012c2d983fc817f0fbc05f856318b64fc470c856517fe1444a018e268a23143ca0340bf8fa61bfc2b3870d0a02142c5fe869f066214042b3850b17fa15945fb88b70ad22f740f5880118b64fc470c83e3183215645b48e07090602fc31a8d7f231a33ac0a3811713ca50641c786d50756389c5df85110ada4e141e3541998b6071c0e781ab28071b44a0c518d98b6159c88a83592852297a703cc5b27e2386407b80fb19d600fc0954c5b98b6375ca0180c11c0e38d421a936519554576318876322b9316e2b28569287232ac8d28e07231a38d421b8e27285a50d42098c5aa31b15a42b2943919564694703918d0826316ca1994351c4d50e6a1c8e07087610e471a8e27284e50f6675943b8826053462d5439a82e4f7471a84430826) (q (ReplayFast.packedGroup 6 0x4576257915c8dd30adc37452af83da4aba027c1e1009d51062ee842ca713165c9c4543f8b36193a9c7c301271d4f3e2ca93ce968701645a150fb877a43ea9ecc4b728714f4e28493d8a71707bc9c54d938a62364a921c59924851a861dc86a0a6f316c49e952cd876a4de28e0c2cb2381145e06192cc82bf057c28b52b783de4adaa1ec2732879501e39a9190a70f04fca034b8387424e1a0fbc1f7170521a635a8868a68f1ca4436486587ba219242cc20310b11cce1db87328fa31c8c3e85121899e4d1a689c565224103060608d12a87b01ec2e88256a87712e41f754398b3e0fbaa1ac519085950ce940825e9c3f00fc70f52dd8d024b72a18c669062150b6044808522754b962b792e508a150a600e801501e20674055542582ce1492a11c70b0e0a192490b5419839207040d4540b80ae076aa03c2230659500e0f980c703b53ece25e84c31f654ffe2d88218a7fb191417553f98ad2032c0ed50bd87ce16f48cb50b3a16610f421990bca16742d421b90b2a7ef046c4f653efa7de046408b8b50a7df26c408d89d0a7cb079c0f58966a7b3141c27e8c0ca78b0b5418353c38bca02542a6842ca753182c2c8538b856e02ec97c925290df1c8c437538785824a5a9b0c0bd0bfa11429a4c0930a3e10b2998c08904c94c9e37e87050db148063928696a35714bc9295141941601a447a4d9382b6364a70ac1e50309364e0f281869a330b0416588fa9a2f0e9c9984d0d9c22507469f4d0b848e4a82637c63305b5000e0018c6f18ab05fc62a400380a2000c63785630ace071c0e785650a56342c2739137035227bc29e8537180d27be2b185670aca27bc29789f09a17000c637942b194200042098d0a800731bc2098c6f00a250ac32880031a17053462740038b4e346462a8651007a0fd45fb84e70826000c0a68c488007143c70a865f000531563288413029a3152684d38b07dd341652f84ff14c533fe31d849899f70b240734cf587ee1052637c05107ee10549a980c09853045c5184bfd8b52091c106441f8026083a060c5670aca33d46858c291a0a166420f849b01820fac8d58cfb17fa0fbc3ec88370ca2337468e90eb19fd0306686805109ce107c24d8c291a0a166467a8d0b081e03043e983ef17fb00c4328441f883e2ff46374cff8862343a20fcc291a0a33d420f4bfd985234142cc805107ee105420785630ad203bc23a86170ca22ff401883ef0faa1cfc2b685c29853104c6bb8c2899eb01441ef840f283a33d41018bf718de00045fe8cff27ba345c2ca85d11a12505c26884c51a3a343407d84e70c624c9c2414d09a7ba345c5fb8c6f0882341267fcbf718de00046878cff1a0a2fdc21f8c6e99ff104c0a68c2897fb201c5f5cbeb097212ec6f14beb8946201c24d93f10972373a403c5ab093648022d6c0432281107e21a8d0a80a31944028814d275101462088d0900a2160c124928880a31bfc38680531a120144403841f19fe19449a98beb0d3211f617f8d9280a3014c684805103aa1c34169847d06560924118447d80a634249a4865126a62fac17c8d0926a62fac2cb8d090c6611f43d2885526c1103e2d685b10b5e35dc9d48053081e194220fc053083d103e2d885af1aee4ea420785ad1a12092494493530b0e2fac17f830105f233fc5fe8806a6a7092499b4e35906210526bbc14d0ca12ff638881d91a1236c418b82e905ce006c1ba913b0465201e2b38569278911f618583171aee03e416d441f9a12092c02893ac881f16c42d7840f26a62faa207ce3527b216bc2d885770afa16b42b38565081e4f0c1f591ab17fa4fc4265863b083e11f424c803101ee006c1f791b70fa605346848c451aee1e949f2440f9c6a4f642d785b10afa16b49c3840f0ca11ea62808b68881f32fc0b1856301f605349d4840f1a124d2418583171aee0b6c3d488070906140432f8b6ca7cb4f949a453879c6a15dc2be847d270e4fbc26a841f01f600c41f787d31002120c281865f02c54fbe9c3847709b64f8e0898650a70f11f471a86510aee15f42b180fb00620fbc3e98801090614045b64e358b5e16c424d938717d64fc471a93c3093e11f29c3c4bb0ca138d624d85af0b624fc49e184a3093a000471a8d19270d4f6632885b10b5e053c67f53c59aee48b467d53c38ace15a4686922d1bd54ea62b38569188a48b461453538c961bfc386935299ff159c2b48d97245a33fa9c3c5670ad24f8a9c0c2a125fd4d2612591faa42711cc0575177a2661d22895c0470b921e0410c4de7840609a4143885899cb022413140c181821cec9e14cdb8e9e1fa265fc5630ace315e28593f89813139c6044bfd899e4fda597d3d9192120be18b82e68ca320bc3288b2f26ca33ba597c82f17fa2cbc6684bfd8ca22cf62d5911e965f20bc2b486510aca46942198cda905f20bc32881a10ac615942ab882f0ca2068401d8b2f223e02c42c18019236d2cbe26981a1082a03bc4b0d39723a519464178001017e1bfc3868c6b197e32c42ca8961192a4d7c65b93ff165e1a5c34486510c3631ea597d35f196e02fc4b08c9519ae328437f85670e1a1a5c34484e709422ff24b0cb3d197e32c466b8ca1017e1c440ec86ff0ace071c2b28569245a31bc6728c57196e46bc36a824d07b231ec31682a101ea186c909896105662cac5918479165d315e2b48567245a) (ReplayFast.packedGroup 6 0x312e2d486fd0e1639ac11a8247049a3f74759804718962a74a6980d928ee16a487c91390b265352a69ce6b049a3acc2d488fd01be526479b4c4b9cd609347598207048e08d42d490f92272534c62583cd290203647ee80470b265362625d4d31cd6081c12682470b1216142c1870b29b65174a4081c1038607cc1d6949f281e0d8430a832f05be115422c8375012e312aa6dd4d31cd6093475982471fba011c2d490f92272036411a85930e96126c2618fb9033e04a2a6cc0eb29ae3ee4261874aa9af1c4c388819f22a5534e735824d1d66091c7ee8047040e08d42d490f92272164ca698f3701be23aca6b835b29aa23faa6bc23521f25274a6294d58c9a1d2aa69d4af029a3ee29cac2e705d20e949ca54b9a97e058c30994b8a9a323ac1658a92a9831c1437e864d2982524647a82cb156d39ae2d490f90b061bf4385944b041247147dc8011006e3cdc75980df1cd652040fc9490a99f160c3829445275a0e32735c8d511d608dc17c8fdd275a41f214cc2991cd616a438586fd0d324c2c57354c18db252562aa80aea8bf09041218e9e9cd70a642d4944d071e160c38286fd066239ac126945f292a52040ee81f903f62afc57186d90e4648f63e8852b24795206a4094b183a203d2a4ad44d0532517c2c185a91cd6081c123949506b62b9c2c28583296252ae30a846d2943142c5715495853216a4a4f8abf15ce1c7404c8331289a0e3c38286fd0db214ac0d2899903c60f1c3e688270ee215bc0c38ae302b6151456f474d8e9a01aaa2fd49f15ce52942c185a91cd609341238a9d0b5653042d485ab0b0a160c38286fd0c2a0a14a4a864d29562b4a746c54f0db139ae54e944b1426082411c8243002200dc75b8e6b1d1a399214cd44d05325284a2f94cd806e01d4104545f8e1616a437e86992942531c2d585850b065334a67945f049e517437e94c70b521c2c34c85ab0b0e1614382861301920a5410e80f523aa07cc78983ad071a0ba4887801d0855533e10494a9002617045038a01068a11a4789842b221d53362d486fd2942531c2c385850b0600ec8e2824f28be117638286fd043a0a5436c81a5075a117405854c783f24642a54cac1058e2852a50c5a90e161bf434c94a92942531c8c881c103ea5334124832d261623fc0b1899b15520cd404e8f12a99b1bf42d585a929525284a6383db0e161a6412794cb08ea1154878868b221e3c4aa65c8ff02c652fc10e8aa9066a3a7c06f8f12a993184c23a54c78b521c2c37e86992616531656094c3859623faa50c70b0dfa1a64a508a1528f20f6ca5ac50b142152a62d486fd00764714a548249296a1c1437e94a30db206948ec54bb91d60d1447f54a98dfa16a48e2803b0b0e093ca5494b5a322066c05754a98e0a1bf4a51821d052a1b640d280a9075a117600e808719c10a66a2685850b060a6412694a9079a52d4a5d81b101ea117430a54bb85320d541ad824d048e0cc42d485ab0b0a160ca5d8615297e5306344845521e152fe47f94bd856e2a32a5dc5a90b560a14309949526a21a24a5cc38f11fe2aa456681330ac20eac1d3899b29362aca2a8c55108e952de53e82b711d552d6a2694a9294a0a641038247296716142c1945f29631614a39933101120e9405854af833e4e5409254a9a89a0a6412682470b5216ac2c285830e1652a4a4f94af28be503ea3980c901ea0d840e081f3281e0cbaa57c7050dfa528c1428613292a52b416588eb11fe1934a5588f4a95b528c30987050dfa2a4c560864d156e52ae36c854f08e952a6a268299040e091c2c28583293e5294a2f94a78b121614388947301924cc404480b103364c0c8918360a94b16a4a4c54a3a9460adc15a88f0a9472a0c16588e8a9331c1437e86d929270694057512b8212126214fcfe11d6e16c489542998b52160c8e28209002200dca4983cd053208bc8e694988533527c2d491c50412004401b9493079a005400985870b0a1c1437e870b03621b641d583a704ca0bac14c928103a20cbc1b142998c261c4c38287110dfa1c2c14c829f063a460c0b9854508e9528616485c111fd527e2d4949d8dfa1c2c34b549b822e036aa4cc5850b0618544ff82b711aa525e06580f4a39b090c8e65495a1c63f8479d8eb70472037c8bb54938dfa1c2ca48c69706cd3a3617c93ad1d19523e077824ea91b050ca45c21d065952261a58a92a90f046c4c8548588aa4542a41c2c9118152062c285830e26517407a93f901921852a3fc50b132d51f615f82bb14a151e6a3c88f1058e2352a3dc50b11f551e616482cb140d51de34b8ae6a8eb3f7c11b8eb4a8e7032414d546fa8de51c61a1835102c551be5ed834b16b151b61a18a9ca8d70acc545546985820aac58a546794f60b045295465852a1852a31cac10686058a78ccf1908663c5aa2bd4572171518604480aca8bf11a430a545d837e072c07a50f1a1c643c421a8f3aa8b716142c1845523ce472630a91c90855516608382e8a8af3c7c21a90c0a8ab1c1437e86daa2ef00ac0238e2722ee01aaa29c1f3034d45960449164a8a311548ca544f8062130c31991eaa89b1c1437e85a90db551162c285832889512e01f8208a89307cc07a4c6f81f231baa23c2c5157d38ee02387d30fba1f54899874f0e7e38eaa22c295045e00641315443852a0982176c5870b060c5c9d6801b05d9))) (q (ReplayFast.packedGroup 6 0x58ca5f899b022e0d2419a948b15510d2684a8f81295e173a14cc209238a312c00a803f006e0a647a08e6d11aa23041a481171f010b5e038823f048216a42d5944d05ae3b6478182071d160d2c84a85cf069642bc326861d0e0a1bf40788cf501d64584a6b82b51f022a1c08b939b0db13a2e38586fd0d3252dc5499095056a3a2c53e4f038412471401f803705320d2c74e814d1f013b662d4870b0dfa1a642d594a91582081c15a8a8d0e161bf434c816315820d0c84a8e8b8b9e33d62c380ef08ba093a16bc5a90e161bf434c85ab298a53441a5909505ae173e2208f1085af1c2c37e8699298a53048574071847e0904a268cf500e2173c1268207048e0f3410ad4b3290101c62e7835506b6081c12683310b5216aca5c80711d6a3aa42c38215200a52bc9ca8e6305f23a2a10ac50b15361424961854f152d01c619883cd0b9e0d6c1aa94b9040e093412382350b0a160c7ed900b00e21854285821508ca23ea10ac2b708ca2a22038c2850c26142c284807111ea4d1c47d4071829a16a42c3858501be018c0328f39225e3b6476483dd27b2080403887d31e0644cc10a843305ae3cb439c80790855402e2d585850b0652bc80585ab0b0a184c7efc14d1f3a10cc8ca8fa89fb7142c2848a9b268e2a5a67ad44d047e09042e78207049a091c30e85a90b5616142c18cf51d5247247ed86851fbe4e1c15a9005294e4d729c3c33122c240127edc6fd0e163f6a8e4ceb51d525344a4e94c5298240162208e549d5b068c0944cf5a00a51342d4823f0482173c123824d040e33d43428fdf066218741c785850b061c2c8e482b503d20f1c3e687711d5a503c9aec61508da4b6e2858a889d5b0e3c38286fd0132529c36c852b034a3ab44c251c98d0a0cc42c285830e164584a07861508da461e2858abca2c30e3c38286fd013239d44c686d903be045c295818b0eda1dac3d78821061215bc3268abd0a9e2ada802d44d0b5208fc12085cf048e09341038cf50d0a3f7c30e85ab200941f6044829aa00b1a14198838f0e160d8480282cb03d20f1c3e487af029a0c0c169832f0286140c47b50058d0a23c406f9005295a3ce2802d4af200a046c08b9491131a06942715005a9823eea7efc70b29a22a4c15a8fcb14f933d62e78207049a091c2d486fd0e1633d47edc6970e162b0415a8a8d1f97529ca0747e781b216a42c987e727223f7a73ac1a5264d33d637e870b0d2e53122e7c5a90b0e512c10491c50022005401b82990b9e0f3467a8e751e833ad473182f91cd63a2a73ac5870b5247141048015006e0a64736948111aa0ac447486131cea193447a934708e939d62d487e708823ce2736c0df0f4639ae1d382ea99eb0a642c383cd2902312c1ab884785d2211c7458eb505f2398a625d2db11fd211e2c3858304620ba43d180df11aa08dca3a8f4105f23f2a3d1cf391d920be478145cf841200dc00a8011238a1c2ca3c835d28ba52040e081f3075a533c197916128e60b4616882b5058e27fa168ca0705622a0a14cca01058e0ac41648a9314fa06c44754241847e51341c7861b053209042d585a90c361c2c37e869915ce2a741a585cf05a2186c1a587a311fa1a2403a8ea08f47186c1a5871d03d20f1c2fd82b31516184c56580bd0d121f343e18e6b2131173e30d82d10e3a07a41e387c90f5e1a240a68308848316a438586fd0d322b9c50982410b9e23f4a638abf0e3a08e41c781e9078e1f243d787b706262a9c3d182d3153a1a2418247a3a2c61e162818ad88b9f0b14168cabf07b6528214cc23f0c3616a42d5944d0b0a164c38286fd06622a746258235048e093467a83bf079a0d6c1aa8ae705320364a4082d10f46210c42387851cda193456985f30db20e9c2e785d10a924cc48c38e749cdb39b43d0c5b10b8d1e1630d83bf05a21e8c42388430f421f6c54e85850b261c1437e87850c9a2b4c43285f30db20e9c2e785d10a924cc48c390048f0b186c2c285930f0a21942e3843d0936046c2d88fdb26ba3d1214cc61b154e04cc54e85a90b5641f4a4c861b0e0a1bf42858ae3053245ae3268e8d15a541f630d88fd153a16a42d5838f01be529483e864d15a64d1c1d583a715c62664558855b293541f62c285831e523cc422a91512391402e30a8459082933d611f861b289a16a4625824d157e527457382470b0a160c3858cf51fae503ca554fd786620e3c55f8ae70e3a07a41e387cd0ee22a7438286fd01321b6429581a513323ab608b818a99eb0cc41c7861b0b5616a4625824d293a2b9c38e81e9078e1f343e185fb11fa0acc545861319ea2b2a735c433089d33d605e8cf508a11e167eb85b1008e1e14142828719ca402a625c61b0b5216ac5098209238a090c01b949f15ce1a2414cce5908823ab211fc5a9289a1bf4385829918961a64856823f15ce0d2c54e423f989642b42d4870b0dfa1a6487c85890b0e16142c1823f040e39aca6394b705e60bfc83e8fb9020635fc98f82e922c20ddc8b59387248a008c30a8455012d52de0b18351152539ae2d490f90e161bf434c823f215a161c73594d323220704a6a832d0492532c10e834b296d5356a6a82f305fe41f40388fb8a9ab058c19f8a8ea9a75344a628345295939ae38586fd0d3239ac8c8947783ea02ba735d0f929a25304a62423fa15a082401f80371f723acc17f823f1401) (q (ReplayFast.packedGroup 6 0x3f2c985868904f23c4222ec21500e2513437e845d1daa4644a6381c128be093c37e870b0b521a64a0f90b12886530410e92e90696520659a82a912d1510e16182ab122a0874489834b12012456a21833f06962452a21c92d066a058aa0fc5850b061c4c3858295283e510aa2fd45f1da951a647382c314f5517e37e94c7235a184c1ed84749dab3b5412785850b061c4c37e870b0b521a64a2f9481038207cc1d694cf28d242c4a0fc375283e098aa67c21d052a4754858545fa6ea087414a8fd128fa42c4a22d445057e0ccc495544597b60cdc5c550b1a9a63c4c1358ffa9fa34dd430982c10586249448b8945066e3f2c326893b16ca11d27e5cf1504f242c276ac86b290207ec589828501b20e3c37e870b0b5616a434c9467299e517c7e594451fa209e47258ed51e223c248e791769f9721aca4081fb1f96534e13c826d1dc5533e16082bd0a16293a22ec2150dfa1174a3bd191298e51daa65c8c3022e2402a60d4c102c60cfc5a054c186960cd45cd54b785860af446e445d842a01c4a2691c5049e161c2c285830b5200ec22e861508d24dd69ba82c105860aac4835469a8d252dc9c8546985820aaca3454b7a96e0a9c1a28b34a96f0d2c5ed5469a8d20d2c576545f86a60d445284fcba15a517c7e554b380b208c27e8d0ad1d3e425c8e691771fa1519ea3382b9057a2f6aa57c08b015952b64b482bf17b50856a548214a917529c60251ada9160b0c15582bd11ad21ae8d6886b05820b0c46d54ab819a02b2a54c24d23692c4e58982c105560af450e549fa94e30142838c16a6bb2f642838bc6a50f05c41c6507d8a1629ea7e5c7050dfa294453b87d10e4607c43e688270ade14ac29c928714c92c4e5898a51054e288a746c05d045d2eee0568781819a41f23aeca650576255214fc5b11c4e1e042e34215a89a16142c186fd0e1616ac2d4829f082a1a5c22c86150eba0f340d8803b238a091c10a475d9f960d9a14fc29f289a16a403886fd0e1652a423286970eba25a43fb8b658e0a1bf474647f78a1225523aec5ab082a0fdc2d4870b0dfa1a5c2c283310bf6527c5dd83cd06aa4b0c3ae87f7268e14245c98be3026602f422887f90f6e50c416a83a717551fde96186fd0bf62d945a08561017a11440f383b302661ffc3bc850916de45ec2a189b902b62dea3aec38f02c62fd40f380bd08a20eac2a293470fee27f460a8c050ed61d725ddc2bf07ee1c1437e85fb28fa2f6c5dd80bd08a21fe43d7935d1d1a2f129aec38f26b9527e15d838f235a28cc52d949f079a02f422887f70ed60eac2a29347130229cc53281e10eb9527e10491c5002610aca4f54a98b56105422c8474a94f142c2848c00a93f027c790423f839608fc14d548ba91623941528910a9170aa415d8a22a5d324841548af486ef0ddc17552e7a5ce074497452e78e261c4438581db25ce0cbaa3ecb5928b70afc490540f97ae0a9c598539196b20a9c57a5375a6ea250c153891096270ae41528b12a35b51f443588e4853f51342d485ab00e24e441238207293e522c1e68215294e0af415582c30b2652a414f934707560e9c057812928b646b446585f1022e503a8d6c64d0be243c214fc5f1053e4d1c4ab84b71d5646b41d58128853f0a7c87c54a982c614249a3891aa94f0aac16194c91226142c48754a5923e526e2858162a91701c4a4f85a9291611c416182c10e0a1bf448b89450db2154c2a78129270e24eaa45d44d00e2527c9c882ab05860b04a458fcb28d252662858b10a91725142858940a8eb17c4a07c0a11d954e6e16a94309f97081c123870b1f954e567ce8fb31f754e4615e82ab0586512c10491c50022527c1b383cd2902235c30988e70e3223641e685a90b560e3c2c4858306c64e1c46e8f2b09c6476c295855111c222fc0ad81df022e06143b588210ade4d1c4715387823619347dd936d8c363ef29aec11b0c9a0c2291ec50b15cd472637e870b0d3d45ae20884f6a2c300449b651358a0e2b4a857c65d0d2d402e56990058a0e2b8a7efc13b05d53f6e1a18a069faf0d2c5004f4191f60b245084f039e06142c2818ad69e072b9456dc50115b53b6615b947a9d6b282c745c2c911e9173e2e782b1059223a2736d347025133d601c94ae908f0ac453e47e7a26a086230ec7870fbe45c22e7c8d5056e27fa1a4c43b089d0a6604381930161090656082b5151908fe1bd8091250101c6a2686fd0e1616a41208071047e0a6434c83db05af528457342998b522a741e6829915ce173c11a8247049a081c1a485a9153a0b5ca4085a91d6a1f9c075811b29ae3eea1a4ca9d11fa52641a442d785ae52822e7c5a9153a0f3414c8ae7142608248e28037290223f41578a8b0c2601a475a82d708e90a662d4858706b60d5ca258209238a004400a80372902211a11fc071048216a4a26838f0e0a1bf43858abf153a08fc34c8ae7068a1c7485782d715c61b640f8923c847f01c4a26823f048216a42d5949f06ce09341038ae706622afc14c8fd7290207eca50429991fa0acc5458613071e1c740f483c70f9a1d7c54e82990693142c57182d71e72037c75a42d78e0a1bf48b5429991fa2b2c05e8585013252bc7ef80e080e3090411f85a90b5651342c386fd0e1601c434c82d707b64644a6381c103ea0a6410383490c3a0d2c84a80af0b9d18762858a9a8693) (ReplayFast.packedGroup 6 0xb64237860902922cca16cc0dd01020aa4038860905b211bc57942d9a37e037404082a911ae02bc04f815780e2182416c80710bee0d2c30485870e0a1bf41d1811702ae0c4c1d385a90db214ac0c4876d0f5e0c0c237889795fa0b5458343138e0a1bf476086df0db6135409442d988de269a06ec0810552235c038850b237e0b6406e814902c503760f382a90c0e18241d1811701ba026c46c92d90a7a038492e818881bb045c30386090bf6018406e80df11b22c6c29e81890ed21fd422883f70a0e10541f88b2485b318240a489aa810346fc46b88db015e01c404081491336142c237899682931bf438588ee810301c40a4808108de2a6a040c6fd0e16020423788ef15c9020608b81e70176181c2c3834b013a11bc56485f702ae2a940998081253e0382040c09d03ce02ec03280630101055e37e870b06aa0f548c88ebf074e07046bf832a8103287444b8899022e164c38286fd0bf602043b4818b0a120e3c56886630db5020633481330ac20d2c1da87b30fea1d1c18983112596114404081570b660b6420d921a943b14ac29f93270cc62b420a4c6fd0e16052428588ef02c5052608b850b11b2079c05d80710c0e1c14566809d0a7a052407087570eb21fd43b592cb0a2e060c20b8ae102aa53c42a48526829305240a880710bee156c38286fd29e2198c36d838f074e036c55948ef86b61a7a46dc8d700e218242378a890a162a3446cc65d2a35235e038860911b20ae647788d711b60ae4152890691b723c415688e891af23bc46a88d7054e236a477c8ef05760b141578a8291df498c15f82a9143923b60a1832e91b301c4304846f11da236430488ef05760a944878347150a46fc4614a8583d61bf438583a3022e028429e818b0eda1dac3d78821061215bc325871b2a8d23be30491bf0dfa1c2c47788bf11c654a429e83a3022e02840c5876b104215bc38d90af11cd23be37e870b055225b45109529013e14f41d1811703161dac410856f0e3642bc51248eda37e01c4304953f2a96550c23795410c0e1c1437e85fb2a76045c54288f311d2030c1da853d11da552436d48ed83d6156c1c783a711de056470a87690fea1d1c2288133026a0fdca7188ec950b01c4304953f2a76045c0f586070e0a1bf41578069150a02f429e809d01c21d64aa4876b0db60e3c0c5554ba37e01c4aa1846f142218244ff88d52a7e16142c187050dfa02bc4b58117013a552436d83a704120984008803f1d7608bc1438eb8aa93197433194f091b3236415d82a51201236646c82a9142d551e34b8912aa8b027c45f55438c5201c2aa0c8fb055e2a22a9fc8eb14020abc53e553d942a23fc1578a8caa7723041578984aa5b54b453b527ba33249ea940c781250123464688980aa7354eca9c89b8aa77045c08c8b6eaa73046c4f55487aa72521c4c35539822e046454b553795ca0cfc552551f8a16547aa9ac6690e320e3c98883a712654c461d99310a43f487c2b75533a9022b9aa8fd51f15c554c615582c3120154be1ab869891a3266415d88d0aa5b259415d8ae2aa57238c1618a10aa5307ac0f388e2a8d3312c15e9468aa4f29ec1528b34aa4b142c4f455238a0229ba66dc0492696336c035539baa460aa457f939b1611548e4958935273704cc9cd552194f60aec4b44fdf9fbe3f42a8fc96505522cc2a8ec8d1055226a2a8dc6fd0e160d6c34c54bfa97e546615582c31225545e15582c312055456a8a82c3056e2a22a8ac90f055623ea9e4c6d72585187630e93c8a7ef045c9fb55138a1629daa88c1bf0a49543e2858bd6aa1b0d4419c8b9aaa17153c27154a3a6ea528aa84c13d092d541e28594c4aa0b07241975503826650c293dc1e5073649ea0b5c5270a4605ac8f652578a7a495aa80c72324ad53fe2998bd080e3169403854d9a6ea528c47e946ba8d62afa168d4d916260b4455f82ad151553f61d189d6a9f7045c0c44bfb8a022feaa7cc74d19cd53de8a58144a9af00e4a6b54f58e261c44385832f29e70dfc0ed54f18a0e142c56a54ef88021852a76c50b15812a3e1a18339151d443e8878f131e1210cc78654eb957a53a615a8a88a9cf0d445414d0182e205a424b483d9a0220f2a72c1430659538e96e88f6a9c32ad416588f2a9bf52fc76cced925b5537638286fd07521b7a894d12901c14f262d993c8a1bf43b479b843521bd536ea5a8a1486ef042c1bb54d996260b4450954c18e0a1bf436f54838a16266aa3ec4fd15b151e6569850515cd06ce408815e831306240d9818aa8ef1424569544d8a564b0aa23cec90c363b2aa0fc50b14293f467e88a329fbf2a7415d89209fa3280416188d88b9f173c15e94828b9f22fc161896a88bb46b42e78a1311fa0abc545421590d651e4509944711f901c6038821508ba507c7e886fd23220704a6383db0e1616a41248699065a3f7c48a841109ee3b549be82c32887305c973c501181d245648a82c329813f7e37e94769fa301c4a21944d042a1174a0f80750e161bf42d48699049200dc9ba823f1fbe51147e894da9fbf16242c3870b109a0cb49738fdf06515116a6c944528f9536e76a94aca9b30b0416194ab29ab249419b8916a88701c422e9443283d534e16082c31275533ea5694ab85820b0c4a2544380ea510aa2fc16900d9510e1249375006652ac01994610535507e8da845c9dab))))) (q (q (q (ReplayFast.packedGroup 6 0x528c22e814911f21ccc04086fd0c2e528c0fe886c91f30204a6f489d8c1e4ea2399c0810c2e1174a518733113a22542839514913b02043998509297d1cce54382b711e90db62388ae281030204038836d0c12227479a86fd0e1653ec304873315c6227479a87850e16122427a81c1268d1cce304889d1e6a1ccc477c65929391cce304923c86db18240408ad3010218241b6870b00e2227479a86fd2a810db630480810a122b9a040c08108e21ccc040836d112a01c4308860d290623ba47bcf830c363e0244ac1fd261d0db6040847106d91bde9948b6486db0db4a6280710c221834477861329c20204284850329221bf48bd80af298a1c642fd870b1132534444a88f111ee23040f4948909120e7c1fb84f5078e07043e685750f86150c37b489585962ae44c692630912045c04e836109ea3afc09e91d28ff7047404e8ecc86db02048e181fd0e661de41ed8331297214241b6934711e90db604091c303fa1ccc3bc83db066252e4284861306da4d1c561436d81021ccc0fe87790ac24d1c28491c307b60cc41b68133071e46fc1d38991290e036c55646f7a6c2113420c88f886db142455140818c1a184403886fd0e162254a4695411e062254572870b00e218443068733291a0db455e8d19252a2a94334813306a207a403a80c90e420ebc3098ac90ac21c142fd850915a2522424483f709ea07240e080f528a214a456e8419089a1fe43ff87fb0f6e1f3c37b8311078e1a94169838f01014a5610e884ca01708741ac824e91df21d416588919122164244ac8ef0c1a1844038870b112a550a477cf0306da1ccc306861100e21c2ca8380c900ea53c444a8591091213d40e088ee99734dc465c48efa23e03d2426c143065e456c1f5c3eb0c8e16421b6c6fd0e661c2c477836d1e051de61aa9295043a21321b6c73302920db4385873320161bf4038954715ca53c4a44848909ea07040e8919107b20cc4a5c807503621034a6b954a86db1a1403887332a8e1c2c80586fd0c2655242858ac9154a54dc1b688fb03f2032403a83d90362535c2848ad129121224206954a86db19a409983b30ac21c6438285fb017a079c9b087f90ffe1fec3db87790dee50c40aa836d05a62abc1d38388aa97136c36a84deaa9301c4aa3870b07ee5524a44850915a155261fb80712a8e1c2ca4494f0aa8f1834308948d0a16227c2c8548d91361642805c3552919224e0ca80b08e671824449821508e2182403886fd0e161ccc805889d15c63cd428594fbaa362b9a805c733112601c437e870b201653ec1638891157a3cd4285951b158153ee37e870b142253eca0f865906ba1a6a805c8930e6601c480582c711222af479a92632a13140455c500b8e6601c4a7d926325451cce304900b2a12224c163873315793ad6205841491273ad423888931d6a1bf4038870b2a8e2254a8d8f34912b0fac1f3889b09e2140444a55478dfa531c03883631e064b748ad83e709123cd2449c89308e23ad2449c0710c1a1844a9f88931136550a449c5072a7e01c444986110c1a550ea418590aa83195c34b553faa7614242838ae4aa7753c4568550994223d062838a0a9d6b3d040fe93471d6a5424a41c65729393ad63048eb50a12312a7a0d5090dfa1c2ca418f412a37196434b54e38a022b627a0c60929c63d02a84c6090c1a184403894fb10ea0b2444e8f3490eb21d42c854fb91163cd2a71c6090a16312aa44c48909e1520e3048f410a0e3ad2988c6090c1a01c42fc53058b22498e244915a9e833d045714c4b98962b9a75aceb515a5497647f82b31519055e0ab88fa9623235c1548b10a4af2bb4154891690bf035c0ed469183e20e7c92b41b785aa19a418286910f5606dc92e4691860a1eac3d687bb10be0dc43728690a4bb1ecca184a25944a0aec1528912944b289415488e6a4375504508511d91ea0abc50550b187521b6a857c4f72a1213c27f8c08d04c53b860af89230a2d2a1608b9482943b046c4bc49038f7a1dda46dc0a129f523663db831091330d44a44408187122aba038c08108e601c2189c50912750206040846f00e10206189808100e2226430488d70dfa1c2c46c82a70a1642bc48948d98dfa1c2c28590af1289235e4a082a7121d226637e870b11f6142c85788fe8edb0aa45764313810201c430486fd0e160c4c3b682bf055242bc58a476d8626020403886090dfa1c2c3b682b3215e2b023b6c6fd0e1642bc54647338a0e2ada189c08100e2182418982bf05525262189c08100e21824285815685b3153493c4157957a0acc544408191ae05240ab816300e211bc0ab80810a16247a0abc2d900e2235c0a4815701021ccc23791bf12ce4f9405788d301420e8c08b853d03121da43b585f706260e9c3dd8821126e15bc12981590dca0dca399c07108de46fc1a582d902ae020446b80710c12161437e870b015e1ccc1aa83d523220704195876d06ea09823b6c5a521611cce05786090b0e161428588cf125202841d181170bee0c4c1d3826105ce24cc12982d51dc10b6603888d70292020447f846f28f5055e8df807111ae020430488e905b24c143b6873306b6244c2b58901015e055a3b6c0710c12240c48088e90b0e161437e827904d60284461911d04c2241417382d50c523fc216cc609121e142c0a4891281bb1574988408181020aa446b807101ba) (ReplayFast.packedGroup 6 0x25545d58be30ac2447243ac509172521ce1a586090c26020403887050dfa22ec4fc8bf112ca2e5c79a81170746158409980db175e0e9c1ec81bf23de18f4a414871803e113430480812a5a07f49a3850902911d7608b811b137d00862a792c2803f1bf400f94c700e222f4010801e8cd3046451640218dfa4dc4010415f8a0629aa010c0710415007e00f875d0ef21134309802110e20ecc33491c301021c6416186130bf61424961852b03fa4d1c1d38545128e24c40af895090e307f404082c3268e1424493402181020b0c37e85fb0e16252c494891f0ac214249bf8953091213d40e481c107b254d44af85492309007e30480711e6a46fc00b807101020b0c43c8021003e21c40548125022e4ea405094468ebb020416182bd089a182403888732a563cd41ed836301020b0c15e85090a06052493188de891f00ec8aa444d90ea1d74304860d0c220204038870b089a142c5ed946711a254340b18723073a1f443e6882703d615bc280853d0a5e303c4fe848f1829234694a92e6911b223413b82691ff522367fa826d211521f688c8ede889b21d422686090dfa531c285887d00ea0d8c20892dd25cd21f62268071111921d6285808105821824306861100e21c2c43e946711a2475404082c110fa142c38580710c2218343ae844d0c12519c3098bbd11a201d4064870506c223bc4ec81f301ea51449d482d90be221d45ea48ef82c602041608071022e141c5e3865b29e2538436b929111ed234694a8501179d21f637e844d298e142c3ae807110fa22f61b188b580ea223688f81b090fb1bf404082bd26e2141c2808a6724c629ba43ac4192145113630480810dfa21d4226850b295a54848c883d50ef207d44fe8969173604cc1c794ad0ab624540b1811701b60e9c5d948758eba156c304808100e21bf41988875089a142ca568969173604cc0b191bf13fa0e8c08b80db17660e9c1ec81bf23de18f4a78444d90ea1d742b5861301021c1437e85fb0e160b0c38f850b2956253449694a503d64df428389570912522427a83f7039207041ec844d0ade14ac8c289630a6246fc469444d871e207c3dd87f5089a105c294896325c60e9c49b46498c9213d409e82e490eb21d430480810ef2142ca6748758102182428582408ebb1d7443a80711e6a0f941f38075082921d6304808100e23cd428588bd058621fa436c86d116a0afc43e486d85820b0c43d475d8c1202040388f350a1622f415e888c8b9f3f4415e8fde855f173c4684241a8d254820a4d4b70eb902061208473010221b415781490dfa1c2ca8d88748103090423988ef010221b412082af0292055e237815691df0904239808110da0abc0a4850715b5224619a8aa090eb0904302860300e221d444842af848211cc1208081055e11bc90d42af84820abc040886d0a0e23bc47c53c5807202c292ec7c30f99090612087b110d9090692e824115a609042389004a4bb0904569886d0102117447e946b112a401270ac1e3073e0f1a689d3d70aad226e08b816290db21b444d824108de2b9a447c58d0b1e1852436c89b10da11bc4474b658cb618a45b2488f84820204a35883588e223f20afc56102be1a9441a48758c0a180c040807110ea485c159888e95b72adc54382b311e921b644d86fd03fa21b456d42af80e2180c302887501020abc6894adb913611bc56d4d1380e2485a56dc24128ed123e2478d12913f227c4c383951521227e1cf83911315226e44f889b048211cc573489f9136142c120847315c5226e040889b113e2a1692e8ac0913f142c0ab489b8482020403886fd2a7e226ca9e8ae7113e23fc57292171c2a46440fa8adb02c62aa419a8a8495b7498c56d4e1586620d548df8a85955204cc0b18ae50ab62a144cd911d15660e9c37e83d9037e070470a511d8732036a70ac7050e160e248b984f51e05226ea9f80810a1623ec90d911d0dfa46440e0824115c601c444d92170e16140c70a8ad6a23b46fc1aa8aa502662a6c198824115c6181c564856100e2226c90b8997022e44741c780db074e2aba88ec6fd0e160f640e08f031c2b122427a4d19a57a0fdca44488b837e0f62157c88f055e222a47cd11d150d1cce119824e84831ccc23882410f62020447c94eb0a0e524247cc73308e202041208733262a531404082410e664c5428388f90f631c2c3b3c65f24010a2638286fd0aaa196c36c42418e66020414482410a1611c4a754289851211c43994289a37e54fc37e873303f20f641c794c70662346430b808100e21d9c5468ae513362aa41da855b03d604cc0b18117074e2acc0ac82d51c2a538432593c50f621eac0de87b305120c3a70ac1590a56152470a8ae10ed21eec97147678dfa1ccc0fc83d9071e531c1988d190102142c5448997154a2a6c0ef8133022e0e9c557815905aa50c43dc87710ece4b340c081531592026403094969a331bf4a6f87331a3254de0fd886c9a33020468c82410a1653aaa83c075049d53ee2ef8ce4a9e31c1437e9482a9af462c8ad4d1981021bf439993711a32142ca6b54e1a7524c9aa6fc08129be09042849490906b204c41a54df8e66020437e937129e2535e23894c594220ac454454b9856a2612a48ca87056a2adaa46ca93056a29f2a41c6db275317542fc537186aa531a68cca8d0562285247cca870562282a399c6170102)) (q (ReplayFast.packedGroup 6 0x275a452c71b0e3a2f5a02fc0c700bd22862d793ce912f543467e42678bbe099a449c4df0aad21fe00e82ea90f70704a5847fb8b061fea43cc2f520c521de8468f7505f2417243ac1df13a921ce59682b5179d0dce1b98b2890db3cac2da841483170e7c70a88a903151fee2c286148fef078c1cf88ad1c291fce1cf8391133d1f063e089b9072a2d2a3e0c39f0722272a3d6c5dd08550fae60b8bd9056a2cca1b9cc0b056a2f2a042c087010a076a1b7c0110026035a189c08711250b8e2ef8262854b0b54963418781ea032416840db8122076a00fc31301021eb4152818701b6007c37e836f05a228cc53d81f907b246fc1d382e3071e260452281df022e094c0ac80a103021da43dd83730d4a4afc539436f862602043d682a7030e0dbc8df8bdb062a543a1b7c31301021eb415381870fe61fdc3f983130f5a061c06d80810dfa07e41ec937107d60e9c1c789fd17362ecc0b181df0266094c0ac82d506de1f0423492cd17e91fdea878bda8fe711c406d47b9869628aa324c50b0c911eb60c3801f06262cd406d80810f5a1ee401082e28f731bf42859537281d1eb61898187003e2cd42848b22862711cc06dc01f010201c406d937509120c4c3d682bf0f721ef62858b108f732bb445092170f720c544d047b9813e05d41d18117015e2d940948b0d1d8219343fd853f0daa3b1a3d6c3130102007c06d848926ea01c448387ad0a16235a3d6c35103d21c7443b921712020e741e387cd0ee21eb418a88c28f5b045c05088db030214ac29b853f02aa24348c289088627020400f80db09124dd403882a9054e142c4a0887b242e2d9418944898912244c15f8b1489130aa4153894481b7061c00f80810dfa17ec38591bf091254cc30387ad27ca058c3dc89ab12262c6c599809b0746045c96c856101b6501c1ea81c1074e2c2c1d8815903021da43fa874708a204d409983f7165a2c048b1918b09f1036e48986071636158437e8081144a058c8df89ab022e0e8c03888a7242e1c141988355160204cc06d850716162c941d3865b0c521b6a3dcc07109120204154801f030e54cc43f92170f5a46fc46983a30c0e25344b385fb0e16141c4ab853d11b61da49be87f51a311eb600f8187091211bca994489a37e0b8c8e1801f074e02040c383db071e11bc198845d25d254741aa81df022e4e6c3dc87b50ee21ef424482a9126a24ac129815905aa0dba244cb091222056404d818085c70b8c23983ea85c70fac303860301020b8c154801f0a16252c2b080c3123e46fc04082a9119e077c15288e3076a0d2c08b83a309120e9c144893304a605643d68355125204cc16a81bd0f820dba3d6c07125223d22244d1bf119e0e8c08b83b50e0a1bf41ea83d906aa06fc4948489051224cc12982d51e964b7c7f64489925204cc1a581df071647bc131809505a645cc294950312be1ee40ad81bc87d746fc04082e3054a061c00f86fd2a3e531c5b88331071e0e9c2858a7713f22dfc5d7937104a605645cb82d52a064c4c1b742e3a37e061c00f808100e2142c59888a5134e2bcc30186070c0a16441a583a3022e2c642b083eb15fa04cc171890f16e20e9c44b943106071ed43d6830285c746fc4d38af3022e02041d187050dfa026c88e8b07074e0f640df91ef07160b8c13180890026049476043eb803e142c0c38b310c0e2bcc04080710c0a180c37e870b07d6243c9b8820a87d72c642b091bf134e045c1d1834b057628841aa919107aa07041d3832b160e0fac06d813522b62ca20c3c01f030e11c424446f784da3ba2244c08105820aac00f848929322c52244c01f030e02041558b71237e0e9c244816313562c2c08b81590dee11c459946f78e3e14f405091468913007c0c38471003e061c5b883a7071e1bf4a638331237e0204155848926e2142c57989a7160e2bf444b811703be056409994310f721dc405081808913007c04082bd0556142c510444d8a162c82144c5df04c1061e04082c30556185ca5194bf0a16545428492c30a9e242200fc6f708e2122400f844d0c1202040388bd70c12305c1a8871d03d2182445d8f350fe64ca4a78838f078e1f343b893a905124c9c4fc852b0a9202840c3815b18211fce30494a68def18242448081003e52b422688710102182443680710dee020430487f3057e1fda3f9c6090fe521c65eb82bf12c91fce2848bc48913122423880810582007c22686090c2601c44598bb91e6a4c444389329051253c499389d5071e14ac2a481df17a2056c20c85f10142061c3f9844690e30204160801f089a21c2244c08105860b0400f844d0c1201c4436894109121bde9d486f690e32f64324c5091785122600f808105820b0c18994aa803f46fc304844d003e122460b83db2386184c5fa8561010227f43248609089a11c460b4649866225a412087791736058c0998117074e44745d94489a37e12242388489003e020415e844d14f201c445a448981020b0c00f844d0c1201c44b388d32386058c08b92c30a9e3ab446993a9015e51d200fd1bf10e211c437e887103f20f6400f844d0c1201c4382870b11763cd41d38503181621cc994926309121922439c609003e529a438c01f089a18244388b7f03fa4d1c2848b6e90e3007c22686090c2621c43bc8873238607f49a383a72a7221d409988790a1227aa43cc34b0a12) (q (ReplayFast.packedGroup 6 0xcca9055538cea1cc434f46af8d5e0fa4293555183f20f4aaa7c11716d955360b892b9092a1adc1c455439c3612b46ed418b8686062a1f4c3e90b42550aaa5c04107e94ca625b84b30942374428c8dcca613004c9c24529890e4ca498484f30e0619f40e491250b221094294552b8d5614a295cc17125711abe35786b30b21334e66983fa8b3f167ca9540a9807602a2aa4c4b31ba1551e0e484f4aa1f4da4a8793c0aa3f547ca9155438bb21642255c4ab2a46200c40693c0aa834a4466c553d8ac2157404185d3084154de2c585f8a7130bfc9c455358e5e52fa9e0c55f0ab64f02a99c175015d47fe26491fea74313249d0552b895654aaa96d25b07dd54ae1f7925b2a4715742af863108fd54860458022aa3f2004405551b99a65432a87c80f0fc94da62b0855f26d154362ae855f01f612020aec04907f501fe3c4807f04b2057439c55038d1e1732a80c72b07a9095613a836b050e0952147c0c3051d53e60f89500a9e3195c32e889ca9df0eec33b8714a76702549d95105a20a08caa75d4eb11d6028446254eb813a027c4c352f186fa4bc2a72c64505cd53867da8f9f08623eaaa6fc6430c7e1c52a6ad14d19cd534e066913a8c7318e431b8714a9a31ab41c654cf8242048c0685261818649825b0c5670aca15a45af8b6108f22d72a62c6730ce21642311c5fd0c4548560f69214a97f19d434b54b783da01a41629215a42a039aa58c2cb175552b639894c6a94f1aac35387032402197c32e90af080a465aa52c7250db1528e04c81a6a93307cca2994978dae06a26accd4b1ab2351c2589116a913195c900548389960fd23b1c67509ed047e2cf811f0c661d8aa3bd0550962410aa3ac5fd255551ae2dc87148d5316142c786a890e71cbc2ba46a98d5221caa34d1e705454e8e0f690fc99ff138c67f84da851f180496593a3051d519e90a80e4a8cb534454e545f8c761242a2dd45f28b60b2c15f8ad2a8bf517c49d496992d20afc5735117a22e519454b8391155951961ce8393168d445e55b911716a1517e4aa82c111e9516e55b94d31789514656094ab17b5511ea238b590586245aa23c2c128b5486e90d903d20aa130c7b2544391d62a741648a00a877178421354318aaa1b82a07c7050df218b29f2d4d722c54f6637c87030d2d4f1e3c992cb27471f0c3cd539b800602fa955c72125560f12973c0490c36165412194f88a770f9c973452d8a7614b44e9538fa07e3bec21a9048a6ff00a4a1d537d8b364e3a5a1c107168544662ef91189c2b068470a494d83ce2532452c71911494d7619f9502a65319e4a4452bd8c024af2989c02b27b10b6635582d8a6231a04a724e8d8b7a3a3297dc5dd28a146361d492fa90db15848c643e587ca21b2973c5b50b214b6628c8b0aa59b1a343479058a52b13b424c4acf95a214045674f219e4212dc25c8f6aa4fb1774213522782be29e25c6cb8d244e12e424f8fb097f72fec6005271978627442988bc0a4d30724292523b8a6e14f45ff46558b3e00c4261923b0ca9499e2d2820ca437486c7b584bd1eb9486e26084bf20850ab615682c7164529060ad8159148147d606480f4a3d716dc1164bfb8a0e2fea5cccb9917b1461638f92690c4545de2628cbaa253142ca9150cfa19e2eaa88ec50114d929ae27e8a6aa23316dca324ba3940e0d4450a46158b6a116430a49c993922e8a881c3a1142143f694d90cfa4e22d9282ec4a3096a43ca7d7c4bb096612847d74ffb82de4eea7f6c5a327513f961438f529fbf287c52582b514c93f467bb8f8509563df27a9c23d22ed3cae79584c3095a42a2795d099095e424247cc54911f13c8682184bb1eb9385601c84c9248d34667b08f6508623d7267ec0152745305604380b088bf117c0594bf58062130c8f549298c8e24a25f8c14b1ea52e8e5d189d497c73f94139903697a309bc87e8fe890eb07a443a4ba397460e6c55e49c186a22702324c64926b921d60f5887496530d445944baf9f5e12ac7cd4bab8e420f2a5ccc50317952e5e77d868b1dfd2d963908622965b499c31049c9965a27241c98996969705347ba4b2d87420e5455743e587ce0f9420a4b2b821e137a4e0c33913812ca619c8b98962316d4a774b0f8dfa15d42a28b0b8bba115421348678a921b623dac1ef0f690436790810d10ce110c21f90ce8f6b027429e927c8017002c1ff46f1822e04cc19f82d502b24474a8186f1278e1ed2583d0ab09aa3e0a57ec1c10ae929be2a786dc9457100427c4a258a062d4a4e5c1c107b1062e08b818a933f0d541ea4965856e2c824b1c54f0dbd25360f481df118d1a463918690926f44a42b7493388024b72496c503120124a608784969223151436c490d921a0d0c1a58944921b058c1a889169217242c1a894d49217251419c892c92032434480890a921b243415b82b31799243658782cb1655240649e82b512b523de47b890117b60acc59a4901a20647d247bc8f712d123e624c84de91ef440c4a248ef91de2ccc2808b2c91df142c2818b2891bf041426c48d7a31636ec26d48d1a3220704196429181860a4245ec16d28bd22ee39083c6916b0934124832c9167456c1b048ad8e3a0f1a439c6650db10faea21850b0a06302a1b9c37310e64b9c1f5487390e60dce285850306e521ce1f5850110e522a621a8f9e914f1f045ac8ba50732) (ReplayFast.packedGroup 6 0x195c32e8590a35f070c89d4dab8e6236aa496c92d11ed095e01b825692d351444b494ab298544a64aa912914c942ee85d8f87096e3e5285dc4b9097642ea8afd2d322a144a61628bc4a1330b241658a4aa0db25fc2858982a0d744a491350698cea1a041b150678e564eaa82fd091094242625a0cb4106862e2a80acfa109663e6a7f7c5e307113fae2dc86750815001e136800684af478c34e4007850e17449ff800704ad3f2612693369ee301c41074ef5907a0d8a156c2ad161a0ac45e24e898a32137a6b7c4d51d5928de2ed8a369a57074415043e787ce10149824c9da85a02b25e8c0cb018a10aa12cd42d016100361b5800d04b12f36143836b150128de6eb8261011a0a824f9c6750d3d256e39293d90db523b606482a0907b19d427a47e98be214f48c2479d8cb252fa3c5c7272481086e31982f304351d561c78edf146e2f42288c68111d90b3628c89288517416c77f82731fd504562d893d080ef16b4220906f088216b403b81151d1240542888fc902a227ca08ac077088216b48378249107901de2d68441059a3a24208906720de01dc83581151f9216541ff935320e5045622085ad0f3a41ba03bc4410b5a41bc1668e890822419c2d783df0f1635bc6468d73088641b421d90690a324ecca518fef0212080c139807b0b8a41cc344807702aa072404993490852163c22591ff092e12647b8849b09ca4b7401683f924161fa43f28fc90f221d544078511009650f4286800f0516045497b80a280ef16b4220843b20d2110c8368d73191a1e2c28c82cd1d1201344ad842d084e004c234807692b711042d68c8d0f160b347448d73087641a4221906d0a32528c084841120de162c2c7849925ba47ec41ecfc90f3b144480a42cd8f1611042d68c8d1ae6110c836843b20d20184166906b0a32528c084841508a610a421380930b1e4a540ed42cd8b5a11041669073029a46bc7b842cd87c611dc22085ad20de165421d90690c620b34833936b08a63fbc344879d1f9216c411e88291de91e76695922c859b11042d682cd20dd1e2e2d68441202a09e4221906d0ae6070c21d906920de14447e4878b08e6119c8a892650f3a256c208922d1b4e3a248b180df06b220f4839868911fd1e769188e8d045e10542c5879d085520f69328da722b6131ca9f478b8b5a110480a906f0a223f2430d859504f2110c836843b20d21e2c11a895b26d63fbc41e950313e7091c82f483d8ba220f24adc249082914462d684410c361654221906d087641a411c85b10b8e20e43c4873b22be3fbc04a936b0a22419a3c5d015038248c43c5841101e6419c64e851920d613cc273895b14da027416289f303ea2f3264ed3b50f3b004c03b478ba0de405474484152492037c121936b08a648b474688e522b64b649494511a2e21444273844b193a41aa2e2c4c727490b3e3c5879d059d0b36aae9014842f08e430d82790b6216548af82870f161e0c39f879d042e171419d82cca76b10b4a7b93b4aabb009cab1451d8bc2147421654f7a766468421454a3811e115c2144da18a3a50ea63ac04309dd0ffe27385af0d1212843188c7500120ffc6d087e4a7e30a1c10c4c758c62166c27386890906200463a4cd38092139c6698480a74b18ec9c0c519092d4a2e10e82a088f311e4377928aa59f0e5494b52c186720ad4867529f8596246a8afc287287930d62d88c34984f0ee41db8c26a243146489051498ace4b3a7e8c49b0252486a795c2cb21f938be2d085f8937702844dd4e2b873e058a5b2c1430d02458c197821d06cd13be26885a707e906d6277840a81d317c45b240e381c606d40744e13817a4cb2700c433229137be37683709bbf1cd41ea4dd9a38a06c26e9c72b03f20e9c1ec4dcb8b321d2a596cb2d24a5036e12f808d01b537161648213017617fc43092c101cd36ae1ab86770d3d013e1a3806903ce045c94f804e9ae33cac7e84d4b9e6e1a2c79d4d35a9ee076a695d15b0f19344696e8e8d2621333633b832a994b485c3164219a74a086253fc3bb077a29f416a8a7e991b34d46ec8ca519ee32341dc91e708763712652cd351bb2352c1dc83bb077a34ac652826d150229fc6668a7d25be0b546b84ccd9ba636ac1dd83bd14fe0ee45408ccd1a2235c416a8a7c9a231c241dc870107760ef41db8d111bf6372c6ef83ad095e1b642aa8a869ba70ef41dc8a810e121c041c7836b1ae237ec36d4d359a960ee41de83b71a6a31b46958ca504d2367e5418a81072229f26bdd4a318352cde1868b369a6b36ac687c3b9038a07341db93df075a4d94a4b4ca5808a0a1c69542dba29600d4095421b8b620c3411d85c9107244cc3d2821b00120b6a1eecdef0b5a374c3288031017e103c2cc83dd07de1f4c3ec88371af6343c9cd8e2f2aba4e246cf8247194a3804a0e93dd1a6a20a47154ca5886a10cc65292511c5535ee2d68dd30e2207642b28569042235ec03c84291c0210d42198083194a38ac9c08d349bdf19442d68dd3093612dc2568e131c5d35ee2d68dd30ca200c46bd83dd04021ce48af804b1bdd384e9f88e12aac7037c97355618ac615a40778474aabf139c9a54d7b81f603e46bd555d8c6618c46bdcd7b2822384a3f3c7e704ad556e39a862ca51714d49455559874e47baaabc1c12321198633a84f08cb3198432c8590aaab0ef43088714aa43)))) (q (q (ReplayFast.packedGroup 6 0x8143198cdd10aa20b420d841d17dd27be2b385650a1e30223a5c4dd000610dc63589ef2ac235dc62f44dd8aca15a49ee84dd084d000e05f8c6b0ac615a48db8cb11b92383421f8599193611d4ab080d91892354c12180031a66176c97f82850bf23d4c2d0874b00a1000e05f82430b323f9402880030e970124708865109821d2a8dbd40518d627bcab08d77189137d62d185f898d71c4437f862d1bea15a42b28c6b084e46dc6e49405882631249b28c9b029a00028dbcdf50ad215946358427087e4d9464d4e1d808e01240284df5a80a10e49b28b2f082635dc60f4c6b98d6162c2c7923299df373ca088d7298d71bfc6354cb1887a10dc6e44c6b8b0a163c65249ef93de32c421c8e0c93df110c21b8c9a89bb162c2b285692842469421495c70032505c8db89ef09ba110c64a8cb71942166c1ff80be89bb14ac6588001022613724f7d5c70a56071c0e784d7035231ac6778e1d196237d4273817b13dd31ae2218c6b0826053460f55c7ab8e37742218c90ab8f10f421f8cb0ab8b14bc8dd52038026480aae1c0332065062e04e818aa6a7141c2858b24a6934d4c9a4850714cd1e961db873529bd194e284850717e50036319859b0ba2194c42a87890f4a0032ae0c5ab2521562641c93a6a28b03ec25684828c03180409e84f2906f1f643ea88370e7e4512ab7c44320814bae0f780bb056e1c7c3ff87f50ec2207c42580e50ade110c97555218a7a56229e9c7cd0f8610ec91f4acf813a4cb245bcacf0a0e13f456b41ad835a4f4c45b540b80b6502a94cc71f2531463e04e918ea55f0b0487e42bf81360afc9574095812a1794131543d8bfa0b042f890fc81a7034c01147fda9561ff29b9c6d50c7634048f7460189e24b7433c82e8859f09ac167943c87fb4dcc1fe42918c020a42a35c72d26ca504c2e6862c8fd307943f445cd8e161bf434c42ed848e0bb410645cb8a8615d40e0925e8aef17342bb85caa8a316d4a354017802e51428fdc01723f5546600b956ea5af005c96b479d802e1e7232cc0170cb11abe00b86aea9ef005ca904529802e14a2652c0171949533e00b94ce90a3005c42854a7802e529aa62c017298953c600b94f0917b005c45e4161802e058244ec0171139508e00b9422a63f005c98f4f35802e3cd2113c017044d48ce00b9232a42f005c90b5159802e45628dcc0172371465e00b9196a247005c8915125802e4492036c01700d9008e00b80228b23005c2c84def8f921f143db87bb1bdd5206a8c9480a9a74544a7b927d29a556fe62b81628f4f07343d342b383da0aca81dc4b32075219e3558866aae71cc4ab941b58b7206d2a44c671291156f604492f081a3005c06846f187321bc20dbc337036d062e0f4818aa47714fc91d505d89764172addc52f23090ace15983caab73027c2f892108dd31c7c37455b78cea1d9a379c7290de53b960508ee4a5f34be42b755b586b6561aad9d4d1075956c605e92149e5707b479554b7869a52da491c419124556be29e8b80aaaf0ca419386fb2aad56b60f3806902a537be6f78310ab5707ec9a355a98c1a0a8a848d091093e128c7bb50919efa12e484855a7ab3a1a74ad2c67706b9568e8af9472ab43184c3d654ab8cbe4f62958c389070a178c672521981164ac2894c6290c5618e2682d2191a09434e89b810ca07712dc25090d2893b12cc258849d21ad24de0f2853d013a24da77bcef7207611048255099a2524264a5588dc8dd307bc374559f8a7221baacec72d0d2d43c638286dca1a30e9ca805047a2223c3a700d0531c02411a861c7030db943068f29551015526ee0ad8537074226ea798d0f11e62434421d8f28a16742cc86090b90862430aacdc351296307a4a58514da29a4e9a917c599248616bc91755998aaa1382acbc72b298d236e1d188daab2b0d1c1a98162ab27032494548d991b21efaac8d0ff1f36128c8694f2b8bfa3caaac7c49d1f3142a68119025086640aa82fd05f096e127c854558d8e620f62ac5c1e71b8b01a46e24f8d89ce3e320c1c09d0305562604e938aa38f078c0ad8184a31319dca7947a7839e1c5216ec36b05ba1e9c8e344858abe15742424137a31204daac3c73107a956168b383eeab071c0c36d558187520992abfc55308e933ee0f3806919f5481638c80bd0bfa0b242e09204aafb0c7c118557b83ea4c3a954c50302c5162609983b325524bb200bc589002e083aabcc1f507560f4a939c7352481222e39583a7111647ba491d2731246213aabbc09d117106ae0e481c103551b8e06a86e2aaeb506c8c5810b025d55ce1ab83d4aae30d5c33b832b0382464aab7c5830b1a3292ab6c64309210b164c682c5118155ae3558767092d148638a85212ac555a636586bf0e29559e0fc9192aacb114c9dd5563a9be125a90fc1e50a62487a718ce310882329aa81c52f0a7a14e44f34e09888210d470454f38e5e1a7aa61c5d50bae1c52625cc4b05a1217e042885e9897085400f88ec909b1014340884c8483090462554ab858e24eaa28cf350b22176c89d53ff864653ca9a4c50526914f4635c86bf09c54ed636286cb09c54eae1f582bd20d54e962ea85db25254d4e53c850914c54d262858a66a66f4bc41e78714a60b144497bc10f22b54b6633a8ad896832d0419c833516b14a562838c0aa44f122c905c13d107947fe392869ea3f7) (q (ReplayFast.packedGroup 6 0xa424d82ed18ca137c23b8689289e0862100c6310b3200c401483ef17ea1f4c40085032289071e2d681c681070f84100808327e1071e0bf8d4f03b21c4412382a1018202fc01486ff038e4d943168bef15ea0a1c69781d599ca161488f41c79a9e30fc0ec8029038e15942b480f51922075406f93db123a246420c8dc883ab30fc64880bf00521c440ec86ff038e03d46a7862d17de037c490417f817e19449f1883103aa16646128beb02fe0fba0eac14d187d05fe8cd88310ace15a40bf89e5018105fe0148cbf017e103c48191de80a7163433240298616075401480530dfe1c3405f8697018201441238d0b238a0d8c18b817e805307540148d77295230ba014cd770b5a0c142d681d5005252a49f1805313de000c1ee85630ace159461993eb112500a610881d90e220a842d6802900060f740d281d527c6014c4f786ff0ace1c342b283e3183e32dc63f824d27d602fc34b84df0d1208e453343e383aa0f8c20e941d2952312421a8c3e883b07549f1805313de1bfc2b3870d0aca348c61593eb049a137c05f8697047220b21f1c1d527c6194402989ef04d60a1c54384df08ee5044677821908820934950841c860b4f8c02989ef0ace15941828d8927d64822182c65113de12bc2618cee85db08e43a142198ace159461993eb189d05fe328805313de30cc20e8c7f2aba350a029d1b7005327bc00183dd00a600a487594111b1100a602981d513de000c1ee82191b1235e47e48c33017e4e6c014817f1ae500a611e840f27c627bc66380290b3212b44328e3b1a85086638381cf04320e2c02982ed0b5a1944016830b017e4f8c1828e211a7e31946f1920907c603ec101807b1c3a49bc432430ba9520752176c05303aa15a4176824d1f9220c494493e9196e161471f9195164d0bb638381cf04320e2c02985ad017e103c0ea93e3060a388465b8d3f18ca378c90483e300764d9443282ed1c7e1f4c68e9133105208f4979862f06160b9a182c65103aa000c1ee871103b21bfc2b185670c7a16a4a0d882f05ce0054151820d06aa0d6436885d31b09086610c805303aa4f8c0e381cf0a1e069c05f8651081e0c147e485a92736082c11a873d18f6307c650802918aa32442cc84ad0e8738ec432473d83b207540e38fc90a1e03d411a941d0e7a312400183dd086a05fc61f473da73602fc2078651283a38743a1873d1aa51d0e328817904ea037c460473d80fa0f8401682010c7a355c07d873d0f064bcc185928c860b143c12881d51a1a32dc18294a918c90c160bc802d00fa388407d83e303aa387418282471a3a359c10082750ea10c1641884351bc508669f18db719960f8c07d877d0a1e322ca0e8db500fa07549f18ccb00a636fc7e48c3b005227bc63583050f561ecc31e871103b21bfc2b381c7017e4e6c2078e1d047a080410c8743050a1e1c979830b258e0ba400e92fd0c5a35241ec80f512011df60298dbf0b5218f40ea800307ba1c4438381d90dfe158c2b381cf0716506c41782e7002a0a8c106835506b2352436885d38c5a0dca029c6510602174c645850f1a52080c029450f8076075438881d9041e47142c2824705423392029c5650ace4f8c64293eb0ca20c042e98c8b1b6e03ec31883e3017e165c207850f0efe014c61d80291c3a003c0418bf71b69014e2b2856703aa4f8c64293eb0ca20c046db84af0c620f8c05f824d10624a246d78583245e014c6d845d38aca159c0ea93e3190a4fac32883011b6e03ec31883e3017e165c207802d1ad634a4101807b0a1e1df43a18e1d1876093441893e91b5e11046de450f8aca15a42e885d30a1e36f26b5c651060235ac2d68dae9ad71944180941d086a36d2642c9ef1ada0c0466341d598d607546d48c851b1a0c043284c8598d616b46c8800307ba1b5c6d28d6b223e32126b5cc6b00060f7436b8da50b0a16ac6c885650ad2109c6b54c85888232126b5c4331b31075663589ef1ad618f438681d527360844196928d85d234ce00a91e293df27bc17a865093df31ac32882f91a6636346df8fc913dd34ce3288d3318d60be48db8da89a6752a43288d33236f000c36a83dc9c1b103c71d937e9b0b05346174c5580063152699c0bf05f20b4c6328d33046a091c68e8d671b0a447c65b8ddd0b5a378a167c2870c360b3a6eec0df1fca10d46864d858b2616942d5841d1bc6186c14f828708663432699c2f905a620c48e292a11bc632dc220841c9a0b00449594cb1802208ba635d3e30ca20bfc658939b018207543868c6b244a22d645a91b499630cc438681d504220cb437f81c70d3e502264dc03519d531ae679814b18c93096635803100563092635ccd1005230fa62fc3351711311601a81249813103c9dc4bef9bba186c6a74b2f89ce45c208fc2f9023d2c9e6f184331c2127be0a68c3a920708e411e8c2e905b158c2b38d0514cd1fce0008ca08927159c2b280f701f6124c710474b856a43f2287d3db1b6913761d880c312064a3220ecd8505f238fa20dc58f0b0e17e2102c2b50fe5000e26e8c6b000610e4218874b040a2cbcab08d77187d0816102840d082635dc62242058e96137400184390e2207642b385651aee104c60f8c2f040a4e6ca158211189e0a8428784e725fe2c9c1438c2a840b0f8405f840f0dfe1c342b2856918ca1a5c2cb868913de313ca0886511866) (ReplayFast.packedGroup 6 0x2c4c72b82471e260f0416f935f1e761a2c34e8af085bf09dc13a8f1302963b2a0c6c087147a11cc13a82690b4a17e45b885db16a62c4ca2e824723d23b8c1e081652522514a0b2c9d70556313a043d1c501e203bc0758a3d08e609dc1348211008a091caa89365010e029416f81c9031a059406d8ba485bf00ec13b8269042201140608783224a448c16f8563174b39dc5f8888c810f00ec98380b105be021c44683c113ae0aac8f48c4e93af2e944eb4c4f96060e6c4d04c49842201140609123092528f651e8a49849246d251ec473175e0324234827504ee09a40148eeb1e6e06c4a2e80f51cae45440f982431e5e3124418810d189e3c4c1e08a4912ea10640a5839b149a3b2c51e92b90a9200fc9234c4f8412082c1ae80130b0a0c5c8f78264989309dc014827508e62ebc72b824704ee09d45d781511e2530fe39286da805316b4108804518764a4c0148414987701c488f4baf8b4a2eba5d2c39b23d22e9261bd123018130ce9d4829c985f1c0c37c869890bf06740ca80c087bb1a042c6422781920ef40538165231a0f741138783224a217a2eac70b0dfa007c2ea91fb0d3130ae8d08474984b19dc9004c1f8ad61432606c5c705863d4a604c145018129ae8d484148c7317dc39386390d7229aa2bbd3130d1215dc3ea4bf7a98a076a5fac7250d352fbe36284ae97d7118c23a48378d1212dc41b9312975f4e942fc4b75862a02ba5b0c31b0f652d7e257859096a74dd403a8b128b8f011c2d88243005616642e34b498b0608ca59dc3b70e561ecc44545c7853e171c154874c94cf299c15c4b27808e16c49c142df99ca02242c582df04bd2bd61a1834b19f12bc658a82ab17b529ae182859094cf11cc58942df804608cc0b482df256127be17d925692430ae46ef91ac923b040c01149199232046408d88c49233246c08b88ca9207465c36c4901a91a2a72449c0930181218e00d849890bf041c0a2482f8e12149a416c82d1efa13147bf482d89a61334852482996a60ce459d4805901e14323f9c01d25ad1ece1ff82e88aef1cfc2bb47ab84b605b492c913a8f4b1ca495f478788a648b23c1c05900aa03023bfc4c927d91df67c9814b1d491d462cb91308e870dfc060473d8b4e520a253c2430b6238ea252c73d094a3ec425e8f98894b12942538fa08e7b2ebc7db431d876e0c7c18e85670e2b024406047118cee54ba386c1f502ca0e940d34707885610a42f08524800300043d246ff8002502a350c0012065194600095c28c8b0004a284639800244a2317c00129c9174e000885e8b1b0004a614521800214822b6c0012ac515a600095688acf000499b456580024ffa2b1c0011a69036e00080da8a1f0004aaa42db80020b6a282c00127f90216000808489f70004a6f44af800218e2249c001220911de00094ee883b0004a01440f80021a821ffc0010c890f76000930282130004084404d80020132186c00123050c2e0008862860b00048fb41db800246e20ecc00122a5073e000914a838f000438a40c18002076a05fc00129be44aa041c08314c6140452f40838a0e29aa02ed4c50d350146000818d22a500a602e803b0112518405880f101d611a4428922c80073b5c1248e4c800302fc028800109ce0c2c1f6808300060f743288beb24861f5439f802921d64e6c7e493791b3900a601486ff0e1a1a5c95440518616020c05f859900a2071c0e780c1192a5584328861700620fbc3ea873f26f230246cb8fc91bf1073e2088082838f020c20880bf00a20c2c2cc802f01320ffc1f787d50e7e4de46cb808300521bfc3868fc90d2e4d446fc40c186160fb400183dd038e127c1824001881e0c3406085630616159c1f686ff0e1a02fc0e78bf707fe50845fc81d90d2e137c60681130d12000465b41d9817e0c2c9cd91710ca21cec3e99242839f02fc185800307ba073c875939b1bfa45c439d87d3093e490c32841cf817e1bfc2b185670e1a1a5c70886891819030606080292935030637f870d0d3e103c18680290ace073c5a9835b06ae28bc59d841d00521c440ec856705422bc410980c0883b1bfc386821127361a5a0e7c0290ace07ac2b28b730662020c00187110e0e07640e783bf0e4653e42b7838f103e1fd440892cb254e2bc45a482a10712092c9fd440f8052159c2b48b5e87ff0c2c1f6800307ba071c24f8beb21d61fca1f1c50716e90c3601485670aca10645b9430b861a0c2a1f0c59707fd0c36209808286170c2c37f870d0d2e0c2c6f1802926a202fa185c0831f9200a437f870d197e1a7c0b14305a1d637aa176c15b243d086628284fb16e908065b684ff16d1071e00183dd17d6071c6f18cf3093e335c71041c797d6000c1ee84b70942334466b8dce82ff18cc1868c6f100a4e22041c0830ca205340a78c36810700a42b1856702fe08d405f8651081e071c01885990106126c62b8d088107000c1ee808321d605fc11a8651048e03040e38d85017e076438882a1005215941008c4f095a2d845b58aef050e30aca0e8419189108062cc80311c19020e0bf82350ca2091c06081c71b0a02fc2cc803107da103c0ec871105424f8c18282011c3a0bb42618493241237748fc93f32842163c6728e11010634fa100cc65098608046328029043218cc2b68bf4860b05fc32882470182071c6c280bf0b3200c41f6840f27c6))) (q (ReplayFast.packedGroup 6 0x1d443e8087041e161403881650cf10f4e012802923ca000c9b2824f00ea0f4c485937487a7000c014824f00ea00ec5dd43898ac609f4150426984d21a7424442698eda086e8468689211106363458597043500a60128003049a16b401482a70b4a083c009826925fa0632134c5a50ac60a848ab93a8805316b412680030076447c9b2858500e200a41348ce484eb06d420a426991da5182012c025000609a45b88275049e377c1e983d5006e070437d8731041e0cb42d28915010d09d62d6800306aa0d6c126801f054e1d240c6c2750aca06341c4826b2002171c7fe47498b4a083c00a8b3b146d0a9e001886b054e1df41c48279218a171c85c42df8b0a163c13bd2b5041d09a613b80ae8053000c13487bd05be00a42e3900104da431213bcb71004909a613482771f82403c73b85c720110b7e752826d1ce500a67fe826d217100960018029004a00dc126820f0b0a169403880af10fa021c33c816512162d4a0b2c2a125ae074404692a504c9009601485ad046a000c127802502ca02bc4464165804a16b400192d302ca21f48a882de854f3a9413c8e4c82cb00ec8ec40258b5a000c2d29365041e004c012816525fa09d40c68565054e027c1c4cf1d0b8e3c5a153c04700d61d248998389054e0a1c77288c68713230c71380a11e3909d613482751d9e3ba472285c71dcd05962d2800302ca46cc6194165877a169410780150026000c2ed8dd70bf218ac3149157081e072c5b091ee805316b40018075049e059423983890052223643e809505bf0b7c435c27704ea1f0672b8f371db63c9c2e3cc0d0556171a014c0d90b5a000c01d8c15223e161467280b119fa022c07880290f821ef2014d11f0b0a33942c3826904ee00a469d82e9063202121c4c075000623b4a3980c90e0a01c400f8f351876083ca2e801328660e2431e949c82cb000c03a80d90b4a4d94107945d002a11cc20d85f9175e176c2eb838b05d600a40c685650bb64f7c2d681648f8331ec8628ea521723f9480147bd9f7e09b47e9477d9dae09e47e9476d86a21ef22eac093277515967df826b1dad09f630885d4831b39cc1358e4c82cb05347c88f4b1fca3e1a014c38502ca0b043e04003805209f4001818d235a2de415c418d800609f43b68029031a21f4104820b236a004c01f858504ca1c34435924108ce1cb48a88367010e2434446809f14cd0636950800384fa1db4014824704924794001887d010e2484a6c80950b5a04342b2888d031a1df22b2c211008a4a440c881990b0616140388783046609847f8862d0aca1be41c449ef8b9a48a2490c76d048e000c043887d04fa4794014821d052a19e2446c27704ea3b2c0a58e56800724842d2827d048e4794124876d00064f7c107826b04ea004c97e8c4f111924862d2824904fa1db410880450442158c00b89210c121c9c8cb8bef08ce1b748a4855519762792490c5a50ac6106c00b45638396070c9ef81a684fb1db4014827d13de46b449082b9254221f4aad856300320b8a4f7c27d0eda27bca8092a110fa082410580110026160c2c293ad1116099257ac5830461299e4188a6693df09f4014886b13de1e2a533c18d1e3d27be13e92a08d0f16ecabe427d848e540413e8687048e00a4a6c890b8e4e18b4038801f242e195c2e646878eda091c13e8087005208743438ddf07aa1cc448a46878eda09f443e8295043a091c04380290cf331ac32ad22923a9190613a827714ce3cec17e816284fb091ca80802904fa2bd4001c0290eda4f7c2d2820f00264bf4123888d000609a413a83c113de3aea13ec5a527be09240148211008a088410e8c550c1209f4320865504d619e45fb809f121519e62ed8c4e8cab4f7c3b680038422000a320c60904421694107801327be0924123876d00520844022888d1e0e3a441498dd701be028400b840f118a2fbc320887684fb3154304821d04421694107802500264f7c2d68249048e08d4108804504fa17d45fb91d484fb09d430485a50bd21db41088045111a3c447258f091d7e0a4c6eb8599002e103c5f784670cf218fc78a922d1ae20c0432a8f0b10ca1a1c13e4c558b4a091c3b68c55043a00a46354c55a77a223257ac09f0142231c15388c294cf09dc13a8d4a810f021c13b82751e25223662a826904ea3b8a3b6d1c50052091c9b28a67223e1614672888d18de4794a6c946b091224341a88af50ed931ee1368ffd08663ffa637c029015d299e01d802914cd31ae5a082c10586249419a891698cb053c72f4b4b96963a4262bcf4d1ea210c47a74ba5842201141ff83250b1a1642533cc3b1939021e7838279211500a6014808716e2299a043c5ad00522e940438c5710fa025416f4c57848e01d45d28473010e08442d285f90bb631549ef8c4f04d6000e001814b1d813156783826b1fe92e960148469007603ac0788c550b5a2e9262ac08b085602c42c591a318912e9607880ef01d600ec2348087042201149b290b3062603045d2814313c9313e739814b1e952fc684190850862421a5d2c02901de2bc66d38414947b54ac2ab49d786960d0c5784029810e00a42348473175e21f48a885ad05bf515c0c6c2791e3100a60778028810f09d413b82690422011451e8087031a3bac16f955103f2158c037945d0f05158e123822f276e160c20f42df84ee09d479b847316a6) (q (ReplayFast.packedGroup 6 0x43da35ac6b5015208fc9328003075a1db636b876c97132f042978bc296c312fc2524a67894a130c907476d8386072ca0a46b5815208fc8d9822124ca072c30483bd0e4e534492083ff246516fe62f8b56847f02a439392410bee08fc039820e8aa3452433e859084fb163c132425b84b609f21bdc4050b7d09f65df85011785096e28384fd179508fe0548609000608fc20f955a847f02a40018727248216942ed8609077a1b040e394c50cfe083c1b08011002600541278dd704420a4c1d4837b08de11cc0ff416597120cfc5ec40d1882a119c91640a982ca1ad4054855101a231541ed8c2a81a3059435a80a90aa209f411f9245049e08843b6825b01a231ac62740d18b5a000c01f935f299e068c068945b18d60414606910b1775096e12d94130d391df61368f4884b7511c00f89692276096c0668a670efa4d7c6274a67807602b22a8c6b501924a4c61d9448847f16b40b286b5015209f4123829d00e230ec9488003047e0a6c0e181a928e6511c8d0855128b6046c1e9c3d304f2299a35ac03704923dc414e40a982ca02a462a824f04421ad498781c30edb173489d46b5803e44ec0e1872b2321158e94986fd298d02a60b2827d00060eb43568563248a093c11085cd252644eca2381cb019a0e3405486790d3a1df233cd1cb2519173600f860d23f617322b1c165048e0a74247c0710cf1096635a859082cb05948df825887a32d841e88279198e43e21e8cf291e72171c72c425982ca000c2b18259049e00dc3b64259852a09240b285630b5a1de413e800304b2123c1e8935f19161cc44f984150f0e245636a810c87a30594124829504b2158c1e8869d091e158c0b2877904fa322a1e8cc7f04f20594124829504b20a4c11085630ef209f41de869d0252126c9488587091e16b4001891523a64fd41e88fcb212e3a7c85680f7020a41843418865214e18cc272939298ff158c34e8c7e991724546454c7f82ca092414a8259091e158c2d6877904fa08d463f43d1807e474c0ec801d07a24bc40e34c7f922a3f2c7848f111c963c4c30d857684b306c401d82588ac705941de8003048e0f3c1ad92d3003e23b42b185a9095e199401084748ac7059400183bd06b6007c12382a1019a159c47683cf295209f463f82790006007c15080cd25e2123c2d683bd193a299c2b184df082a191427591a899430ef432291a894cf32845338e650b8e3e7a663cfe121c6171c75b4c7f84fa05943bc80032952091c1e7835b003e23b41de82a1019a159c64e92f1091e16b41e9856309be105427d864518fd0f4e1e98ca0993b000c01f876d874e1db2535cf23029e3902533cec904f23ee23f9c03b28c11df64b48ed504b70cdc1a2877c82cb096c2d6827d000605941d491e70fe6091c10e8c6b14ce447c8874a6780060ea42c285a9266232723f9c0030752479c2d692d30eda00ecabf810c8edb083c2c280710fe609921e9ce411d86171c76441658b5a000c1d6837504ba0df40b28011006e081c1e9824f25a61db41b08a67197d1db6805867f003e34ac19743d382ca081c12d848f00060eb412e83bd04420a541e9876d16bd059612d848f00060eb412e837504fa083c2d4807107a629ac1268165193929ae10780710b520f4c15092d700364b4c2c185ad049e32fc1b08b6514d532fe9008bf79fd610521e9c27d048e087464e425b800603241e9825b07525124490c921223d096e06483d304fa0ef400183ad04ba096c01f803b040e331c1278221043a0a545fb8cbe998f032412382a10cf319e400f4cb78be222a46374ca19d7209e47a1425b80060eb412d80c907a616b413e820f0b5201c44768247043a087c0118ca1196e1a7465fd1d5191532de09481050d3a13648ea85492766443a650c07104b10f4e01b824907a6083a64ec69d12d2511476a476d8e4a1ca43b64c95821247b23b6c76d12d1324636781c69917321413c930c990b3c8c7254c7f89d61a0a63dcc7b04f222a40a584c31d5522a64548faa98f731bc0a584c31c9d31be7618ecb08663b12632cebf04f23e0a5b0cfe104f23b723b6c50b0ed9107e2d2841f27c109f65b085a50006083c00993e10d9a315413e91af23213156123835b003e0a72627cb7923ae05341358e4a98673b0c1358f4c981b3c241358ff697df3b1c1358f5097773fe41358f0e971712e425d84b521b92de675f826b1e912d8600193df0b4a0ef488f820f002a4b245bc827d248a44ec0e581c3292e2d825bcd2c90b4a091c6194b61875a1b343d994d08cff19fc33d85909677197c34e4b0187d60b0c9e646598cb25272533c7250d26143c8fd4871a73202b40a280848bc317840e3476d90e20b043b64925a3f61a72490c585266122f60b1850b16d90dee1de825d06f61644060914902891a563498695038d223626184c121b521f651b829c90d7176c2c847bd803a05123bec92505862e2a3b6c2c312811d2696184748cf3522479a4641880211d22b2c2c1293d158e48c82c32a71122636086cd038d0f4e03882a087130aac57642a782a2319210dc21b0d1e1a34863426986722c02043c7010e2618b2014cd271fca36e2012c8bd0715000e0018831238a082c8da85a5054d000e1c483d3004a00a48f28003049e00dc03a8b53041e16a42d289ef010e11bc320826887130f4c012802923ca000c1278389006e) (ReplayFast.packedGroup 6 0x7e443d83a701b60f3c07a80c5018e02d4a2e93f9071e11c43b6826b0f06058c33c81c7082a0fdc322840b09d6171c295861f17662e6c4fe8c1702b2077c2ad85888c3f0aac30c861f166626ac58d81e525c91e0e11880a9076e07e4037887b00060e9c06d876d04d6091c2d69315003e0f3c07a80c5018e51749fc8679038e1054322840b09d6171c36a868907a11db6238800300de02a42d69315003e0f3c1db841b0dae1b4c36085a527be071c2fc858b0d061db420a84e309d6527c5c682ab16491db6238806f082a138c2758b8d293e0aac22647498d1209aa388d53125d11bde9f2922c8acb4a446828b48861b0c342b242c1849e0c1416045cf86b601722b2d2e9022e5472276c92b05522bfa186c2c30556532a160c24f0b4a4d1213cc1d9024a3414160426b84d61bdc79b426b84d609e4807423181520edc0378231061a46b41aa83db0076504c19280af015a07d4042814316010c963988710861b08c405491c50e564dc2118cb3d0076000c11880a9076e02bca4980ad03ea0064438841508021d22118c0a90006471488f80710b0a4c541d3892126ca46fca09803b076e01bc60a8469260e33f4615919508e20df40a282750712105427184ed171a08c4a4582ab15de045c4d242c1803a035a13bc783045509b61be808502e507560088019169a083a0a4c1f3035102a6054800300de2c4c9ba814904da09dc2e785ad061a11a4a2e81d5289207cc16081a90daa15542a694a31e62443c17f8c7b068632dc5e241d580de09dc58980a9049e0894001826d26ea11a40a485ad0b9e19e4a2e83ad29a20c949fa81d50e4a2bd434c80b312290756054826d00de052418689d7189d02a6001806f16264dd40a4826d04ee173c2d6830d08d211c4a2e8359048e0754a2481f3058206a41e98555023602a42b28bc483ab01bc589827706b2007c0a4826d048e000c9ba84690b5a173c33c83bb28ba0eb4a6893f506360f4c1c481c703aa1b2427146798d861aaca1d810c8b9f0eeca2e86c10d9a16949ef93a92932071c1d694d1064a0c6c12744938e060de4197427780de4dd4589826d08d251740018277289207cc0eb85ad0eda0b040d486c30d9e124c2e7824e89270c1424945cf80de000c136937504ee07cca2e8469289216b43b682c103521b540638cbf06c117367f592008583031401f81a3263e04142e3427780de2c4c2d682770581171e383810c84ef01bc589814904da4dd400183ad28ba534412382770cf216b48b993f507a6137c0ea42778b4a106c13b426d80de4dd45898003007609b41278211008a0a6488f85830b9a07cc05285c709251736001806f00760a64589826d049e0844022814926ea0eb4a688b4306f90b06578824e84db000c01d806f26ea09b41dd8299058202942e3d12306f90b06001803b053201bc13683bb02924dd41d694d106320df2136c003223e161c9b294130076052414c826d034a47cc900836084db0eb467e82e929a108c662b826d29c107569f782c12a71052603793751626000c04a92c903aa11a418685ad021a1b0c36786d51e6217341d683750b8e091c11881488b8f16b403780951e62173c1e982f9055e09e476987a31c92171c78045cf807e4a442c2938504c5173643d944903e60ea40eb80da829316b404a932f048e0c140a4910f04662d0417f8d05196d0e263618c9083ab01bc0ea437d81e203ac060430da7220b041c442af8f8241c421a90768463458c4f24149a65e5174a2481f31fe2162c24940a985820aac586406f800608c41be806f0c123154aad406f86fa08c4037801f06ae1732037c23106fa46fc001872b00de46840549293053a44ec2e782af0396070c0e89191063e0c3408b86bd0d861aac35388310412512c00a8475268e052424b84a486fb0df43c5837d0462000c62ac609077a312e2fa87270bee1b04492c67f038d123e381837906550df603780a9042a123c949423180de02a410582090b0601c40088231053901be03780a906fa000a42ed17b08e90df61d382090416004ca17431da5a611d214ac3cd063901be0378c550f1501be054821501920a5442e944918aa000c03780a9042a032414a885d28920df4054821501920a5442e944918d62494054885d042a032414a92252891217604480a9042a0a5405381f3077a032400181930182448c42e8c4b10ba02a410a8295014e02240f983bd0192000c0c980c1224656f43c187250d69312e054821501922496150835d239121760548215052a022405381f3077a032400181930182448c62594b30b16560214ac0a9042a31540018c7f052a2174037c725019211a4209806f22a2043436a949d0d3a1a5c34382a090bb0a54054821518d60df6208847119150a5663f80a9042a000c43d885d124a1c941de8677075a0dd41be832f052a071a492c0a910ba1c941de8003075a0d7412e837d0b9a071c339892490bb02a410a80c918fe03d40fd8c55000621741d6836706ea458c9d54c8ba5ba4eaa63fc089007602c2635d2251895217610a836510ba20c462fd10f08d2454257ac72508ed1846104820b00222bd22e6c6110b99315605492c9187717dc1054c2b99fa45ba606c50112f52eeea4d8a308d6b0c14118423f83ca078447140a9815208fc93291b303861ad412394068c0345cc30046b581521ad43c5488d911a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6779802d1eb9348e87084c121b10c362d086c5061934762c195369a2f1c2c1974d0da086413421a8efe9a1700042464d098b3238641f74cf9a04a3bbc21a902291a30d5c4684cf3a04e3bbc21f902299df07040d34baf88e62eba0bfc2ff02fd0afe1d082be801b0bdc00645678d4e159a101c1e90405227e0008fe68727227c1ce83928583181416049bb898e4dca3f4c0010fd11eae00089ba823f130c08f428180020a020dac0cd0f55016e02d81b499c314642628585085a00742c3849690ff0dd42c3858510fe0992182c21106090b0e16195b88acf1c0cab542bb876e159a027c2bb009d080e2ff92c080ff080c03f4cd785964e8a426c84d25b90a7e11e829e8103000404049fb93f6140c4f84bef81ae03025d1cbef17451626258858897172e2c80a4589896e1622668c4df09c6152c24c4ccb99962d5c1a38a4e99970d0c1a68a30998f448c1954b619996331a39cc7390fa60fba254c4a916c2435a148d19d0fea0a449658251082e179a665c34d06a62f62663ca4f06a229e2594c34b178d059659481648b7f16fc19c8343167d32fe219909e996f042c0604cb18126179a64ecd61088231da648c96f068625d2645c01d02da338234cc72d0d31321674984411d3d1ef639395190c5a180c3de4c7b98f639442198e5698f7110421a8eb094cf483c5339221094931ae26d810919fd3196084856c91332264a314c558bee1c9c91991972291021e0438c6518a9021e3938087264a54644f7830b23f5319610880450e4e17dc2fa863900b9315e5728351157903ce07980ed0181315654f824e920b1c9c1088045120915462a881c6989f0b6456e4c3ba98a1d9a619c7270dbd3056a62826b0d72071a049c093085130261ae9320869f4b6c546434186820d3c0b14bf78d56071a1e2c71d07892fbe1a9834d15812f8e503833914050c16022830497671444746879e905f0734417452d8a5a49c204bc1c9012e448a5a6c01d01262d324bec52f0a7a25f25d8c39b136126be05280a717350e4e1c983a1135d05a61c581690f660e1a5cdc3bb2246008c060810b065d2de600e93ba96a7569434b4b4d809a30225a4c53d0a7225e25a1ca710a6e25fa245c13d09150dee33e837a964f0ee40604b1ba3f61b6a589c1cf0212137a584c58b08152c0611e8b2695ff082c104858319610516190814495e3069493f4a6b86ee0cba50dc5e3038d286678c843b2219285e8458f070882420a3a1c3bb02861d0c8b149d78a7a21ba49ac0011fc640ac138902092573bbc815827b20411d563aa800117c63b7a48ac55509c52416112885090e3000468f82711ac121462fa85f7232e24923e0c67502891ef68fd949c8f47304c5f98bb11dc22cca3c1c0011cdd1df698f944885170004145476d80021d267f1902b04e63bba388ceed00ee407237bc43f204d1ade0a781511cb51ac60f388ce8cb319fc195461f94d63212037c06f16fd173e33f832e8917122c279438d833e30aa12cc38d0d6209622c4cb8b1f6d107e9a98b210a122cca1d2c4af09f6137a186c58d0bf10af697b916284d7531434b42578cea4802054d2370d3219dc1194071814a2142037c11713f1000e35b92868003000403780a9057a000c038845d0572556ca5491c880e3000c15e825700e248a212bc001000601bc5a9835b04ad000e15e80a900de007c001845d2ab60ae2001c01f057a000c12fc7270c59000e0008073057a02a4037800316a652048df83a70e220c341a5826b06aa097c6328c9b0492555a12fc00319ea097c3be8f8284bf455404483a504bd0af654f800084d701bc001838f29021c4418682bd04d60c0e16a830326b902a6a668000810b02140584001800202a439382318c5a007c038c07104610dbe2d684148583180c32c40018152000461d42af80321ef2000c0a9083e1cd41db806f00061b4c36085f70bea173c00f81c70cfe0b04054841f0e6a0abc2fa85f700061b4c2e7801f076e0e9c36081c700de46fc36b8467079a16b41078011002600541b78275277603040b98523000248cc2dc84148acb4d4c59044eda46208ca20fc0a90bea000c36087270b4a4f7c9aa806f0c52071c33f82c1015217d42d2872700064f7c9aa86c10c52071c33f94c506c10f4e27d91ec855f11cc05442ab838a075c07a4231a912485a054c0a9237e08c2154c6f7082909ae135893505522c22135c2c305562412118c231015201bc001826b055e46b438883550e560e9c130830d07a60d2ca409571064a18f46998e6a87a716b45bc93df007e4a449af81250252443c2c2801d10ce10b2157c26b046202a41db806f000607e443d945d2ace03d49fc801f018e1cac1d393710b5a082410580150b06141411785111d6909ae11880a900de000c13591ad0e220e9c18682bd066a09841578b790aca093a130c25f04c20f460098585041d0af6a8b84ec855f01bc13591ad01520c3400183a704620d6ca4085ad048e0abc1e9929126be16141e882610e910abe00186d70b4a4f7c20f85f917de30cc2ec8431087e3b12135c0a92b2e01bc11880a903f203d4063858904560edc43d8003074e036c1e7945d27f24a8413585ad1a2e082c2c280710b522f441e882af0cf2071c3448bf72a4d0abe118806f05560af430d8a1b1432285c16a82ae8b13000c03780a9046216b498a801f076e) (ReplayFast.packedGroup 6 0x42d265fc587041d31be17b83011ed92fc60b1835116ad24d65f88935087a32fa5f8d097215610c48514ba3849e07da5bac65b0cc6164249ad093086e423a19ed0972126110c784421989f61242100c1630432080210dc50902c507de10d8935106207dc10d83db17460cf4237847108ca2dd410a90231dde33e421f93db160f1514813433d9062086c2388bf107b60854232841503ee2c1c39791890d3e0cf47f58011003202b49154b0787b608545d1902324562c1c8154bf188de086a5ddd34714152c1e21e8433015e409c8128547234907de10d81f7126b1a74397869f10624cd420a801108ca3faa35bc6b71cf51db6050809f119507de00081f70eda20c410d89350dae352c00992668edb086c1ed8935160e1ee43b64b07906224d410d800108ca363251dc431209524d610d892b88e22dd2425c09b1de107de10d847103ed1fe608382e883ef4a8410d884b125607dc00087f89257494410d83690f721fcc49a484ba542086c00086f3015e1fe63aa88310ff12016000892a8ff34ecc6a742018402058a06ac6130dc60354a344283850623ea3a1c67f0659189605095448547184c06a82a28c47071c3228682857b0af420a4563805600c472e448f80d2079c902442f8fb21a2440243d5a57656b2183c1e917550a0e28588fe8437086c71082830f7256541db873520d62eec6d286811a22050c8ad91630c12462c0e3848f07a90a0e10d88310412471410580130b0a16942338c6e8437388410d8d85106208248e28b5b0416512c20a80130b0a1694781953f0802137c2438282860717c48154283885e443a10dc21b1c42565414142bd88d2102a141c001289639ea10dce2120d64d245dd821b0f72369471389331a22458c15e92dd23b6498c83e82eb07ee0c1c2b1421b9c422eec9a4906b043624cc6889163057a4b748ed926305d60fdc1818cf520fa00041414303a0d6458c1698307060641f42b1c71f03d6142c52e8a7511ce17f405e92e50a6255e44c14303860629e2183c1f901921d0c2b1430394ee29642fe87190002238ca949361017a1fe43ff87f50f5e1d8442591dd01ca188c312814d04f61a24183421b9c422eec000821b060641f4141d34920d607ac2858a5323021f3441386912b8a260c1418a7486072eec9a4906b000229e453b8a4f14721c641ce83c50f921f343db877126ba0b4c16a8a430d5a46344bf87ab11b629c4295848702e2149210dc21b1c424d2451d872b2af2198c710907d17764d2428589830746045c2f8853d06062c1a51dc21b1c422eec9a48a770e5655e4331897f0746045c2f880a106063e0c6158f1286071b4c2fc83d7169617640fc8bf0843700046958e21043638ec83e8bbb269241ac0008a3b14a60c0c1ce918105061f1453a87bb25c6291c1d490209c7738840008d2b14f1086e7108bbb0002086c83e95791a560c0e4c181eb0a7a46ec8cc88da843729e451c957912fe0e8c08b821b074e0c0c5214e27869629e26d2c34b1b4933d653b8a4f14b20e740f4943c97e3135426b8d5319ea2fc2710cb5b0d3916ee8ad878d09e213cc2dd94b29b0b56546c24e1d82160e2a70cc10705d536d66da83471fb52e2e17491732415253e4f48bc3072a2ea2350d0ff2b2212d4ac745898b122e2a0c8c94f0a06255a01ac035033206443504c0f89fa303a658d23b13d12e9e5de8b1517aa3b845d34bbf977e140c27e8bc6977f2f3c2848bbe82db00740b680c087cf100465883e685030284140451382b6144a677c1c919dd146e271851b09bd37e62398df905a138466608d63023e35020cdc19b0326030265bcd2b02c522e6175888f0a0905f60be88b894cf3d6c81c82f92025041e0838cb686f70dec8cb44c19eb640bc81c811f202512a60e7812a894b299c25284c10951383633b86969bfb141c54d4df9810223b26f5c5011639378e000953e9aa744448238d5308623c326eed49b153534cea6d8d33048131be215910e915331bc454843b08823e5a6a1c00128852fee6a18bfa96ef2dfc2808b769b9f37246a7416d865e05b4a0d4dc98bba109a6dfc367184a0d726dec58f084d36dea1a858f270136d6549834d140136c67b3905905f2406a6d7d1130c7a2c9e0858107164e0b9a28dc51b093136a66868689271d10b62ee842c9b4b565419a8a3a9b3b3d6481682f9202136662208f689b2f106c3324d919b223bccab7903c9b23364421e843f1df9364682984411df136368a88d4f9a9e3bda6c4c5fb219d12c625884b91ec936167eb8a149af317646fa4d238da6540225fd395097e348a5fbc72b17ed35de74484e28bc3223c25745dd8bba17826b8cd71243535ce040929305a135c628c9050805b00b4018802f1d791ee6aca94710f72294a6b6caf506b91ad623b86b483b719740ed4b2b82062caa1f1c4fd07c52346398867711a135ae3b295ac9acf178c2ef86949aaf1c9418686969aa7444478444bfa72a3ecc25f90f480bb1c9402e4925877624926a7cd4f25a23bf26a7c4331a9d14763d6851d038d353e21d8ef29a97123423293ba9a9315340d74be3a342479c371433d97c60d3419e8aa09a8713f494a42ad855a3f7a69fcad909fa2b4a69ac4f709e204f42e2448b9e06122ca9f4d3385ae0b24a3d4d2f9a5e51da60ac725182934be25b84b3207934ae96690290d1240b2694cf350541)) (q (ReplayFast.packedGroup 6 0x458478a4cf9a2a233e2006c27100192fde1db8bf6935f0e9c83341378e3e04da428c1f3135d09b6078826c844f029411344dd8ac2137238bc1e10e2d0ff61ef83fc8cf31c9c42842758d8219e20a0c14104e901460df80508d5f16843574b1b8e4a2c6a5c4ceb117112f96000953a93cb27941274653a93e3c5c2fe8653162b2f842858be484d309a458a4d0d873228125d8c3a307260e5c4e14ac3824604840114a6f85d2387417342b78002261415b8998945328a41d1839f157928a64cb839d13a9267ea7e8abe90ef14dc4cb4641813a23d2311d45b15a62b0c55b85fd1d851166040829d29b1100e47d8ae305962af21eec8fb05962b8a0b4d3df02d10e6e4b78a01073628a214bc41508ea1164200862282d305a4950410b85d20b9c08591e882d30a5c39583b71a3a106c2d285ad153e4ea49de919707ba05a4a80824710fa470c20143dd8e56267a14bc5e90c8216b41ee8bb107ba16942fc820f002a004468e93bd153e16b4320841b10ee0eec14b87290b1a1a047b64877a3aa0d841748877229e273488b83930c9a3d4214bc1ff0b4a17e42ec93bd275216b4057841b14de091c14e94d9052e453c5338f21222d0a5e14b848c94df3e6498881ac87bb16941ee8e6f02c619042fc85d90b5a02bc6d443dd9a3a169453785f9041e00549de864108360f748ea836105d221dc8a788f9939a142c4e443dd8c8216942fc85d9277a16b4057841b07ba091c8ac94d911f2343453348f9a76a3cba1eec5a5041e00549de85ad08360f748f482eb22c63e6419488f91d893e6610e94d91e750f761dd85a50bf2083c00a85ad08364ed41ee851a976339bc7908f98968b0e4c5a28bb115253e6673789b5152e246c5b78b510eda078439083a1251d39be000946488c326d454b8b6f16a22dac39087aa852f0c6c18c83bb0aae1b2c2b48f2f052e39bc9eb82eb1c320074085952b08c210aa76ad15f01290a5e1dd829729ea386214bc2971fe135261b381f68c834d949ef8d4888073b5420a84030c821a0a76ec21d262135260ba841b035e3b746a485550d96169410785ad0bf24ef400a858b1156125c1759239002e5364260d051222e130245ec21b11790c7610e831c9ee31a2c3a84f499e92058a728c6fb1ca13d3629e95769e773d3479d4b37966e21da193c329064e3dbe37d8afc9edb1054232840a9ea7408481682f720213d469f78f849e9f08941964f4d9e9a3dac17d90389e9b0bf417f8f5a91ef0d2c47b4f4986a22bb27a1c35113613cee810902d06023d6279cc1e1013a48426b5c721079652dc3e481bb1ad5175e2eb83b9229e05a4797c3bb06361632689d1071a2508ae3c686e304553ca60a68e4694df1ca48cb8a6e9e4f1a242cb93a69d9f103476784749e47450c77d4beb881a2faa78fd0350d1240e278ec3bb26710de618d8379038d3c6e08b952527ed3c661dc82e485b70b6c0d34f17a93e3b0c3244f15a72e53da789c4b719193c4612591b489b3136446f84989e1f46c473f4c0f8a12303a321c6430939237e46f84e299a30dcc24642e18cfe0b84a8291ee96272c4c6684f0da31613821bdc37b0aa13c2e4c1809d11cd3c26778902f086a40c2253c4a710c93c1e27184d9020a474a780d1a127661b8a3bed45d0efa514a77bcb6f253e2d42658d16f12c3258407f810106f917862f086648a67540c2998cb09dd73d2c7c38f911cbe3f9479f4ee996a22e7c1cc89d09dcf01a45104ee5807e2df2686d3d506023432771d3f523a603fc1974edf9cb639fc73c811f1d0d3b760e581c3034d107e324949f056a107a22dc45b08291df609081230ef93b6e04793ba82073ad4095912302060cba76bc64508153b56765841487070c6418d83830f4e0302231c3f726c108ae746822b23d601542314ed3a22a45cc26d4ecf819e118a069c86f0a162e9a067c0cf01a53b2e2c68615038d3b1e37e90f0968725f45a14ec58df6430a761c1e9219d2de67fd93da892312448f68b7902d53aee2ff92aa9d6f1444737915a9d6b004c9ad4eb18a7253fa1c1c0c107063862748c9eb13a2232c79589da9d1326d429b8b6a9cef1aacab6437b8e0a0dea739c01b2759190e27d91f0893b12743214cb1aa0632c2680c6fb1ce50e169eb89290709190e81d90dd093e43ca1c2c387070a190c68045338a6614fc4fa440388061052739c7030e161542201c40308e939be49493d7231539ae04e80e29ccb3b0421a8f8a9caf395c72cc2e7111e18ba72bc38b02d2072c44787f89ca31c0c385870f0aa12c9e59382e89c9319142c84bc7886a11048764b9582c60d445a74aed95da0d2c58a45d3833a06542e94797866a0d2c55443458f2e3aac2218e4e867727a404d8952866f068c8f94333866e0cec1a2833317290cde19d8b87066e2f1a722c8fb013a265a71fcf2d08663c9219dc16316a20cec59c4b37966e0bfc1798f6e966f3e5417890648e2b0bbc59b408d811a1c5271dc1030a090f4e00a83d28def1bdc7774e2786722622710c0011ed23d1c1398ebc990b0a1c14f4a1b99ee286c99849c1990a392a19fc9c1137a0cfc4ec409783a2025a4b8c983067e25c25f8d4bb11e12f665f8834b06862f6219ec33d1c4210fc22090aa9c433c4c21e8f0e9b4b1ab41d64d8d835e36169af86e09a97263404e88f099f347a49eb809299eb3c6c78b90b90886) (q (ReplayFast.packedGroup 6 0x5154476825903f61e9407a94a31b31096665d945511da11cc0ea80951b3107563aa953e8167091c0598359293a23b498a8cbb28ba48043928469082a09647f581d52b650966a4e86970f66006c7f540b381661b5c12c86cd24e9096665d80b30b4a517412c8355079e517443d81f927f211cc36b81b1082a1b042448bef094a2f94708425988e60d841d686cd1a3a0962059c471197651741238469082a02cc0fc835503620f3c07a80c5097e1a0c08685dd8bba2f42341c63f0b8d12fe2398557074e3964341863f17ee020479084be8d072e345f284bf905e22f2059ccbb082a11a41c7887b08e60d8443a83ad016647cc1978375097e1924249d53f293e50f458a40b386c20eb424984730d9e155c3228683065e0e241ba808128e602cc6a746838e161a044768f7103aa102a31fc4eb0b7218fc3414d999d4e39446a7482f905e3c6c6cc8f5c911b02046a744bfa8e611cc7e884bf00023944759861b111a4e1c9034eb388e60b5a3a6c74d0b913aae12391c49d4f3cc450c83011151394600089009c9f3fc47f780da9c7f0edc7e48f1c9c771ca436d4c7b8a224c64205462398f6188a708c0f51b223b6c2464d7388e635ca6e7c03b0109372ea5c89989a1b0e7c54b4cbfa9222b4a3d3c2e505ce005465f439b8d8e1aec3d3439787360e5c686896a9737017c5cd40538b06014a6e1c6ab02d522364468fb4812302441bf827d1c3113e672884f89b2f38446464d59a232071a668ce7d1f86011c8178e7d1b9640d228fd0571d6608dc7ee40938a3e024a542ca851c7e2f1e5e3843b219932ce1c98aab95560e644c64bef89d63b2a5d8d4ab187d2de637d87030bda135436d4b2b96ae2a6c1d089b694332864a2b4a85a2722f1c79b487797622d12435c5971b851ace43b8adc8a474c8c8f382650d66148a426c3b728ba06c413b418788e6061a3fcc5ff0fd109e69ec8b1a822307a40f38940819f074408880ce840f0c6c207417382e6154c393884d281e1b6c36c84c90346153c2a987f910d60d840ff8d0508ce0eec8ad92410c5a09e403983e482e7154c4d783b70e4e219c42691bf26123414a0786db079a081c59592df1c7605cc18c86070c122fba103c7270aa6503c36d884d0db20f3423383b72ab64904a2584c90346508c103827890d7569c1b3484d8aa61fe42718555015e1c9c433884d08ce0d841dd886a925700046a7484d909a138c39a80af292648e2426c5530e6a0edc233884d10d708c49928dce909b1cd46bb82311a9d1fe6992959c8ca73ee42208ec88c8710f42198fa68c473aac753843b1c9d180696e86008baf000454245a18da23a2a2a9c057093b093495044918b42365a12cd3bd0bf23cbc12c431d81024a2ca6c42a3843a4b4a14bc84d11fd03465a8886f16d9015e06880570b420a5c6cb86d10d721b1436985a101a24a841ad86930cae10542308e490772356214bc0570da21b142d080d10cbe196c14b82a3268e45ec1b08d1d0bf24ef40e180af063a0fa4ad494d909190a8e24880d108ea24cc02b865b1a3a0fa41dd82a3052e197c36885a1223e3342248c2971966015a14bc0570cbe1ae436280d125420edc1aa8021052d118604094d9077a071a18ec3bb063e0c3202bc0d125420c741ad8725240252749a0867500ae3b5c230945b0c861242230c31d00ae1c942d2911f04d602fe2ec848c80af4f7c05f849d063a4a8490086750ce64d0420a948906b60d6406885e906623c842eb84651256154c7b685730a8a188c230876d00ae1fe441745d7893a3c8405f86d7063a4a849008673082a5224392835b01a211d4229949d0b4a447c135886b1e12175c88b40bf863a4a84900867526825274392835b01a2153c2aa854908ea07fc22d80bf27be137a24ec31d2542480433a841527b25274392835b01a253641238ca089231624a2d431d81a23a2c0b486cd0d82124418e93c90aea106c1b081c525ba1a042d28e48863b124478c80d1066212741b0831d1266194a24ec0d125420d541db81690d821b3414b449181a205a436086cd1e323a2c7e08465279249b420d8491015e12745bc945b09193f060d68f1981a23a2c76b431d81a25364950831d06c1122668e841b27521a0c2444ed7a7be138a426c001297a2b9a329c5e90ca520be75e8eff05f23bb2068c0d10e5a11bc233882f082a17d42fb948904d6164436886b9080a124488f88b716f2342a417c5f50bee30ea1bdc5a5267d034639385f50bee119c20a846f0c523b5c068882f06f621349ab482f8bee083c00993bb002a00449ef8727081606b49e88cff105e1912068c4150e4e42f40684ed78c52105439384670bee17d435f8925041e00449ab85511dad034620a80d11c6e15423d9cf190f652a467b2901905f2415253eca9514fa2a647708a9095b7000456d4e498b1a39227dfc39d255d3ece0c78124994332841504f9f8176030c4794e8b8dae05a2151c5a108ea4ef4186831f05450a5e20d829692e73a2c569439787460e5c4b94f999c8e08f47684f7180060c6c8bc4f5188de06b25f4c55b0abe15845f44f438e1644ea78bc3150251143e8fd94c50a1d3c560e491ee9d870c1411944a78b32129a758cf4302c51a66a6286989ccb141c4bf4e1d9cca3e1a33cc3bb0cf118e62fa863880a3073402844a78056129a003c239000d08ee11d8f709b53) (ReplayFast.packedGroup 6 0x1f343af87c30692039226ec46f0839054e20e846f1336054c4c987b108a313f44c8415393361c2c3b384e51336107423888c108ca263c05e899903ce1c2ca798331010217ec26e815312d60d6c4c687212962433c90a87cd0b2a1f0c2288653a29a4d2a0a9c0bd03ce0cc42fd806919f61d6c3ab87650fea11441fb87630262521c0a944dd883a11944c7870b29e60cc423888c113321c4c941898d06b602bc6ab896b290e04a403486531cc6104c7ce441d932e51fc4cd85070f6226421e7d1b503ed0e362ec8e2e8247098cad94051807e07e41e791b5071a03d443d81b1018a031c48e8123020a01445d98ef482470eac0924051883a15ac835841d0ad6048c02880828247048c09488310cbe237a1c6c38d079f00fc0fc83b7079e073c095805103b10f3e20e856b007e07e406280c701924c7c48e810507b21cc41e78362883b048c9618123007e07e41db841d14f21cc41ab83d914720e3c09991bf024a0764675897f0202041406480cb03be288452c888b025e28445218a7114821a9426e441d807e1a141b191bf0d0a07e41db812503b233ac08280c9079f2ecc8354123807e11c43c183cf06ae048a1e7c03f083a068c0928ead1a0a134c6b783cf06c6489c8da881d057910760fc841d007e1e0c8ad8357238641aa20ed58d06c501468da803f03f20edc028812106c64c7c39880f5083a0f623f3d2c31d5a470a3d9c3151cd90b962388f028247456c83540518242048c0fc83b7263e03d402880a5186d09f617282e7003a09f23c1c4c926751e061a18b7e8efb38246568c968e1b475488742df8b660b7a381d15b09ea3d0c6d345c5821217122e5c543090e172c2ba87032a211b3e0e3831b0c5d1b0e3148c548813102427b46198c323a0a162c001058a25aa0c1c1e103051a0e43d80f50192036a13bc78d04ee07243b1463f863e356228fd1cd0a3d18660a68f6681bb03749ef8088883b067c65840dd883a256c06e441d883a037404485b5834614ce9ec94a4883b037404481291762022406e81291a0a4c541d687250d5a52fc36c84d3240219cc15e40dd81124f7c299808901ba04a475a8c51048e00fcae0820f123a51242c1858517a210745b8863f06c11076756810c81bb03745b880dd0a6602241b082470efa2de477141d58a9e1b8206ec5330112517443d841d011200fc1078585048e14cc43d930927ea037413181b111da345c1b040dd81124fd401f820f0b0a5704123853310f651741c7847328e656cc0fc8355079e03049fc8bd10ff6534443385b51e0e14ac1c48667125611cc53e8d4f1e62075454282d70d121c7c30c8aa915c2037455945b583f24d1a20ec41d0b6a512231fc5110579173677f8441208516d60628ac28a6714cc044803901d603c46588051018202948918b7106c114ce1c680888913000455e94e915c5117ea9f8257116d101e3448bf280bf101c02f43d18c4e16d422f4393898a0fd2190c317164d024618c8091018107565448ac915ba1acc7708aae81671c14ade9292811302cc9b2808880bf449402f408983aa2dc404442af955e142c5594279818e032c5848bd0827f138c42f9125162502c60008dcb1319022609f849b03aa02cc01d8247046a0cc406c94550dc2153c476852b0aaa16b418980b1011247a413c8cd105330e4c43b8aab168909e623980d90002240465980011dd6045c4c694f9132d04fe0ea8b7103aa1b8423880b3048e0754a2a88ed0076083c2c28ce506260df42c3858301e203ac13c836106423adc891813f10a232540458a3c84b311cc24441d581662cf40ea84e30166447c2c2824703aa4c9c4768ce523e6161c59e803b01d603c49008259237e0d541e792c3074e2fdc1738c65171a2f942998a91117909661b08259039229aa12cc37d0632448c05295b283ab1b0c059803b034a447c2c38585167a091c078808501620a643c0808903aa0d54157847308d210545888141071107561d695b30632322a059c5ad0166138c239825901661afc3658549175e106c68e846909be10545f781d484b316b405984e304b22dc41e880d9046a02cc24d824704b233443be887b28ba353c6bb95a3012a528c0608573176247a447c43d184b22dc412380b304b211cc04088ed1b3235dc234842907a2109a12cc0b304b216b49ce43a58c46053445442598b5a096216fc28700961f9a12cc0b304b207e49878355079e07e407a84df082a18fc2ee84e3111a0e2212cc4710166096427184df0ece1524a4486750ce6126400d82bc84b302cc271824706c21b3c27182df10ce137c271846904b20b8693e8d4e85bf11cc04088ed07121a041b9425988d210543618645074a0e2434081d590c6102a059d45d0166514c0a486d7016607cc8fa81d50e1a55ec130825908e254fa12cce21029a1e0a0ead45d0166514c1238cbb029207cc8fa945d10f607cc9fc841d08e60ea436786c3082a191420581d50b9a0d820ead305117231ea059c0b316e232ec0ea85a5041e004416f92010cea096216fccbb03aa16941078013002202cc123836105be3adc12c42dfa5fa176c6eb88ed05c23cd212cc47308d2105468e840a83ab02cc43d945d04b207e498783550362470c07a81d51fe20b7c72742598166256c12c44bf800232fa12cc0b3048e0962244c00101022adc56988ed056a2a1a12cccbb08e6)))) (q (q (ReplayFast.packedGroup 6 0x37c013824319b6139c8bb8fb091033eec4408fbd00ae35e2440d55d1181015e10b8e6700ae3ef47b588b91d9a3eecaae8fa30882220245cc8b91f5a015c7de88df08663e8246fc0571f7a3eec2ca82171cce3dac12188b91f5a185c2068fa319ce20e439d955f1f6210dc8bb8fb6918310347d148b9a5f6097c02bcf6b00ae085c73382431f75015e02b93651d99015e10b8e6708e63dac00080df11aa16b402b43c18b32090ca6a93ae842f46d41248037042e3b548b28fad1d9a10d445c421784923d141268f6b01023eec7aa829d050e53341e08a9f1ed609247a2824d1f0a3eec7de82171d9a224ca4984130c850f067c28f6b00023e541e08a831bbe561c545816926d922e62098fa0912700cca574881881a3e8202bccf100c2015c02cc1511f090156108804522c2015402c885e8b7b16b42de85f7183116f623384730aa610545d189e50c5216f471b8c54895b33042568d5490f3458c5d29310865348b41944877887a28ea3d1c0af03424d940cf8d848a5f404c81c82f320410bf64b28c0085df3d4c17782fd00ed034e29780d2858b0b1438081c50aea0dce0d08c2a858b309c16287a326be074c38783bd076e21dc70a84f526820dca43bd35f1ac621e443b8f1290f3026443b8c1b19ee21e46a08d471a3e00349ef8d6090f34d7c6b142c5984e4d7c162487790ee4d7c1dd83b7236a4d041b281f690ef21e49ac887690f34d7c9a0487788260114108824e8f471c4c380857da7be18b2122c57d0af209149bb46b5862a313a334c44b23291256300849489ef00f4a5744ed92a62e0449d44d982023eca164d365299a5174164822d08e6169420d85f90bb249dc2d684d8859308b41648ec526ca53342d2887b09ee103494884e285934f7c2d6939e845b08b459d86690422011435f86cb060a153c164800101023c0c2b48baf0d0213b41198da7098a016427942c9845a2cec36b86cb07ae15542a4854f0a5653342398d2b0b4a2ebc9de8879139a11a45d38b810f4508b63348211008a1afc36583050aaa533406e8877293a2bd435a822d260e06c41644879877247a40df81c91b9e517243bc6d716e20d9a334c6692a0e19a439ed4cd03ed0f5e0fc83d68cd31b2ca66866903f20b22334c6cb0dae53341ec82c887ff19d4330873d0d2d0ade1ff82b687670ecc1d78aa08647041c191889300450f4e1e98a1d12dd0f4e08b866887270e4c26283d290d33404278449d862e184214fc67717e901de03b85ad20e60a7c782803b26ca420421e843320f62bc483c429f8b5a41cc03b8441087e420436b907a80ef01dca80901f20ca01dc831800107822a4c17d8f7327be41fc840861b12162afa03bc5ad00ee12746c392a100af01d402b4077a0fe01dc2d6907280ef01dca548d87053e03748e2429fa102167403b94a91d1e47141238fcd203e186c14f87f3050e3fca03bd08100ee3c12428c519276520ce6fc82b8905f1cac39382148adb10b400e856c903b091c1b347fb88ea0c2c21547c1966e31bc43c8f848f63114c20a47839e920d0c57647758eea0d0c594477582c60d445a8452f8a5e142c96a42679e6a099a3add45504bd1cbe0f483ca8dbb1becac146a580a616a45af4643a9c2190c7cd84371f2d19be44c833c89bb30bc36c44518e161c4c763830d298110760f0809b0ee90e0e55e80a113a90c1e5b882c9859203745a9836680eb01d406e42c987764d041b042c58e021c2436e42b787062c9a159c5870b0639cc865417388e605ca152d4d70a21092e0ad926a8407020491494d883b7084402281da82a711dc3e040e788321d5c3fa923e80ff106491f406380fe018c4cb850b0a02266cadb899280ff018c4cb8507132101961ad808680c7018c4c980650a060b244cd406580c6264c228841d00fe11bc4b5806901b226648da81f706620acc03280e680ff11bc03f8985133213744cd872f1c1a1a749ec898906b6263410185e90a9e529203fc0631326140c16282b708e2230403f898d00c6264c4cd872f0eb60d644c48987049611bc4cc86a5060e1f243db92c705a6054c15293d90d2e262c337838f09fa26442a78465294a263c2f48f2a8cdf21a471d94c50b46015a0a9c07f056e266c23786a5058a26344cc83070f8a1c8403189930eb60d644c4866f075e0ef42af81530d2a1a8c41985fd01cd092e4c68061049611bc96989990d4a263c39095b08eb7266c03189930d3a0b2632f8450858b01fc4c6833106a2389c8c4899a856f11c4460896b00d201fc4c6834d0eb60ace16288c1131a1c84ad880e680ff01fc26e899a80ff01fc073c465131d01fe0fe930f12d611bc4cc841d00cb07f40f382c900d202f407387570fea48fc20c87a51329018e0a984dd13361cbc33a8063077a1e0a031c46f133213744cd8471118211944c785fd017a15840f386751102261415b83b50f62263439094b712d653cc198835905664704ad89283219e26243e6806300ca16542e881330f8606f49b0807f2b111ec60a986750e5e0edc3c1d4a7038d1d961ab8d1089bb13743adc46f133113763ad898d08ca263c3b285fd09ba10723b2c46f0d4a1d6e284802113211a964cc898d0596107623888c082a7054c20e85091321137605e81e70d49107626e899902a61074232898f010217ec23888c103ce02f4010898d0d4b0d44acd8349a19e) (q (ReplayFast.packedGroup 6 0x42ec8f910486069c2d1840d1bea3e24239846f182a336c47d84ff11fd069e0e28e5f1eb63e4476080df00023e1c0d3843f1eea3e3c36880570d1616942fc869908e623fa0e2cec1082610447c381a71c3a3e447c485a5087e00bc7ba85d90b5e17e47c7868f0da2185c85d8d08834f00a42a994cd1f0e069c7c584310cb6037416e8f5a834f11cc2ec92c4811b00a4046418d9302026c509417f8eda190403140a38a6e248a03dc2ef0a5d012e02583fc808f0ba48b9801b05be0f92022c609299100a62d68045191a16c401480471a8a01ec60d8c771a820b14660817f2826358a03dc02900f6358c9af8029008e35140a78cc080f732340178029008e35142d88599008a063411d8d41108234549c687db095a0fba023c1d7005230b40238c8d00f6154c64e407b8052026416280af2826306c0ba8d96808f16c4022823d191a0eec1db80d9269a011a014c7130e0216c40148099058a01ec9b2862d03ae306c0228239191a1c241dd870f077a0edc2308e51282603641b08685008e30c461082f918c101ee01487090e261c0438783b700f611849b2862c80f700a40228211077a0edca47883280530ef41dc8029188e3234636877c8053074c23980290b6201141dd83b700f62d048ea861b1a0637ec0518d0f034e0a1c15a8d270e2a34820d3c3bb077a0edc63383bb077a0edc1a1833515f1028e02283bb077a0edc69d864f050e2be41a18ae880f7074c23980d9005216c40228239191a3494640802f00f6343c1678da280f7320403d8045050e00041dc83bd076e362c0d3938d1ad209541b5878f16062bac3a9839f0145069e6c58c81077207140e683bd076e33240d38179114e2684102899c83a7194401482ab0002074c380870f08de45ac34f8f02855701141088ba2805332340eb82ab005231c422085531a7500a602282870e9a00a20ebc24d1c7d00a6646804504220ef41db81d71066321c1268c3901be00a23a6c00107720ef41db8d9e8b6316c46dc83b90e260114108874d146e16c40e281cd077a0edc6ae8d3700020a1c5418a8106d60e546be8063271a35ea3a6c04507720ef43a68099269e306c4388d5d1a6e2f346be474d9c623232328c7090e021c3c1db84608b6316c404c8c8d087e38c436b8e2283af1c241dc871303ae1c0438783b72952343c1d694490c5a11822d8cd5d000201141dc83bd1836329c6be8cf71a6e0a1c53f8a8082ff130c0bf4047808e00ac2cc85b10e99193e02293331b0118ce332853b0d29188e11e87508b2746848ca456d88a6465229ac17308e904fe0ce808b0a324d8c08494a30b1e04fa014c0290089131628c8b0b0ad90b7647c88c084e3443c311814b115101e608b839f061100b62d58f5d0b0a12dc2d28f6900f2216c3ed9313287210cc72d802d087a3d847b2936308223d8c1f08f5e81f33d742208ebc80f316ac7ae84b70b2616947b486890b0a193c3188f6308823af421e84331eca4d8c7b04059a36a396a026c591232e163436f402399c213141fa8013002a36da006c00d087610cc21b802321b22cf47994023801a10ec21980791e4a008c1b98f9c80470034219843b1e4a504c006843308763c9432890b70a6a008c84a82fb21c2425434e9342804742dc3f9900704e200ec646814d1d523f2412690e1240603e497a906f032a067402c804d207e3f5401184111bce043c864878f21aa1f7c59740f9860203e431982dc8a6b10cc21d8f25282603bc7548113191a14d2328cc8d034a504ca498cfd01de3aa48e98f9d0a6b052c84a8089238901e603c800c85bf482c9d84079886610ec59e912f0826495472a814d1d9100360068f2d088643a42f48bc725de003479685e9178e3ea4209896a801b244405789110b5a433421e90e906e63ea4018859d1c0605d40ca819d034a42fc25c803b0fe640342e8853512ca43bc180800d029a457483a8eaf21ce043c328804d0492008c11a84111fb201e482482df21c925964b2896b829a3aba4b2cfc9029e4282488c0ef1d5e16b4866843d21d20dcc0a68fa8833f067c370453584e2524c85f422783e6089a116c6d10459092e29a824a8bbb075c2ee444f8e52113a33ec3592369102633e8408822307ac08848f988e64b2209bc1ef026d237e1638d6a82db0eec0b6407183e601c245cc1e50a7a028493d91ba910307ec3d246ef8cbe529232dc6d30da23e3a227c6ab1221098e05e815b0832060c3b487f51022113c377884e811b02341314625a81e1c9c36c865b1949143e3128063013a2352253c0dd06b9085e0648d2880bb1c94287805c80b30acc944405791023e8445c8fbd00ae11047664057842e22e47de8f6b1f76186c46f88811f42167402b8cf100c2090c02c8433087a3eb47db88f907de129c3ea8f450e7e091c6738a651f461ec46bb94d31d1923e624d8b8d02134d8c28c858f2946125ca14810891bf22047d0802b042d23065b88d72917316944408fa100ae4d9476684350bf217647d648819102085e10b8e6691033dac7dd824311023b3401e93651f7a165430d88b901b210347d18ce710721cecaaf8fb122ee3edc21b94af1f5922e67dd88811d9a4d947de861b0002015c47e8fbb11023b349b28fbd0c361654121806100ae33c420684711f46339c41c81510e763e149a580dd0a0229da440cfbb11023eb421c8fb71182) (ReplayFast.packedGroup 6 0x17d423041db83b64d4c2378b20844f119458b41db96461594036890903ce2c9438c8465162e02f42fe82c3150d07360ad8716836b105c3134071aa9e27a2036c06d00be06d403881cd073a28b20e6c1e908e62994a1e846914a901c60ed805f00da06d40e6847103d2533423980710be2089c1a6846903d2433c2fe8bdd0a022f82113c7250cea529c0fb81c7066236220edc05f00da53341df8d48839b11c4239806d293e2fec33a8b5b240106d60368b5b08e2117a038c00115a60b1c505406d80be0efc0e6806d00e2000412c80810442087c65d94cd08e22b442858ad503b619d415e4071836a091c03841b5a99a032414d88f925a611c42d48d292826083c2d6863b2892517400995a3147a171a038d4cd26be1ada036c1cd00be01b403883bf08e65334238846901ba21d434e849282c307cc0b080ef05b501c60da821f01925334a24807108d2037465d89e4836b533406e824e80db0e3c1ae83bf222e0ee41c781b503e60324113918d2892041c03643b987720e8468643b980c60e744da435d819223b414d88f928a908de1a183391671073654381cd08e62c8c02f81e9287a11a458b41cd80be0e7457741b780022a1a02fc1b7039a08dc59284731646017c2e08a1f08d20d741ed844c86bb11cc03a872b0b5216320dbc1cd046e2c94577805f06ba565c5b8807506aa0e3c1d3864b15f606dc582435d839a287c57f819c846f017c98a91b500be46fc0e6805f262a287c0fc82370132464c426819c846f073457789a5022e04a402f9315143e07e48c991c5109a3af472082371d71073602f80c903f2533407a959716e20e9c94080c91d5603d202fcb0d00be2adc3248315000211cc5e28b5113a204a49f783a3039a19242f88881178214dc7b486d71ec9017e5a88ab700be274409493ef074607341d6847117861ab4392835d038e19d412d435d88e62f142fd87e880bf017c2388bc280bf07cc06494cd07720d748fa80a7014a01c410f805e877315ac12d435d88e62f1455b80c90be253340f5856b03e6000423481f7176a0d742fe8143230a03040b38b88827b19d430991e108021b8c09e83b90cc11956040913b29b119463708da50db1193e82e8faf00ad0dc68bf837102b2279a322c06303c60784478464192362dbc5a88e1316b9131652a8a651496384c46e402980521312084c0290211129e01484a68c6700a4319404d8052013209fc029027d18fe0148960895300a4254432380520c8a31cc02916990e4e01483928c5f00a43524075805201d230ec02910d1182601487fa8bc300a436140898052022206ec02901b9174e01486ce812300a404842b780520ada13bc02904ed171601485c48b6300a43414593805218fa2c6c0290bc10de601483788ad300a472445518052312a16dc02905b514be0148e56843300a410c45218052217a28fc0291c3100d60148034885b00a421641078052041a038c02900e114760148d66833700a40cd45058052355a27fc0290a3913ee0148dc8895f00a463540f3805203ca256c0290aa111860148c14871300a41c4426d805209b2042c02901090df6014837c88af00a434a440f805218e21fec0290dfd0f060148644877b00a431743bb805216321dcc0290a410ede014856881b700a406d434980521412189c02909f50c3601484ae861700a49fc42f580520c2a177c02922e9076601481d8839f00a40e741c78052071a060c02901810b7692f848724d10b3e20981f6858b47b4014888f09f50ace085921c855700a4186425583da0b2c2fe80bd069252c211ed0371de208ee220902e84733cd4949414b9d0a052c7b440d78052314406b84a884670bd417b8056841b0a74393840f146e4902102c5030c39075e392865f005219d403a869a83a70c14127402d805a3d9a0d3c07b02c500b60168056833b08d48da819d034e074c11a92a10882147a0e9c19d046a074c121823710623f520e9c19d046a074c11c88311cd1074e11a88311d51069e0d3819d046a074c11c91c51c85074e0d38235238a39520d3c19d046a47148e7419d846a069c0ce91c51df506760d3819d046a20c47e292a10882415a0d3c19d046a08f40d391c51da1069e0ce823510623f1411e844125423f1a0cec2351d0620c473f819d00763e649f384411d09067611a8208832b091c159820c80ab369c8ad922c800f001c2d68f86800f065476080551cbe001c12491c4832b069c2208f92800f3d6c0d38f931f22186c79f82390b3a06547a587a110721e248998006832b07340d38f9308821fcc7604055834e3e4c2ce81cd1eb63e44220861b1d8210f421987f31f1e3e2c7a58195190a3cfc02a824703a506560308ba30052069c0e68f5b1f263e442208ec1087a3e3c2198f8b00764bec04590c11eea02ac0ca819d0fe6186c02a81d303ae081411291231892115c2e942059eb6069c7c98f91039a10f47c784411d8201542198f8b0c36369c1198f890b1619a41e041d7843a19545a041d3a34e160c2c28593045d07367ad802901b2069c7c994cd1cbe16b47c3843d086611047c78f8b1d82022c01d831306fa44947c8802b034e3e4c2ce861b25ce2c047c487871e7d0716ad09292834f4d9476081c51cbe009c7ad80df034e3e2c70e8439081a3e3c7c48f910486336c8bb8f8c834f00a476081c51cbe009c7ad80df0102))) (q (ReplayFast.packedGroup 6 0x38920d0c067034210f471980ab006209aa0d0c02b0256019c21e87a319d904ae09f8312805704fc01581a10256019c137412b8046533460e402b859a04fc01180670056323c66780f101d600e40e7812b03b245b4a18402b86e602ac25b802b01560ab421e8e2486e700ac03380ab1c5212f41568e3284df03bc13743138046019c657843d19450b36089813f0ac2156c2c484e308e211a45f0426f98a610f462e41a18046323c0778c3c827f0b3409f826f199e06840778273829a30f20d0c1a1015e0b32137c26f1c2a0b32137c2cd027e09bc1b98cce84df02ac09f83b91b9a548c40088550c62019c6ed937d1b5a09bc9e58dd484df04fc16680ab05fe363ca4980752389068609f826f062a15742ad854d15b904fe09f82cd06e6068401580311845068605584b7055a09cc61180ab096e00c41568c58827f0b34019813f034218fc092413f827e02ac25b841119aa543c674413f815612dc16680ef0066019c08980310b3e0ab47198e170866381409f8da8859b008c0558c8f059a31a401884c3055a32a2166c023059a327c01180ab095632a2166c02309920414166840719310b360118c89099215742ad851910a20b349d08b0b18e60e1463e831306d615c45d644078046019c2198cae820b041470f426f80023532113c43b0882371a01ac5610abe00d43f282270aca37c2113c55f0ab61a249b4850d2a3e37a201ac55f0ab61d0440795230a1a1a2470b4023844e019c05580231bb610346f98e3326d2165c344873b10724dec9d34023844e02ac2b0855f006a09bc6ea84131be2316402483fb0fca1d0421d8e0504e6008c24d84a10966552c70b8ce11c49008ea918e170046110c7124273829a33a2137c40d1ba900d611380ab006a103413784bb094212cc6678dcd1ba209cc21d8dc684e7114c9948dbd274109be01a840d0156089c34485610aba157c2ad850d1016200421d95231b8e3734229936b1a5a110c1398dd10a322b1a01ac0ab044e1a242af855b006a3704137850d1016200421d95231bca37a401184431bd909be05584a1096637a46f680230876379201ac6890b36157c2ad93690b5e1f9439d880f107214342e4849b097612cc11a826f082653346678dd1006a47f2137c2351c69089e055802f04d6019c2208e3280fb12dc055406781564d9403e845f04de019c226822680cf101c2a98c830abe156c2d292c90bf231cc25b868d0bb2143464c880b00ce54f2203c5610ab611c4234844d159109be13783c38bb24b1414dc5610ab611cc113846708de027c4a5426f80fa117c21a826f083a089a137c07d08be10d421f8dff0dae36cc2d293bd1a6209bc14d806302f25502135c4b7055901f62d19365015615842ad840d00fa11ac2ec8d79078618ac233846f1abe09ac203407d881a15842ae855f0ab6124c6498df100fa1a242b6850d101620340338857084215fc435456d893612ec91a8cd48927104c2b0855f09264da42b2c3fb00923162249c5a30fca1f8c39d880f0fda20e4a9e84931a72176c1e18d5e892716bc2cb85a30abe156c344850d0b86126c25d8617246a4ef465e446b8abe156c7028de50d124da43f2880f0a1a126c25d923519b1117e9b28c8f015615846ea868908be11c423283150aa61a7456680a113c5117e2ad845f0aa61a74572809f12cd117e2b0855b08d22fa412b8bf2889b000463c442f8c524ea2156c55f0ab60ab220ec0011aa10f0e04080010ac2157c2ad85f90c560f0c35584ad158a11ac56b43c38ac215742ad8ac708d62b721dcc4a11b990c3ea1c82dba2ce4da2156c42f28710a6e2ae855b0d690a1e01d94ae8157359400080ab044f15842ad846f08ce2b22055cd65000215842ad80ab08d211c456440ab815638f42d293bd1a7a35942fc85d91c1e0004a9e87ef0f2221641438d1b050a156c22e94d9048e46fc1ed80af1c8a32d2055c2270156104463140ab844e10346f080ab088232d2055c2270536383c20680ab1bc10a6e1138433081a3782113cdf705361cec41c82271a3616cc71c8d650b2a06746204227844e2924631429ba6d238e2113c5610abe01241fd873b107238e42d793cf1ac905762b0855f02b902ae6b2843d1c5a00ec045822701560364078829b1bee114c2b680930b160df41fe912508150a6e01592e71c71089e0d0814d00ad076e00690de836f07b4a334065855a4264142806c809706dc0258065161a0d0c5774065950e012c57783312af2269408b812900da24241d18007074e2c140ac81510839012e0258b0d00ca46fc4d2406595de01b4484809d044e2c8429e804b161a079c0ed8117053639ac07280690372287c8a380650e3e2c8a14dc53d0eb21dac46d8a86844f012c586806d121207f4113831515de269408b92c30f4a14ac1318b1e8097012c232846f162e0a6c591404b95de01b44848b210e460b6c543804b0bd2140458e830f03b619d4036890908ce2c8c66b85fb0e4a0d76a5381c6809737ac16d886f0a562a1c0ed867500960d7439286ad0db253c40e3435d8e4601b41878908809701b448482db150e1c8c582804b061f2c5c05e92ac8097076c33a8a8700da24240f382db07861f243db88a3089624cc23391e108022bec59181310c020b5480e8311061e405c2f785eb0cda19ac02542db95de0e74543429b80da095448442598bee) (q (ReplayFast.packedGroup 6 0xd9a01cc039282601f4033803901d6029405380ef03e646fc37093270752064c0cd80891242447c8e292930b063124127408981de448c253407da6ca00e2033c315237e00e407781a50aaa029c05280eb0a42449489193652826129c36e8bf5035900e62d691bf062a019c01c854d0aaa01f4a2494a301924f7c2398d4f097e141c244407d80ce00e40d18555236a03b40b04039a37e01f40338473062a5334a2480c9018e03142448ac3007101f6a66944903e6032c708406780ce0524a66945c80cf11cc8df854d0aaa5334a24945d0192528ca4c8d4f0002240425f811b115100e628384be80470004011850711f5008e011849b000200e4ab3953e8073008c24d800100720d64a9f403988e6141c015c00114222b8c1638abc804700040158023093602048da850711f611cc57182c705622af454481f9252606c41b1942d0e620f6415d9069116d00ae283800111f600042398119093605d4040812915361424572835b091228a447680071e220eb404486ad08ad008e2838a1080130024a098022801300e40d4807d005603dc01785610aba157c24f8067090211fc00485792b0a0fea033c0f7035201f401c849f005600bc2b0855f10061d043f087d9233e0fe201cc1a900fa008c0d0812b02ba15cc0cf806701ee337c25c80391c2d06a6011812b0da2019c07b802b0352110467641a9804604ac368841101ee00ac0a6844118b901f601181a1025605742b9819f00ce00ac07b802f19aa37a425c807d1be1067e28c94a30b8904ae09581a082bb15742ad81cf033e27d42b08bed005611a40ae419f805607d404e80f70882067c0e7806707da008c2af855b044e06a40ec8958844f00ac0fa80a10ac2156c2348ac883eb00ac07b855b039e11042b089df0abe27c40cf806707da008c0ecc1a10da2100428c8ced1be6550c01c8e32833f073c015819f08e6119c0d4c5610ab6277c04e894a833f008c0d4838d033d073e0e7819f00ce073c01186d3035d073e01186d100ce03dc015855d0ab615342208ced0aaa12e45ff41a981ee00ac21a843f1bfd019e03381a181ee00ac0118435088210fc70586d11bfd019e033812b8256067a07ec5cb0df603f20b3c4f11ede13ca095c3c30055019e09580232242008c07b802b08821b4401580f7005e386c6c18e3300ce127c92d80aa825703dc01580230abe156c88a8dbb0256059c89086d116fa004c0d0845308ca1e7c5fc8441093e386a0d0c0930856454436a912c82cf008c88a8dbb02562df40098167092a55940cfc0f70056110421f8e2882cf15742af855b2646059c2298465033d04ae01185610aba157c2ad84d5099e4c8c8ad812a833f1e7c60341678ac215742af915b17cd057604e895e81fb1be416e40f7804603dc0e786d11bb600ac07b819f01fa059c0d481cf0802008c1138d350cea155401580f7033e059c0d081cf0aba156c0ae854d17fd057601580f7033e333c0d081cf0aba156c0ae85091825073e07b80fd035200ac0cf816700463744a0c91e1081218dc21c8dc707d2073a0d4c1a1005606a414d84748353067c07b8ccf299a09ca0d0c02b033e03dc18a8167999e059c23284710ac206840ca88c883431584050809d11e5059e01185610ab6059c4ef817b02f207646e8416788d2156c0b388cf032b027c031416788d2156c0508e4481fb00ac2af855b01fa059c4f88be908d202744ac41678ac2157c238846513ba02744a440fd8ac215742af80fd02ce11942a38be682cf15742af855b0a9a301a07ec0f7033e374418a80fc82bb008c2518dcd0a32089c12240fd8a5606bc1c7802b0dea15742af855b180e2fa40b3844308ce11a40d48c0b12b207d466b8bca81ef067c0118413081a03dc65d849b09a2132c07e8c2318863134a8d81a081fb05342ae855b19aa338c0ae81950fc903de0118c75082600ac65d840d004615842ae855f0ab6126c265826f1846337c66a80fd19a6331407b941b0c024c8c095cc0708ca2f9a07ec5610aba03f4669812a84df05ec0a68c5284d714a41fa42458da2376a0ecc6d51b59073e2218dda83434da40ae8c58805700ac634819fa6be008a0cac81b0a8104fe01f933c80cf18d407e8484805700ac0338c8e815716641f7407d8b3254b4a864067897200ac647814d183a10446498ca900730b6c92140359b4215c40e3402b8826053460e4023805632ec0118035005602ac24d840d1926543c65440358056201c015807d006a02aca87803900ce04ae2068cd480cf00ac01e840d01564f04406885719ba1a24407883f0c46543c0338df31a0e35d4a1f8195048a365201cc0ab00fa543c01c802b0826310a03ec035005633a40a6841318b100d601584130156103465d849b099a00d201cc40d005702ac09f802b2a9201f4015c02b027e019c0cf83130256068421e80390862382a01cc039295d068609f819f062600ac095803900ce38a421994af1bfd04ae09f819f025605340338ce3087a33b20cfc02b027e008c2ae855b191e37440cf88192a6615020cfc023191e00ac3d1873b00ce376c09f8dd1086e371c09585610aba156c0ae8dc108a6138c5f0844f17bd04ae015813f0046019c0958c8f1bb6374461e84371126371a095c0ab096e04ac015813f00ce06847148c53039e338c2198dff033e48620e7c13f015600c42088ded061e) (ReplayFast.packedGroup 6 0x68688f8754833f085c06483208337227406582b683331ca44b1416986c2011c04f810d08d233e204fc63d0cca131c8ad82e4808f011c36a809f0b5a3b4a04fc0470daa027c1d385ad11ad027ea0985ad00720eb4023865f0daa1b243698169013e0de20b4cd91000219ba0b0c3451cc1011e31e80470b521992023c6c90d7a18f402384772519011e36986c90cba18f435e85ad02c205a4023819316b505a631e83770daa1b4c364865d0d7a16b46528f3502d204bc8e48161299a19f40ae936719165104086404785d2006c8b99459107a10541e08591008e45f42f341938cca19dc1ac91fe82d3043c8c5849507a2125a0b0c63d06ea316c00e826682bb00e40574149860a08ba09dc3fd1fd5047e0ce808280830dac556403980722d6c0204039808200e436886d326be04ea04bcb99010f14042858bce807300e40208087012d00260048af681df00243bb40ed80121dea06bc00903790296004874680bb1b2435e81c68073017402080a50cbe00e48df831512d203b428580d681db46fc02080a50cbe000402e803912d20c548c340d780020f7202ec05d04bd02a6813902b087a408a052c0a5010e01740208315282616a46c686c90d7a0c340e386650d260222052c0870082000404bd413024102264f988b6810f021c02e80410d8e1aec0e3830d0aaa0c542d485ad1832083c33280110d2611dc33a824f1d8603bc49588b680bb0104044860f0c162dd4043805d012e44dc04fc0811b21025e75a80810dfa1c2c020854d085a44dc6a7405d8082022402e863d0b52227202ec041010e025c044860f29e2184c38591bf0b523064107801100ba0bbca06409799de1b54a0c405d810e0224309860f0e16010402e824f0daa33bc177405d808216a49af80810e0a1bf438591bf29ba506465591e30b5a074c1278011002a506c19582ef0c1a01740ae40898112010401c80970cc6189437e885c812f0224043808119763642044c0870dfa1c2c2a6855509f632ec4464087a826010203ec3c108290116319841480830114020807d007246fc054854d0aaa025c0d18089000253640408adb0e4e021c3ad85f70bea1afc91a84ad124a1dfc65c905e811302240548097034615540208ee500f5022604b804127be02240524097815215542a6852b008a010401c91bf062a025ca6c80d70dae106c79d809f01da125c00a913c81db16b4828409f96de012c54b891b16da027c9c540d780821a7402280d7007246fc04b94d90152155465d81a5008246fc79087752455035e04b8039008201148df94d91e761b74052cbf5196d025e020807d010e1c9c05485550a9a01148df8cbb0292035c052862d264a242c130860724fa05740768ba3065a00dc04b40ed84920aa2054c0ed008a010401c91bf02ea02a40b086e1264e04ac2d683a904be1e9ca6c921b023e138c199411fa04640b47ac811f2021058602280a9008201f40b086cd0d8244f454f801103a61cca0b0c0ed0277169488f81ae815303b4022804100fa00e48df813b0b4a16b40b080a929b2020448285f50aa206ac3a1416191560ea497f81ae815303b490d813b0b4a011402091bf26ca44f454f81af2832004400a86cd02d256640c982eb0b1e1d0c054877502c1064e90d8ccd0eea33ca0b4d18b22c60cac32c867b0bb2064a0b0c0411cf504ee0768045008200e48df86e123e64c9c09585ad0752097ca6c921b02c2447c01d85870276408c81394af0862409209dc03b02d2458c1958cc70eea04ec04584e103270b6424c4169a31656643ba4161a436506491587751e1a0caa0aed1d5245503b69ef913f007201148df80ed29b204862d68d908207247466340ed8e4e15f43149326808b03b401c8315008903b6076812102060574a07916882bb048408181498b7a01f2090c0ed008201f4927821d23e63b141d4887c820703b40208121020604ae39284dc820746fc8ea812102060ea40768039062a04ac2c2847523422f8c99891e7081a0432095c0ed008216b488f833c824300e418a847525924682081c04101da00e43708ec517ea05a2077c54d27864684a6940ed8aaa153401c831501da1c9c39284751e02100409040ed807201f40768315008a155402080ef0d7e040c04385f70bea12b40d64121862a06b2081c69d02d103be01c807d01da0c5402285550a9a01048df86dd0db60294927940f077a11d45fa91a11e024f0c50d840d0802080403d80011972443a076c6d70aaa32ec3c586d7034a010403e8039237e0c5423a91a105461a749e1870c81af1c9c076404180821c9c06b936501db1d6c73a862c81af010439385ad01ae18b404093270c0e15341704041808201f412680d70b5a0c5401c824708ea4b4c8df94d901da03bc07bc7b11a9d03be2d68039237e05d401d87f3295e447c9cc88ab05b2161c24b82eb09823b7c0d2814d1a3103b62d680411229035e01c80a78b5a154a052c6ad2161010603e824d0081022619b86dc80830104044895b008216d4044c04101121b74a18807d237e02941b0821d007e040a052c041011250c401c86e12b82066401f8eb50952116c06b40898082068c99391f3075244fc03e8039237e097c2d692911076161c6bf8361065e074418e8d90808301f401c83150112010491a85bd02423fb46bc8ece811300e42a9407d879e46fc6df4067984a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc02485a10aea070c2d292c90826195405f85f880af0c5402b847107b61b44057846f259216b41c684590919015e23883db0e521b440578575081e4b240e18049071a1954209848c809316949de8729275217e41dd80490b4215d40e1913b08ca07dc127836f245a13ac02a404983ee093c33a8465245a0dba019d2c306c1009e02b8f83004e00cc7bb8cbb22ee01247c040579eb2009c0198f770a562a7c72e8cbb1f021344416840d0486015c3a28f788093134420680a500ad00ce7c08f5900663e0c54f8e5d004e090c368883700ad00ce01985631cba3e0402f87d7108a1f5439f859d1eb2000430d93cf0af617ca019c5e9006500f61c08264804f3d6401e8ebf1efe02b4045803d1d7e2a7c72e840d19763e0401380df1ef2090c0248cdb00d6139c3a78f7d1086132c7938056811700f475f808b1efd02b62218f82811710fc7bb403d9efe00f47bb808b007a3ddc7bf8039015e10c42348d9b1ef5022e21e8f82807b3dfc01e8f7b086e4d947c1403d9f0210340458f79007a4dbc2148f830896104c72e93af0e7602ca01ec08b007a02b42068f81007a11cc23484711eb2366c8ca8f830b0a186c880826b16760faa059c83911423d62019c4131eee53347c184411d7e00cc21994af1ef5017e2ce805f07dd02967bc83e11ef9017e24d8cbb1eee1104219843d1d7e3dec7bf81092121008e000802300be06ac05992a301021cc405240b38046017c0d58001236a07dc1ab8a03140202cc50282d502660cc4398808103fa470c2ba838f0f4a283c97187bf0f6e0c4433383888167008c02f81ab000202cc50883a7238502ce011805f0356000439880810ad64a8c052c67506b9017e05286170002017c69991b503ee008c5b88081004602cc02f80010192285400094b48193029402f800105620d3a059c8ed2526032414a836280bf051c02f80a501c2185c2388241035e19346a1405f814a0384158861700460efc059814700be06ba0a3c021004502ce070802323860f6c040849b0166051c1b1819d063e01720a3c14700ad02ce8da80e10046470c1ed8737014a185c040811b06c6350c0d1846d11da06c494980b30b25051e3f3802281c300040118a1503fa14245dd40a581c20004052846f1425038600080a50046284c23987350102284407083cf0a0e282c3168553081a0fcc1ff92a281c302940008a110002507c052c023014a0e9c01181ab000202940708ae723860004a5040e1804606ac04080e11bbe0d8c103888a81c30e9c01140a58002029401c8062814b061c0ba80af030e073c2378023035600041578023000206ac2338f032a7e077c8da80a50a7a142c47f8acd013a01a405e8e5301c215243ab81b315c102960ac83b103be05d472288fb159201a405e80e10eae1d64052876b0266051c552818323b61aca0e7c001030e23f401181ab00d2000447e845d004602040e9913b0542479c0ec83db23860a541158acb017a073a0ecc00105ad074e0118001016a0b5c0e7c001156205648e1838f000223f40f0809d01c21d643b5944d2655061e000847306da00042398023035648f2015d34f0b61008e8da81f706ce07648da81f7066211cc16882851bf235cc14981d301b200040f98187289221ec0fd80630056008c03681cf0a7a10343b187252956197c36d838f29f254220e7c1d908e60b4414280d9236a07cc0c381fb03ee00046fc8d7305265124031802300da48c40e741f383b246d40fb8eab1bf1076641782150572020431685f50bee076433c82290cfe08320ecc1d906be0f3a0ecc215010207420e9c8f91ae5074612c87bc839f1a1c3b341bd846a18440ce41af800225ca0d5c235035320c48da819d16b60c9492441a38002211c54e419fa2c6102c2dc832883370d2c5de417184d20d44926416d9ab603ba0b4c5830b0a1e72085c86104222342083c3f1120503ce3f5904081d723e494940db8cc218ec85740d3896212d47ae40cb8072484a04fc2c10c59025e26984d70db1024676a8d4e811b197432b8f3515e9011649489ba803f16a431e801f0d5a0232012c117073e001a00fc01f004a07040df804716e211cc31e80f30122025c36f804506c24424332831b042e13440e385df0c2a1052022c091004a06fc0e080f30c7a197c28e8cbb0089025e01281bf03820df4107804716e21c9431e9109042e1b1c00f8043012a0432048c025037e011c31e838b011b0bac00a820e803f00940fd81c1037e07740238b71007211cc198863d0bd21b4436286b911f2042c11c838b06363cbc8c595750ba615a427c85fb113a4a841ac801f0119009602384730c7a067c01286c50d7223e40cd852f1e5e381a046c0d307d6025c4e490fc804b18f402380390b5a02346d781070a3e0c8418d83190d5a03040b6815506fe05c4012945d013245bc01d91a717360d64332819901220e6c1f384ae812318f41ac8665008e2dc401c84730662530400f852b098e456c1f580972b7e1c8443787f713f5009601291b4811b072c04885ad0072011c31e808d021647a418b8dbb01b6027c32f8359290e06741cb8006813f462c06580c50396027c2e340db8c7a072c023808d23d20bac00a803903a20212046c1d1012216b431e819f011a036c28e80eb008e2dc40b440918b5a18f40cf80470002068404a809101d6353a048c0911b5d) (ReplayFast.packedGroup 6 0x464013803f248e049c07f8ad30a1234fc41e8ae6801f003c2b582d70a0256dc56c400f8ad6008c569853928f2003c05c8731011102e655f946d0171003e198835b001e2afa05cc00f007214f4031400f953a53e401c8206801300e4295800f017214fc0048b4314c6057c5279103149e04bc471809d047e036453b932d05964a5c0dc87cd0ee2044a06cc6ab015e05dc0598c33075a0364991417780461aac77885f50bee1b4c3938023085e15440e394c501460d7c0e5415f8172003c0048b430a7e298c5ad872b2542219a097ca111462045c1d1812f01b24a8405940d981b2028a097c47314ee28442f880a103be1aac0b793bf0a464c8c2928a4302aa06043b787950502094c0e28a20822730a40c040d9890e057a004c0b90a6e14fc29580d514c2077c237802101c211c45398a4d14d2119447082cb075e04d452b809d017a384c0bb800881ab220435592c30f4a11bc02481bf08ca1bcc227812f071e035407081fb099e028c3dc8367004e140c08b8a2e81ab237404e84c48173003c295897f12de119423892c308de25dc45f8975130202de1a18254816b52ac0fd400f8a5615ac29e897d16921aac00786ef20d9003e355800f08e617d439385f70046143c057842f187624941b189711ddd003e00786ab0a0225ec2438525277e11a42ea400f930217a445f80230a1e09fc374897712da303424385bb08024c8c06a4005800a28442a48f40800b018c50881e50a56283c0ad800511aa11cc50995c510421dac0078a0125da0e3c5b8400f8046281c6da886e800b155c06c8063141e056c50881e5004614ac28780af000a1b9437587230e361c7c50380a31426197c007884f102a205c893877301c605340c1400f82b6008c20b841914120c94501822b001e04cc004400f816a02ec8ab89fe800b284424d80d9141e056c0f288871112008c29591470ade208c40f8821104a202440887f1224e03940719317016a06ec05c80bb016e001450489ff0c26089c20b86e30226112411480fb001e1f744328b2d08ce284a114c3f70451044e20b81128453145437684e908022832089c5e90226119c0308beb0749089e0f2856f10421fc440f881102b6451c24d8513088a111c07d859d0e71088679888a9221e11f40ed421f81ba01441b3421786023d5a10ac23314cd08366008be125062f0a100c1291232001c100820711d60e844624207873e0e740314201922e23c41d188c683f7153c02486ee83e70d340f94115873204520fbc359053d011626380448167197c0594105899204120a9c153038d07d638184f283e707a446f41d98a6e098a0e9c08f0c7103a600080e8839f0ad475d41cb972e3bba0c4c14311fe028446940a3831229e40e581fd0f4a062453c846f14f611c44738315142a17c44c1802314ea074c2fe80bd01461b9479c41cb831229e418a898314a638ac529818914f20c540e58a7b039e239c7858e1303a7119452e41cf831211c453c41cb831211bc53c4189942a00e44c1853d031229ec01c8983039e239c0e59284839f073c0c48a7b0072260c0e9882b2531074e3e78b831ba6294a0e7ca47031229ec01c8983117228520d9c15b0f69062601c8983142a072c23988e7142a00e44c1853d0136008c0f281cf01ca1d643b581b30311073e23988e7017a119c52e41cb8746058a0d9c89b130506be0578efc8347426c344909c832f00e41d640ab8b3202aa0cac34313b1063e2e6905a810b11cc042418798020b2c5e141578bae5364000850b02ad05c605394d882cf051c00082d70a1654520a3c001052d033631884a109ce120a01ec0eb004602041b0831d043a2d9434080cd053a071c2f1803c814f03ac0a392d308ea029c3c541658002100a0a3c247004503ae011808111da091c04080232b26051c000959719724a4c07585ad007231fc62f4147804602044768221043e4a4c39294cd028e27cc2d682bc828f037428e91fa80eb4714a098074822b056497040ed81da1e6414640ab822a466c0554143813a0652084c5bd0045041e09493ef004d00d6232803481fb24649f782cb2a7103c60c7819701810386078854f01fa4d1c0e0920d01c2012433191970332011c32f802101be1194083868122c620741974107a3aa0d8419e91a5126903f69a381c1241a03c4070854f081a132c0b340f18a9e0c5406f8465009230ac984842921a64d1c0e0920d0a9e1ca418a804912060fc478340e18a9e1ca402481072a15037e2a180fc819f54e4064c129000d02ce3928866814b539c54640858b4a11a4217808b014a03ac04240a5a3fe0dec7f540858b5a022c04285a50bf21764a66842f1a3a015c02480a506f60af2052d5971aa600e4052817119720cfc44b87f902c90296acb88790d8a0b240524085a99a07dc23480f100722e8c4f28da70076050c04240ad807204a2052c41f0919022ea66836e80d735b41b3405f881a102c68284da80af015ca6686d70da21b2c1838057007208b4094805700721b5c368805f0836347436583d711f20124116855727ae169421783b7299a1a74024913d0022005415e82eb0d0247543e088bc80bf08b465d405780921b442d085a52592141433b86750d3a00e42fc85d9085e1afc20d86cb0dae11d42a98beb284e0e4c53781cb147a0fcc067404988e2029c23780570d3a11c41ed80390e52)) (q (ReplayFast.packedGroup 6 0x57e23980eb1ca104f60b78022826b2e3426f804e826704cc4d88339135904ce1a183351379042e758834b0329038e3328b670c76187206bc4fd0a122572033c1290109019608c811b136d016601c80d512a6013c02c8ba913d2253c0c3809d16da2f0c96787cd0ee205644a981ed022e060202cc0d5009e2f0c390895303da016402585ff01760b0c568405981aa013c5e1895316da0d0c02c825517c1016630980590cee1c940e391d127b20d645ad4059809e2f0c5b6834300b22fe4568839d00ca1c9409e406581aa013c5e1872112a6061c39787cd0f861a141068be11e5602f4ad893610b2a52dc3294059972203540278bc30e42254c0c38b6d06861cbc3e687710f921edc963805913d2045c1cf8ad113d2254c0f682bf0676492a02cc2d32319013e0718039009e1564071803902be06bc02780650252016408b87a880b3019c1ad850100b2297a033c0271b5614045c7833516d1019609480d513d22db408b8065004e0d1c19a8a6317221de402582fd0bfe042c5b6812913d2045c0328027068e298c19a8b910ef2012c05d83b517f204d43cd80d702b243445d4404f807204a40d780e3009e27a45b6811700ca009c1a3818314c5019608b835b00b2298a027c1af01c600e40af873101aa013c03395b512f201940348133009604f44ed91dd0eae1fd49b083f713961d8a099c73113e60d6c1ab89791b8a26fa033c04f035e00e409495b5026604a450583d300ce28b2099d1b501aa019403480591cfa05e40be404f835e00e41d38129009e060c0c68978809f06dc0e28b47170a045c19a8133155a009c02781ba838b035438f838f02b21ed20ddc35b147d06de1ab93e4835f06bc1d38039119604a448c891b000e0e8c47a41af807206dc025891b035e1de41ab88dd068e05420dbc039050a24c4094891911ea000412982611e8d06be48d8927066a05441ad81bd11b9063639889f306ae06f202cc06500b1038e18a83db06620d6c1ab818d004605fc47a9141290e282c55180e302660f520c6c3db02260c5406a80010eda17c40d7405980d2016206ac03d007227ac0c6895501360004094953901a906ae0f792f8831b00e40db81ab031a2f120d5c1b716de0d1c1a581aa836f11c40db8bc503f201b4142949f17f64c543b2800904ee2e4c03282132a7204a479e41b793d611c4600869116dd06ae0049315180906361a18b6e83070d6caa9417782b20d0c0f1839f02660b546f783c70dca1b9c46c811480cb06ac032410f821e0d220b7c35b014d05b631392790759059e0b7842a822716b408941618d5a0a620afc1df03d61ac20a8c1291232009a0a7c1fd2321051e7798efb1c8e15dc77f40a7814e059a069c4b101a640f2078c0f11aa504be19e814f02a20582079c0f31c01003e0078ed9028d03ce43b80f28057008c72d8e7905f22d6c74340098012299401c8981023200ac47281290046063406ac0af1d7900260048a7701aa56dc88e40d58146544c004c00901aa0c544c040d58a9e00ac9618a51075e23940f3849b013a0354070846514e629b452d815b026a02f40b6839f146500ae0158039130100ae0978a51146600f41d18117005655440288006805704bc5288a33022e00f41d38a4502be288c12980230e5607e48da94c7005601447a3415fa36a3762097c73d00460cc42388a77001221ba093c52b071e2e02089c05b0aa503fe30d8001001d02161538b4a80b7016c04240f19a162262033c3a3000d016ea66805b01ba4a8202fc0dd00cd016e47c801f0da61ae41c386d10072533423984690b5a3474155838d082a016c02f930701e2102c27593be80bf533423986d10836347402f945d0d5d017e2348473055653342d6841500b61ae436986d108a2115c5b8841b003e0d8402f831f0d02218c63d405fa99a11cc2d684150d721b4c368845108ae11a45b88d1d007212441b0915b00bd03c667e826c81b303c468240cf8bfe1d2a05cc50b16ad02d64a988cb0a62254201ec0b5007a51f205ac0b5017251b455f40b9819e05d405c88fd028602d41988ad3007a2b64007850115c611941b492c315960e3c2958543017a073456f40b988e202e205acad3017202d4ad588fc816b033c0ba800f028600842328abf159602f40db871d016a2b9a067c0cf007a34fa067c063019e2b9c98e80b981722b8a067c03d0f0902e6a71803d807a0b5c05c95b715a502e6802803d862a2a7401e8ae3226a00f4adb82d6807b03840948063022e11c400788fd015e005e0a18ebc801f0204011800f15c6005c05c8a9d01b20d5455f80ff15b21a0401c82070e52071c01e86ad29b20eb4ad580ce81ff02e42818ae681b3003c57183db01b202e4573801700463b743c240d988e2536205cc00f15c6008c00b83592311005e0078ae3062a005c8e18abf01722a7410380cf0a9e1ff205cc00f15c6005c8e183610171005e0078ae3062a018c5538023002e2afc44a83a715ce2a7455886f11069005e1c7800f15c60c54031872901720cc404083bf03c62a741d686ad038e005c295854f0a8a2b4c56f811d238e1da43b588110f8e0f1c45686e515ce092c96c4017801e2b8c1df80b906c2020439481c708ae19cc33894a510e649d42d281c3002e536205cc00f15c602e40708ad90a062cec57340b9801e2b8c1ed8abf154e0ce401c806315a6) (q (ReplayFast.packedGroup 6 0x8fe00186088223000c088423980063a2a119c0031f3d08c6001892c845f000c47b422d80063a42115c0031ded08a60018d4a844f000c5f840d78006035a10fc0030fe5084e0018918841b000ca6c41ff800625a20fec00328b507e6001890c83ef000ca4941f5800607fa0f8c003123507be001891683d7000c48f41e9800622fa0f3c00311d5079600188f083bf000c49741d78006230a0e7c00311d1073600189068397000c48741c5800624e20ddc003128d06de00188ca8363000c49341af8006255a0d6c0031275066e0018930832b000c4a14191800623320c6c0031225060600188c482f3000c463416f8006233a0b0c0031279057e001894082bb000c4a2414b8006232209dc00308e904be001893e8207058436f40f5972a0d0c0bc40f3977e035412a943681db06b402481ad08ca0f6c07980ed082644dc73d40ed81da48aa079cbbf0006035c7a882cb181e0352076d02b204642a421e8b072349035e06b819081d31cb46524079a3c61d2403c889e810b02142d68ea2810b021c7268085022603a2042c085010e39349ef80e881d7000ca5740e988823a9200dc6472741005e00b801f00361c9c11892730196097c2d685a9041e004c17187550daa364206ec01f0f79005e00f87bd003e006c3938231019611cc23782830072097c302860316ea04a4a4380168037007c239940f04be1d6c8b4860700360f3406e8ead09a603a206ec5ad01b903a69a3853481bb006c00f8727046200e4065847302e652a4790817f01b3391c0a68ebc8037007c4d7927304be0a24303940f22d21c9c11893250072032c4f791910382006c2098d2b02c6031c60c88b50b0e0b9c6ce8db100f21e5a063d30909fe353a00dc01f0e4e1d6c8c881c3038226bc939825f0512503c8b480c71d5a036426984c900360f92063c01f0e4e08c435b40c5803e4c92057c003015d028611b8b87066a2d42046c00309ed022e0018286810f000c0ae4083803e097a03cc28b08fa388203acb670c5d01be123849c80db0274429405f83c60e541e4405b876a03b202ac09d0215007e54f85ad082a119c00f8113245a10445d1401f880a178200dc1f51745000e00f800300aa022c00d805b08e200e406287250ca214ac02f8b810b7e07dc665405f871e058461f401f8006006ca66805f003e022ca6686b680bf00e4615808b00b616b4915801b0006533400fc05f094d000e02a808b003611c4239806f0cbe00e443a8075000621bcacf853d01aa01b403189b50be217fc7df400380ea01bc01c865f0252015400d805b0b5a11c403880dd010e001c00f86930daa0eb402e864300062c2a03ac01b08e201bc01c88750cbe04a402a808b00f216fc03880dd010601d433b80070be201742fd90fc80f301541a1801b08e201bc01c865f02520154045805b0b5a533423980791372018c2f8814a80f300e4198865f02521c94ad7838f07420a640b086df1a262a3c23b808d290a53ec1384003a90a000a037c0c500aa022c239807900de21bc01c853d0a1627f2037c473007a031402a808b08e22dfc60b839d0a060f1460587cd0ee200e4238801b08e6229401e805516fe0e740f4806f13f202843d588db0a120604608852b01aa055494e4079818a11a432580550116006c02d8471018e03aca0087c90f961ebc42480790be203a4a3a81cf0c4217ec5f98b190b822964ac98361205501e602a80c508e22a6c01c807900c503ae0638055003611c401c80dd840e2caa063c0c508d20154045801b00b621bc079853d0072031c1c78cf90531031e0f88063287a142c4f140c580aa022c00d847100722f6408595af040e042c1d08ddc810f04a4013807180ca01c202ac01b08e2015401c816f08e62f5c55e808b00b617c47b484710036015455e847317ae17c401c83830116016c6158efc80ab006c02a803913622a4c2398b590fd217f42348b4e80ab01540438725018a141c0638e0c810f006c23980eb00aa03140f5808b003611c42858649010e11a48ed8bbd17aa17f42f895ba80ab031400d847301ba0d8488d80eb01160152075c50b17b50376062801b299a141c06384a70d39031e00d84730cbe00e406a806d0ff22742062c01b018a142c560801b0a02141c55c8ab70cea075c60440c58036031433b85070ece2ada062c01b29d9022e000801b02be11cc23880eb091200e4058808b0a022ae4011850b0a0e2b040eb84be81170d0c348408386862a6a03ac47108e61e0202ac05b0605006eacb80750035014601c8c2a8037014400d81f90b5a533407a81b1018a031c02a841501064d7c10f4083a98e2e8c37d8da7007e040a02ac1f9299a03d4062887b28ba0c2c0d8801b00b616b404583a5085610a413c80dd01062e8c097851900a903765b38b710daa28d2041c1f9299a03d4062887b28ba0c2c2148051003616b423880dd1aee4d22028c19d046a53348e281b115fd006ea56873100361a4c0fc94cd00a203d42ee93150b5a016c0118d4e80a3504c00dd4ad262a07e48c994cd0b5a10543c6819d00a211a439884710d2e41a43388feb0276006c28d808281e716b429580f282a7368404984291616528c0608019003a054a0c3c15f1cdd05f66ce82ff05e63d5a0bcc19b172905be4ea811716ad042619e8d530bb216940b785f902121bda0b7c5d92046008c2d285bd0bf1) (ReplayFast.packedGroup 6 0x2b44e789a302360e448e08027138a09441ac82b2816b0cc4a7940ad8072151436a852b0cae197c12a810713a626841ac84191dc24f1c4e180a184a20aca004c00912ea32444bb825503d1004679a82350e1647fc0ce814900222ff202fc04f0e16009401c91ff06b6017c0508e650cae19740278dab1e6a1c2c8ff835b23d60672050c6d52385017e36a91c30732013c6d586570cba3cd438591ff06b647ac012805f171602b40ce80a0815b26ecaa395588143141c521405f809e36ac32b865d1e6a1c2c32f91ff06b647ac08f404f8daa1aec22b9587009d016e38f80be809f197c35d8725038e19d436a805f0cba531423b865705661794aa6945f00b6013c22b8025014213f441440a19976424202fc0390531016e32f80ac809f00e4103804e80b30e645d081d91739013e32e86bb0e4a071ca62867508ae11dc36886d5004a195c32f803905320acc12885e504ba5534101804f074604cc083404f80c62a0c1d981e504962a8455c8abb017604e40ad80ef00b6204c23c40258cbe009402c872508ae11dc027805f046e504c042ccbb0211017e027865f004a0164024872508ae11dc02f80390daa081c11b80af142e104c033404f804a1c9402c845708ee197c02780390142041a02cc65f0cae197490b80d5009e01640d6889d176a3cd425f803913a2021429580b50eae1fd491f8417034e0fdc024802501b605ac29b8bc0816b013c03681ac80b3197c0278039010a14ac02c82430cba195c44e8049004a1c9436f8047071e3cd490b84bf01aa012c385805f0e420f243e2919d016a06dc0dd92610f2608441288575037e0704a68832f033605dc0d840b58cbe0214295865d0cae012401287250dbe0e3c90b80d51e6a012c05d8acf0cba195c44e8049004a1c94042852b0dbe0e3c32f921701aa013c01c89db045a110c70940598cba195c44e8049004a1c94042852b0dbe0e3c32f804f1e6a485c25f80d500961c2c02f80390c9621d402c80b5019e06dc05d8443265902d61c7852b252e1f343e191ff016e02d40dd92cb082e05b205bc331252e1f243d780bb265a05ec18440598cbe195c32e921701aa0164042852b009e3cd4025889d009200e40d6852d176a4bac91f9361082e0fdc06d8dc2810b197c02786570cba3cd490b84bf01aa012c04280b701920164a908240819302dc042865f009e195c32e8f35242e12fc06a804b113a03240d68bb503c202ec07380e50e2e1d5c0ac815b0fea2e7c5e0923f0a8a06d2073c65f009e03240d6809d016d032605b80850cbe013c32b865d1e6a485c25f80d50096227401c81e3252e1f343e28771233a03240dd879304a204a41098007030a488c023815529a2066a064c0b7010a197c32b865d242e03540278f35097e4a5c8c787cc816f021432f804f0cae197479a9217097e035444e8039036e27444ed822d03da1c841e493d31c25021632f86570cba485c06a889d00be013c01c8085036e274405b89da810b0e3c32f804f0cae197479a9217097e0354025889d0092017c01c839f074622bc77488b1035a2ed4064808500b103260d686f301922f0202fc65f009e00e44da8b5100be0e8454b40c981ce01b2042c1372531017e32f804f16a200e44da805f16da021411595ae810b195c32e80e880bf197c01c89b5009e11bc0f8809d08ca0912012c65f009e00e435686ab004a26d40f88b4716a202145b6846f01aa08ac390805f0f9a1dc4744839502b24caa042c65f009e00945a88039136a1ab45a383950d562dac0f88531256e06ac06a40258d5a197c0278039004a01c61328ee8804b197c01c86bd0192197c0278039010a00943dd87c50d5a1af403880f306861f42042c0250f761f1435686bd0cbe013c01c846f0252090c07980d504ca1c8400380fd0791009635586ad0d7a1a8c32f804f00720094133812901e609940038269022a0dc4178846f0eba04a400380fd042640841ac867d07a601a4042404f802e013a012c0390cbe1ab435e802501e704a407940258072197c094856b0d7a009432f8039294e1562134c117138d099e5e189e902520092132c391073e271a08ac11525c6279a02fc9b500be2d1a131c207133d08e677381ca81d3007c074406d83c201b20e4c6890c4506e600f878a835f007caad41ab803e503a0d3c04b257a2ed20a8c1f902a103c634e8d2b034d012602480578b5a06ac00f811300ae348c3689365071a03c202bc1ab003e08e476b80568357015c0898b3a817f451c04dc1b90355015e00f80570002026c0fe804f2a75026e02b811301361a746f1409b80ae044c00f8d230a0e059202bc01f00ae16b404d8d2f26be034a04dc039003e021c02b8113017e1a7469581af13da300c56a809b0a7a3be205fc01f017e07242d6808700ae044c3ba8108817f007c2d685a5010e015c08991c9017e11820e4c1131a45027e396801f013d036e33a8763294e0724a52852701b503ce9f78ee9000d035e07980d684bf410c21e90548007000c14142598006525209ac0030269003e001800e827b000c09e40a78006029a02cc00300b105c6001817082a3000c0a8404f8006013a100c003040102d600180b482cb000c0b242038006080a0abc00302ad0626001818884a7000ca7540fd800603f2125c0030c890916001864082ff000c0bf424380062532120c00309d9)))) (q (q (ReplayFast.packedGroup 6 0x29247e3801b1d0a16b401480511dfa410401794a92056007c2d690410052127c25b904f027e416a00dc5ad003500a62d6802900363a12014c4131ed2410401494a9205500a625c803120ae02ac5248fc6803f02ac82b401ba082007c0288d4f1b2200a49af905b26261f4c3ec87d50e76203c39f8055209e214408284c900363fa481b8755070a010480e4055a0ae004c34481c92abe3f1c822878708a6139460f813a805312dc24f905b2242413a00fc14d1ed1005600680748027004c00a88308027007c00a80230026021c6a74025871e003200cc6d516ce059a00bc019003a023c0a280c08027005410582090b0a004c233842a802b032c0dc85ad0072019404186070f5a004c062860516160094030801d025a00642378727002e0cc402a8015003e03748be806b00e2034c01488b280e300e46c8852b0daa034411e8cf900e101ae00a861700ca020c30387ad0c0a00e400980c51616009400e812d00aa08d40a38d7102fd019602a801f1a9d018600a80550356007c030841519761c9c04b86b680c3018402a801f081a353a030c015049e11bc06281ab08ce005c01c8727047e0c1427d80130032023c76181f50646067c03080258e4e007c012886680c332ec20a40158826031400f80dd08ce01cc02a8015049a00e46a78d91012a01e439380c6802b015420880dd08de031400f80151a9e3644781953f1a6a05ca00ac05508ce0374030846f018a00e40328063002a501c0e0916b1e0500560528c57044e00541198723126d019600f922a809f00240274015956a079455e80bd126e1c6c00a8ac080bf0024a4e4055810207440d78156808701540fc400b80d60194749800b1d3245dc74d8043086e3a5a021c0651d26010c0468e4a8017010c72580651d26087c73885d1081a3a541ef8e9d0b2a01fc01380fb0016504c75040438132010a005c6310b5e139c06688030e821f840058580808701947498043081a3a5474e805f22ee13bc74c83e11d4101fe0328e930b56014492a805e80cb0194035c0491d3d01961f6806b00c901f61ba827d04c221fc1058779032d01ae01d843301d63a5a032c5e91381017e72584431d3501760a6802680b3002434e404f809214ca022c05916ae0174225804900be013c022821b16a101660228064809f0024227804e808b0174225805f009e011402c89b100ba017c5ac85fd16ae1fa4549405980ba112c02f806b16a2016498e813a80b30174225805f02c6013c03e80b900d62d448bd86f900b2509203ec06b16a20174225805f0a96013a036d4ab0ddd01ae035850716ad01ae02e844b00be013c2a3931b043501765a7805d08ca01ac01c89b080d7017c006838f030e017c5ac8b570e3e07bc033c53d013a026c3da405d969e119402e405f88de2d5c02f809f00cb141c5a8405f88de0176a4d8b5680b3121c512404f83de2d545ac8b4f00fe1fd440f91ab16ae1ffc3b083151362061c03640458d5601140fd8162808b037c512402585ea2dd200ac0090d3a52749ec806b049a005400480870d3a044c23284670f6205c46a74015807200249ec949d0d3a021c900811323e6095c39280dd027607ec2278573025208640a98b8d03fa353a008c00902550036004804912b5002632e820f0012009432f8015008600fc008867500190046008803f00860024012805d0102034a008c03f0086005400480250e4a012436f85670d41003651386a08013195c32e80e9001200347e491c880131aec36886d50cbe1c940048b1b197601f2004c00d0bbe197400486d10daa197c01c8129000e0684a43400d8daa197c35d8457001a00e40048066801b197435d8725038e531433a84770012197c01c86d508261b440068413027602bc50c85450ae6074c214400d88ca155c05784231431002632b865d009e485c79a889d0daa009432f8039001200341f1850703d601945bf8b6315e6004451881f32b162d5cab98b3e802307ac0c1819316ae16fc12a400d8daa470c00486570cba013c90b889d0e1600e40068011030226e44d980b504a9004601284fd001a195c32e804f242e002479a8e510a8a1c2c36a865f007204641d0804500220802022c65d0cae227454a401180da07643ab8b7316f61fd423190ae801b1514004865d0cae013c44e865f00724fbc5aa8b4f136207640f740098cae19740278f35113a17ec38580250072017c1218009073e0e64006854509fa00440e6812f038a05840ef83b502b61064061804509ea04c44364011804a04741cf865d0cae013c44e870b0daa0164050804500222eda050c025023a0e7c32e8657009e227438586d503b201645e48045002313d416f8f14801b197c004839f00be096c01c86570cba013c35d86d5004a1c9428389c90022293c0c982b31716177c4dd853b0c39002602f80390cbe195c32e804f242e3cd444e86bb0daa0094392801100120034056850713aa27240b789a70686064c05091c0815b141c4fc400d8072009432e8657009e227490b805f0e4a197c36886bb02523cd4058801100121a142a2927d015a229c4fb89e113522214a9c8883008a10647d28fab278e0a3c23d800d0b2a174461a40ad8072151432b865d009e3cd490b80b10486227438580b5015a075c0c8814b02f2145c92e8baa815b197432b804f113a00e479a92170162197c09486d5004a) (q (ReplayFast.packedGroup 6 0x50c30f401587b6004e00c804900420c5400a8013015e012403e88a8802b006400a8465002215142b98021062a1b54043801d00a200d404984292946005c060800f028100760248f311152076c34480328033008465d4015804232ec01080110a8a1ca402f80092a6a0864043857308ca054c0248315014a22a404c8d4e8027004400a80510dba00d2008c049002200340108729062a1b8436f85ed00a61a9c02685a72386040c0578cf48023012402792c30022207402792c3062a0044057872908ca008478b833106c215d40e0801923e61b64993832f0d5a043c152864f0025006635480470a220cbc2e7870b0b4e043421391510856006487d801d014d00460108cbb0022016c02180210e52017400f807f25861dd200fc7290086007c988807a80bb010c00f80470e52053c19391d48087008418a80af0109007e008872908ca007c010805d00f2010c03dc14f23a901e601085a7081a4b0c07191d501d9017639486d90d5a0f6c0cb4033a7ee058a00fc72915fa008400f832b008e113c494915b0066088c112800f19763db2019c4650e521b6418a82cf015e09d200fd1f30cf619dc00f80330042169c332403380421194019804396ce24d48ca810880671ca40a787b8803f19dc1088021062a087401983db02a2090c3c1801f0176020c2ff88610f361d7c02180e480671ca40a791f30066169c10e8021062a016c01380a900f601e408e809680b7008478b4033a3e619dc33d866500430c542a7805b0012198c2329347004201240ee81c100660cc48ea81f90f72010c07a805d008a020435e8047064e19641958211043a1c2c3c1808f05221d5c42940818042016c00480330f724754198934703820124331854f033217b47a7919680bb016c0049471006701742d6808700b6038418a854f0e5211940249347037e0204661800900660704331810d011a007467f86ab0de610940238b75124a16dc2e7408d88ca016c024854f021a45440709347001200841b3803303861eb498080950241020626d8c2b2612171a02ec05b001e002c04084d700b902062a78315015e042203fc6d91cee129203ec03f290d00de01f8ac0801f32ac02494a90d3a01fc98591b5046a0924695809d0822003c041807d050a068c1028fce801f52a469582490d3a00dc1ed8081007e122c96b800e80ff01fca54869d0052058a03fd4a90d3a16b4046809107b601fc7908d2f1dca3ab40784091a9521a7401f953e811b52a434e803f15a901f601f889880cb00f401fc03f009200e40008061815e048201fc03f0072094c0308039015e4d7c655800101b1018601c80af0002012400d803f00fa153c129812900c2019477f407d807e00e41298001007202bc024801b007e3c8c0b182570be20232032c4bb1d7901862f880a0807f012401f803900c200a404d80010be2006a030c0010b5a504c03086d50da63642030c04928262d6c2d680010eaa0184123809080c3504c004803f00720004402950105f607e4425810a807f00e4000803f261204a49e2802909aa0124032403f809201840009413007d0186030800100623cec0be8087009201f47104061807200ec0578001022600fe00d8ebd0b5a018201dc039007e00ea009c01301ad029e00982c4814b004c09a400f8026003a050c01301a9027e0098170813b004c07f403d802600f204dc0132a71026600980fc812f004c0584095802608c2047c013045d02360098b768107004c106407f802607fa03dc013097d01e60098e5080ef004c0ca407580262f6a039c01317a501c60098b3480d7004c5984015802601ac00a813a80d7114c2d68cab08290146009845500d62c2a00ac6c70daa153c2b98b0f002900fe0288039007e04a2035c545027500fe26b806b099e135401c8113021a114c089810d007e4c2409281010e0d01ae26784d509ae00e40388c452612040403581130b8e119402a407189ae1052035c1131b21019626b8d9080c311047ae403b825200a602d803b0052015459d80130072000401f812502763c0c200848a805300ec01c802900c2013c39294ab09a62ceca259291295220ec01f949d06b616140b48415194233ac26c930902450186009805b007202bc03080570b5a52a420a813b08a6353a030c03b007202bc0308065259a0622032ceff05e63bb42d6944b19363bcc11a8efb106e391a030c0af1dde34ac0c4403b80b6015c01c80af0b5a018400d80310076004ca54805b027616b40308039015e015c07b4061802600e402d8055015e04ec009869d000216b402b806125a6003a030ca490f62088202ac01300a9016e01c87290a9e0124961865080ab04f40b840298072003402486e103aa14ac12c805500ca016c03089af0992462c01440658026029a030c01300921b8412c852b0dba0754006803900c2016c8de81c100ca04ec5158f0280cb006c13d85ad0475016e030801b00b63c7c13d82070451018677f8ef106020bdc75e93f51dd9016e00981891dfe3bc41808263040e28a44ec805b02b9015602481d5001a00e4a80805500824fd403d40418026010202ac0131e7601060ff850b02c900ee91582ff01f100c62d6904300623cec089801b031e00ec0758433209900c60188049003500c62d685cd015e069412f402f802604ea014ca67042a085c03b401f802651ba00dc01b1d0a) (ReplayFast.packedGroup 5 0x2d6c018820b005a0be400591c525420074006871080170f3c000c0190002001c04f40018032007c0008011002a002c017801726be1a74003804080330044019803b001e18642d6800f0066044c00d8021282603e400c84411e51008600885ad0066003c089801b046a00c47878433106e3a0404580208067004401985ad2046016401a935f002d00d601f8d2b205a12dc0148ad4806700fc02c8898805f2a3c4484021800e004a00cc14d1cfd004e00c8012803f0a14041400b843a002a00bc017004d00760de8004801b0c5c00640198f6200ba006c19d000b00e40028007014600fca5a4005800e013c01f8004801700340058018801b001c01f834f001a007400f85070095007e1c7804900ca1c841df800700da2cec29585550662004408888bb0f9a209c8dd81cb0316269a005c00b003b001c00e400b8042002c00f802586b60162010c50b007e2a3200cc03f1505002e11a8019001600840038b32804308d4005802100e201a40118f4d007226aa010c00b031a08d400c400b801608d4003850b0471007601f8a8880171a1411a801d000e23bc499835306c6002a00ec01d000e142c0e5848f16310076003850b00d5006600c81a9003d006600380650046006401081ed004a00341c7929b0f9a209c01991bb003a14e40254033801a0e3c01c80230042269c8c7852b009d009601c801900ae007c0118341004a269c437852b00c1009600c802103da1c84011801f06820f2c3e6875f13ae08e47354021807e073a00fc03f13fd00762b58057001a049c0364019807e079400c8039003a008c0038057003e008403980b30a0e0282010c0570042274c059850713a1008638f800d071e019a00fc019001a00e41c7801d007e00f4031871f03650076003803f1579006600c8007003a00dc00f850b02be123c5dc401f806e001c00c801f02be2d84034850300162f2c4998364803f142c01b401d80ea01dc00c835300d20d9c0054019807e281a008c00700210056007824e802300fc6ee803f002a018c00881e700ca007492988210ed6006454b80570166003454c838f04a6364a00ac01f008a00fc0ba8014803f007c00ec52b007e007200fc065007e079c6ee8011004a4ada00ec019152e015c0368ddc803300fc6fe4015801a0eac0314011807e2a6a005c00f0015001e00885730f66001a009c5ad1a9d001e01083150026016400a8369003a001c00c8032803b0c54010836902a211940088545003a058c0198027021603d41cf81d917a900761b4801d004e0d441a58044803b0c54010836900334fbc1a88017801e053400540158022004c02c8021062a003c00a815103ee))) (q (ReplayFast.packedGroup 2 0x360328001007e003438f800b0022142c781953f005200e4395950100c646441c786d5022e06fc0e082ed146a2b82006c03f0016004402b8ae500720d2ca9f80630052045c0068055001f003c2d69413002500369af8026801700940004009800200fc1ad873100220224004802880030044000944b0046) (q (ReplayFast.packedGroup 1 0x14001800900010016008800b236a00140068069289600ac037819c801b002c1e74001800206a4002400b807e002c0088057001a0154a9f800f0051) (ReplayFast.packedGroup 0 0x7007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36930 : (runProg 6 (evenMask 217) (s36930,get4 s36930 0) p36930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7441 u116 116),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5194 u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),Z5847,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4127 u86 86),Z7632,(R u1 Z212 1)⟩,⟨Z1100,(R Z5315 u86 86),Z1100,Z1100⟩,⟨Z2105,Z6054,Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z6798 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4799 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6250,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3252 127),Z6961,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,Z5070,Z692,Z692⟩,⟨Z1491,(R Z5582 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R Z7115 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7501 u88 88),(R u65 Z32 65)⟩,⟨Z950,Z5218,Z950,Z950⟩,⟨Z1897,Z5958,Z1897,Z1897⟩,⟨(R Z2882 u40 40),Z6672,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u38 Z267 38),Z4328,(R Z7664 u116 116),(R u38 Z267 38)⟩,⟨(R Z1180 u88 88),(R Z5341 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2139 44),Z6080,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6828,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z492,(R Z4823 u90 90),Z492,Z492⟩,⟨Z1377,Z5490,Z1377,Z1377⟩,⟨Z2338,Z6298,Z2338,Z2338⟩,⟨(R u63 Z3273 63),Z6993,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,Z5091,Z715,Z715⟩,⟨Z1514,Z5658,Z1514,Z1514⟩,⟨(R u113 Z2572 113),(R Z6482 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3550,Z7136,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7529 u88 88),(R u65 Z70 65)⟩,⟨Z988,Z5253,Z988,Z988⟩,⟨(R u38 Z1943 38),Z5994,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2953 113),Z6713,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4752 u86 86),Z7710,(R u15 Z318 15)⟩,⟨Z1197,(R Z5371 u86 86),Z1197,Z1197⟩,⟨Z2155,(R Z6114 u88 88),Z2155,Z2155⟩,⟨(R u126 Z3212 126),Z6890,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4855,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1405,(R Z5518 u90 90),Z1405,Z1405⟩,⟨(R Z2371 u62 62),(R Z6350 u88 88),(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨Z3324,(R Z7065 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z5125,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1617,Z5733,Z1617,Z1617⟩,⟨Z2665,Z6535,Z2665,Z2665⟩,⟨Z3595,Z7305,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7576,Z141⟩,⟨(R (R Z1071 u81 81) u86 86),Z5293,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2019,Z6026,Z2019,Z2019⟩,⟨Z3005,Z6744,Z3005,Z3005⟩⟩,⟨⟨(R Z375 u40 40),Z4779,(R Z7767 u116 116),(R Z375 u40 40)⟩,⟨Z1274,(R Z5410 u86 86),Z1274,Z1274⟩,⟨Z2187,Z6148,Z2187,Z2187⟩,⟨(R u126 Z3228 126),Z6933,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4895,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5561 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z7087 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),Z5169,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5819,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6567,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,Z7397,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,Z7451,(R u1 Z9 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5200 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨(R u127 Z2841 127),Z6622,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4191 u86 86),(R Z7640 u116 116),(R u65 Z226 65)⟩,⟨Z1135,(R Z5323 u86 86),Z1135,Z1135⟩,⟨Z2112,Z6059,Z2112,Z2112⟩,⟨(R u44 Z3085 44),Z6808,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4806,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1314 u18 18),Z5451,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6260,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u127 Z3256 127),Z6972,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,(R Z5075 u86 86),Z696,Z696⟩,⟨Z1496,Z5604,Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,Z7119,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R (R Z7509 u88 88) u116 116),(R u1 Z37 1)⟩,⟨Z961,(R Z5223 u90 90),Z961,Z961⟩,⟨(R Z1919 u102 102),Z5968,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2888 104),Z6695,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4413 u90 90),Z7677,(R Z294 u86 86)⟩,⟨Z1185,(R Z5350 u86 86),Z1185,Z1185⟩,⟨Z2143,(R Z6091 u116 116),Z2143,Z2143⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6845 u116 116),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4834,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨Z2347,Z6308,Z2347,Z2347⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7000,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z719,Z5099,Z719,Z719⟩,⟨(R u126 Z1536 126),Z5689,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6492,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3560,(R Z7149 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R (R Z7543 u88 88) u116 116),(R u1 Z92 1)⟩,⟨(R u82 Z999 82),Z5260,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6000,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2961,Z6718,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),Z4760,(R Z7738 u116 116),(R u79 Z334 79)⟩,⟨Z1201,(R Z5393 u86 86),Z1201,Z1201⟩,⟨Z2169,Z6122,Z2169,Z2169⟩,⟨(R u126 Z3216 126),(R Z6898 u116 116),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4877,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1409,(R Z5526 u90 90),Z1409,Z1409⟩,⟨(R u126 Z2380 126),(R Z6360 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z7070,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),Z5134,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1630,Z5738,Z1630,Z1630⟩,⟨(R Z2671 u36 36),Z6540,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3616,Z7322,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3880,Z7589,(R u12 Z158 12)⟩,⟨Z1078,Z5298,Z1078,Z1078⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6031,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3025 63),Z6769,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4784 u86 86),(R Z7812 u116 116),(R Z379 u40 40)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5418 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2215,(R Z6159 u116 116),Z2215,Z2215⟩,⟨(R u63 Z3234 63),(R Z6943 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4901,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,(R Z5566 u90 90),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6402,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R Z7093 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5174,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6579,Z2753,Z2753⟩,⟨Z3651,(R Z7409 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7489 u88 88),(R u65 Z19 65)⟩,⟨Z917,(R Z5204 u86 86),Z917,Z917⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5863,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2850 127),Z6628,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4272 u86 86),Z7646,(R u65 Z237 65)⟩,⟨Z1155,(R (R Z5328 u86 86) u90 90),Z1155,Z1155⟩,⟨Z2130,Z6064,Z2130,Z2130⟩,⟨Z3093,Z6818,Z3093,Z3093⟩⟩,⟨⟨Z455,Z4810,Z455,Z455⟩,⟨Z1364,Z5460,Z1364,Z1364⟩,⟨Z2302,(R Z6282 u116 116),Z2302,Z2302⟩,⟨(R u127 Z3260 127),(R Z6979 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R Z5081 u86 86),Z704,Z704⟩,⟨Z1501,Z5634,Z1501,Z1501⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6456,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3525,(R Z7125 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7514 u88 88),(R u1 Z44 1)⟩,⟨(R Z967 u81 81),(R Z5231 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1929 38),Z5978,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R Z6702 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4527,Z7687,(R (R Z298 u86 86) u102 102)⟩,⟨Z1189,(R Z5360 u86 86),Z1189,Z1189⟩,⟨(R u44 Z2147 44),Z6096,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),Z6861,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4842,Z512,Z512⟩,⟨Z1394,Z5503,Z1394,Z1394⟩,⟨Z2352,Z6319,Z2352,Z2352⟩,⟨(R u127 Z3297 127),Z7015,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z723,(R Z5104 u90 90),Z723,Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5703,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6500,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3569,Z7162,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R Z7556 u88 88),(R u65 Z117 65)⟩,⟨Z1023,Z5265,Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z6014,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2989,Z6723,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),Z4765,Z7747,(R u79 Z343 79)⟩,⟨Z1208,(R Z5399 u86 86),Z1208,Z1208⟩,⟨Z2179,Z6132,Z2179,Z2179⟩,⟨(R u126 Z3220 126),(R Z6918 u88 88),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4884,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u12 Z1413 12),(R Z5535 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2387,(R Z6371 u88 88),Z2387,Z2387⟩,⟨Z3372,Z7078,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z5141,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1648,Z5743,Z1648,Z1648⟩,⟨(R u49 Z2707 49),Z6555,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7341,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z179,Z3980,Z7595,Z179⟩,⟨Z1085,Z5303,Z1085,Z1085⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6042,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3045 127),Z6781,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4788 u86 86),Z7817,(R u104 Z394 104)⟩,⟨Z1291,(R Z5425 u90 90),Z1291,Z1291⟩,⟨(R Z2236 u108 108),Z6166,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3239 63),(R Z6948 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5060,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1470,(R Z5570 u90 90),Z1470,Z1470⟩,⟨(R u104 Z2494 104),Z6410,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3456,Z7097,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z768 15),Z5179,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1752 100),Z5832,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u38 Z2769 38),(R Z6591 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3672,Z7421,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,(R Z7497 u88 88),(R u65 Z24 65)⟩,⟨Z940,Z5209,Z940,Z940⟩,⟨(R u38 Z1873 38),(R Z5942 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2866,(R Z6664 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z247,(R Z4299 u86 86),Z7651,Z247⟩,⟨Z1174,(R (R Z5335 u86 86) u90 90),Z1174,Z1174⟩,⟨Z2135,Z6071,Z2135,Z2135⟩,⟨(R Z3119 u116 116),Z6823,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4818 u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1370,Z5484,Z1370,Z1370⟩,⟨Z2326,Z6290,Z2326,Z2326⟩,⟨(R u63 Z3269 63),Z6984,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R Z5085 u86 86),Z710,Z710⟩,⟨Z1506,Z5648,Z1506,Z1506⟩,⟨(R u49 Z2544 49),Z6464,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,Z7131,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7521 u88 88),(R u65 Z66 65)⟩,⟨Z977,Z5243,Z977,Z977⟩,⟨(R u38 Z1933 38),Z5986,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),(R Z6707 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4685,Z7695,(R u15 Z305 15)⟩,⟨Z1193,(R Z5367 u86 86),Z1193,Z1193⟩,⟨(R u44 Z2151 44),Z6106,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3208 126),Z6885,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4851,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1400 12),(R Z5514 u90 90),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u38 Z2359 38),(R Z6339 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3317,(R Z7035 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z5112 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5728,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6522 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7170 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R (R Z7565 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z1048,Z5288,Z1048,Z1048⟩,⟨(R u104 Z2009 104),(R Z6019 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2994,Z6730,Z2994,Z2994⟩⟩,⟨⟨Z353,(R Z4770 u90 90),(R Z7763 u116 116),Z353⟩,⟨Z1239,(R Z5405 u86 86),Z1239,Z1239⟩,⟨(R Z2183 u108 108),Z6139,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3224 126),(R Z6929 u116 116),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4890,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1429,(R Z5539 u90 90),Z1429,Z1429⟩,⟨Z2401,(R Z6386 u88 88),Z2401,Z2401⟩,⟨Z3393,(R Z7083 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z755 79),Z5146,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),Z5748,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2732 113),Z6562,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R Z7374 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,(R Z3996 u90 90),Z7611,Z194⟩,⟨Z1092,Z5308,Z1092,Z1092⟩,⟨Z2084,(R Z6047 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R Z6793 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4794 u86 86),(R Z7852 u116 116),(R u1 Z414 1)⟩,⟨Z1298,Z5432,Z1298,Z1298⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R Z6955 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,Z5066,Z688,Z688⟩,⟨Z1480,(R Z5575 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,Z7109,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z792 79),Z5187,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1786 u36 36),Z5839,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6600,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3683,Z7430,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,Z7442,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5195 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),Z5848,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2834 127),(R Z6618 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4177,Z7633,(R u1 Z213 1)⟩,⟨(R Z1102 u18 18),(R Z5316 u86 86),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2107,Z6055,Z2107,Z2107⟩,⟨Z3068,(R (R Z6803 u88 88) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),Z4800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1309 u18 18),Z5443,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6254,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3253 127),(R Z6968 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,Z5071,Z693,Z693⟩,⟨Z1492,(R Z5584 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6443,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,Z7116,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3760,(R Z7502 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z951,Z5219,Z951,Z951⟩,⟨Z1911,Z5959,Z1911,Z1911⟩,⟨(R Z2883 u40 40),(R Z6690 u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z268,Z4341,Z7665,Z268⟩,⟨Z1181,(R Z5345 u86 86),Z1181,Z1181⟩,⟨(R u44 Z2140 44),Z6087,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3124,Z6829,Z3124,Z3124⟩⟩,⟨⟨Z503,(R Z4824 u90 90),Z503,Z503⟩,⟨Z1381,Z5491,Z1381,Z1381⟩,⟨Z2342,Z6300,Z2342,Z2342⟩,⟨(R u63 Z3274 63),Z6997,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z716,Z5094,Z716,Z716⟩,⟨Z1517,Z5659,Z1517,Z1517⟩,⟨(R u113 Z2573 113),Z6486,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3551,Z7144,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3800,(R Z7530 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z989,Z5254,Z989,Z989⟩,⟨(R u38 Z1944 38),Z5995,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2955 113),Z6715,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4753,Z7728,(R u15 Z320 15)⟩,⟨Z1198,(R Z5390 u86 86),Z1198,Z1198⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u126 Z3213 126),Z6891,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4856,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u12 Z1406 12),(R Z5519 u90 90),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2375,(R Z6352 u88 88),Z2375,Z2375⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1627,Z5734,Z1627,Z1627⟩,⟨(R Z2668 u36 36),Z6536,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3613,(R Z7309 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3866,Z7577,(R u12 Z146 12)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5294,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2029,Z6027,Z2029,Z2029⟩,⟨(R u126 Z3008 126),(R Z6745 u116 116),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R Z376 u40 40),Z4780,Z7768,(R Z376 u40 40)⟩,⟨Z1280,(R Z5412 u86 86),Z1280,Z1280⟩,⟨(R Z2188 u108 108),Z6155,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3229 126),Z6934,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4896,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5562 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3418,(R Z7089 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z5170,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5820,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6568,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3645,(R Z7399 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,Z7452,(R u1 Z10 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5201 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z1817,Z5857,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6623,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4192 u86 86),Z7641,(R u65 Z227 65)⟩,⟨Z1141,(R Z5324 u86 86),Z1141,Z1141⟩,⟨Z2113,Z6060,Z2113,Z2113⟩,⟨Z3086,(R Z6815 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),Z4807,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6264,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3257 127),Z6973,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z5076 u86 86),Z697,Z697⟩,⟨Z1497,Z5605,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6450,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,Z7120,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7510 u88 88),(R u1 Z39 1)⟩,⟨(R Z964 u81 81),(R Z5224 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1920 u102 102),Z5972,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2899 104),Z6696,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4415 u90 90),Z7683,(R Z295 u102 102)⟩,⟨Z1186,(R Z5352 u86 86),Z1186,Z1186⟩,⟨Z2144,(R Z6092 u116 116),Z2144,Z2144⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6846,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4835,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,Z5496,Z1390,Z1390⟩,⟨Z2348,Z6310,Z2348,Z2348⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7012,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z720,Z5100,Z720,Z720⟩,⟨(R u126 Z1542 126),Z5690,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6494,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3563,Z7150,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R Z7544 u88 88),(R u1 Z104 1)⟩,⟨Z1004,Z5261,Z1004,Z1004⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨Z2965,Z6719,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4761,Z7744,(R u79 Z335 79)⟩,⟨Z1202,(R Z5394 u86 86),Z1202,Z1202⟩,⟨Z2170,Z6128,Z2170,Z2170⟩,⟨(R u126 Z3217 126),Z6899,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u12 Z579 12),Z4879,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1410 12),(R Z5529 u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2381,(R Z6362 u88 88),Z2381,Z2381⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),Z5135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1631,Z5739,Z1631,Z1631⟩,⟨(R Z2672 u36 36),Z6546,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3617,(R Z7329 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3881,Z7591,(R Z164 u36 36)⟩,⟨Z1079,Z5299,Z1079,Z1079⟩,⟨(R u104 Z2064 104),Z6032,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3031 63),Z6777,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4785 u86 86) u90 90),Z7813,(R u104 Z383 104)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5419 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2229,(R Z6160 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3236 63),Z6944,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5057 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1452,(R Z5567 u90 90),Z1452,Z1452⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨Z3452,(R Z7094 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5175,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5826,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z6580,Z2757,Z2757⟩,⟨Z3661,(R Z7410 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7490 u88 88),(R u65 Z20 65)⟩,⟨Z922,(R Z5205 u86 86),Z922,Z922⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5864,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2852 127),Z6660,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4288 u86 86),Z7648,(R u65 Z238 65)⟩,⟨Z1167,(R (R Z5329 u86 86) u90 90),Z1167,Z1167⟩,⟨Z2131,Z6067,Z2131,Z2131⟩,⟨Z3101,Z6819,Z3101,Z3101⟩⟩,⟨⟨Z459,Z4811,Z459,Z459⟩,⟨Z1366,Z5461,Z1366,Z1366⟩,⟨Z2317,(R Z6284 u116 116),Z2317,Z2317⟩,⟨(R u127 Z3261 127),Z6980,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z705,(R Z5082 u86 86),Z705,Z705⟩,⟨Z1502,Z5635,Z1502,Z1502⟩,⟨Z2541,Z6458,Z2541,Z2541⟩,⟨Z3528,Z7126,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R Z7518 u88 88),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),(R Z5232 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1930 38),Z5980,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2921 49),(R Z6703 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4540,Z7689,(R (R Z299 u86 86) u102 102)⟩,⟨Z1190,(R Z5361 u86 86),Z1190,Z1190⟩,⟨(R u44 Z2148 44),Z6098,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3164 127),(R Z6881 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4845,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1395,Z5504,Z1395,Z1395⟩,⟨(R u38 Z2353 38),Z6320,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3298 127),(R Z7031 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5107 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5705,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6503,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7167 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3832,(R Z7562 u88 88),(R u65 Z118 65)⟩,⟨Z1025,Z5266,Z1025,Z1025⟩,⟨(R u104 Z2004 104),Z6015,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2990 u62 62),Z6727,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z4766,Z7755,(R u79 Z344 79)⟩,⟨Z1235,(R Z5400 u86 86),Z1235,Z1235⟩,⟨Z2180,Z6134,Z2180,Z2180⟩,⟨(R u126 Z3221 126),Z6919,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u12 Z586 12),Z4885,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u12 Z1414 12),(R Z5536 u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u126 Z2390 126),(R Z6372 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z7080,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),Z5143,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),Z5744,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2719 49),Z6556,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z7351,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3984,Z7596,(R u100 Z183 100)⟩,⟨Z1086,Z5304,Z1086,Z1086⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6043,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3049 127),Z6782,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4791 u86 86),Z7839,(R u104 Z397 104)⟩,⟨Z1292,(R Z5427 u90 90),Z1292,Z1292⟩,⟨(R Z2237 u108 108),Z6168,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3241 63),(R Z6949 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,Z5061,Z669,Z669⟩,⟨Z1471,(R Z5572 u90 90),Z1471,Z1471⟩,⟨(R u104 Z2495 104),Z6412,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3458,Z7106,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),Z5180,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1753 100),Z5833,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2775 u62 62),Z6595,(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3675,Z7422,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R (R Z7498 u88 88) u116 116),(R u65 Z25 65)⟩,⟨Z941,Z5210,Z941,Z941⟩,⟨(R u38 Z1874 38),Z5954,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2872,Z6667,Z2872,Z2872⟩⟩,⟨⟨Z261,(R Z4300 u86 86),(R Z7657 u116 116),Z261⟩,⟨(R Z1176 u88 88),(R (R Z5336 u86 86) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,Z6072,Z2136,Z2136⟩,⟨(R Z3120 u108 108),Z6825,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4819 u90 90),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1371,Z5486,Z1371,Z1371⟩,⟨Z2328,Z6291,Z2328,Z2328⟩,⟨(R u63 Z3270 63),Z6988,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z711,(R Z5086 u86 86),Z711,Z711⟩,⟨Z1508,Z5650,Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z6470,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,Z7133,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3794,(R Z7523 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z979,Z5245,Z979,Z979⟩,⟨(R u38 Z1934 38),Z5988,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),Z6710,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4712,Z7696,(R u15 Z308 15)⟩,⟨Z1194,(R Z5368 u86 86),Z1194,Z1194⟩,⟨(R u44 Z2152 44),Z6108,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u126 Z3209 126),Z6886,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4852,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R Z5515 u90 90),Z1401,Z1401⟩,⟨Z2361,Z6342,Z2361,Z2361⟩,⟨Z3318,Z7036,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z5113 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5729,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6524 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R Z7171 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R Z7566 u88 88),(R u65 Z129 65)⟩,⟨Z1063,Z5289,Z1063,Z1063⟩,⟨(R u104 Z2010 104),(R Z6020 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u126 Z2997 126),(R Z6734 u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z356,Z4773,Z7764,Z356⟩,⟨Z1259,(R Z5406 u86 86),Z1259,Z1259⟩,⟨(R Z2184 u108 108),Z6140,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z3225 126),Z6930,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4891,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1438,(R Z5540 u90 90),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6388 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3394,(R Z7084 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z757 79),Z5165,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),Z5750,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2733 113),Z6563,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,Z7394,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4008,Z7629,(R u1 Z200 1)⟩,⟨Z1096,Z5310,Z1096,Z1096⟩,⟨Z2089,(R Z6048 u88 88),Z2089,Z2089⟩,⟨(R u127 Z3057 127),(R Z6794 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4795 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1300,Z5436,Z1300,Z1300⟩,⟨(R u44 Z2245 44),Z6244,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3249 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z5067,Z689,Z689⟩,⟨Z1481,(R Z5578 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6436,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3464,Z7110,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z793 79),Z5188,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1787 u36 36),Z5840,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,Z6606,Z2806,Z2806⟩,⟨Z3684,Z7432,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,Z7445,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5196 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),Z5850,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),(R Z6619 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4179,Z7635,(R u65 Z221 65)⟩,⟨Z1129,(R Z5319 u86 86),Z1129,Z1129⟩,⟨Z2109,Z6056,Z2109,Z2109⟩,⟨Z3071,(R Z6804 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),Z4801,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1310 u18 18),Z5447,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2254 44),Z6256,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3254 127),Z6970,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z5073 u86 86),Z694,Z694⟩,⟨Z1494,Z5591,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6444,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,Z7117,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3761,(R Z7504 u88 88),Z35⟩,⟨Z952,Z5220,Z952,Z952⟩,⟨Z1917,Z5960,Z1917,Z1917⟩,⟨(R Z2884 u40 40),(R Z6691 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z275,Z4356,Z7674,Z275⟩,⟨Z1183,(R Z5348 u86 86),Z1183,Z1183⟩,⟨Z2141,Z6088,Z2141,Z2141⟩,⟨(R u63 Z3140 63),Z6837,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4827,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,Z5492,Z1382,Z1382⟩,⟨Z2344,Z6302,Z2344,Z2344⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6998 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z717,Z5095,Z717,Z717⟩,⟨Z1529,Z5660,Z1529,Z1529⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6488,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3553,Z7146,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7537 u88 88),Z88⟩,⟨Z990,Z5255,Z990,Z990⟩,⟨(R (R u38 Z1946 38) u40 40),Z5996,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2956 113),Z6716,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4754 u90 90),(R Z7730 u116 116),(R u79 Z328 79)⟩,⟨Z1199,(R Z5391 u86 86),Z1199,Z1199⟩,⟨Z2167,Z6119,Z2167,Z2167⟩,⟨(R u126 Z3214 126),Z6893,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4857,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1407,(R Z5521 u90 90),Z1407,Z1407⟩,⟨(R u126 Z2377 126),(R Z6354 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),Z5130,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1628,Z5735,Z1628,Z1628⟩,⟨Z2669,Z6538,Z2669,Z2669⟩,⟨Z3614,(R Z7310 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3868,Z7587,(R u12 Z152 12)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5295,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6028,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3015 u90 90),Z6746,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z377 u40 40),Z4781,(R Z7773 u116 116),(R Z377 u40 40)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5413 u86 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨(R u63 Z3232 63),Z6935,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4898,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1445 u76 76),(R Z5563 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7091 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z762 15),Z5172,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5821,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6571,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3647,(R Z7400 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R Z7465 u116 116),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5202 u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5858,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2847 127),Z6624,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4248,Z7642,(R u65 Z232 65)⟩,⟨Z1153,(R Z5325 u86 86),Z1153,Z1153⟩,⟨Z2115,Z6062,Z2115,Z2115⟩,⟨(R u44 Z3087 44),Z6816,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4808,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5457,Z1343,Z1343⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6272,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3258 127),Z6974,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,(R Z5077 u86 86),Z702,Z702⟩,⟨Z1499,Z5606,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6452,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7122,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7511 u88 88),(R u1 Z40 1)⟩,⟨(R Z965 u81 81),(R Z5228 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1922 u102 102),(R Z5974 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6699,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4416 u90 90),(R Z7685 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,(R Z5356 u86 86),Z1187,Z1187⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6847,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4836,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2349,Z6311,Z2349,Z2349⟩,⟨(R u127 Z3295 127),(R Z7013 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z721,(R Z5102 u90 90),Z721,Z721⟩,⟨(R (R Z1547 u86 86) u90 90),Z5698,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2594,Z6495,Z2594,Z2594⟩,⟨Z3564,Z7151,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7545 u88 88),(R u65 Z115 65)⟩,⟨(R u82 Z1010 82),Z5263,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1998 u40 40),Z6007,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2981,Z6720,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),Z4763,(R Z7745 u116 116),(R u79 Z340 79)⟩,⟨Z1204,(R Z5395 u86 86),Z1204,Z1204⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨(R u126 Z3218 126),Z6900,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4881,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u12 Z1411 12),(R Z5530 u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u126 Z2384 126),(R Z6363 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z5136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1644,Z5740,Z1644,Z1644⟩,⟨(R Z2673 u36 36),Z6547,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3618,Z7331,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z173,Z3882,Z7593,Z173⟩,⟨Z1080,Z5300,Z1080,Z1080⟩,⟨(R u104 Z2065 104),Z6038,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3036 63),Z6778,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4786 u86 86),(R Z7815 u116 116),(R u104 Z386 104)⟩,⟨(R Z1287 u81 81),(R Z5420 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2230,Z6163,Z2230,Z2230⟩,⟨(R u63 Z3237 63),(R Z6946 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5058,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1466,(R Z5568 u90 90),Z1466,Z1466⟩,⟨(R u44 Z2466 44),Z6408,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3454,Z7095,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z766 15),Z5176,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨(R u38 Z2765 38),Z6587,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3665,Z7412,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7491 u88 88),(R u65 Z21 65)⟩,⟨Z938,(R Z5206 u86 86),Z938,Z938⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5866,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2855,(R Z6662 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R Z4292 u86 86),(R Z7649 u116 116),(R u65 Z239 65)⟩,⟨Z1168,(R (R Z5332 u86 86) u90 90),Z1168,Z1168⟩,⟨Z2133,Z6068,Z2133,Z2133⟩,⟨Z3110,Z6820,Z3110,Z3110⟩⟩,⟨⟨(R u12 Z460 12),(R Z4813 u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1367,Z5462,Z1367,Z1367⟩,⟨Z2318,Z6286,Z2318,Z2318⟩,⟨(R u127 Z3263 127),Z6981,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z706,(R Z5083 u86 86),Z706,Z706⟩,⟨Z1503,Z5636,Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6459,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,Z7127,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R (R Z7519 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z970,(R Z5233 u90 90),Z970,Z970⟩,⟨(R u38 Z1931 38),Z5982,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),(R Z6704 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4544,Z7693,Z300⟩,⟨Z1191,(R Z5365 u86 86),Z1191,Z1191⟩,⟨(R u44 Z2149 44),Z6099,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),(R Z6882 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4846,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1397 12),Z5506,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2355,Z6336,Z2355,Z2355⟩,⟨(R u127 Z3299 127),Z7032,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5108 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5725,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6504,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3574,Z7168,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R Z7563 u88 88),(R u65 Z126 65)⟩,⟨Z1044,Z5285,Z1044,Z1044⟩,⟨(R u104 Z2006 104),Z6016,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2991 u62 62),(R Z6728 u116 116),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4768 u86 86),(R Z7756 u116 116),(R u79 Z346 79)⟩,⟨Z1236,(R Z5401 u86 86),Z1236,Z1236⟩,⟨Z2181,Z6135,Z2181,Z2181⟩,⟨(R u126 Z3222 126),Z6920,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z618,Z4886,Z618,Z618⟩,⟨Z1425,(R Z5537 u90 90),Z1425,Z1425⟩,⟨(R u126 Z2393 126),(R Z6378 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z7081,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),Z5144,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1654 u88 88),Z5745,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2727 113),(R Z6559 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3633,(R Z7359 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z3988 u86 86),(R Z7609 u116 116),(R u100 Z186 100)⟩,⟨Z1090,Z5305,Z1090,Z1090⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6044,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3050 127),Z6785,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4792 u86 86),(R Z7850 u116 116),(R Z400 u88 88)⟩,⟨Z1294,(R Z5428 u90 90),Z1294,Z1294⟩,⟨(R Z2238 u108 108),Z6236,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3244 63),(R Z6950 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,Z5062,Z671,Z671⟩,⟨Z1478,(R Z5573 u90 90),Z1478,Z1478⟩,⟨(R Z2503 u108 108),Z6415,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3460,Z7107,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),Z5183,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1763 u102 102),Z5835,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z2781 126),Z6596,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3680,Z7423,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7499 u88 88),(R u65 Z28 65)⟩,⟨Z948,Z5211,Z948,Z948⟩,⟨(R u38 Z1879 38),Z5955,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2874,Z6668,Z2874,Z2874⟩⟩,⟨⟨(R u38 Z262 38),(R Z4304 u86 86),Z7659,(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),(R (R Z5337 u86 86) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),Z6078,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6826 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z478,(R Z4821 u90 90),Z478,Z478⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨Z2329,Z6292,Z2329,Z2329⟩,⟨(R u63 Z3271 63),(R Z6989 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z712,(R Z5088 u90 90),Z712,Z712⟩,⟨Z1511,Z5655,Z1511,Z1511⟩,⟨(R u49 Z2547 49),Z6472,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,(R Z7134 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R Z7527 u88 88),(R u65 Z68 65)⟩,⟨Z980,Z5247,Z980,Z980⟩,⟨(R u38 Z1941 38),Z5991,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2947 113),Z6711,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4724,Z7708,(R u15 Z309 15)⟩,⟨Z1195,(R Z5369 u86 86),Z1195,Z1195⟩,⟨Z2153,Z6111,Z2153,Z2153⟩,⟨(R u126 Z3210 126),(R Z6887 u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4853,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1402 12),(R Z5516 u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u38 Z2363 38),Z6347,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3319,(R Z7054 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z741 15),Z5116,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5730,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6528,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,Z7172,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7567,(R u65 Z130 65)⟩,⟨Z1064,Z5290,Z1064,Z1064⟩,⟨(R u104 Z2013 104),Z6023,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u126 Z3002 126),Z6736,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z359,Z4777,Z7765,Z359⟩,⟨Z1260,(R Z5408 u86 86),Z1260,Z1260⟩,⟨(R Z2185 u108 108),Z6146,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3226 126),Z6931,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4892,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5559 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6390 u88 88) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7085 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z758,Z5166,Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5817,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6564,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7395 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4040,(R Z7630 u116 116),(R u1 Z201 1)⟩,⟨(R Z1098 u18 18),(R (R Z5313 u86 86) u90 90),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2096,Z6051,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z6795 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4796 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1301,Z5439,Z1301,Z1301⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6246,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3250 127),(R Z6957 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,Z5068,Z690,Z690⟩,⟨Z1482,(R Z5579 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6438 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7112,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z794 79),Z5190,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1788 u36 36),Z5841,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),Z6608,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,Z7434,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7450 u116 116),(R u1 Z8 1)⟩,⟨(R u82 Z906 82),(R Z5197 u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u100 Z1800 100),Z5853,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2840 127),(R Z6620 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4189 u86 86),Z7639,(R u65 Z225 65)⟩,⟨Z1130,(R Z5320 u86 86),Z1130,Z1130⟩,⟨Z2110,Z6058,Z2110,Z2110⟩,⟨Z3082,(R Z6805 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),Z4802,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,Z5450,Z1311,Z1311⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6259,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3255 127),Z6971,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R (R Z5074 u86 86) u90 90),Z695,Z695⟩,⟨Z1495,Z5601,Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6446,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7118,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7508 u88 88),(R u1 Z36 1)⟩,⟨Z960,(R Z5222 u90 90),Z960,Z960⟩,⟨(R Z1918 u102 102),Z5966,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2885 u40 40),(R Z6692 u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z284,Z4364,Z7676,Z284⟩,⟨Z1184,(R Z5349 u86 86),Z1184,Z1184⟩,⟨Z2142,(R Z6090 u116 116),Z2142,Z2142⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6840,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4831,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2345,Z6306,Z2345,Z2345⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6999,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z718,Z5098,Z718,Z718⟩,⟨(R u126 Z1530 126),Z5661,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2575 113),Z6490,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3557,Z7148,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R Z7542 u88 88),(R u1 Z91 1)⟩,⟨(R u82 Z998 82),Z5256,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5998,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2958 113),(R Z6717 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4757,(R Z7731 u116 116),(R u79 Z331 79)⟩,⟨Z1200,(R Z5392 u86 86),Z1200,Z1200⟩,⟨Z2168,Z6120,Z2168,Z2168⟩,⟨(R u126 Z3215 126),Z6897,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4876,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1408 12),(R Z5525 u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2378,(R Z6358 u88 88),Z2378,Z2378⟩,⟨Z3327,(R Z7068 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),Z5131,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,Z5736,Z1629,Z1629⟩,⟨(R Z2670 u36 36),Z6539,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3615,(R Z7318 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z153,Z3875,Z7588,Z153⟩,⟨(R Z1075 u81 81),Z5296,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6030,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3018,Z6747,Z3018,Z3018⟩⟩,⟨⟨(R Z378 u40 40),Z4782,(R Z7805 u116 116),(R Z378 u40 40)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5415 u86 86),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2191 44),(R Z6158 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3233 63),Z6936,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4899,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5564 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6400 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R (R Z7092 u88 88) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5173,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6572,Z2750,Z2750⟩,⟨Z3649,(R (R Z7408 u88 88) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R Z7486 u116 116),(R u1 Z18 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5203 u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u100 Z1848 100),Z5860,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2849 127),Z6627,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4256 u86 86),Z7644,(R u65 Z233 65)⟩,⟨Z1154,(R (R Z5327 u86 86) u90 90),Z1154,Z1154⟩,⟨Z2121,Z6063,Z2121,Z2121⟩,⟨(R u44 Z3091 44),Z6817,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4809,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1362,Z5458,Z1362,Z1362⟩,⟨Z2300,Z6280,Z2300,Z2300⟩,⟨(R u127 Z3259 127),Z6978,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z703,(R Z5080 u86 86),Z703,Z703⟩,⟨Z1500,Z5632,Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6455,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R Z7512 u88 88),(R u1 Z42 1)⟩,⟨(R Z966 u81 81),(R Z5229 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1923,(R Z5976 u88 88),Z1923,Z1923⟩,⟨Z2912,Z6700,Z2912,Z2912⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4525,(R Z7686 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1188,(R Z5359 u86 86),Z1188,Z1188⟩,⟨Z2146,Z6095,Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R Z6860 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4838,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨(R u38 Z2350 38),Z6312,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3296 127),Z7014,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z722,(R Z5103 u90 90),Z722,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5702,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6496,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,Z7159,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7555 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5264,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2001 u40 40),Z6008,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2986 u62 62),Z6721,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),Z4764,Z7746,(R u79 Z341 79)⟩,⟨Z1205,(R Z5397 u86 86),Z1205,Z1205⟩,⟨Z2172,Z6131,Z2172,Z2172⟩,⟨(R u126 Z3219 126),Z6917,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4883,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1412,(R Z5534 u90 90),Z1412,Z1412⟩,⟨(R u126 Z2386 126),(R Z6364 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z7074,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z5140,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1645,Z5741,Z1645,Z1645⟩,⟨(R u49 Z2706 49),Z6548,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z7340 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3884,(R Z7594 u116 116),(R u100 Z174 100)⟩,⟨Z1084,Z5301,Z1084,Z1084⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6040,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3037 63),(R Z6779 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4787 u86 86),(R Z7816 u116 116),(R u104 Z392 104)⟩,⟨Z1289,(R Z5424 u90 90),Z1289,Z1289⟩,⟨Z2235,Z6164,Z2235,Z2235⟩,⟨(R u63 Z3238 63),(R Z6947 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5059 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1468,(R Z5569 u90 90),Z1468,Z1468⟩,⟨(R Z2478 u40 40),Z6409,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3455,Z7096,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z767 15),Z5178,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1736 u36 36),Z5830,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2766,Z6588,Z2766,Z2766⟩,⟨Z3670,Z7413,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7492 u88 88),(R u65 Z23 65)⟩,⟨Z939,(R Z5208 u90 90),Z939,Z939⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨Z2859,(R Z6663 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4297 u86 86),Z7650,Z244⟩,⟨Z1171,(R (R Z5333 u86 86) u90 90),Z1171,Z1171⟩,⟨Z2134,Z6070,Z2134,Z2134⟩,⟨(R (R Z3118 u108 108) u116 116),Z6821,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4815 u90 90),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1369,Z5481,Z1369,Z1369⟩,⟨Z2319,Z6288,Z2319,Z2319⟩,⟨Z3264,Z6982,Z3264,Z3264⟩⟩,⟨⟨Z709,(R Z5084 u86 86),Z709,Z709⟩,⟨Z1505,Z5647,Z1505,Z1505⟩,⟨(R u49 Z2543 49),Z6460,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3774,(R Z7520 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z976,Z5236,Z976,Z976⟩,⟨(R u38 Z1932 38),Z5984,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),(R Z6706 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4649,(R Z7694 u116 116),(R u15 Z302 15)⟩,⟨Z1192,(R Z5366 u86 86),Z1192,Z1192⟩,⟨(R u44 Z2150 44),Z6100,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3166 127),Z6883,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4847,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,(R Z5510 u90 90),Z1398,Z1398⟩,⟨(R u38 Z2357 38),(R Z6338 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3300 127),(R Z7034 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5111 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5726,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6512,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z7169,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R (R Z7564 u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z1046,Z5287,Z1046,Z1046⟩,⟨(R u104 Z2007 104),(R Z6018 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u126 Z2992 126),Z6729,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z349,Z4769,Z7758,Z349⟩,⟨Z1238,(R Z5404 u86 86),Z1238,Z1238⟩,⟨Z2182,Z6136,Z2182,Z2182⟩,⟨(R u126 Z3223 126),Z6921,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4887,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1427,(R Z5538 u90 90),Z1427,Z1427⟩,⟨(R Z2396 u102 102),(R Z6380 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3392,(R Z7082 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),Z5145,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,Z5747,Z1655,Z1655⟩,⟨(R u113 Z2731 113),(R Z6560 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3635,Z7361,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3992,Z7610,(R Z188 u76 76)⟩,⟨Z1091,Z5307,Z1091,Z1091⟩,⟨Z2083,(R Z6046 u88 88),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6791,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,(R Z4793 u86 86),Z7851,Z406⟩,⟨Z1295,(R Z5429 u90 90),Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R Z6238 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3247 63),(R Z6951 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z681,Z5065,Z681,Z681⟩,⟨Z1479,(R Z5574 u90 90),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,Z7108,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z788 79),Z5184,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,⟨(R u126 Z2790 126),Z6599,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3682,Z7424,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7500 u88 88),(R u65 Z30 65)⟩,⟨Z949,Z5215,Z949,Z949⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨Z2877,Z6670,Z2877,Z2877⟩⟩,⟨⟨(R u38 Z263 38),(R Z4308 u86 86),Z7663,(R u38 Z263 38)⟩,⟨(R Z1179 u88 88),(R (R Z5338 u86 86) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2138 44),Z6079,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6827,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z484,(R Z4822 u90 90),Z484,Z484⟩,⟨Z1376,Z5489,Z1376,Z1376⟩,⟨Z2330,(R Z6294 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3272 63),Z6990,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z714,Z5090,Z714,Z714⟩,⟨Z1512,Z5656,Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z6480,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,Z7135,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3797,(R (R Z7528 u88 88) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z987,Z5251,Z987,Z987⟩,⟨(R u38 Z1942 38),Z5992,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2952 113),Z6712,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4751,(R Z7709 u116 116),(R u15 Z315 15)⟩,⟨Z1196,(R Z5370 u86 86),Z1196,Z1196⟩,⟨Z2154,Z6112,Z2154,Z2154⟩,⟨(R u126 Z3211 126),Z6889,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4854,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1404 12),(R Z5517 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u38 Z2366 38),Z6348,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),Z5120,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R Z2645 u116 116),Z6532,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,Z7296,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z7568,Z139⟩,⟨(R (R Z1070 u81 81) u86 86),Z5292,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2015,Z6024,Z2015,Z2015⟩,⟨(R u126 Z3003 126),Z6737,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨Z365,Z4778,(R Z7766 u116 116),Z365⟩,⟨Z1273,(R Z5409 u86 86),Z1273,Z1273⟩,⟨(R Z2186 u108 108),Z6147,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3227 126),(R Z6932 u88 88),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4894,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1442 u90 90),(R Z5560 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6391 u88 88) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7086 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5168,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5818,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6566,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7396 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4044,(R Z7631 u116 116),(R u1 Z211 1)⟩,⟨(R Z1099 u18 18),(R Z5314 u86 86),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2104,Z6052,Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z6796 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4797 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z5440,Z1304,Z1304⟩,⟨(R u44 Z2248 44),Z6248,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3251 127),(R Z6958 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,Z5069,Z691,Z691⟩,⟨Z1490,(R Z5581 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z6440 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,Z7114,Z3467,Z3467⟩⟩,⟨⟨(R Z810 u76 76),(R Z5193 u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,Z7436,Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36930 ok36930)
