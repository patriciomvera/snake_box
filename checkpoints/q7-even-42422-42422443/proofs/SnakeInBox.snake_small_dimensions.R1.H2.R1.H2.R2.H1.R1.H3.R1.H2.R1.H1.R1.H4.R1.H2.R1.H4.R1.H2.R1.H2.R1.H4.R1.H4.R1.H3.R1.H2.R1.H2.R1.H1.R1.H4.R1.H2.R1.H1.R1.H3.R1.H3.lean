import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 7453331372673524531236) (lf 57349)) (node (lf 1315106069256880132) (lf 864776894657298448) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772278987) (lf 1116998268757803072) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 972886383981690950) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3416479) (lf 7969885250431186681906) (lf 9597722763)) (node (lf 7315365933) (lf 981897974504865808) (lf 7315365933) (lf 7315365933)) (node (lf 133605361344659) (lf 666607518017028104) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 1098999263142862940) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 107213927022636) (lf 7969939304621831503942) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1004393986301149204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 8117513223126915891208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 117659958689846) (lf 139100905906333) (lf 139100905906333)) (node (lf 942181) (lf 972882534013272102) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 6936723450620822208532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3293521) (lf 9002947946860493013028) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1116987273641295888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1008919572671742024) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 990902981514461258) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605188) (lf 100066497314832) (lf 7674737348549831868472) (lf 9887652997286160605188)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 729109) (lf 972882532000006152) (lf 729109) (lf 729109)) (node (lf 66528440393785) (lf 8117233999950018412552) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416376981) (lf 878304193596047406) (lf 7969939310119389642832) (lf 12416376981)) (node (lf 16711622839) (lf 8265105209906579554348) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 945837291984273428) (lf 6510321755) (lf 6510321755)) (node (lf 974943) (lf 6936714439023520940044) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615890572) (lf 1080971125838446656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 105014769844266) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 7969822183543728963604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 7674692302657953431590) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 13825064976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194641) (lf 114356457824336) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222795) (lf 131952334995472) (lf 9002983986652628320312) (lf 11745222795)) (node (lf 4362444817) (lf 138548935098396) (lf 4362444817) (lf 4362444817)) (node (lf 119311441649815) (lf 860278797688422412) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018073) (lf 6789203534629336137736) (lf 17249018073) (lf 17249018073))) (node (node (lf 972878685320429716) (lf 13826023502) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 138001394393259) (lf 7084369475098456277038) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 860285396368900132) (lf 15101304989) (lf 15101304989)) (node (lf 1958079) (lf 7969822179145682452492) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 981897981551394894) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1098976173398679602) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 7969903248337021779988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 846770195682263082) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 1116994970222805008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502259728) (lf 9150593986731289870426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 927848736091652124) (lf 8117513251714218213436) (lf 3422724115)) (node (lf 133603213598867) (lf 6862972516317008347180) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901705) (lf 1004418175020449804) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 7674692286165279014920) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 100066497462326) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 1008901980485648430) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095537184) (lf 105014367191076) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018097) (lf 8117513225325939146764) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813469) (lf 1080983768276009050) (lf 15100813469) (lf 15100813469)) (node (lf 5436416071) (lf 8265069186607118663734) (lf 5436416071) (lf 5436416071)) (node (lf 1974503) (lf 945860937725395004) (lf 1974503) (lf 1974503)) (node (lf 3522875) (lf 7969741127546529169444) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3490121) (lf 846766897147379748) (lf 155655)) (node (lf 1026915284114751620) (lf 981870486713761808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314800843) (lf 9150512907644345892928) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 990900776048754758) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476787339) (lf 3359103) (lf 7969939293626715226162) (lf 11476787339)) (node (lf 59926403915789) (lf 981902372551442448) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089990970752647314) (lf 747672311309844488) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 6051162634893771505672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 963877534184423468) (lf 972886378411655238) (lf 1237015)) (node (lf 9076653868811560468630) (lf 864785691287486508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 1004403881905946644) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 9002983960264349253640) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 1080966176089964602) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401632412) (lf 105565599039546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876579) (lf 1004423674323501094) (lf 876579) (lf 876579)) (node (lf 3244301) (lf 6789167512429386874900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342675) (lf 9002956954059747770404) (lf 1597587)) (node (lf 12416508041) (lf 837765192095219728) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644900102929465358) (lf 1008923970718318664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 122609103372362) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 105564055535632) (lf 891813888537444408) (lf 95118293049477)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852498965) (lf 990866691188293640) (lf 7852498965) (lf 7852498965)) (node (lf 13872496543863466033208) (lf 7305649318299359805448) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139159) (lf 963877534318641198) (lf 972891875969794128) (lf 14564139159)) (node (lf 2039993) (lf 9150593961442522431532) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 1004421474092253204) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 7969732107153134878732) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 117660831105096) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 14630469704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 860290894866645042) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 7305757411287486660628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 129204361732267) (lf 16107044880) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 972892981051457618) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892968591) (lf 138551552344080) (lf 7969885255928744820796) (lf 13892968591)) (node (lf 1369129474180087824) (lf 8043645193033766928412) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 9076798002144061571222) (lf 860285394758287372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 9002812823478508863496) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 9150404811357684154414) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 891817740586237988) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 7674692288364302270476) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 1080977173353726030) (lf 1564815) (lf 1564815)) (node (lf 56630687899719) (lf 138553095848026) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 936853738202202168) (lf 7986798631) (lf 7986798631)) (node (lf 3162419) (lf 9002947938064399990804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3277173) (lf 7969930282029413957674) (lf 1122313)) (node (lf 3020251149) (lf 981890277923356688) (lf 3020251149) (lf 3020251149)) (node (lf 16174948559) (lf 9150666047623862812768) (lf 16174948559) (lf 16174948559)) (node (lf 8121131123) (lf 118760074477656) (lf 8121131123) (lf 8121131123))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 972880880853516348) (lf 10134659219)) (node (lf 1089973376418857106) (lf 8855220876281263800364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272279) (lf 990896930777956364) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019261) (lf 846751503984590856) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 981891933365026870) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900736126696767532) (lf 8855401021365870575662) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 141302345474265) (lf 1099000915631702052) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952513) (lf 9002983962463372509196) (lf 17248952513) (lf 17248952513))) (node (node (lf 303139) (lf 1080987066810892384) (lf 303139) (lf 303139)) (node (lf 5973352521) (lf 8265006138411358617658) (lf 5973352521) (lf 5973352521)) (node (lf 2040037) (lf 1004421476776607804) (lf 2040037) (lf 2040037)) (node (lf 3440961) (lf 7453250307880231714852) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 891802893421166628) (lf 1138821)) (node (lf 10847144912193109418018) (lf 11543085072) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14832722061) (lf 9150566950839874437184) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 1098987173548294214) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3506559) (lf 9002983983354093436978) (lf 13624500363)) (node (lf 103915460059277) (lf 1117012562409111568) (lf 103915460059277) (lf 103915460059277)) (node (lf 761939) (lf 891787499385962504) (lf 761939) (lf 761939)) (node (lf 16712130743) (lf 630578721870413832) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 1008913530458210348) (lf 7969930299621600002122) (lf 1499287)) (node (lf 1405189058732695606) (lf 9298023798844391161900) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003407855771) (lf 891794096455729172) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609204125884) (lf 6789068428839538032652) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572181645) (lf 107215269199936) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 136351925076026) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1099000915765919782) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 7674647256766074994708) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 990882085223497764) (lf 1409359877)) (node (lf 1515685) (lf 1008901980485435408) (lf 1515685) (lf 1515685)) (node (lf 114912858300559) (lf 1117012562409111624) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943791) (lf 945870277333106768) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 113260637044752) (lf 7748569360841078079544) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 1098983321566609416) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554777) (lf 738665112927502344) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416360585) (lf 1080971124630487086) (lf 9002984000946279481426) (lf 12416360585)) (node (lf 94902964506261946789871642) (lf 105564793733166) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 105013293449236) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 6936723446222775697420) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 123158389325896) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 16912449608) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 893029) (lf 972882534818578482) (lf 893029) (lf 893029)) (node (lf 3162407) (lf 7969840197942238478356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 8117540261217354580006) (lf 4764803079)) (node (lf 102816082649227) (lf 864791188308672528) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 8265123247394833252438) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 990907373118521426) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 819744752848519196) (lf 7969903270327254335548) (lf 1140957193)) (node (lf 63225878470707) (lf 8265069172313467502620) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288983) (lf 846753702135431180) (lf 6510288983) (lf 6510288983)) (node (lf 8255135803) (lf 7674674271766769500168) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 16107724912) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 9297996778346138517550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 945860936114782244) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 7969885229540465754124) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511622) (lf 136355548954736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892551) (lf 1004421476508172344) (lf 1892551) (lf 1892551)) (node (lf 3408183) (lf 9002956945263654748180) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 972870985248866346) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 1135012667535654928) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 105014769737770) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1098997069152944216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 7748542346939895201862) (lf 12013723795)) (node (lf 31339772796951) (lf 102266124582956) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 7969885227341442498568) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 1135007172595253302) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 8855446057362144362542) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709622460577) (lf 860290894061338662) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 6936714443421567451156) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 103361341546556) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 9002812838871671652388) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 9002920925262728740900) (lf 1138823)) (node (lf 11745419399) (lf 94562832187408) (lf 11745419399) (lf 11745419399)) (node (lf 13960298636) (lf 9150666030031676768320) (lf 13960298636) (lf 13960298636)) (node (lf 1957999) (lf 945866978798223434) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 107213926793232) (lf 7674692312553558081592) (lf 9887580933094851559428)) (node (lf 95119165653132) (lf 1135030259721961488) (lf 95119165653132) (lf 95119165653132)) (node (lf 7852417045) (lf 936853734980976648) (lf 7852417045) (lf 7852417045)) (node (lf 16577781943) (lf 6936642379230459625480) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1135014320024813612) (lf 8117513259410799607882) (lf 12282159239)) (node (lf 12953526455) (lf 1080958476085690412) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 666609717912698892) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 981891934036115520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 909832139498405930) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 7305739396888977145876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 106501) (lf 3359067) (lf 9002812839971183280166) (lf 106501)) (node (lf 1400875) (lf 12214255632) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1135030259721961544) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 972891875097378896) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 119857706909712) (lf 8117513249515194957880) (lf 5301739535)) (node (lf 7583686701) (lf 119857237147676) (lf 7583686701) (lf 7583686701)) (node (lf 119311441748167) (lf 666609717040283660) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283609) (lf 6789167505832317108232) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139169) (lf 13087752250) (lf 990910672525819992) (lf 14564139169)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 1099000914557960212) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 9002812825677532119052) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 138551552344136) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 136353267253326) (lf 1728707) (lf 1728707)) (node (lf 827429) (lf 990889780932476978) (lf 827429) (lf 827429)) (node (lf 3309863) (lf 7674737328758622568468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 7969822195638356869162) (lf 11208302727)) (node (lf 6862972516324592599178) (lf 1008906378532012048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 8855446079352376918102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 122609640243282) (lf 16443662515) (lf 16443662515))) (node (node (lf 2214731785) (lf 864780749122306076) (lf 8117504244514963456060) (lf 2214731785)) (node (lf 11289920815357025861650) (lf 9298167905236374257692) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 909804096918732812) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 828737105475076104) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 8855301942174068244526) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 1004421475165995044) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 7969930265536739541004) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 1135024764781297750) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 8855301946572114755638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 1099000916973879352) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 990873289130475540) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3187075) (lf 9002839868166017318962) (lf 1138699)) (node (lf 4094009381) (lf 131948912115728) (lf 4094009381) (lf 4094009381)) (node (lf 12470512453668972421138) (lf 118760074371160) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 138555110105330) (lf 120953527591004) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161436819) (lf 878301994438541356) (lf 7969930297422576746566) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 117659287601196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 738671709124853780) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 7969930263337716285448) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386186389) (lf 107214866546746) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 9298276001523035996206) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005126304) (lf 936853736994242598) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3285391) (lf 8117306064141126238228) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 1135039060579942512) (lf 1351717) (lf 1351717)) (node (lf 1486246156383641610) (lf 963875879145504832) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7449960523) (lf 936857586962661446) (lf 7449960523) (lf 7449960523)) (node (lf 3342661) (lf 8117396144929766834212) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7674692301558441803812) (lf 90117)) (node (lf 10773348923200854310916) (lf 85766739034128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893197963) (lf 1135012667535720512) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 972886377539240006) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3441021) (lf 9002902918560800620594) (lf 10403029131)) (node (lf 7315234829) (lf 1008919572671741968) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970954113218) (lf 860277697908342792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 1099000919389798492) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 927836092177694764) (lf 8117513257211776352326) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 860280997248581652) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 9002956938666584981512) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521223348365) (lf 981886984287633466) (lf 88521223348365) (lf 88521223348365)) (node (lf 864795044787617948) (lf 123157516910646) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 876647) (lf 972868785353195558) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 7674593213570546450452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3162451) (lf 7969939285930133831716) (lf 1335435)) (node (lf 12416508069) (lf 1135001672419213328) (lf 12416508069) (lf 12416508069)) (node (lf 44535523139655) (lf 1080977167783411784) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 990902975072010314) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049483) (lf 107214597963792) (lf 7748524324844804292664) (lf 95118293049483)) (node (lf 96218744414351) (lf 774704902646890524) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852466197) (lf 972852292678778888) (lf 7852466197) (lf 7852466197)) (node (lf 66528305946681) (lf 9002677715489687502856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14563860629) (lf 878307492130979886) (lf 8117513262709334491216) (lf 14563860629)) (node (lf 1581241) (lf 9150548925446248644652) (lf 1581241) (lf 1581241)) (node (lf 68725987057755) (lf 1004418175557320724) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 7305649320498383061004) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 1116999922857476160) (lf 270363) (lf 270363)) (node (lf 4362575929) (lf 138551351017536) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 1098983323848310826) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 8117396136133673811988) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 7969840207837843128358) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 14362001424) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 9298122896727891165262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242064) (lf 1098992666072973375) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706443) (lf 131954482479120) (lf 9003002001051137835064) (lf 13892706443)) (node (lf 7583834157) (lf 7084369465202851627036) (lf 7583834157) (lf 7583834157)) (node (lf 135804116164807) (lf 747674510333100044) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018041) (lf 6936777487219280986120) (lf 17249018041) (lf 17249018041))) (node (node (lf 972878684649324680) (lf 14362632278) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 138001394393243) (lf 819750794525327406) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 860288694903832612) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 828739304498331660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 1008919577168183374) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 123159932829786) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 1099000916571226162) (lf 7449927751) (lf 7449927751)) (node (lf 3211569) (lf 9002920916466635718676) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 7674737340853250474026) (lf 13355901063)) (node (lf 1417261) (lf 105557948629008) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 9298167939321234718810) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16309182643) (lf 990910678095855704) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 963859940924637212) (lf 945859283089244220) (lf 5570207763)) (node (lf 837769598262853778) (lf 7084333445201925619756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 972882532268441612) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 7748479262460251439112) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 927841589735833654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 1080959575597318190) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095471648) (lf 90167202013220) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 9002956940865608237068) (lf 17249018081) (lf 17249018081))) (node (node (lf 1581217) (lf 1080983770423492698) (lf 1581217) (lf 1581217)) (node (lf 5973286983) (lf 8855401025763917086774) (lf 5973286983) (lf 5973286983)) (node (lf 2040039) (lf 1004418178241675324) (lf 2040039) (lf 2040039)) (node (lf 3277117) (lf 747687705345048612) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 7674737337554715590692) (lf 155659)) (node (lf 1368103) (lf 1008892084880637968) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8855401031261475225664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 1004423676470984774) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3383707) (lf 9002956961756329164850) (lf 13624270987)) (node (lf 59927477723149) (lf 1008923970718318608) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 860288693024784392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 6789032397843495747592) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 981879287706239020) (lf 9002983994349209714758) (lf 5838921751)) (node (lf 1515577) (lf 8265006130714777223212) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 860290892853379092) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 9003001974662858768392) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 1080971125435793466) (lf 121506840682637) (lf 121506840682637)) (node (lf 1135011022429847708) (lf 12482838586) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942115) (lf 105014501408806) (lf 942115) (lf 942115)) (node (lf 3260685) (lf 6936741465019331723284) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 8117540260117842952228) (lf 7158066364012550996100)) (node (lf 1515687) (lf 864786790262095888) (lf 1515687) (lf 1515687)) (node (lf 100949364644900102929432590) (lf 1117010363385823304) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1098989372571549770) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 107215269134352) (lf 9002902921859335503928) (lf 10537246853)) (node (lf 855780147877691534) (lf 8264925057125391384604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 958485) (lf 1004423672310235144) (lf 958485) (lf 958485)) (node (lf 13872528070710259286072) (lf 7674584199774221926408) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10805747849) (lf 981891932828155950) (lf 9002983999846767853648) (lf 10805747849)) (node (lf 1531963) (lf 9298167914032467279916) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 990896931314827284) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 8117306059743079727116) (lf 2105583) (lf 2105583))) (node (node (lf 778267) (lf 119857706909768) (lf 778267) (lf 778267)) (node (lf 869299194305118368) (lf 15033172040) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8929278100447367282850) (lf 936853737799548978) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 7453331363877431509012) (lf 3260709) (lf 3260709)))) (node (node (node (lf 738671712145571973) (lf 3490145) (lf 9002947947960004640806) (lf 738671712145571973)) (node (lf 102815948431499) (lf 16643981328) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412361) (lf 8855446074954330406990) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 972892974609006674) (lf 1990771) (lf 1990771))) (node (node (lf 927837190347636870) (lf 878296495806578716) (lf 8117459208518689669180) (lf 927837190347636870)) (node (lf 1369155863667130412) (lf 8265006121918684200988) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 9076798002144061472918) (lf 801717705861644300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 6936804508817045258248) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 15033983072) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 9297978763947629002798) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 909832139095752740) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 7969840193544191967244) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 1135020366734786638) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854519879) (lf 131956428636256) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6912794663) (lf 945860937456959544) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 7969939277134040809492) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133315338247) (lf 3252619) (lf 936842188229836842) (lf 40133315338247)) (node (lf 7315234859) (lf 1008911876090232848) (lf 7315234859) (lf 7315234859)) (node (lf 132506252353743) (lf 9298240000213807661152) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566579) (lf 118754504335448) (lf 8389566579) (lf 8389566579))) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 9002983988851651575868) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 9150368781461153497132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 990868890211549196) (lf 16711885015) (lf 16711885015)) (node (lf 70926889558125) (lf 9002857859474782650376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237020685) (lf 1008913531129298998) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900734477227884572) (lf 9150548926545760272430) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 123709890961569) (lf 860280998456541222) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248821441) (lf 9003001976861882023948) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 5436416009) (lf 9150449853951027707962) (lf 5436416009) (lf 5436416009)) (node (lf 2040049) (lf 990896933999181884) (lf 2040049) (lf 2040049)) (node (lf 3506497) (lf 7674611236765148987428) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 9002902910864219226148) (lf 1204357)) (node (lf 10847144907794593103878) (lf 819749693805658128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832771213) (lf 8855446067257749012544) (lf 14832771213) (lf 14832771213)) (node (lf 13429788193594314407980) (lf 1098987168514957382) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 9003001997752602951730) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1135026961187029008) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852499027) (lf 1004411577682149384) (lf 7852499027) (lf 7852499027)) (node (lf 16577880279) (lf 9002641686692668473352) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 1080958479508570156) (lf 8117504252211544850506) (lf 1761431)) (node (lf 171531867463734) (lf 927836086473392172) (lf 171531867463734) (lf 171531867463734)) (node (lf 138003407790235) (lf 1004411578487455764) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 6936642381429482881036) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 927848738507571264) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 138550948364346) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 860285396771553322) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 7748434233061047418900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 9003001990056021557284) (lf 2483101701)) (node (lf 1351817) (lf 1080959575597105168) (lf 1351817) (lf 1351817)) (node (lf 131405666967751) (lf 1135026961187029064) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 1004418179583852624) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 113262784528400) (lf 7969930289725995352120) (lf 1171471)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1098953083654496264) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130777) (lf 9002749773083725561864) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563844233) (lf 1116999921649516590) (lf 990907373990936658) (lf 14563844233)) (node (lf 94905178124558541550665770) (lf 11677532206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369885) (lf 81371108990996) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 6936741460621285212172) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 131952334995528) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 119860592590926) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693605) (lf 972875382422962226) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 8117414150532183326740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 972868786225610790) (lf 4765048839)) (node (lf 129205167055019) (lf 100060390408208) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 8855419057754612645974) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1004423677276291154) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 878301993364799516) (lf 9002920938456868274236) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 8265123215508996046876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973401673) (lf 891817738975625228) (lf 5973401673) (lf 5973401673)) (node (lf 16980599027) (lf 7748461248061741924360) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 16643981347) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 864786790799114286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1004418176631062564) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 891789699281633292) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 1080981569252753494) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 138554572243056) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 990896933730746424) (lf 1892519) (lf 1892519)) (node (lf 3424567) (lf 8117540251321749930004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188989884648439812) (lf 3473785) (lf 990885383758381098) (lf 1188989884648439812)) (node (lf 33538124898317) (lf 113254932742160) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107619411) (lf 105015306608690) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028069) (lf 1098997064119607384) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 7969903275824812474438) (lf 14161207443)) (node (lf 65424767508531) (lf 105564659515436) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 1098955282677751820) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 891787500258377736) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 1135014320695902262) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 9150593962542034059310) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005191888) (lf 891817740720455718) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 7674584206371291693076) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1117024659922944112) (lf 1368227) (lf 1368227)) (node (lf 58829979607051) (lf 9150566947541339553850) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255283307) (lf 1098983325056270396) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 6936804524210208047140) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 7969930278730879074340) (lf 1204359)) (node (lf 15503581351) (lf 927836086473162768) (lf 15503581351) (lf 15503581351)) (node (lf 120960239353996) (lf 9298239982621621616704) (lf 120960239353996) (lf 120960239353996)) (node (lf 7584211023) (lf 972888583004946506) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 107214061027344) (lf 7969840217733447778360) (lf 9887652990688889487364)) (node (lf 103365704237196) (lf 1117024657037197328) (lf 103365704237196) (lf 103365704237196)) (node (lf 761945) (lf 936823495659749384) (lf 761945) (lf 761945)) (node (lf 16577650871) (lf 7305577260705321746440) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 11678277678) (lf 9002956974950468698186) (lf 14429642887)) (node (lf 136902151184567) (lf 1116987273641525292) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 936830092729516052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 9002677717688710758412) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 1008911880586788928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 119859653066816) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 936842187357421610) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7453313349478921994260) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 6936804525309719674918) (lf 2483200005)) (node (lf 32438747504683) (lf 12482723856) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 8043744299713359953998) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1004421478118785104) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 119859854393360) (lf 9002956965054864048184) (lf 5301723147)) (node (lf 4362461201) (lf 123155772080156) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415315) (lf 1004384090159480844) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114393) (lf 6936741458422261956616) (lf 16712114393) (lf 16712114393))) (node (node (lf 14564139145) (lf 12886237248) (lf 9003002018643323879512) (lf 14564139145)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 860278799299035172) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 6936804511016068513804) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 963883580894396494) (lf 1269911) (lf 1269911)) (node (lf 827465) (lf 138552290541646) (lf 827465) (lf 827465)) (node (lf 2007269) (lf 105015306715186) (lf 2007269) (lf 2007269)) (node (lf 3162411) (lf 7748524305053594992660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 828755797172748330) (lf 13355786375)) (node (lf 8633913991695816810658) (lf 1080963973643681808) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843385361) (lf 9150593984532266614870) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 1098993765584617535) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957257) (lf 89620667236380) (lf 936852083834486844) (lf 5435957257)) (node (lf 102816619585683) (lf 9150666010240467468316) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882121) (lf 936825694683004940) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 9002839845076273135624) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 16913031292) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 9150449847353957941294) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 990896932388569124) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 936825695555420172) (lf 17249050865) (lf 17249050865))) (node (node (lf 6510092321) (lf 1135024766928781398) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 9150449851752004452406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 909832140706365500) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 9003001981259928535060) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 7674692309255023198258) (lf 2885787659)) (node (lf 3020201997) (lf 136347495497744) (lf 3020201997) (lf 3020201997)) (node (lf 133605361377491) (lf 12818677855) (lf 133605361377491) (lf 133605361377491)) (node (lf 136355885498596) (lf 122610311331932) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7748434236364146507923) (lf 878304193461829676) (lf 8117504250012521594950) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 119858310889516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 1004392886789505044) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 936823496532164616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230805) (lf 927843788759089210) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557073053) (lf 102266795671606) (lf 106115557073053) (lf 106115557073053)) (node (lf 9445746397715736690848) (lf 936839988334166054) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3318163) (lf 738671709997269012) (lf 3318163) (lf 3318163))) (node (node (lf 1315075282931302404) (lf 1135043458626453624) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1486246157188947978) (lf 981890277923422272) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8255266891) (lf 936857580520210502) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 828752498637864996) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 7748479277853414228004) (lf 286725)) (node (lf 11611185285) (lf 927827290380009488) (lf 11611185285) (lf 11611185285)) (node (lf 15772377291) (lf 7896134310629814681664) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 1004421477447696454) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3506557) (lf 9002920932959310135346) (lf 11476770955)) (node (lf 33538124849165) (lf 1080977167783411728) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380672499858) (lf 738665112055087112) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 134153237332076) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 927848737165393964) (lf 9002956972751445442630) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 860285395295158292) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 8117540244724680163336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 981891933633462330) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730668) (lf 131953610063926) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942183) (lf 1004421475300212774) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 7748380189865518874644) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3195219) (lf 8117513238520078680100) (lf 1597579)) (node (lf 11208532105) (lf 11677319184) (lf 11208532105) (lf 11208532105)) (node (lf 61028331806795) (lf 1117005965339246664) (lf 61028331806795) (lf 61028331806795)) (node (lf 110620845065368920025317422) (lf 111063493083210) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537246859) (lf 102265520603152) (lf 7969885253729721565240) (lf 10537246859)) (node (lf 131403384971431) (lf 8264916049926136627228) (lf 131403384971431) (lf 131403384971431)) (node (lf 958557) (lf 1004421473286946824) (lf 958557) (lf 958557)) (node (lf 13872528070710259515480) (lf 6789140484234552836104) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12416376969) (lf 107214061240366) (lf 9002956978249003581520) (lf 12416376969)) (node (lf 16711688377) (lf 8265123224305089069100) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 972882532805312532) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 7674584201973245181964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 1135012670153392192) (lf 270359) (lf 270359)) (node (lf 4362543137) (lf 13825065032) (lf 4362543137) (lf 4362543137)) (node (lf 1925283) (lf 1098971775352168490) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 828743702544842772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 846767996659007526) (lf 10000375941)) (node (lf 102816082665643) (lf 14630469648) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125265038) (lf 8265123242996786741326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 1098992666073096272) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745222791) (lf 136352529055760) (lf 1098979471933669432) (lf 11745222791)) (node (lf 7583670289) (lf 8264979100320919928860) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571270) (lf 860280996711710732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16711884985) (lf 7305712368694143107080) (lf 16711884985) (lf 16711884985))) (node (node (lf 972878685320429704) (lf 14362894422) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 102816351084699) (lf 8264961095818015064110) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 860290893927120932) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9002839847275296391180) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 1008919579315667022) (lf 1564823) (lf 1564823)) (node (lf 56630151028807) (lf 131956025983066) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449927719) (lf 860290895269298232) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 7748569341049868779540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 7969885246033140170794) (lf 13356032135)) (node (lf 3020251173) (lf 927847081589604368) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771728) (lf 9150666044325327929434) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056519836713138) (lf 990910671653404760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 963877533110681628) (lf 9002956967253887303740) (lf 5570256915)) (node (lf 1089973376620322978) (lf 783720897994670124) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691900407449987498056) (lf 972854491702034444) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2072701) (lf 7969840191345168711688) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 927848737836482614) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1116988373153153070) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471083827036192) (lf 1098983323445657636) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018049) (lf 8117540246923703418892) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843361) (lf 1135026963804553306) (lf 1843361) (lf 1843361)) (node (lf 4899528713) (lf 9298122883533751631926) (lf 4899528713) (lf 4899528713)) (node (lf 16712081637) (lf 972882535489667132) (lf 16712081637) (lf 16712081637)) (node (lf 3350935) (lf 6789167521225479897124) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518673074317735018500) (lf 3244363) (lf 7969885242734605287460) (lf 9518673074317735018500)) (node (lf 56628540203047) (lf 1134992876326060048) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771275) (lf 9150548936441364922432) (lf 14832771275) (lf 14832771275)) (node (lf 68727060930605) (lf 108864469827654) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3408255) (lf 8117540267814424346674) (lf 11476885643)) (node (lf 103915460059301) (lf 1080981565829988368) (lf 103915460059301) (lf 103915460059301)) (node (lf 729171) (lf 860290892048072712) (lf 729171) (lf 729171)) (node (lf 16712130791) (lf 6936606350433440595976) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 981891932693938220) (lf 9003002008747719229510) (lf 1237139)) (node (lf 66524816023607) (lf 8855301941074556616748) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 846758100181942292) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 1098953083654602760) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 1135009371618508858) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898615964) (lf 123157785346106) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 13060808272824844976162) (lf 1098983323579875366) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3293453) (lf 9002776801278559600660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3359063) (lf 972867686713983012) (lf 1089541)) (node (lf 1368201) (lf 95662343831568) (lf 1368201) (lf 1368201)) (node (lf 114912858300615) (lf 1135024762163740744) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 1098989367538212938) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988677) (lf 10939334672) (lf 7969903268128231079992) (lf 11610988677)) (node (lf 1071961176664260774) (lf 9150368772665060474908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711205908) (lf 105012488142856) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 13872528070710125068344) (lf 7969732104954111623176) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12416458901) (lf 1008901984982138926) (lf 8117540285406610391122) (lf 12416458901)) (node (lf 33539064487979) (lf 100067235512366) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 990873288258060308) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 738667311950757900) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 119859854393416) (lf 778263) (lf 778263)) (node (lf 1153027620231151800) (lf 16107044936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 936846585403932722) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 7674692292762348781588) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7969939287029645459494) (lf 1105927)) (node (lf 129205167038635) (lf 16912449552) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434569) (lf 9150593980134220103758) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 1004421478253002834) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973581) (lf 878297595318222876) (lf 891816087560699964) (lf 1140973581)) (node (lf 1369155862459154448) (lf 9150449837458353291292) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9076798001593970114710) (lf 860288693293219852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 7305739390291907379208) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 16107044899) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 7084387489496965791790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 936853736860024868) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 8117414146134136815628) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 1135020368882270286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512367419398) (lf 136354475212896) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1958119) (lf 1004418177973239864) (lf 1958119) (lf 1958119)) (node (lf 3277107) (lf 8117513229723985657876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 7969939289228668715050) (lf 1188959098322862084)) (node (lf 33538124898341) (lf 1080969471201902608) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079633) (lf 9298276037806919712880) (lf 16175079633) (lf 16175079633)) (node (lf 8389599349) (lf 122610042896472) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 990895279363031100) (lf 12013707411)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 105012756578316) (lf 16711950553) (lf 16711950553)) (node (lf 68727329366109) (lf 7674737322161552801800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569869) (lf 1080963977066709046) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900736126696652828) (lf 8265123225404600696878) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 141302345474209) (lf 860285396503117862) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 1098955282677858316) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 5973286921) (lf 7896134307331279798330) (lf 5973286921) (lf 5973286921)) (node (lf 136355549855972) (lf 990895278490615868) (lf 136355549855972) (lf 136355549855972)) (node (lf 3522881) (lf 7969759141945038684196) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 7748542328248197529636) (lf 1335429)) (node (lf 10847144912192639614982) (lf 837764092583575568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14765654218) (lf 9150593972437638709312) (lf 14765654218) (lf 14765654218)) (node (lf 13429788191944845590572) (lf 1099000917913403462) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 107212852920336) (lf 1098976173398786098) (lf 1155085)) (node (lf 846771849111306380) (lf 1080987063388209168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 958547) (lf 909832137216704520) (lf 958547) (lf 958547)) (node (lf 16577880247) (lf 6051198663690790535176) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1080971124496269356) (lf 9002947967751213940810) (lf 12282159251)) (node (lf 171531867521081) (lf 963864884029227052) (lf 171531867521081) (lf 171531867521081)) (node (lf 9224371956933029675210) (lf 909832138022010900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 7674512144379207122956) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 963875884313002048) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 12885491776) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 860288695306485802) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 9002812830075578630164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73733) (lf 3490135) (lf 1098968476817391652) (lf 73733)) (node (lf 1515657) (lf 1116988373152940048) (lf 1515657) (lf 1515657)) (node (lf 114912858267791) (lf 1080987063388209224) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 972891874627551295) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 117658683621392) (lf 9002947957855609290808) (lf 1140973575)) (node (lf 4362461229) (lf 10469572636) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151126) (lf 1099000913752653832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 6936723444023752441864) (lf 16712130745) (lf 16712130745))) (node (node (lf 14564139157) (lf 1135014320159031342) (lf 9003002015344788996178) (lf 14564139157)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 1098983322371915796) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 7674611223571009454092) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 131954482479176) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 958565) (lf 1004421476105519154) (lf 958565) (lf 958565)) (node (lf 3227943) (lf 846758101054357524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 129204361715851) (lf 963870381587218448) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 9150566962934502342742) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 115461539594322) (lf 16846332147) (lf 16846332147))) (node (node (lf 2214731789) (lf 837759151358033948) (lf 7748569363040101335100) (lf 2214731789)) (node (lf 11289920815357227327522) (lf 9298140883638609985564) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120901719) (lf 891789698409218060) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 7969822176946659196936) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 16644333688) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 7896071250339426730030) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 972882533879054372) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 9002902897670079692812) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 1080981571400237142) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 138555109113976) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 105015709368376) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 972858890620960788) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1122439) (lf 3506553) (lf 9003001993354556440618) (lf 1122439)) (node (lf 59927477723179) (lf 119852807815184) (lf 59927477723179) (lf 59927477723179)) (node (lf 5839151123) (lf 105015709261880) (lf 5839151123) (lf 5839151123)) (node (lf 1135043461982863588) (lf 1099000919121363032) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 13087637548) (lf 9002920943954426413126) (lf 12013756563)) (node (lf 65424767508503) (lf 11543314476) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978123) (lf 1099000914021089292) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 9002902895471056437256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 864793393975787578) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 9150666020136072118318) (lf 103916399599773) (lf 103916399599773)) (node (lf 8302034753247350751392) (lf 909832139229970470) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3252619) (lf 7748371182666264117268) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 1117024662070427760) (lf 1400995) (lf 1400995)) (node (lf 1486246157188972619) (lf 9298167921729048674362) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7315742795) (lf 1098981670956818492) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 7305739405685070168100) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 8117504231320823922724) (lf 1335431)) (node (lf 12282290311) (lf 1008900880973791248) (lf 12282290311) (lf 12282290311)) (node (lf 14765605004) (lf 9298276011418640646208) (lf 14765605004) (lf 14765605004)) (node (lf 7584210991) (lf 972888576562495562) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605194) (lf 1335312) (lf 846777892263657528) (lf 9887652997286160605194)) (node (lf 103365704188044) (lf 1135039055815114768) (lf 103365704188044) (lf 103365704188044)) (node (lf 7852499033) (lf 945830694914506760) (lf 7852499033) (lf 7852499033)) (node (lf 9150697582724241866934) (lf 7674512142180183867400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 13087653934) (lf 9002983996548232970314) (lf 14429905047)) (node (lf 1515703) (lf 1135001672419442732) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 1004417076045676564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 6272631652368769122316) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 1008913531800387648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 123158187999296) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 972882534281707562) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 7674674278363839266836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3490139) (lf 7674674288259443916838) (lf 172037)) (node (lf 32438747488267) (lf 12885426192) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 8265105228598277226574) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211053) (lf 990906273405468735) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301723143) (lf 123156241842192) (lf 8117540271112959230008) (lf 5301723143)) (node (lf 7583834159) (lf 131951865233436) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748119) (lf 860277698176778252) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 7674611221371986198536) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302433935496) (lf 13087801408) (lf 1098997064119713880) (lf 828750302433935496)) (node (lf 138001394393267) (lf 136351119769646) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 860280998322323492) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 7305739392490930634764) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 963883583041880142) (lf 1269903) (lf 1269903)) (node (lf 598021) (lf 123159664394326) (lf 598021) (lf 598021)) (node (lf 1876133) (lf 1098976173398417458) (lf 1876133) (lf 1876133)) (node (lf 3195179) (lf 8117459186528457113620) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 9002839863767970807850) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 864793387331960848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 9298167937122211463254) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1098993770618060882) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 107212853280796) (lf 9002947960054632546364) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 95669054717996) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 945860934504169484) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 7305757404690416893960) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 9298023799943902789678) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537232) (lf 990882084351082532) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050849) (lf 9002947933666353479692) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319069) (lf 1008926174237950042) (lf 1319069) (lf 1319069)) (node (lf 1035945575395639430) (lf 927841584031531062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 909830485197799484) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 1098959680724369428) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 7969840214434912895026) (lf 5033271307)) (node (lf 7315234853) (lf 138546787188752) (lf 7315234853) (lf 7315234853)) (node (lf 120410953375891) (lf 860264503768612872) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754148) (lf 1098999263142838335) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220629) (lf 864785697394393132) (lf 936857581392625734) (lf 1220629)) (node (lf 135802102669491) (lf 123156845821996) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 860278798225293332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067049149) (lf 9002947931467330224136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 927848738104918074) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 105565330604086) (lf 139101174472877) (lf 139101174472877)) (node (lf 843877) (lf 945860936248999974) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 9002749779680795328532) (lf 3211529) (lf 3211529))) (node (node (lf 1315106069726666786) (lf 10469212176) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12175328519692063694858) (lf 1008911876090298432) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7181262891) (lf 945864779774967878) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 9002839860469435924516) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 7969840206738331500580) (lf 90119)) (node (lf 15369347237) (lf 963856087935844368) (lf 15369347237) (lf 15369347237)) (node (lf 15772246155) (lf 8265069192104676802624) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 990900782491205702) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3539325) (lf 9002947954557074407474) (lf 13624254603)) (node (lf 59927477723173) (lf 1117005965339246608) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089988771729391762) (lf 860278797419986952) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798647) (lf 134148204101727) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771907383428) (lf 963864889196724268) (lf 8117540278809540624454) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 819749695013699628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1004400583371014164) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 972852293551194120) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1008913531397734458) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 138550679928886) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 990896932522786854) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 9002758786880050085908) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3227987) (lf 945846088949710884) (lf 1335443)) (node (lf 1368229) (lf 819750793317302288) (lf 1368229) (lf 1368229)) (node (lf 61028197556295) (lf 981902372551442504) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 111057922941002) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 107214866432016) (lf 8117459206319666413624) (lf 11610988683)) (node (lf 131403384971407) (lf 9297933718055750565916) (lf 131403384971407) (lf 131403384971407)) (node (lf 761877) (lf 990896930509520904) (lf 761877) (lf 761877)) (node (lf 113643749955258445950812216) (lf 6936714436824497684488) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563860617) (lf 927848737299611694) (lf 8117540284307098763344) (lf 14563860617)) (node (lf 16711688377) (lf 8855446056262632734764) (lf 16711688377) (lf 16711688377)) (node (lf 8389369947) (lf 972858889748545556) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 7748371178268217606156) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 113262784528456) (lf 778273) (lf 778273)) (node (lf 8657575993) (lf 14362001480) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 860288695843356722) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 7969885243834116915238) (lf 11074117765)) (node (lf 96218878664843) (lf 15033171984) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092016033906830) (lf 9150566958536455831630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952529) (lf 1099000918584492112) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892706439) (lf 138549404860432) (lf 7674737350748855124028) (lf 13892706439)) (node (lf 7583834129) (lf 864776895194464284) (lf 7583834129) (lf 7583834129)) (node (lf 8191327264458147414166) (lf 765688908842614796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 7969795155348894924808) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320413320) (lf 14631329882) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 138001260109995) (lf 8855256906177794457646) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520860) (lf 846766896274964516) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 7305757406889440149516) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 43435608825863) (lf 136354072559706) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798663) (lf 909832140437930040) (lf 7986798663) (lf 7986798663)) (node (lf 3309873) (lf 7969930269934786052116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 9002920928561263624234) (lf 7305658333200028598407)) (node (lf 4094009387) (lf 963875879145439248) (lf 4094009387) (lf 4094009387)) (node (lf 15101206735) (lf 9298239996915272777818) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 1004423677678944344) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 8117540273311982485564) (lf 5570453523)) (node (lf 1089971177395601554) (lf 8264925065921484406828) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136904298930391) (lf 1004421473555382284) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727732084845) (lf 8117414143935113560072) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129505521677) (lf 981884785264377910) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570745373) (lf 9150512897748741242926) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890961617) (lf 1098968476817285156) (lf 123709890961617) (lf 123709890961617)) (node (lf 17248952545) (lf 972854492574449676) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075617) (lf 1135026965952036954) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 8265123229802647207990) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974501) (lf 972880879981101116) (lf 1974501) (lf 1974501)) (node (lf 3375425) (lf 6936741473815424745508) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 8117459195324550135844) (lf 1106053)) (node (lf 10846928735012479320070) (lf 783720896249823248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027415693) (lf 8265123235300205346880) (lf 14027415693) (lf 14027415693)) (node (lf 110016824881924623630630956) (lf 108858899685446) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3441023) (lf 972875383295377458) (lf 13624369291)) (node (lf 95119232770189) (lf 1008926169741606928) (lf 95119232770189) (lf 95119232770189)) (node (lf 7852466259) (lf 891817738707189768) (lf 7852466259) (lf 7852466259)) (node (lf 16712130775) (lf 7969624018563054534664) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 1008900885470511148) (lf 1098987168515063878) (lf 1237127)) (node (lf 171528109367350) (lf 9150449846254446313516) (lf 171528109367350) (lf 171528109367350)) (node (lf 120410684874907) (lf 891817739512496148) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054572732) (lf 6051198665889813790732) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 1135014320964337722) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1098969576328912934) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 6936777493816350752788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3408215) (lf 9002983975657512042532) (lf 872488965)) (node (lf 12416491657) (lf 963865983540641808) (lf 12416491657) (lf 12416491657)) (node (lf 131405666967755) (lf 1008926169741606984) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611119757) (lf 13086818320) (lf 9002920936257845018680) (lf 11611119757)) (node (lf 1071961176664260750) (lf 100066027552796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 74774039224328) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 8117306057544056471560) (lf 16712130805) (lf 16712130805))) (node (node (lf 14563942549) (lf 1008913530592428078) (lf 972892975481421906) (lf 14563942549)) (node (lf 32439015923739) (lf 102266258800686) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 1004423673115541524) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 9002749775282748817420) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 123156241842248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 16643981384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 945860937054306354) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 7748479269057321205780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 9002956955159259398182) (lf 2617319431)) (node (lf 129204227498123) (lf 837769590141796368) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523123217) (lf 9298167932724164952142) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 990907379560972370) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973577) (lf 13087506460) (lf 9002902924058358759484) (lf 1140973577)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 860290892316508172) (lf 1777753) (lf 1777753)) (node (lf 8255332443) (lf 7453313342881852227592) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 16107462768) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 8855274920576303972398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 936838888822538276) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 846753703007846412) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 981902379597906006) (lf 1318945) (lf 1318945)) (node (lf 12027736550504451858438) (lf 138553498501216) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2023655) (lf 972882535221231672) (lf 2023655) (lf 2023655)) (node (lf 3359031) (lf 945837292856688660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 8117540263416377835562) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 1116998268757737488) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430990) (lf 105013293342740) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250681444) (lf 1098997064119550015) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 1116999920441557020) (lf 9003002003250161090620) (lf 14161191059)) (node (lf 31339772796967) (lf 100067101294636) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354476007638) (lf 76973062479884) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329366077) (lf 7748524298456525225992) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 1080971125167358006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187757) (lf 9298140893534214635566) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345441489) (lf 860288695038050342) (lf 141302345441489) (lf 141302345441489)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 12101460473106039095304) (lf 8265069188806141919290) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925227) (lf 105015977803836) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 765702103854563364) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 7969903257133114802212) (lf 1597573)) (node (lf 12282355879) (lf 864785690750451728) (lf 12282355879) (lf 12282355879)) (node (lf 120960239353996) (lf 9298167925027583557696) (lf 120960239353996) (lf 120960239353996)) (node (lf 13429788193594314358828) (lf 936859779543466058) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957921293) (lf 94568939094032) (lf 7305757431078695960632) (lf 24740957921293)) (node (lf 103365704237220) (lf 1117015860944044048) (lf 103365704237220) (lf 103365704237220)) (node (lf 679957) (lf 909801897895477256) (lf 679957) (lf 679957)) (node (lf 16577781975) (lf 6789068426640514777096) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1135001675037114412) (lf 7969939306820854759498) (lf 14429642899)) (node (lf 12953526455) (lf 1008900880974020652) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 909808494965243924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 7748299120674179547148) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 963877535526600768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 860290894329774122) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 6936804515414115024916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 6936741474914936373286) (lf 2483134469)) (node (lf 101166211170440) (lf 1135002771930857488) (lf 101166211170440) (lf 101166211170440)) (node (lf 131405666967695) (lf 1117015860944044104) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 972891881539829840) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 117660831105040) (lf 7969939296925250109496) (lf 3154255887)) (node (lf 3154485265) (lf 117658213859356) (lf 3154485265) (lf 3154485265)) (node (lf 103367511432038939215052822) (lf 860268902083624972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018101) (lf 7969741112153366380552) (lf 17249018101) (lf 17249018101))) (node (node (lf 14563942537) (lf 13087719478) (lf 1098993765584830546) (lf 14563942537)) (node (lf 94905178124558541550600218) (lf 117659421818926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 1098959680724262932) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 765688909715030028) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 136352529055816) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 990896933328093234) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 9002857866071852417044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 7674674290458467172394) (lf 10134560903)) (node (lf 129205167022219) (lf 981884780365135888) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192777) (lf 9298140915524447191126) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 115455969452114) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957261) (lf 878304192388087836) (lf 7969930291925018607676) (lf 5435957261)) (node (lf 11289920813158002606098) (lf 8855446047466539712540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287348809) (lf 909832137485139980) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599003) (lf 8117396129536604045320) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 8265006131814288850990) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 972867685841567780) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 9002920912068589207564) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 1117010368419266646) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 7084387493895012302902) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1098983324787834936) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 9002983966861419020308) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122437) (lf 3539321) (lf 7969822200036403380274) (lf 1122437)) (node (lf 59926403964941) (lf 123151745351696) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107586579) (lf 115461539487826) (lf 6107586579) (lf 6107586579)) (node (lf 1135043461982863588) (lf 120959097733212) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 819749701120606252) (lf 7748569368537659473990) (lf 14161240211)) (node (lf 30239992635415) (lf 113261241024556) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 860277698713649172) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 7969903241739952013320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86322065875085) (lf 102265520717882) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 9298239972726016966702) (lf 139100906021037) (lf 139100906021037)) (node (lf 9445746397716005191840) (lf 909818390569893926) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260675) (lf 7969732111551181389844) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 1135039058432458864) (lf 1466531) (lf 1466531)) (node (lf 1486237360290619402) (lf 927847081589669952) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7315742763) (lf 909835989198389318) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 7969822192339821985828) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 936838889694953508) (lf 1597575)) (node (lf 15503646887) (lf 1080958476085461008) (lf 15503646887) (lf 15503646887)) (node (lf 14765654156) (lf 981897974504865864) (lf 14765654156) (lf 14765654156)) (node (lf 7449927759) (lf 1004421477716131914) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652997285959254020) (lf 1597456) (lf 9002857885863061717048) (lf 9887652997285959254020)) (node (lf 1433647) (lf 1135043453861691408) (lf 1433647) (lf 1433647)) (node (lf 958553) (lf 1004418174752014344) (lf 958553) (lf 958553)) (node (lf 2039929) (lf 7748299118475156291592) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 878301994572759086) (lf 9003002010946742485066) (lf 10134659209)) (node (lf 16711622839) (lf 8265069181109560524844) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 945860935041040404) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 6789140486433576091660) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 1080969474624847936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 131954281152576) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 990896932791222314) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7748461254658811691028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 303109) (lf 3539291) (lf 7969822193439333613606) (lf 303109)) (node (lf 90068884532267570048622626) (lf 589840) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125297862) (lf 8855401038958056620110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8657969261) (lf 990906273606893648) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301985295) (lf 123158389325840) (lf 972878681830260792) (lf 5301985295)) (node (lf 7583686673) (lf 136349911810076) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415303) (lf 738667311078342668) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641107641) (lf 7969759126551875895304) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972865490509791368) (lf 1597512) (lf 1098999263142969436) (lf 972865490509791368)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 765702102982148132) (lf 16980386013) (lf 16980386013)) (node (lf 1958111) (lf 7674674273965792755724) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 981897979403911246) (lf 1564827) (lf 1564827)) (node (lf 178127595175940) (lf 131955757547606) (lf 178127595175940) (lf 178127595175940)) (node (lf 16443547813) (lf 1098983324385181746) (lf 16443547813) (lf 16443547813)) (node (lf 3309867) (lf 9002902902068126203924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 7674692304856976687146) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1080966172666970128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396716473473078771784) (lf 8855446081551400173658) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846315731) (lf 1098993765584724050) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 927831143905607708) (lf 7969939299124273365052) (lf 1204243)) (node (lf 133602945163411) (lf 6715398563727063498796) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967257) (lf 945832893937762316) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 7453331357280361742344) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 878307492667850806) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 927837185985019950) (lf 68723570860061) (lf 68723570860061)) (node (lf 106389051217826615441096736) (lf 1004423674189283364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050817) (lf 7969939272735994298380) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329821) (lf 1008926176385433690) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 1008906378532159542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081639) (lf 936852082962071612) (lf 16712081639) (lf 16712081639)) (node (lf 3506491) (lf 6936723459416915230756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 9002857882564526833714) (lf 5033517067)) (node (lf 4094009357) (lf 963883575726948368) (lf 4094009357) (lf 4094009357)) (node (lf 133605092909203) (lf 630578720997998600) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110105316) (lf 1098999268176199772) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1946329107) (lf 94568939323436) (lf 9002947965552190685254) (lf 1946329107)) (node (lf 135801968418983) (lf 131952938975276) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 747678908379611156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 7969939270536971042824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 963872585778118714) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 12214403126) (lf 139101174472861) (lf 139101174472861)) (node (lf 876645) (lf 945847187588923430) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 6789149498030877360148) (lf 3227913) (lf 3227913))) (node (node (lf 10773348923200854310916) (lf 819740897712504848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 1080969471201968192) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 1004418178912763974) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 7305757420083579682852) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p35995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5e2cd8676906b213441a47d390e21f4a94ac2450695413e0aa81969f0b3e14827529383c60ec2154c743055207321efc0650bba0f7a948c0c5018200aa947c39d0d220444182528d8a961d5c2b0528b893e12542558fca890f0ee42434f85892a12ac7c2528983a60d640a5816ea50f1d442a7927f08e620e441d888b1102210c4179213034a12d2942c75109be14bc936928383aa213c940c16f0f3b1fbc3ce527f829e1b4423984fea4fb1b641a645658a96159293dc5570aa613ba93cc6290c4e16aa93bc39d02220c0293ac1d50a5e49ce2a58751242649c6352926f908e21be438886ea4db152c0ea852f0ac149ae7ed8497226949a639487310e0d121e3318486a4cf054c0518196a4cb1d6c384504f9f0e125c82752639a72125c73052619f6e125c872448781f2121a92fc75b23c6175c2d5525d876e181c2d5434f87360d3a92dc1b1037604f292cc5f700f6163412088550f831f943e052578372071c09e5255a492494e0ee81bb033549460778488a49f124424d9022a49b1cac38645db8aaa155c24145d78bb6175c3a1524b848a0d3216bc1ef05ad49260ee813ca48f0afc5ad5245877203bc24352438db20d3a7bcd2431eea12447bc5243894e125c81251e38eb6478a920c3b9090d1e064208780a47f0444183523d876a17441ed435187360d4291dc39b0db20d4291cc155033948de303809104bd0ac61cf82b0a46b0e640ef83aa841307c42df8208a46748cc799826b1e9d48ce14082671e6d457e13f915ea4630ab4917c6350c6216aa916c1ed00f6090a1d9c76b076548ae205842f083d48a68c18784a44f035c06d8e8aa44b1d2437a522382261322910c1b1037604fa90fc1ed00fe090a90ec1f10526485a3fbc8410fed486e0d881bb028948662df8676a42f011c10452158e0a19e2780cf01092a3c2a909c4df0ac148463af870ca41f1dac0f383b0a41b0dfc3af83b0a4171d341d452098a961d5422e8562a40f16c41df47fd8b5e1ff2902d1830f491b0e8f987590e85051e3b581468d6b1ad436187428f9301fc120457b90f21f220a3c55303ce15ea0a1c1430366051a901c0f909150be61ca82f8a40300d41df806f0efa1fca8ffc035077d0b7e015917105be0c128fec55722e647ee0158151039947e6422879791021e5a8fbc1e323eb044c0a251f38daa1b4c2d551f187321d9418d83b2a3df0e641d951ed8dae14f438644438ab2032422151eb8fd6212e426884aa3d30114074802aa3cf1b440a78334a3cb0e6c37091e38c4e1d0a8f0c1e70765473633180f905cd068632985ab0d1a19ea0cfc19f036206828dbc58d239a18521e7c5cb00a60f3a8d7c1ff00e221663d3877d90f61df23b7c62d0c91080e2d685bd1fee07a401f876f040616f48db4775850e080a3b7c7750ede426a3bac7a90eea21642de8ff70b76430485f85ad0dde0a1c30a91af239317d4856476f8b7a16ec85f876f1e8243042558fa1008a063c8e48106a3bf063c08351dd80a201ca8edc6d90e8547663ad8706a3af184c8ead1bb0f51474e36b8706a35f12ac25284951f4242f485b80ef235d47463768614a39f1fec3f851af8b2a164c24a91aea39b215c43c8850a36707a401b91b2a39717d430851c989563e8424a80ef216d471e2fb82770c2147160f18140a38707740a051c1816205dc0c181cca37f0efc30a91bd8fea46ee4358858a3730a8482c51b79fee09f485f480b88263d023b7cff7051200dc86081e90b5a080c2ca85930f4a1dbc40584ab094a12547d090bd216e03bc24484f10a0642b403e91b58bea0fea8d9c289040546c634d811d060946be85b8503091146b640588790fe146ae0688ed4a353202c43c87a4a34f04ac08f81cca34b16dc10151a38d36047426451a183aa06bc2b0879f1116210a3c9c8630f25467e40588790f09467635786b70e85466e23491998c5619228cbc1b503660ac439c8306a32b18b415851938dae1462744ce8904fa09ec7484e899d120a0c7585191810a02c28c7c5530af546362f686178d661b043a146138c2e15fc309518b825a462609081cca30f17d430a40e981d603a40e644438c6e110a157c39f055d1c462ac8637088d1c3e38787270e21456e0fb915aa2f715642214801908220023ddd17b0f75461643c880a8ff71dbc3fd4fe98bee17d47f4518390f21eea002c005000617dc12047fd8dde18523e6c11303991de63bc87cc8ee71dcc3fe5181901a21ac41347b38f6621ec3e5477b8ef61efa8bfc61522fb202c8bdc87910ad203e43d87b285570e7c155477b8ef6203a3d8c8790f6145e60f88208a2ef03bc083517590921e464338790a2e7045c08d802aa2e3046408a802aa2df043c086802a87630e641d8516d8dae055c28c516b8aaa11a41ff8442a2d31f64445887ca2cf03b4173467f8e5e1cac12382ae8cf319fc2c98678a2cb09f413d82651e6d458e81682831e51458681a82831e5d457e141826920c1457624d8491216d456e076865905cd45660d981bb0339455e0ee8111028945560f9801f0b3a08828a9c1b5037a06728a8c4a5092242ea0ffc1e903fd453e397872702aa0d3a4d0d14d134222ac15f8922a29b453449882bb118528a61638a28a29b0af4163889aa2971cbc396914980ba01840e65147857a0b1c51a5145808a041a8a1c48d09363f328a0c1db0751) (ReplayFast.packedGroup 6 0x4ba60f192e8a5734ae41aa85310c1a1d2c0ea8563108a212443488650dee1c743214687a5f62f4455f8bd510822f3429881d514961a1c1c392ff17421d2c1aa895712aa2ebc22c8563109e0aec3f68b3d10d618b43b7824506160ab49788727044e08b40de81b503860d4c14c813d01da02b494852ff9742292c5e685310e9607541aa84490ac6211442782bb0f2e1fb459e886b061618b49788245055a070c0da81d506aa089c1168299027a025407e8174a5fb135c1e192958d12042c25b468797a2098c298874b03aa0d544a9876906de2e443109295175d1886366814b072614c43a581d50a96210c42287d90f2e21a419b833502de05c437b86f523a201ec2fb864f01c2184442b91830af61e8c12082d70d0e188442852fb957e2f544208bcd25ee292c1b78b910d9a052c29881d506aa4824422879710d205bc2559224a5f304441824841a5f22f4423687670c921dbc3a08b3d10822e8415d8a4aa5f34bd497bcba1058e292a956c61b25594bd63b581e725d14bce36e815905c20d4a978c245055d4bbe8e68352a5db113c5d7484186462102975c40b08314ba619191eea5cf1bdc972c79d110d4b8e0a786d1066d4b860a78500a5bf098414c52dd84720a6296dc1b5038604fa96cc51f0d9a1d2c29d8bc7029e0cdc3ef87d91096202443e856109fe123c37a52d794964b5622c8baea4bf497c2b152d388da14fc968c1e50af14b3e29f8578a59b07843e052cb82ae146a964c61b08514b1e3658500a58b202444252c387fe146a960c5b3257f0a248d992bda3aa185295dc45b175d4ace0ea92b2a573115c5d752b787fe110a95ac3ff02c21b8c28d52b3a4124ac68fc8170a50f114c22e928717a14abe8f58562a55b02e421452ab8dae146a954c61b078610aa953c3c307dd4a960a686cb08e613fa951c62d055d4a8631b82aea52b158c224845708962f448cc8bb8a50f466c5dc47998f221e6293fc36f05d149d636584fea4e7070c0a2525f8dee4966434884487670e641d947c18a8215e23d0c7c10f41492e428884280af015402b81cca47f078c8f75231835e2152915c74b0a621582909c62d0559482e3f0884ea3c703e433182e8a3c3003c00d8106a3a31bd42d786f6a38307cc92f42a9873e0aa28d7c045238146960f69258a3430edc91542df873a0b7a8cbc54b2341450634192869127137c9394891873a48fa447c39f2461223601991ae9117137c93a48898ea2484a440c5af23a121fe1cd929490f7153493f48798daa478a438c39f249521ae1c8920a8f9317f43e448678ed21922426c1b7232d21063b391e0907b00ec8d242d383de0b4a0fdc1e903f508fe0f6823e848707b4121424183da09022b1c54b0ac50bee1ca82fa842b07ac10a421183d60842109c1eb0425083e0f5820e86670e4c199420183d208020fec1e903f90b660f782d885ab07bc16a47ef872245021d4c391075113f62a684fc8a03153428044298aa210a23cfc7ef0f3d1fb63f787ec8fc31fbc3f041af909a06ba3cdc84d0f35206e426881a9013213441e47e5909a20223d7c7e50f5d1e3e3f2878e8f071f943c14821908220823c6c8410f19219643388649033219c40c480790ce201a415c871105520c64388830900b21c44024869910221fa41dc88110751f6e44087da90a3222c428477791161dda41cc88b107120b6445882c9027222c40947d991161f623e7c88b0f9d218e43188688fc7218c3f147d790c61f5a312c86b0c49207e435881e901b21ac40647c590d61f123c4c86b0f11207643d881c8f8721ec3e147a390f21e8a3b6c8790ed9208e43c88228e4b224c3924861911a1c9242ac8910e49214e447872490a32224392462590c218922c6c8530b191e8e428858c8f4321542c641af8f4206ba3cfc7a3035d1dde3cf81ae801b1ddc00647718ee200323b6c76d00194a7e205842d083d1dd60f485af0ee90cc61c98330866b0e4c19a433787260cda27fc54d09fd12d62a784b4896f153c25b442b8aa210aa2b0c54b0ac115762a5855c8abf152c2af51438942450a946c1db251949f61cd927ca32715548c943b383ce0eca94ec7332499488e2ab9222a4bb07d492e52438736490a928c3b924a1485e0f89216a4130764904521f8bfa487a901c663240546ce2d991b2a3cf0e4c8f35195873e46528b6c53d22d90ab61cf82ac85670e7c15944478ab2111a12cc1f504b109760fa825c84b707d412d45158aaa1452205c3b70815459e0fb916688831564220443f8ab210fa222c55908890c0e1ce8302860f0e741834309873a0c22241c3b909050d4e1cd8352869b0e6c1a6434b87360d2a110c1f30441097e0fa825e85c707dc17142e783ee0b9a245c3b9091512161dc848487bb0ed41ee44cd8aae1332265c557099513262ab84c886030e741804305873a0c1233fc0c10cfd0bae0fb82ea85cb07dc17242e983ee0ba2130c1f504c10f6e1da83da87af0ed41eb43d9876a0f62244c3b9091113162ab84c4898f155c26343ad87320eb21d7c399075d0eae1cc83aa8aef154c2bb516b8c5645aa28ec5550a3914662aa85188a2f155428b451b8aaa146a2bac5530ae915ce2a985728af3154c2bc43df876a0f7a947c321251d176e1dc85daa46f07d491b520d83be48328d1c557234547360fb91cca3630e748d8529b8b7619da94cc2470055)) (q (ReplayFast.packedGroup 6 0x55c202851aa6e31c9c324536f8c6e0324222533b82164cea91dc37924754b8636892e0984b3094543844b14f5309622c845318494db62a2870ca6d7055492153698cb219ea9b3c40b08394d9602080b0a6bf4d7c0ad82e2a68318dc9a043098556070c184535fa39a4d7c17253638c0a097a9b0c6cb0ded4c06980816ea6bf198428c52598a5a49629aec42926b720644245359815e0dd491c5357815e065a9aac0ed05c54d4e08e84caa6a314b43669259a44a4964904534f8226132a9a6c56124b21bd29a5c0b9016e2d9a92fc74b24bd4d2694882b0a6870ee41db8516a6830324158533b8d120be298fc3ff263d4c4e9898816a643042c3449230a63f1c9c395851b263706f48bd530b862e47bc950c7290e564a82981d2e502e14c063cd87dea5cf052c36692e702e14bb60229190a5af011405852d5848e0aba961c1bd0a352f5610b82ad05561ce45ea52a1842e0ac45eac1c3060d2f462ee806507b92f3610b830297730dbc98d4b3d848a2c0606492a09497026c3c787f88a03292c5808bd10a0211245ea8bb90c562cf45e692bb8ece19225ead2ed0a011f060f087c097430e6c99d40578086015c0154b918dae4b0a59ed2d50a012c0695d8500957f04440a049578b22168433d495584964d024a9c5bd242d21fe7a4828321b51f3641888468ef320ec422450194961de45d0850105822c02280c7791742292c4a980af0f9a0b1c5e882bb167a2f1c5ea850112ae255443f8b9106b63d240688ee104660a724a9c7791742292c55f82c705762f4459e87cd178e2f544a98bcd0ece1dba5e3c75b0edd1de63bc850126851de69808a4b26162afc3bc80950a02483c5e6931f0a020afc59e931b1722483c5e6934b178d436639992f0978f482442187cd0a02436495992d7029205340a59321178d1de6280920f179a4c7c28082bf167a4c0c5c8934b0ef14c0e9819349036a0ec29a5c50106be4a4c5ea5349a60609141d6829504460aaa3bcc501241e2f349048843057e2cf43e68f4921b2034477092d7052a1de411781b507554b5e3ec8239048a2e440a592d7066e2f543688539178d4c7e2988bd50ebe4c7a9a3c82d268b210c2b2534185b600aa990d32117211de61558225052900363bc800c9083052c420532b82a2054c015484186be210298bc157033948ee0aa923aa5b31ca4398870ca49b18548a9c78f10bd1f365258501249a292c99587cd0a022f349a2933717420b0415d8b0122a62cf243fd317036a21fa8a9c50112ae2554057829b053a08e4122820722a62f543ad854526821c328a9cb910a024cdc5d0835b25b2454c1139194a68b292c3e6850117a20b1c5d09343864648d243fc15510fe091498b819701da0a540249290a68317848f9533f8d261d0a99ec62308514cee36e834f267319743a1533783be4cd63b483b0841301241045333809245e2998c72b05614cbe3f5884b0ac94c5e0aa9316a65b00e404f532b8a02075c0ec8ba1241e2f32994c6e106a14c9e36b85370e194c9612292f1037a48ea991c1d1263a18861af8620a6431b8c1a847cd8f9a2afa98ec5310e96158a949c75f25254c6e9499303848a1c9c3958351037a4bc23e6ca4b0a021f34926d24d241e2e82926c46d26351f365e68a4b0f9a2e843ab81d112a62f5498e875b263e158c9818b910a020b0415d8b01249a2cf298fc5010a3e149438686d7178d4c0e1ac814b12a62f543ad81d10a02255c4aa8843108a20e43cb85e70bc247cc386851f260605ba98eca4b26370b1c5e8524d8db2091491d829b037a104c92692f092a71d5c0e8850112a60d9429882c70ac62f4416082bb1602188459e8b910c5a09141568227052d1f360f187cca62f0914978873306a14b5e298814b2566025428082c516020a6c11c82bf167a09145c8814b10831b3419b47cd8a020c8c1d547c18ece15e2343c5570f99140642086870a0211243e08bcd175f1d9c96647c1a5ae140642086870a021d9c0f087c108da2102280c68703ba1402403c807109114062808a4b179a4c5c5d082c116020aec59e81d9175d4a66082810300552ebe5d087570d0e0d540578baf09ba159442787ed0fde0c2c420862d0d0e255c4aa931b020a040c9489195055e086494c531b833206f492d822d232914063438a4b179a4c5c5d082c116020e045ea837517221b3415d875703b20d5428f85631086211441c88690dee474428f868716020e045ea837517221b34420863b06aa254c29d92d9178e17dc0a785010c221eec3e4531984760cda98bd2ff10814c5640d8854a62720c425b531189d247d2420cbd114962104343837b26154c3e94882aea61b0aac158863104bd21061638ba08d0f292c343930d17a21d6c4208b0105824ba45d0530d90824c2e1628b009083210452552d3838604f2943c46d0edd21064208687250e4b4c5e6530983ca15da969c75b25a54c1623692d0a50f1a1c420875b250e1a1c420875b06ee2e441be8ba1157e255c4aa82bb167a18b42f385e123e614bc982530784921822982c2bb167a0e7c3ab8abf0296074c34383550ac6210c42288390f2e05bc9818707175e19ec26e86530e8649ec73353038a722f1c368849709fd4bde8b88306a57302fc215484197a21a1c1be92f68d0f2f5455f8841179a1a1c580838d25724c065e892ff8ed24ba297dc6e30a39) (q (ReplayFast.packedGroup 6 0x37e28efc39d065e0e7c113822d27fe174c110804d279e35246418d6507ca477c9fb80710f061fe48ff85b11ac1477e1ce832f073e089c8ad8d410ba6088400d800f2806477c6a25403865e08b41138c83279e35241f2822b1a864ffc1cd874103920e641d19401088a353406d8a5d14ca0cb42118d3d27be352aa00c40f0826352c6ad8d610bea16c43788281237d4ffe01f803519054ff63d491bb0f5a1fdc1df85bb07c6328435d85ed0cf218ec372861319594fee0c88e62a7f31aec2f653f781a232f29fac07300da0f940688cd2a7e707fc9f8c7ad0fee0efa9f7ca1115ba0aec57953ed9d0a129473b53eb8c7618429e6c39b073a0e7c12d93cd04b14fa632b9244a7cf01449ebd3d7077d4f960428260a7c701ec04d53e18fee47fa9efc39b073e4f66303809104c14f5e3fc878300e54f5641a84b6a7a721640ff53cf873a0e7c2eec5dd00ca08829e6c599250b00641104d8d8b6607fc8ea91869b171e943d687a9230a1e348dd83f9013611543084d87838a1cf432b86bb099a13ba6bac07d10c535c625c8d6f80b60f726b6c07f0bfa0fea6b5c07d013d218e3d6878d013d19be3d588630cdd34ee32b867499fb0e6c1ce8c8781f2198c1754a5f87360e7c6b9432f865e33f469d8233006a321a197c32f14bd33065cf82bb1675297e67e8d3b04664f3c440c1c5036e04f242dc65905c90cbe6c5888114be36341cd87370e5e0e641978d710e121bbc5d18ac10c1f0d645c9432f94be36342d78881073a0e6c9aa8d6d01fa33f469d87370e5e0e641aa838707061b9438382631ade0a4c6b58cc10bee01ec30a885710ba460c3c6824101364f4415d86e50b5e17dc30a885b10c6193c1cc860f065e19bc942853f1739183e2fb839b073e0e645c48b2f245a0af48c188570c1d220652f839d07364d546b68cfd1a76012439b872f073e0e6444091790b22096c6c58d6b1aea064c38383849103362c1ce839b26aa35b452f8d6f1ad633f469d820704c605946c685f71aea48740c98cc11b0e01ec4409153013d35d66c6873707361cbc6b887090dde0cb45c94d6f9b1a33f469d87370e5e0e641468d8b0e1235c43778ba3074608c46b74a5f873633f469d8049073e16fc8bc82631aea297c0b293d31ad60a3c660809f00f201f49e653d382ca098c9e880af19814f4603d809e94bf33f469d81c5036e297c19493d094bf33f469d8049020e00846ba85bf22f20e741cd93551ada0e7c33c867b0b4209846b58a5f0466321a52fc26319fa34ec52f8cc100f635e6068809a94bf362c39b839b0e821cbc1498d710e1a0cb42098d790c92190406d8a5e9aeb362c9e9878f10be1e2c3eb87850af6460c6b88cfd1a7601242df917904c60e741cd93551ada4f54660828f1ad60cb42fb921f048635d4005807927ae33f469d85bf073a0e6c9aa8d6d0cfa192c9ec53d78e6e1cbc208870ca7ab35c467e8d3b009216fc8bc8263073a0e6c9aa8d6d27ae361c9ed8d6b27aa151433c869f065235bc1d18314a7ab33f469d80490b7e45e41cd839f020e008413093d50b424f76372867ca7b70cb42fb922ca7ab098c1cd839f04c217bc9ea53d999fa34ec2df839b073e19f42d082611ad60cb416c53d7812a1cdc39781b7037e147c0b686f1033a1c3456053d38f1e217c67e8d3b009216fc8bc826307360e641468d8b1ad617dc9e983870dca4f562d88614a7a733f469d80490b7e45e41c08679279e33f469d81c5036e4f4611986bb02894f3e67e82311a754f366ba860704c1360604d800700d935f60e281b7027d33f667e8235190e00cc2dc82010f5a1fdc6be8d8107da0efa6bec6c5026a35f29e5c19122894f265598ab106b62b026b9c08504b133f60e281b71ae633f40a084ab1b1a1aec6b98d7d99fa12ac6c684971afa195c9e3c5bb0cf535ce01f85b904021eac3eb81f91ae64f160998236a78712e492253c189724efe2e883dc9ae735bc397873d1b0235cc6c686c7277b1a8c2804d739b0235cc2dd867b0cae12346be4d73838a06dc0a2807500ee35bc1cf869f062a17ac2dd85e31ae62ccc15e8bac9ae736040e28737037e1cf41f483e31af235cc1ee83db099210b432b80ef24a219f4083853d0a354eee32b9250a7731aec0a053a388d64e8a9dbc3930d9a21429abc1b5037a4d5a9dacb9506b62e2a611cc23276a308422a8a76a76b11742288a72984729e4611845318694ece2cd83db275d4ec60fa81f305594ebe23f84cca673198499c53ad8d9a1bda96ac02b25224b529d5c1d102e14ea615782b10492086c2d553a783ca044c2bb872909954e9634184db0d494e8e3b3918ea74306ec28e533d817e4cf2419c113027d20b60458081083120660ec80b926ba159238bc0b9106620b440c884308561c5c9c7539f83c60eaa9cec1610dc614629a6c74b26994e6e3b186c6a7330794967c75d259d4e5e0a586cd06694e563a585230ac54e4e0f08576a7230dec1d8514b8e56452c158538f83b211642b2538d8d12042c17d5389864a4e229c5c53102e14e263b291eea5cf0d7c973538781e600aa8f4c08503ea47a29c2c1d5029a1494958d2b10ac14e0e141827d1e3d4e067a1827b1ff5458e8b1827d04f63d9a9bfc3930d9a186c428537d823a13329bdc6830d4d03ce07b80f303994de6365852724494dde1cd815503994dd60aa8350a6e7) (ReplayFast.packedGroup 6 0x15f416b87b3042117063d8857b27e908f66858cf71cba0cbc0e281b7007e16e42e08cc9196e038411e8cc50d7e333417782010f4a1ec42bd82d70b0a192c328821519ba01340298cd302820e6c1cf84b907ba49042cc802104c11afe25384a1095633a467183fd19e108f607085b9007e125c25384a1095633746748ce319e2195c11e8ccd07fb1afc90a423d865e0bbc10087a50f6215ec8c282d705a6161c2c28211042a08f4026805319a612e41ec8483084213c428183fd19ad17062e08d05094e12ac6db8ddb1b7d17062e084a7094a124424d8d351a3e368c69245c19a06170424b84a1095634ac73f8e4f1cc6368e2dd86570d7619ea695c4ab0942038468185b9007e0cbc0f582010f4a376c7388d2b027632c4027876d00fe10447154d2b865e0e741cf8dd71a1f0bbc9eb45c19a56376c69a849f1a4a125468f85b9007e0cbc1008da30f4a160c2e085cb230a343c25c83d707ba108400d848509e2140c68a807f07f9368e2dc803f065e07ac32782010f4a1e8c2fe84111a29340e6f98d03094e12ac6cf8ddb1b45381e43787dc9be70a4452f4deb8b7207f26f0c7af03fd376e1cd8399032a36be38283869a1733dc6d78ccf1bde00fc2dc8d0b04021ea48dd8497095637846f986571bd6365c9ef8a5f1c0e376c131859127ba461a6f5cd0b1bde00fc2dc82010f4a460c19781eb04e237ac6ed93ff85421f226f5c4a7082237aa6d7ccf7036e06fc6d7819727d60a741cd839915e22bcc1ac8aa0a7d70a1c6764daf99ee39746d74dc785de0c4a6ddc00b05b136be6e38d05095636fc24b84a11b6216e401f82010f5246ec6d7826d1caa1b946dd91ed8bee185272ac6bb0cf136be6df8daf0cae364c52f8e071b76098c2f7859127fe19f26e3c32f07360e741cc8d5123da125c25584a70942371c1778b7b16fa4ff41ab80af15dd371e2dc803f1b8e395414381ff0f5246ec9f553f786b62bca72ace851baa39547348da10cae1afc9fb8e06a7d717d49f54dc7a8124f7c7038e2b1c36371c2c885a10d7e19eaa04cd9f082236629fbc5910cf54fae30a86e527d6368c6ca8d9d0d7e19e29f5c6150dca184431d8e070b3216442d0867d1bae39c436285eca3db16e401f8d0314be381c1318d310bde16442d081ff0f5246ec3fe861527ba34d26a8c32f07360e7c9fb4d438fda21da67bce5d27d6350c8f68cf7092e12ac2508d511aca355432b86bf278d4fde1969408a3db0e6c9fb8d451cba350465e93eb1a8647b469e832d065e0e7ca04c2a1165d47b60228d4514be381c1318d610bde16442d085b123da50146b294078d7a19ea8f6c72f0c9e19446b28d5101de494433e91ed020d501619781eb0e6e1cbc1ce839f0cce1bbc3848b3f236e08345c353f79cba4fac6a193f719794ffe3728614a7ef4ffc9fb8d50a80733dc2558d64a7ef0e6c1cc93f71ab606541c387051aca12ac67b940181de45129ffc497091a33dc09a8d54a7d732f41cd839927d64ffca008d51092e33dc0c78386a8034ffc9f5839b07324fdc1c381951ab54ffe9ff8d40a7d735049f593ff9a8a0cbc177839d07320e8c5be53eb9a824ffc6a8832f05de0e6c1ce839f07324fdc6ad819507060a449f553f7894e33dc02293f6a7ff12542488d650e0a356a9fec39b073a0e645bd8b7d06b22aba9fbc18f22ed35c62e88d70a7eb08442c282d6a7d734f49ebc2a1165945561cf839922a94f3e1478a5ea3bf1ec4109515587462cc272ece0d1cba45527f4c5f70c21397667e849709563fa472e515599fa347c7f484951a693fa61cd839d10b53846027806c9c1b0e6c1ce93549c0f0e6c1cf93e49bf30cbc10582369a9b07f4650d1d50c21325664a87a498fb00d401c8c7c96b30adc1608b58993333149ef8cd6992b46141fc4c8f857e0b1c5a94c8d8cae4902197c32f045a07140db822b027a0cbc1168227279e1d040e48c8d1a9a16dc6fc8c8f27fe08043d687a90fee46ec1df83e307c212946508c99194e104c2068567195a3a242238c9508de17d49f54df9991a35342db8033040238346a68033191a0cbc1ce839f0ba6088402693cf0f5a1e041f28df9094a381c20993f49c1b35340198c8d0b6e08049f087ac9c0308b40a24d4d991a0cbc1ce839f0ba6088400c804d045a089c9e78d491c02351464185b527fe0f941df87f90f0601c49fb80db031e353496b840f0826098c1488d611ab63fa437691be9c03320c2da93ff07ca0efc3fc878300e24fdc06d94011a9937de0e281b7028936363788d8c9b0f0e8c5794c8d865e0e741cf85d30442006c007822d044e4f3c9ff91df0b7237dc6c38c8f19623234083818f040231f413d93fc9b0f0cbc2e993cf1c1a0f941f68df91c02384435d85bb0bda19ec2368d869c1b477c2dc839d065e0e7c113822d27fe174c110804d27ad37de8ef85b9065e089c11693ff279e37dc65894031c2137de8ef85b9073a0cbc1cf8227045a4ffc2e993cf22aa07cc2dd8e0d050e07fc3d687a90fee46ec1df8df7191e0f8c1f08ca119321aec2f6863b08da18446c385ef0b5537de1ce832f073e089c11693ff23be16e4706828703fe1eb43fb83bf0f5246ec3c085bb0ba6088402693cf07ca0fb46fc8e010d7617b49fa863b081e18442fa8df69c1b16e41978227045a4ffc9e78cad1c1a500e1f293f1a7e208026fcc3e507d6)))) (q (q (ReplayFast.packedGroup 6 0x511c1b89190a9bf0a0c8084f25a03e0a0c79254dd8ea25272a6dc5390e0d5366a6c83e907da3aaaa6ccead07d6406a7f6d02d04d63fb2a6bcfef04d23cb2a55c0c129555356141826b1e39534e80f826b1fd55346a6883a8a97752ec75554d19a861aaaa67c72b25d122263428888a96f06f4a5b82aaa99b05840ab838a9677292415b8b3aa997018c26083dca9930cec1744b59a93e2e7a536ca7905822ffa519cb5914da0ad451940bd801e02f243bc8771d49531e40d8874a98b05f405848018f7220041e7500b87c6402aa5ed4bd07da0f8c75454c383b64cbaa60c4e9269d52fe75983e5202552f675683e5201952ee1f2900aa973019491e487787ca3fd2403d22927c50bee4038564834b21b443b87cf0fda0bec0d283a8a96f0cfc046930ca96b0cfc12f54b38e821cfc17382e5067652c607881cca95f076ca4e54ad83aa5272a55c085055552a61e184b6a94f076c271932ea94b28441638af2a3d74a348f587eea65f1d5c99787eea9470144900524b8da2492a56ecadd057e2842a50c0210161283e50782bf057a285a507cae3058e283aa4fc2c114915276271941fa83e1592a4dc21727ad52663c68db681431a14355409d8142000c04e54978ace11baa4ac05b2479524e9378564a9230b1451e548f81a22842574c2bb15d1523602d83daa91710cca305489a9120a0413f8f2ca9133c841419008a90f054407d53d380664f4a6a6c5b31a99334e3288cd2a5ab4ec496a53a9a45e4ea29b8c73326e1469613b91a4a34317fc8d042df8b4e0b7a8dfc5b1237d0b4e72e82d28ef314843bc4d0580723412444c74711111c5e22787169033114c40c538b83aa4e2a8a0c4d9228151560ea9454a8831494a205485807608028edc39b23b548b60f4922ca90716c48c353db84ea4f6a8a5c0c522954aa622692a8a54b14a49524e598b723962a3dc27728f5516e3b491ee82330464a2d53d782224f5a9d7c693275d4e9e27493a6a72f0d7c9cb53738a764dca98ec1d526392e4629c8b90a623079498847c983da1f2241ec1e910791fbe3ab87eea8a3119ca28516d8aaa45b2a40c27904ca417aa3fc38528fb0e340aa8352a8f701ec2fb8240a8f34c3412c5477809251d60c98106a8e703a408353538d364d4aa38c5cd0b9e1d0a9c8c1df2721222626f888885f31a1417c4c238b7a08da60fc08501020aba540c56326b610aa53aca81185e29d42298c1e950b2a14611546f82ae1462a36c1e10ae92a065408459089e3112540ca8f08962a02a35c7390e66199493c54698b3a16542f6546787d60f8477853b3837606cc0cc4c4b8036045c9d94a85950a519c227845b1895519e5428a83089a2a52a32c5ff08152a1622c845708962a12a31c53b091151862ea83daa8bf1d0439c85570236132ca2ec05f0399516e10e8306a8b3301c2278bfc97bf2f842278bde9eb33d6406d80d71d1d3d6677c80d11eb14f4e9e9806ca8af4ce417454558a4a1582a29c62f0b55514629a83ff289f4c7c2bc81b1036a146ca26c73322f5512e05c84550c3610aaa24c1e70ed615da6c4cd2b0bea10846c48610a88f021412f54458e561ccc38353dd8eca4f721d7c1df075d510e8b7813ca8830534a1e477989a221ec3bc855ea87f07540b7539583b2114c9ca543d83aa05c2714c64f05ad387e2f785f51c52387aa1dc6590ced4e163a89384a40b07a441e92050f9150e601891dc8e170de4385543781da041aa1ac18f25ad50ce24a8dfea86303f492b53ff83da099c9ff542f810a09729f8c52d1891480e01f93f09cb300fc1df4e298aaa1564043840a9a0f348c9018d0689e738a42798e58a85b0084083542b809e2232a14d1851a554c560c985530aaa50526c4c63b08dd13de98a842a89eb13dc27a923087bf36241ef8e0aa84f00dc0ff54258cb2508e07682e8a843025420e48538d4a21bc429541fa4de1aaaa0ec2932821506e0ca870889171684245541985360822a0bc0910c0e102aa0ac7050a8d504e32c82e8817b006405840bb817602f43b654118b7e485aa07c339070902662ab8555240501be03780990f121dfaa06c1a50ac9502e150821299c3123467094098aae15549f553f58cae176a9f5c0ef0909480e1dc9202a727016c1ec45438eba150c9c94baf88da2eba9eec1e3064e47ba444c54b0a5a19b4444926f0d4d476e3ad91daa7af0c74183537d80a6084a05ac0b5035d48b6144883c9b1707fc03e85f51b1545fe3c687ad03fd39fe36b85149c9f170416c4ddb884234aa6dbc07d013536be09c8129039934ae03e85f507f1347e2fb82772459342e36c87088ee3085440787709a0b0f8c1df4d038d364df266ec07d0bea45fc1fc4cd381ce0b642e081fe85a733241698ccf198a33a42dc803f065e124466e86570936338c09a93c3199a334c17785cb00a6080410a8cd7901e1e9a662c39b0732064c6d742d38b7200fc9f581ff0f5a1fdc169813519c60efc27085858d7a1402169d3eb007e16e40ff87a5230615ec1698c99230a1ec41978ccd05de335c16b85870b0a192c328821519ba001c6624cd7865e002c00480e7042a33742c18657198b494427883fa85a70cbc196921f19ae0b4c1778ccd026a338c24d848d19d2337465bc6570f67140c92842d385aa0b4c2c3800b04851afe09f8235028117062bd87a4842317043d282010b02) (ReplayFast.packedGroup 6 0x2b32a93d527173955ce0329460a9f7406c89490f91df216cca7d554387ca50aa16fc11905bd2fe6aa3954294d30a6414e837504c1265e0fa81f10531264eacc8c3492bf29a426a8bf89247265c4af89911326248c26d9572aa4f1d445ca8b7d2a4e2aca56dcaad057a2b6a555caab15ad56ae3a087330e7e1caca3895590b2218e2555c2bd155556a65ce8b9b270a2acaad3c889155d2fce0a6814b17e556961508f84ab0747ac3f7851f0fd251144379582ab4716c490055a19552567e1b28b3eab3b0d645974c0d957a0d645c74bdb98023034604931317b522ae3a087330e7e1cac455559b98d2305415e8b72ab330af45b0559797960af459c5595a3421072ac9c6832819564632c9218a953076cabb540d878610ac40b88131062210ca0694a8ab1f1d0439f958d810602040e650fd8e821cfc15282a721f9562e00780110195550602f83daaa03180412e516d811a07325fcc4d3180129a660684e117f122ae2eb82209153562ca80453d88f613321cbc6850c56299405f86290c4e22ac45485ab0ea2152c1cb87330c321ce453184e3089655cc53381130a7a21543688a6922da11ec50084cd03aa14bcaa0558b8c5a1cac97494a52b162cc41608a24ab17529415b82b51479562613e9060ab0f2e5c5ca9573173155f65158b5d2afa2d02a40d4812006099c7f55585837a0d4aac1c6670d512d6e8b493ac946b560c51a82c116b5560e15b82b514dd56061e084cca497152c9259454aaff14940a69196aafb0764444530d803203149864f1984fa09ec78c557b83aa052c574920b06614e0e0239190a46709ac7f3515fa2be48ca9c0d383270155e6399872b0e110c260fa81f303ee0c22480c739023246c408e94612616133247fc90111fe16aaabbc44b078615949ad92b8aaeb116450d5573817e112c989537b8d0a4dea9eac7530d0a4f5499d550f88da463aa2fc1e50c5218ac395873909d253042bb950f28bd534ea698b08aacf559c0a1555383e607c411b54a5a94a554c9f755718576284aab7c1d908a61592a52d2ff294921ae0e9836510d6350caab4b0b9616288aab6d461099955ae0d984c8a2db11ec8b655698a8a5112587c7ef0d064edc3f34aeb95d62c3a19ac7df06694b9629992e4aa035404aac5567822613baab2c1f303ee0c0aab1c601285d558693786a8aabf21f437a555d8a9e4a94365883b10c1556e85a90c10ace430aaacc5cd0bd9514e3cb816ea68b18cca2947d383b61d5c18684d90aca1f4c42344b781720f0c38b842b096e204c38a9344a94b529457f55578e8e19b43535555889e4c4aaa9d4a50c5a2bfa7e7c48d1f9d55463388706aa9f079c9c451fba2de47ea9bdc10b29511f4e43787d30cce4deaaa6c21900cd552e2a3841ca94b533ca5255498992131408d83daaa8f0ee41da84c4a61707dc1dc86630b55244618b930b109b085c426490f921e24442d5533b861a02823e9c68902161ccc39c88310fa64cea591c6d1029e13fa590cb211652135c5914b2189c6136c5905545889e02e49895543a2e6132a99dc4b5267611c416786648d5b195c33d46a98d5a1c54354554187822a02a9bd541056a54daaa0cb53056e298aa2fd48d07ae0f6c419801b28be05ec0834aeb94420aec57554d395ca0aec50c4ae795ce2872835d06b29a5548ea9182b716ad54fe26d9312aa7b2cc415b8a3ca67b055c0cc526d8cda1bd229ec84b10361574936933d0a4228041f8853d14d154ee06581ccaa73075450055018bce5402a9bcb53058228b29eac8750786042c9ea55358d0a54ce3a894acaa6311242ae4a1b9436112c50c5517aa2e157aa97c08904b9412682482a120d141c628e81bb099941ae13e906a9fdb41c47f6552d817e4c4e0859312aa571b2c0a692e58dea4b940b7506ba0d6099480f55298d9a0cca989c3c30d124c4a838c26504fa41c2a93c1d529ab1a14a4e5165a2ca5352a92cf090ace3c2aa91ca6b25970ad45184b1182ae14ec28d453d8a7a4b2a585caed05762c42573cb0b05762b9aa90c713066d547e34293b6aa3b1d442b2551b821612d2a8cd4ab26194a0e941856285730ae41628a24aa2f47e4a1e480190024df2a8ac74b0a5a1582a89c5350ae54c4e989842aa9630564a58834eaa2314c41b291eaaa1f003c1ed52af8a3614540ad9240961b1d5c95787ee95d31d542b24a339466283c50f8ae9161943f6a5b81cc9df743f477d550d81ea0732a21c5970b2a510a1e8c5cb07a14f4e02793d2992b00fc64a81feaa17036c53c5509823a0c1aa83c4571439541601f82008d4742a488786a307dd477e8ef87a4aa07138433686acaa03533c5ac54ff949253f62278bb6a2eb11643a89174a9f70f949f9c03f27e553de2fb8611000b215c42f91830f5e00140ff4b59a9ee2d64a7b82c3292143f61f290fca2eb0764271856522ea03729bec5cb26f953e6173834ea9ef529457f50a19da20f9485054f5a0c60f9475e54c981ea5322a79c7c30f4e07faa78c66b0f4553be01b917f27c553b601b917f01393bce7278f0707c63bca727c3e507da44220d1c64f1c9d05d68d483fa82e705cc0d18174a9d709f413d8f4ea9d30f6c06282aaa9cf00041df54e58a3a151a7f2c26b1fc9535e0ca838c946728cc16182c5057228aaa6ad4d529ad538e128838494db29b416182c514c5531604194c4a9c3)) (q (ReplayFast.packedGroup 6 0x5352503ca0717b12da65b98b69146218aca2f8501147a1d4c52aca5510ea20d45ff4b6996e62da45184b73947a14041868a3896d328f445480af16a92d7634287e896ab2dd41aa8b429697550426649918576264448f892f0d0a0c344ff4b4998360afc5ae4b458d0a0c34a684b418cce1a9252dc5b927e50f4602983d0920317342f386270c562402513ca51144e296a503c2bf168110de1918436940b0df49084437915202bc21b49ff83b2281a3f4c753295d10de5aa8645086e133c185831d13fe1fa450284e916fa18ac30c8ac396622e545cb8b73173128162808ac316fa18ac3428a0495872b1c5658ac303b21a145034a05973a2e545028b96940f1d4422c949c8fd318ac267830b0c32281c2748b4927320aecad087e8940f075c15d84cf061614045038b4506aa2d2a5a2d4d12b061a145a24b4b899e0c2c399872b24ca1c34333851f0d5221d4425928d1671281e5548a070d0a2d14a888b4a940f567ca6849ff97c627fc51e4a058ea2112ca5649ff86aa18ac267830b168613a4280875316d229540e988751406281c50289ff106a4dea5a1c5011686560c5234be38c8a133c1858b7509d228f4315830b27322f8a5ffca3f148629049bd8a3897c714043a98a5510ea20d45ed8b6903a6280c5038a0526f627fa5edca4d06ca27f25bac62b0a022dd45318a5114ca29ac500844b2a692dd6399872b1686499438686670a3e1aa443a884b251a291a5a1cbe3149a54444fe47e983ae1d4c15d95cf29a21fa4342886f1696540c5a149a393460aec4994b73817e55525a4d34b16920aec5ed8c09089e30025a4d34b16922d945b3955516d52da63a995cf1a8629524c8c925057626425a3c2bb168d289e15e8a2696c70f540334b5586462a7654e8aab99820b1c15f8b30953b1cac9748a31944a28f415e8a48886f22a40578436945f28bc5184a37946e0af454e4a8d87ca442a53ac1e5231d28be54d95ab145e323c5b14a2f8e561ce426d8aab03ca5304219918e945b2a6c39587392b5628b426d81e5231e10cc9a78a2e886f10dc39581e50aee104c8c74a2d94c628b453c4a2f951a28ba4c9ca7513252aae5aa82bf0576302a21bc43706462a5253acaab058e29d25aacb55058e2da2546ca67057a2a3254aca9516e2137c2708bfd05762d825b8c4df09c229da54aca9516a62d5e26e8c0105762d925a9cb730576305254aca7b09ba2a5a518ca9b14622a5455584e316c52aae60982bb16e12a5616382bf16ae138c5a94a3194622a542718a78946328c42718a63145b0af45164a9b95362aac60c82bb16e92aae8a39246953750ac54d4a75857e2d5a52ac6ab01421a0c52a4437864608c411582350616173404a88a904c61ce421b85e70c8a189c31580a7015a2aacaa3954926160c749a783db003a006c93c810708f6195c910883328ca56f40e7911118da0a5c53a83550a022ffc5ce94d10d0a2f7c52c4bff88b23c1a555c8a904c6173411a8231086e191431583d715552f96a2c8a6a97c7291c56dc2bb16712aaead99205147d10de118830b0b9a025445487392b5651a42f68597014e02b421b917317f24e1c264843307aa10e40d8802b082a11f407c851f2b7a0a5c1aa95ae886f0c7411a82312b5656c42e685ed0b2e16b4a34822b06160254399872b086e1c24383853906aa147cad7443788420c2c454826315b610dc2198439082a444428f94d9192a2f945f18b9f2b6e53440e98aaa97cb115c22d8993ab2e29aa21bc30b086e2f8c5cf95b729a22ffc0ed9467132510de185826317ca112421b83552a4e2ffe18594c32b2d2f96ad98bfe886f02b4053916f0616098c21b8067005652c40e78be5058e0afcabe8b9c97cb550cadf8a6317ca2e7256dcadb228e491c5374be58ea211242098433293a2f945f14a3194620af4535542ba28e29ba9c3c7392a8e17343a0873f2b5617b42cb917317f213241ea843d270d2ffe824864117fd0dae378836a85bf1ce416f83052b5a49e27a5cee501a23d2a9c2ced501b642ca902d59b01b653ea888d0492b36105406d851f14f6298c5298a7720d31d4c946926f26754126894942b20353c1e2259385140931b680d904920d244447e3920522552ffe78380db18d92d8e5b182bb17fd2f96574926f0ea2393cadd949d01421aa434186ed17c941c6399873920e1576e3c6809aabb317d46a655d78296545a60bc747182d54363a0873f01e25432aeac7330e560e04ae9c67b0e11574604695b485f70bec1f755cf8ea60ea2a58c7410e661cfc14b94b12b6957365658be906be305aae5cb8917362accae4c3932495571e33d8706ab5b00a4174495592aa56b4ada55c597322e2443d8b9aab87196417355c1981a2e7a56dcadb183156fe15e95a0955747ac55555afab5e47acacb54d18ea65342adec73305220d3cada4c6da05a16e4636488d80a22232a51c5b12945566e7568f07285716cc9f94ef980c222aa64ac2631df244a4888912b006617d464a81ff00fe1ea483491bb05221ff486b4c6d9e0e40b4a15905297c71a0c3428be295b7566c56d951118d9550e77290c92086550c80355bb9e0a0f948834e4f9c9e3c1aadcd06f05424142adbcabd173e0d945e955b58c020982ad9d4671df20f9487c55b18b765562ad7d5a90a014b7e008820525bd56b601082e8ab3317541eb4adb95b6) (q (ReplayFast.packedGroup 6 0x18a454e89230e564ba45288a5d1456179c1cb49238a021cac9748b730c522a744548c95155922265b8829a8ac31cac974888915b6140444488a9086e18a41bb872b0e661c3428f8a9d16f22d0c932862b132e4ba43a889230ac2210c409862b0c321ce479f8b9716622f8c93c84532572195cac0492386ee2a7c14e48898e564ba44448a6b0a021cac9748b73115218a421b8a9d06ee2de49bd8aac911314043a8872b25d22dcc3148a9d11521ccc1bb92650cce10dc5bc8b430c56265c5208a39144a227c34292790cae44449088f588c5322a421b872b25d21ce4491888916ee18a411393d69557057c28e46298e564ba43148adb115210dc39592e9124622245bb8629153a140454f87510a9618ac39592e90c322e8c60588430a5a158254fcbd9153d22263148a9d0e564ba421b88a90e72222418e92f902323cfc4c8c2dd132e2642444c6290e564ba456d85010c52248c54e862b0e564ba421b88a9155622245fb88890c561cac9748ef903b21d445be8b970d0a02e46478ab30a6219b44494ef991121cac9748ba291130aec5ec8b3f03b222245964c8f8e66186439c81dd06ea48e40aa834f0a3e4734ac08a80955714043148a9d0e564ba45558be38c5618645614aab8c5214044548437132e2a7439592e917b20aec3158f3f166e1f4c26c927917c60dd45bc46298e722aac9eb88a9086e1cac97489230c52089c5bbc29d05320e1c5b8c1dd283d2d5639c9573099918a654e86290c4e22a421b89970e722aac18e93d725f20b745aa833927092d565bc889f0b552aae555872b25d228f2555caab148d2c3e118829c955b2dc45aa4aab8a021cac9748b7303b629344448a3894cb290c26c8aaa93232ddca15927892472a7431586290c4e22a421b89970e564ba408981111246264428085e71e7e29942d54a9f84622a7a532c61915b6152c3a881d90fa62e8c6058b971732210c22984d90ac91f4e15d8b37166a2cb422987d29323248c08881130e564ba430c8b730a02293451e8a3b06b6291c5268a3d148628ec2a58751161d248e0888ef90226070c0d981bb153a18ac4548437132e1cac97487330c322ab45a1837514ca248c102828d06a652cc2d3945907e226446478bd917461d1c9aecadb172e2e6426c8818991f1864454872b25d22a74315843714ca044477c8aad12462a7e119864516cd26465a98c25153d248e0888113132e0a6411b824b00ee45bc4628c8f1322248a532c8a90e6610dc5a1837506aa04440898a9d0c561cac974861916e62a545324b43853a0814a4e4aad84622d0a54fcb53155a2a7c543934b26ba4c727accf590a015276088810d0376265c14d834f04960b9c2d3916e9eb3291c51e8a430fa628e25a1c12502520c2c0898a9d0c561cac97484371152186414e835506ea191454a8f5914cb2d0c53254598376070c049916ea857081c14c541f8e821cfc30082612ba202240e64a9d8e564ba454e53879e1603447b54b7785ba265c19c8955040a0a725a4cb77058e2d229c2c22705314dee399872b06ee1c249b586592ba915860ec85610ac6138c60452478cda137c296934c97ef114c22c8bf6a2234444520522785765674a614f3f923a0aec49e4c0988a62fda5bcc20705392d9e9138f3f01a23b42543ca8716ce0aec6044a9f96f22a7a908c6190e72132426684cf07821a9ca6392b8a40b19e485a5147889e30e2888c44b147d3c1e8f18d029a87014c10a4b5f88b2114c5af4cc1a7b20a6264ac3810e661cac9b64a2796b62102503ca07144d2b0e5ca8ac309b62e625ffcb371666136c5ff492d917a266c15d892c991f22fc49782bb13392b6e56d8b9c982f1d4c60b4b5396a62a5a636c4e902812dde5a482bb16ed302e5be951f17112f8e15d8aa92a222cfa5a3c1db0ac928de51b8a70940f281c1638b469347543401548c593462312556cacd05762ab25bccb790576307221bc72b25d210da3ccc79901b92dd6150903c945b2ce415f8bca89631d4434184d9283d10de2588437145a2f8c322872b0e724f5c08881e516ea08b409e857900524f2a5f1c4b1145a10dc4d08b758e720464ab293d702224be40f2822d2b1e04f402280ed2532041a533c0f90911240629b8706896f0f9476d44b1886e1ce451681190b9a186451885e70c8a189c315890107b6299c9eb92f9152a08b49858be309622dd428044b183ae0aec1d384b116722ccc59b8b3508b21a0c05c940c89634d2c5a98b6b16ce2d9461283c3096e503425890f697c713bc9c24b75973a2e545988b99172e1d440ec957694cf10dc5168a310c56240430c8a95155529965378a63145629945358a67017e112c3a89592955714045238a3d147e28945208a430ea252a2518caab14612da687f83e51df928be1c38296945b1cac5b484cf152a07948c78645145e28b25b4cb7517c618ac5b4945f18161864315945f1585304e9cc867895872b0c5be4c0b8c320aec5ffcb33166a2cdcaa28b2c97c72aac5b44b7596d22aac2f38b750a022f6431580950e661cac30c8739172e2e74598893d12762df405c875108a649e434295872ade044c423884310de204c352842b0cce19b41e08ba3099a4994383847b06aa0654ad44bd985760c345964b758c5614045ba862b172e2e745ca8b7d0ea2114c0ec94d496eb075c15d875316722cb45998b3508a6) (ReplayFast.packedGroup 6 0x76422e8564a893184c8a9809ca81b066404a823ca7231a3c2655265890214728acc59b0b2617b287ec5d90e8542aea3885ec83c34bd40f04cc18ed64e42546ccc1083915be5468f0883c307845d78a30896f12dc85542298b3216442f641e183c215049b392650ade040c08290fd292215bc114812309d207842a0936721fa07d49328553270a4c3ca06854397a20ac431b9598845307842a0936721fa07d42b78105020608a49328baf0aa651242bb85430e565244a4e814522b24e140a2810f03ea2aac96a94e2a93b0ac4090946904324c3aa48c1f5270a4a429b3c76309da15da87ed26521fa0a640f890fd175e081ca3485ed044e166c447530f820a040c1cf929126cd43f687e84ed261d50fe2de9332a6cf07340a99298a61f15bc0828103175e22a49d882af28d24a4287ec56f020a040c932854103c215dc395938527624c3a2b7c56f03c215049328199045248849d9813d09da43f445481bd0556088c14c50fd8ade18dc0f0854124ca06640a981572766067c9b390fca59b119c9b7456f83c215049328199045206f415893b3045604f2114c39f03c2154c114811f0ade054c06081cc8adf07842a08229026615dc3958105020649949c2841ba76200ac9488059056108a6932854103c206640de815702a608a4966857708ce13b420d856f26ce0aba2b7d4650839106e0aa81bd287e22a41574229a4ca07842a08199037a054c0ab815527661cac15882af083608a40a0441b8e5613a42b7943f17a20924222840b0835517e0f982b2a87f48dc20e541fa83e50ac51f844d148150ae22d84551749507ea7f8baca81b01d4aa6536784924d9aa02cbd3149a0b1c5d153f78a4e11cc89a53af88e60f0c8815385876e10729bdc11102794dce2dd85ed26d7166c9e3532f846e16ec997535d876e10529a5c237265f174c2f652df8b3617b295cc5d10bd949965d780af25ea2d62926d24d29222e7a926c2c3293d29b69268a6d161149369268a6d143149361638a6d1631489e2cd9540a423186caa2520387ba017c8bd51c195e24fdc581514187021c3a7e6c37d25253dd62f285df23e53d662f085e723e53cfe0f284ed1e671d8c8c7485981a209ec42c806c9e4b02bc8d74f23a8b606d48ca4f218b9a4fe2605c3b5181510de21b95cc98371d543a58c1a959314bc2908ac89e3b00c47084d058b62341277cc5212281305e3a88c1698971a4c6254e9f8d36542208bc117275d325636f9372991f0de49b54c2b8b5e501227ac54d09e92cd659a8c3709a230aa605c5d50b5509be5b8826e966b137c59a4bff93aa11cc4f14b7196e20a2c13a82871e392dc65b88f2104e23cca5b8c28916e12fde02d946097df4a2c250848d1fa12fae2dc920296872fac5a18f7c97d712542558f7497c7140c33247a18bfa1e843e44b7995a20d645f74b77850a3cda5b8c27705163f9a5b5c5d5086618e23dfd5db0f7d2d960fa81f1052d216642c81fa96bf12348144b579f4e12547cf4b558956125c85d4b5396a63a7c24a8ea296a712ac24b8f029687125c8144b3783aa545a59ac4d518512b162778ac382261332556c2a52a012aae8b78144953f123424f8f02953b2a74246849f226d2a7689e8495225d268e0fb89a2950f0f947914a678cc6299a540c5b3040129962fb827700f6493404d4a5d9e4a09f47ad827b1e4929568b294a494a30754aeb4a2b83a62d124c8d567027909be7a7906104de40224aac0f30909248e39c85d52a925662462c4951f9922260a68525287d18a675d83eb20bd15861ff84408a7b09bca774437886e0d6c1b28ac4886f2fd41ac8ad8872f09141bb8296868b1f943ef433b81de199216fd31d2416210216ecb9505762cca05fc43711521ce416e81e505be02fc9eb8111283e4e1216fc2dd03ca2a74315843711521d0439f8739017e0c7408892f90232264401280cb039a0d1419d829a817f2a7416e945f0c561cac97486190a0202fc561861905762ffa05fc50105ba2a7439592e916e61cac9748a3d28be0794315872b0ea602fc224918f099e295205fd45f0c5618645208a39144a290c51f80bf2a7d0b7654e88a9086e1cac9748629072e0b7444488c515b61cac18e873925f2044431593d723c62d542b092e912461d448f1862725be1ce408c862b132e1ccc30c8f3f17324d7429e84d90d060fc416f8aab2b95248e31582bb16be18ac30c8751166a2cdc05c84d90d06503459948c591121ce41cb93d7153a18ac088831d25f20b748f18b55115210dc314862725be0b3c08c872b25d21d04399873f0c3223145a98c25150e4d2c29e91c10cb2499438383550a3e248c5f58b570a3e07642af88430fb2479c29c8c109247076415d875716d62a041e18b649113291c39592e9072e044416e8501153a18ac39c93d7063a4be48f18b550c32299216ec397063a1ce497c8629153a10dc454873306ee0b745bc87d38cf6499229ec9970b26081c4aa8298872f1cac97483970a7a2b6a2b0c1dd0702248a29ec8a9086e265c54e8561072e14042f387d30ea207642a5862b0e564ba430c87391e7e2e245be8b9716622f8c93c83930d0a114c08984df0aca210c409885125721b441e0853d17351f4e2f3872b25d22f6415d81d90c56265c79f8b3524f2114c3e9811309be489c9978aa906aa2222491d41f05350e5e52385010ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x31ae2a7854b089245ec21f81bd09722e4462e4c69929248b4544856908be152c2248c6919220ed4635917b20e206f44f786d70a3931ae91685691512252422485170a9631ac29c8c3898d715a4224922d1512252428b854b18d6116c29c8a9898d715a4916862b1512252422485170a9614e46354c698892145c2a7854b0a7231724a4ca890a9e152c5de8569289e112422f8a89245a152c64883b518d225248384c699a6e19b4544854b18d213ac61b4c69951248b469b866d18d2116cac04c698c56152c2758c68ab03152c2758a96a89f112422f8569151248b42a583b9263612e423d843f0c564d149e1c9af117a116c4f4531b8a9e152c5de4c59887e18ac545ca8b08b63162961c43f08821ccc96145178a2a145c399931aa5f7058497d522d9512474e2a585511769314e29c8514988311ec9a24a89a3a613a469b8a890a6a15342a78c550a7e19b462b4a8989d22a242b48449289e13a469b85510a9e314c6204c478aa215346235071887e45ec25c83d3037a1b7c28e4c91a0e210fa36fc6db0dbe16aa624c62b22f515a62a8854f192231241ff8569245a31042a58c3d1a6e314e629866d188548b62a7854b0aa230f48e9c4491e7d3246624854b0aa20ffc2748bb498a71d748e94c498ad22a242748c338a9615345e14c279922317a544c54d0a9e152c2248c511512314c3b392d0951315342a78a89184d15a62a6854f0a9611246198c4918a215a4613922d18a62a2622d8a88a45b15342a78551233230ea624c5510a9e152c29a83ff187930ce274922d18924f0c619808f081634dc2a6854b185e0fac25584952b2612e4ac05593837a1124222862b1a2315342a58d10a78748b469b854d0a9615ac9e18c2f07d612ac24a9581ab2e3272abbc739087213329e1d22d0aa215342a5856b188a06d422484b9088a18ac688cc5f185e324622d8a8e986748b42a8854d0a9630cc2748c4498674f0c25c8449186607243a08444986748b49e184bd09720edc69b854d0a92152c0e6808b09d227742558c2f0a920f841f58d11192203bc02b4c31986619b461853c3a78648b462483b708be34dc2a8854d0a92152c208849518ee337c27489dd188a46b42019577099a45cc0218c9d01a62a3aabbc4c1087607329e1cd37092a34dc2558d20a45b15442a5853507fe2ed28d6c5cf0d2616aa624c4051891358e3ad864899030f841f58e0f292a32ba624cd370aa215342a58401188a139c29f8c47988e19b462440038aa215340014c7b894a3992251cd2d0946399224ec49d0952349a41ec03908c246b41df481d826634ca3f9c3d7291a328c25c8c9c8b5b1ebc8d940038ffe1fec40687f107ee000c1df44618aa21534ac9445f9a6e566c2c9845f0b7a16b43f887f9107a46143d78461195e3214ab98495192e3274281841124a231fc9168c8088c31fcc40e85510a9611822d6c5ad23fe32bc642803f240d20f641e84a5195120f63f887fb0b2615442a78495093e12942558e651ca234b49e195771c11117e69b959b0b7a117c3f88e590956127c67c81331aad117e24a883d230a55cc2c9845f0266127c2528e651c961ecc70e445f8b7a117c2558cf888bf20f4320845e907b358c24a95811cb2117c3f887f9230a1ebc3fd8e572b5231ec41e8d3298f731ec2cb85950aa215342a4804301de00ac03c83f72b42389aad4c5510a9e013402d83cd1c1d5686047808b234d20f6162883c9ac716f46b1559f810a00aaacdc5970b2a164c2a483eb07d20f84acd8ca31c0631e4a4a805b092a392c25584a51a4e4944732804301de141c01580c3234d566e2c9858f2b36324424a8c9d09720f74acec01b2481566eacd84ab02663442acdc58f1ade12e424a84ab2b2f04cc690558f8102021c8bd55738aa21534ab7c5f507e9118606d84609a6f34dcab78e729a6f55cc2508d36aadf55cc69b956f094e3a02ab7d5731a6e563c24b8e5f0a9a153c2a5956f0fe21fecacb8e13097230a429a8c26ab2f15442a783cd079e01446c7822d1965564e03e83f6aadf55cc69b958f007a55baac7d5731a6e0fac1f483e1196639cc70985d11ade12e424b8e5eab0f08cc6b3558381de00aaabbc051079955ceab98d672aee32cc1f580db2b0315442a58e59103e1182abbd5772ae6359c2dc85510a96396422f87f3103a118416293f288bf15442a5845eaafb194423c5573846655cc659557787d204cc7395573806a036c1f585510a96118440e87f32adf481c74355678ca20b5a8a0c545228155363af83acaa8b141c24484850d264d3aaa1c2330b7a4ccc1188142aa7f13ac9c855278eaa158a3d0c1ed0f412c360ed8b0caa3f19c43399344aa2f0e743488742aa1b07942ba45df8bca177c2d55149a2920882a84c69709954d8e1a09362aa074ce41724ec7a9e62ec2762cec707c63b12980c14b26022102a7fd4f312b553ee2b38648a9e719b428054ef8cbe196c3a154e38d261d0c32f84cca04b1254812445f9cb2207c22f54d5a47a1744aa0806523290b2ea7982caa2d31d1c366884122d21bd240fc81f0fe9534632a86530e85531e2df867c8de71b2c29386f2a9831d843b74dd1869e03ec37186dd0905373e6e88dcf039952ce346868b0b5552c685b8495218152be1908890a95b070c22254a99b6e467c695549f8d22526aa48c755292152763ac8706a923) (ReplayFast.packedGroup 6 0x20ce2a585510a9e30f432b8653158515261e98c27292a30c2251c3d30aa215342a58c450a76128c224841e894710241e985510a9611240578b1f0946105413e85488c6737b42538d0c8a93153c2a58551187a270c2a68c45138a325405280ab22e602bc2a488330dc64e7423e886b282218cc6ae486b873602ac05780a51e4a063c948952f26e920ce2a8854b163e48dca088d5d1a7e09d46a3818f0c67129c67c44a387a632042a585511841110698186f487a710242dd844907a6128c2208409263e1bfc33e45758ec21d6c33a44a398660f4c3ae84a30d3e11042ba840889470f4c22084090892128c79f875d0aeb15a433a44a387a61cbc3958727081215342a4854b233a3182220c3d309461d743b184408947128c204865707a61ca42a6854f0a96314491183d308121ae48ac86b90eb619e2251c4090cae0f4c395872708920ffc21ec43f094645ea1e9c44907a64b4421e853f07a5145e186886a887b102421e869f0cf10f4e21e869f081219e42a6854b0a9e0f4c6288409089214e42a6854b0a9e314436b83ff255e195c28b443d87a6153c2a5843d177915ce19383ac8ac316ec33e443da8a210f222fc5d11add10f61e9854d0a9e112441943d3887a15342a583d3185e10f41e9854d0a962a3c22d919b18bd0f4e1e981b5089213a48c7443d87a607242a4843d038606f422483ff17221104275868f0e8613242828414888319e4204443d87a6070c39c843d099613ac39c83d3038610f426684090cae06f45c8929a87a70f4c2248a8908be0f4c22084b9081211242b084390a2e14e433c456189d6117a220c4490ac10f4e224845f0ae60f4c8bd844109d218bc204854d0a9627742dd8c0a87a70edc2b9844908be10241e984890972009c319844487a7117c274854d0a960f4c1cf832f27be31c41508b6c87a710242b9854b0a9a277422481132aee11141e9845f097e0edc2a487430c0616ec2d5457388be15cc20485750cae19642a685490a9613a4089957729a20e741978c7318de2f9c177813518e915d620486570a92044cabb94d1092e31da2b9c45f089245ec31584090b263c8222fc40908be15d439c85730cae488a2b9c7392a8e10242b986338b764d122bac45f08121524224917b088a12741e985730b760edc4f745738a9a152c2248a7513b9117e224845f15111276a6886570ca60714264445f8ad21024224849d0cae1ce4aa3862f0c66117c2d545698b76102224ec7390ae6132421c8b2488bf18ac2a59451278510262248569093a1024a89849d081214d42248569093a10243938d370aea06c422f851a935f056c015445f893e12542528e4b0a063992204c5690aa2152c2048c2108be30c2496c47b1259117e2e8845e925b1a4caa4445f8a9615442048c210a9e30f42b48d3708be55243478c4d0a96154461084e10fe71254725445f88e20fa41f587f2881312742b4845f1a6e15242a5844915160ee4614847b125a26bc9a28c4109860f4c36f85ab0812110c8bd8b6103921d0c53b8c37057e30d261bc5490a9621e43b08c390cda30da620d345087e111420481c32a1216aa496c569125a30c61f483e11c0524b624e83ff07d211242218c2907aa0f4c54584c3093a11f41dc856908be152c1f58ca3186245ec0da80c3188208d4a2d892d0056010420c4c418a9617b49c4899298631cac3159559046a1b1a614c49d0ad2153c2a58c2907fe30c42e88d6f184d30c62a7854b08923162613c3e907d6328a545c54f0a962a2c5de4b258376070ca26851c951712742b484490ae62a2c39c873308724e842644a8b8892127454581c315112a2e22485690ae61274264873109462a261ff917a894706f421d851c893b15a42a6854f0a96112424e84a318a230bc5458a8909921ca4547845b0c92317a545c4a315152a262a6854b0a9e044c6284573898e13140e187390889128e2a6854f0892128c2b988339e7e31522b9c54f0a9a15cc2518c570cda34da251c573093a15a422f8d370892128c4198c4707a617b40f293a290673ccc347956a8ae711242b4856d8eba14fc2b944a383ca3ccc8c787290e561d7426594ad188d127624e85691a6e1534224856d0ae61d8c251456d893a15a42248a75093a14fc419845f1a6e1524224872b0e5e1d8c2b68767188e03cc222848507a617b2419c5691a6e153422481b51e66463c251c7670eba30c4251845b18ca19b463344a3952219b4549449d8ad2117c69b85510a9a153c2a5844918a231146178a8907aa0f4c2618c27036a0724061843b01922a3c5b6845b18be127420c8045008220ca24ec54b0a9a27742a78c5107721524015847f01de16ac24e8879094610642a380af056e2c92613c5510a9a152c6228449151645ec2a78c5115120f4c61789dd077215a422f8d37080216ac6888c270bd63182613c54d0a96152433684e118c631e43ad94ee951715342a58c2f0aa231143158c269513152c2a68551188a153c62883b90ad2112454484450e724d3a544c54b0a9a27742a88c450a9e31442b4845f0892070ca8484cb0e721a4c21f89ef880216aa2b4c54d0a962a242b48bc2929310fc2208739038613322b4d22d151215a422f854f0a96252463483b918d62a2c62e89ef18812a2e916856908922a2c29c92c2951715a49168a89129231a4635862b0a9e152c25c8a8b1851)) (q (ReplayFast.packedGroup 6 0x47aa6a6c0f923451eee7f487bb0f91351e81184971eed34fe32b84889a6f19c433985aa9a5f0dec91a4d25983e4d92688c1dd261e0502685c75f1a1534366868fd5093e3f72686c4a1095644f2610cc211ebe12547b44cfd83ea016c1da80412b3d338e0c9841e99a746ec3094807900e0b525c0c5a1170132ae8dc903e994318b405f4c95853a021414b4243865a36ec1214c91a3c646c2640c1130d1e13ac2644c798172135c954935b292131de8e78e5898eb0764a8e4c738a06299a615c24d0dc20d4a5c0c249111d1ef60278072859b1ef43e182cc96b710b4a5c4b51885a0f6a42dc6570a0612223c9c21705611e2e34894ae8eeb1a0c26d86aa8dd70c8c9cf46e782960d7c0b845c98c560f5422245738eca15ca1c7cf0723610dae2c885a10cf908fe11a90b2841b09c42d982a10c8253da080ce6907360e741068e710202216c6d84101841a39c40808d9d0b9208fc6aa941d1aa2379211fc23f23061e940808d9d0b6200fc13881fe847f17240808d9d041a39c41b58d550b7e31cc2fb832f04ea0cb4150823e86d7172404a81011b3a16c40fc803f04e208f40ff87ab0fc60e3c0b2818f03223794731832d06d50e3e0808d9d04e216c401f81ff0f5246ec2e4809503f208f41068e7123da09c4372838f1bca0cb43788cd3243e398c7248cb71c3517260808d9d0b62338c01c82770b923554373816522fe4f42373c1011b3a338c2e48d550dce37942fb85b107360e6495f86e5070d1b9e9ed91830f4a46ca2e4cce3007204046ce820d1ce216c437381650b9237940b494191a49172613b832f07360e641c386e523da172442b46e784ee0cbc9e887850b93460c16ac2a128f504061068e710b620cbc0e2839b039206dc0df839d0e7a0e7c9ec8e1b0bea0b546f285c9020205943758ce3032e0a2c03e86e7013e35543c2918507f613c411893bb1b9e132472482ef08e62e02375c39f07364f6470d8095279e297c6aa823d04c636349fd45c9807200fc67193cf1aa9040616a8de5073e0e6c9ec8e1b041a39c42d8832f038a07240db81bf0202172467186e71aaa08c46e782ef27f91b9e03e828b0bea46cc95f87a50f5a46143c683fb013e13c41af93bb19a639222e4c2d51bca0e7c1cd93d91c3617d49e78a5f1aaa098c6c68e631a9a19042098e3682030b546f2839f07364f6470d8d2501c2040404a85c5a79e08f2080cce3051601f40b4810085ab0e7c1cd93d9041a39c46f982d5071e13de382841c85ab0834738839f07364f6470d8df319c60b5469281b7037e0e640b281990e0a13dc131838489ef038403e80390203027c3c5879302010e3e1cd8399070d0b561068e710e6e06fc662851b1cc64eec2488e48841b16c419781eb18f20e6c1c7839f092a392467e8db10c9e30ac6aa803f05aa37941068d9d27b237cc70d8ce30bea01f45ad91b305124afc3d287ad0dce1bac8c287a30f1a34ac2e585c90b8a026c05c84f6841b30ac6aa803f095634942528e63092a39240778cfd1b62193c2d8832f03d617dc13881ff0f4a460c2bd87a3041a38a400582a104810836197820d28f631d216acc2b1aaa00fc24a8e4919fa36c432786670b620cbc0f5873707361cbc1cf83550dde0a1c3ba87090f4a1ea42bd91bb2906386c9ef8d9d0bee0cb416a87a3041a2d42615c4951c9212ac69280ef094a398c6158c75a796338a615c4ab1a4a129473184951c9203bca3b8de50dde33f46d885b1051630ac70d93df1b3a47b43dd93da985712ac69284a51cc6125472480ef28ee37941458cfd1b62193c2fa8c2a98e748746f24c71a68e4bf2637c557267d31ae209829c98d30df499a4c65a6720baa62cc76708da1922198c14b06610ec61c583b098af010cac146e38dc64bec0b092ee98ab1da41d64c4d88a64c72623c37d2a9931062c7859b0cf930e612c808922d90b56327832d05a92d6e2d98b5a96af2d545ab4c3794ce340a61ac0e72acd30c6226861b262530a62f185e90b550b4e1698cbc984f3cb41368f369843123424f8f62982742dc24b8fa096b700dc1448d8a86670d6c5ad8332980f07d4a2f4be78a8251b25f0d32b032d2cb61778b2c972310b4a4a42118b6632848d9420fa9321eb2004c2110f4a00243d8820e96f3010ca39817b234d2d865b08fd5092e44ba5b0c4a11f9d27be311952c87bf0f7c73d49af8d7613ba1efc9af1abe08cc655803513de16c48ff87f90f060f7c0394b258aae156417c4a898c22378442f49af935e32ac2a9873b0ab22a2474193f51ca61234733949515171aec5624a898956125469794091ca5292e52591fe935f26bc2dc89ef27e50f7e2ab8559009e01441ef49ef8aae15641f282f91c1526be13e8e7a9077442c24a9100906720cc7ca84951f2520ce2558497211520be2dc83ed27e51c568ef81fe8e270c8c8e246358a6207549a645698a4e21ea2a4c7150e2611cc25a84ff094720ec4174409873e18d43a143d383aa4ac20d6c449035a102479f8c1285f317441eb415f82be26ba0d6c8330a9e152c2a883d3187a30842a484bf099e52e42518ad10ad2153462284090cce1c840d381ad0e321aec2e88c4d0bda1a949eb92ff10da2f8460387cf061a2d1417c851706aa2de41678c4f02c2490a435c00f247920ce2a8854b07a63084618854b07a615442b4854f187a102441984eb0cf5) (q (ReplayFast.packedGroup 6 0x4df416c8ebf1d1e0a7c19593e49adf0ed46b783e52102429417790469adf0ed47628ed505de3ada6a1c63b2212330613e95d8989b1d8c9844bef806a00fc7564bc78e0a19f24fdc5b123fd09de2d882770c2246f48ff49ad8e621c9c36349858b96350a4bcc3b9251625ce7eb8497226124663988708920b0c3428048f983b21d5c47c8565108e21bc48285eb178e27ec99d8973063a4a843b74905857624d43ad8904817f02fc32449098eb62f1c482c6490bd602fa47cc44908b2114c44389a691e74bfc49e48ed899e2fba474c469110f0ed41db917e8fbf044c48c42d186321ddc19c83aa83db23a44c288f282e324f40f6817105a24bfc467889f12a2077c28f920d2712256c28086850fbe0b1447a47df8e921c5c4a0861b0aa22ee4660893912964edc421920885a305c449e81ed113e0b441918d2f0b2a005c8bc85a7005200942d19235032a0dc412f82e922ca1ddc47c42d18b4e00a446981e30632516c1688bb905d21dda168c8ed058a232a0b8c93d03da44b444f871702e202e44a0417182e22ee444f851f05a2169c01482e9126e1dde0f18319022235bc18242d18e2e1ddc5dc82d1029624e23bbc3b50772152c2a78551138a26f4274911285a32ee40e88717120a213c9ee82d10212042c4848979128231344a542d1872a1ddc0d787950fbe24e44ad8887072a1c5c14f86cd06be1b9c420939705a2250428087470d0a26648e887250c3e4692482c39503a21e7c084810b120925e60858109128a24661da83b909d2131a484c3b50772276c4d692e8920b0ed41dc92e90e5213344a24171913e074438b85a70b2a168c2ce83b5077205c448289190aa202e448888f9072a4bd44878453263a210c4bc87770212042c9748909135b1ca42664979876e0ee40a6814b121a4bec47d4171a5fe05c20f3c3b7077225e497d89ac82e3227c0b28025002e02c428f8717058a025c0b283b7077227244fc921f06ce05c44f192fb03ce262c4f586cd1b6209ac16f417183a205340b88797108a4e5497a89eaa43f0edc2248418a25b44b449e476b8ebe48fa1d8c96b1a0627420f3c76b03ce0ec28f8c8a31a0622da8e2c7510aba138c45749f583be4e220f6c89f127a47140f649eda3e227b43aa89f4a3e31d3c3a889eaa38b45b40ef920d27124e14a7f85a70b2a48340ef93890cea41c4191945b0756063c1dc926b238a2464293890ca38b0b144a8516d86f61baa4c2d1c513e107b649e9385004a005c05888cf25ea2ee404a8fcf129607b44c28fcd131d261698e88450f2e487c9c59441130907b67e781ed23e214944ad916d128d47c68f8921f86aa1baa8f8c14b03a250f43cb88450ac61d1497441ed8296098c891835f263a0b7c95981ed0c413f3e1db8fcea3bf234c68188e4944f0d7c51351c58a4a279a8dcd20f08dd45b61db83b91cfd26164c28149268544ce310931ca25b1d7c97448e991d214ac29889de91d323ac29188e8a24714cc29688eaa227044c26350cb892e44ca71ec767250d1e86236935c8c170d7c0a586cd07261d2430d84550172154429986e725ce11043ca860b0fb2204c428866b10824b24a2585c70f41314e0f2936693330d7c9d648ef876e0ee436b8c528e2f18dc47744d787864bf426b871691df0ed41db80c9088d09b686588ef266e26744cc85a70b2a09b471e85eb0cea13bc87dc3b920e538f613683b91902266471e5073a25a125489d4e3d8b4e165433a83b50772044c2638e3d29fe49aa71ec5a70b2a19d41da83b902663c04a7f83e5221926761dc84dd09c2134c4f68c8113a109b61db841508921d6c38686d9004a168c4cc92d9133a1374827825f0e1e41c483990fb21ce551c815826d1c7943ee1da83b9151543861dc912d092e3f4a839c233041208c492a426d84da0a1c8394e3d921a226447d890903b21de24cec99d1c7a413e05793849c7b261c2d385950b4616741dc890f06ae4384827848d092e439c0998fb2933341c42d385950b4616741db899913be149c4f8841d015e22fc487920d058226724ccd071076e14b429089e7083a02bc45d890d058248344cc48efa1960edc1dc88eb11de14b429088f31cfe23a2477d0cb11d6225422c81d909ba0ed41db83b90abe210c8b691271c7a444c89190fb11de23848bfc62b087d45b686588eb112a076426e84590abe21243c88029002e0ed41dc916d2206125c0838fbca2db11a447080b911d611640ec83b707ca508406e48ef91d6152c1da83b707720f0c21388e51a0613ac46988ef158a1d44342873110a2145427c88e8a1971d9c982507182ae4d0a827c3b521960f94773471181921c427e7c44908293e4ea0991e301ea464a18dc31b0d220c140d991f09e6f1b2c95287470cda20e4aaf4f338cbe120a55fc321157d3cb642187d92a513c960ee93769e0f0d949e4460f8c1e4f22741c1dd267939ee23494b89ce30d6c9234e698c820b7a40fd34128c20ac2286c7430a1a394a231c81f08c5399e1228e63870e0a72729d4ef091139269ec841c9c6f0dd48274e1ba34e06626ddc7551b750f4e29783d29c1744ac2558fc69be7075429292829bdb3f2424b91249bcb0d6c9d64dbb89c60bea6d8c53103aa497a6cec08f081536363158bf69b175634a9d43338d9a0cca6b7c72923dd357e39386649aab140c2a34a278e9614c45134d518a4a) (ReplayFast.packedGroup 6 0xee427c44fb87e611dc23a44f9894212340838fae88ef13444a54475933a26a21fcc57312790fce2678312878f18744e4433393024bec4e74313876a0ee488943118052005c1dc831128ea23b2188c5a70b2a2f1a10ac1c10e8501fe49b8d03128900260048313062201fc0988215094e4382189c313066601fc0988978866700241dc94b0862700242c2831306661edc84d4333813e3fdc13c800a862716141dc800918250c461dc915d217908561dc8fcb09223f4a072c5b92a09002604f800b04c600942d183b9042a00240b8831104ba1f542bd8c35204609948364009842a002c03f82b5001208b41894009813e0ed41dc80092046039480640098b7200fc00495048627027c1dc8fe1209a16e461a85c12a090856177809f001601fc1168fe104fa414a07fc2ef01cb30d43e5880f130902d60aa834a8017002c04fc23300fd002e49f8215001602d404f80e5101608d403f409f80fe0ed41f0809e81cb08fc03f40b5801601fc05a82351fed02d6005807f076e02d411a90ac816b01f405a803900fe169c2ca81fb0f4a1eb43d8878d0136039409883290cf625e2072c07f001608b481f8ebf26f902d6005807f076a027e11a90a480170c2c5448313001602d42c08313042a0ee401f81ff0f4a1eb43c6809f0dca11d48748705227a1934897409fa30a162c2c382150a3e24fc1da83b901ca44041f0912108263d7c03e83f907f6027c04d83c7029a1b3c27f81d10eda20fc07f928081cb19340724313842a0edc86887b70f69002e1858a8900160ccc1f980b5007207a42dc81ff0f4a1eb48c287a30f1a0c4a1f9c215127e11dc2dc803f07e511de1da900d1e520f84209901a87e71b9410a893f08ea0ed488483e107e511d6a41885f1bc202d21f9d12908263d9a199c00b1d8a0c2c5448215127e01fc1da80b503d216e401f81ff0f4a1eb48c287a30f1a0c4c19990c90b9608b482143338b4e16541da83b906660f8433e883a86670ccc1e285c30792171c1dc83f509e215341f981950826151c8908e351e7e1f7c24a84f910a6275a1f9c5a70b2a0ee433e8c2086670ed47a8841321f10c4e10a851f127e0ed41dc807d013e026c1fd83f903a2113c066814d078a187c2159101102a125ca2940b5900e401a005c5f5205a17d400580b481cb169c2ca8e4f0cfa1edc87540b5877244ba005c0b501ca039c0058497007e15fc0ff87ab0fae1e643d291850bfa17d4762830b1512085428f893f076e0ee423a847707ee154475b83a5062617e43409547139e4bec47789810666276a189c3b5077206cc0f281dd098e22dc4e888e508b24a0a05ac5f500fe0ee405a812b16c102d601f857f03fe1e944118495042a1eac3eb8d431d6e0e9424b87991d8a0c2c54485f90d02551c2fd80b506261a0c4a240b59046350c2fa85890d120bd423c89db09f60fcc379876d110a02d445b45fb8f5246ec10a85451a8d17e62fc85fb0bea147c430885510d2212c37b928d1de23bdc29f894a9def27c48c788c9058e11b44fc4ef19de227c44648767058e27e2778c70321d13ade1858eb69d8b0c2c3a283a7247e24f275fc2bb1d6f24f49ee81e328b651a26a1c54f0a9a11e23ccc39507220c3a0b9c17303a21e62544c3551511085649f807f1d6e0ed41dc924f0922129425383bb077a44048988fcb1a8607fc3d287b1045a413402985cb042a0bb4177915b21113ade815803f0b720ed4883807f004a168c11a822d03fe42f482887a500a6172c38a87b1053e56e410a826105de423419c8a8921cd393e2d385950cfa25e2307cf070c1d36c69ee893c9adf4f741c34d478052005c1db86e5020e3f04a418fd49a8701fc1dc90b702623f2a5f7c7af1bd52a261d1939f1279201e01480170772493c6a38107032640aa3dbc029002e51d23dac3b70772445c24b8fc0860709f42d98a8885b31e1c3be806c80ff24fc2d38595076a0ee403f83e505b220ec2f5867a85b301fc1f283b528d20b6411890a50606432411390471c9e0ed401a8595002e45e4131921d051a3d4483280d1100d0c0e1aa83a3127a02ee3b283ac80ff0b6411383b71dee0ed477882d900fe165400b8eb7130a1ed48dd80bb0c76393c2d885f50c22098c8bc40bb876a3bc475b89850f6e1f5c2ca801728d208c476a91790b4e00a449b80bb0d220c0c48e82e9048a2f5216cc07f076a52f45f78d4305b20f9475b89850f621e940fd827d1c9d0b666a18237076a0b64a5e4d4384560ed4a5e85b917de01fc1db8d6f07ca43cc85289371a86080410b94690f5624743eb80ba9adf0ed47788ed5076a52f42dc8bef00fe56cc2ca859d077224dc1008d03042e1eac4a2891d0fae0f0c4a080bb08d217b205dc69f0bd60c4415e895080ff0ed400f859d07720bb46b794bd01763bc403f822104561c5c0b88ed5061a250428083c31902251203fc3b50b4e0bb401482e71ade52f405d8ec50b722fbc03f4d6f8b4e0bb401482e7044e08c46b740bb876a0f942d382ed00520b9ca3380bb1ade0b661da83b721e60ee46a194690d7a20ea05dc5b907720ed41f291010b4e0bb401482e72102039c0f783b721e600d400f859d044208ac38b8171214a0c3428089411a8608044a887a51902186c05d9313128901fe1dc8eff01ce19441db8ef7076a3bc40f485a31d6e080402987a50eda1ec42bd807f00fa)))) (q (q (ReplayFast.packedGroup 6 0xee42e391048627169c2ca86750a020c441da83b90cda125425589b907c20fac41d8fbb02663bba0f6d4ff00de169c2ca867506260f842a081ed077217e489a41ed803e0edc1dc81ed2246161a2fcc449084a169c2ca86750626108c1f085410622124487d83b5076e0ee42778949134d15062d385950cea007c1dc87df0a8226e40f393f713511506280866d13710c4e1da83b90626129424a910286270ed41dc910509224432037cfcf29fe169c2ca8675062601bc07e83b9062244c422483b70a823c0c09d8b5708320ee40ca8a8921c915061da83b9220a0f84028913701a716c406d920080df0ed42d385950cea0ee4189910507c20c448988165084a3f440c88f6300fa00e40998f0301a6014403743138a76150421285a70b2a19d424b861f0c4611cc2fc88e9076a26f418989a707c20fac7df81331de9187e22483b5076e108c7df8191083117e630f89c50bf2269a30fc449076a0edc1dc8949116e187c4e8462388920ed41db83b913821504474894913be22ec30fc45d17fd18764748477914e11744c544258b4e165433a83b729fe11dc1dc911b0922109424b8fc30326434c188911d026a2a2485744778a020ed41db83b908ee19b424a90f10b8f0f844dc447788ee169c2ca8675003e0ed41db83b9223643d424883e1084a151c2e1c7df0b8326a423981e688ef169c2ca8675003e14041da83b7077213c497d898f0cda43d41f081e6884b0edc1dc9119092a447a20bc7510ab90f1e18883b7222a447c2b3911c87631a1418686a685d7169c01482e7191d05c612e923a816f007c49c837711e9007e00f81e1016d007e00f88ce816f007c467894b076241c428085c30e8e1b342d38595016e19d41958311005200942d183b7077219b429684d524d611dc0b882eb04c2424c83a832d21de1bd40c78885082e212ca9843b18a3e14ec1d885010b860ed41dc894b078e1a0456143c789aa05c429d8425078e24ac311861d138223a44f144258a9619b43a386cd07260c4442943c789aa24f40b8866d0a3e1d1c3668311076a0edc1dc8619084a0f1c4a484470892070c2ae84cd108e2114394886f10d2555c37a830b06aa0eba1e3c6f7078e249a212c14f09aa24f40ef851f0d9a23a421283552669109633687470622491c37a81d9110a212c404855d258e109445944d58d9a076c73843b188ee170c280831109aa27441d889df12d615a608484a30ad113562e3894488ef0ed41dc8d030b8214042e187470d9a169c2ca80b70cea0e4c1db866d09aa27441d889df0ad211cc404911b220a21542138477138a23a44f544d58b86140433683b50772340c17687470d9a171c4e7814f0c3e0d7492386f503b621f40b887d92632135230fc31109de002a2e3c5011df2251a00fc01f0b8702dc4ad401f8a66169c2ca80b70cea1b34280874706be19b48b486f5110621bc188863502ca0cac00f859d0772171c930838707160e840b8861f0b860ecc11095a5125d187e188830b0d51171e0b286ce816f23bc05b44ff88da51a205bd469016e11b41fcc3b70a7e105205bc501062202dc1fc89df0ea213fc005890d117607643b684490aca211c43785c70c3d1db64ef86e50eda187e30f893c8edb0c4447c88ba8b8f14044ef875106220ed41dc84ef1a064cec4b444ff91760b040b882b712550fe605b894b0656169c2ca80250b460ed41db83b90a420fe42a2841d015e097c27f8ac50cf649a227fc3110016027c837902b04e244e21fcc5210a023be43a888e90da215341c98311076a0ee41fc83f311c2239468188d320d205c4466862310a2210c2ae844b11b90fe6290814f0da2140418885c71086211441c879709fe0fe40b8849725110fe62808ef911d22474280875107260c441fc858b0c4601fc92543f986221d441c986852496188c4a040b792a2251c05b894a821311cca8d40b793da02dc368854d072614041da83b707723be429088b70b121a140848851108647142248451129222ca084c61b0c3a22cc38b889a816f053c368839303b211743bc85010a9a0fe41889491109e210c0ec83b507721db43cc88510d021334084879f016e02e43bb47998c3618743bbc58b0e2e13523b6c3112922210c34288510c3a247416381708def186c31189308de73d8424a8f6a8d9f00a400b81068c9b07740cb461f83c631a22fec2c1127917ee2fd82b7124917ee16081708bf3112c22b89c88b8f1d44a2a45c38b4e00a43bb927f273d01fe1da83b90d061a1403f43b1876a0ee43418685076117062a7854d139d162e1da83b912ca340c4de4589876a0ee48f84587a5f6263a26ac3b50772247c681892887e70ed41dc86830d0a477a188c4cf0626161c267831109aa31342c483f289ab13541f9458989a626c22c3c4d11289135626984d5136d161624f848d217516060ee81970376050227dc9df25f6261a27cc29d05320dbc13044778c3618744e28717125d11d616382bf02e224f49ee893287e70fcc4e889a909c2275c79f846d13aa22dc1fcc2c7057e13e21f9c4dd13510c461f9831107f223942a0847487f30c4423b854109a62372188c31109aa0c441f983f889f305c449443f989c226a2188c3f3062213ec2c089d702ca13e41fc83650a7e276a2c0c4fb062216042c2893d06ca134c29f89b88b0b15cc28045818622059427cc029002e) (ReplayFast.packedGroup 6 0x42c0a585290da2152491841098b52009c244810912ce258429493ae8213555434489ab12ee042429484a310f5109646f88d12aaa236a1f9c91b276207cc9a081f50556053c39981bd003a070c2d480270a3612241fc841d11c6074448d81f303ea484c4e981f7055606f49d8873306a625fc9a089bb0046005404a80b104c6182c4ec82c7140a26520a7c91b276207cc9a081f524260aac05981b50e720c240fb81bd0e660d4c0e1872b0c3216a4013801d03e2008c00a851f07e6133c2b392cf0a6a12241fc847508ee109c04a80b104c60a5c1aa814f13b225fc471842513a5053e48d93b103e607d490982ab0e720c240fb81bd0e660d4c30c814f1306112c46a414f84c6154448d93b103e607d490982ab01661ce418486190726053c47889f712e227940e8814b087e1a2408586d10c7e48c20a7c91b27621ce418481f303ea484c0a788e713c210960e8860a829f21ec212814f107e23443ce93aa88ef231c45088a51172109445a44759396258c4dd897b084a26fa213c943084e234446a88e7084a23c2213c4271306112e4ae8989131a0e5434487492ab910fe4ac814b072607442a886cd0e922664442887d103606bc42884b32895109e0f881f522ca265c485891711ee1096344856887f31ce4ab643f3a31e104c2d4802703e2165c2d2859f03ea14d48b289970912552447f889711ee240c48384d32aa90f1e1329588877348cc80443b783e207d413743b58bd632821d7c75101410e9e25c8bd0874b0d3c1a58605285d0cce35886b90e850c968e783be86274a2c4768972862356cc161c3ed07d20f8c77641e780121b7437085de816f14a4299852f18c5027e1af8ba2805307540e981d114d5005e00481c30186031c0a28c570281002604f8009058e227a005c325188d002600b8db10742079c00580090586005c1dc896f1186320427689d513d6135c18989a0801702dc00b40098586169c01482e7002e1a7c188800900160ca483b43138e2e2722175c29126c50b0e00b85eb0586005c116878a8587005c9478321076a0ee468185a700520edc4da82c317fe4bec17442c380160ed41dc90a307ca3b4a136c689021107b6209819682e3079429f93668017005c6d8801702e217ac00b83110586098c276800a82e30bac38b83a7074a05c400b869f0772079c54281ed08ea2724640949f04d907b638b8171150a005c18883b9116622fc4618c81293e2ba445b81ed11450b0e18988990586230a189c0170d3e11d4160891485d7005c2f5914c84db0c444b789eb18e227520f6c7cd25f9079e2f5801682e3005c34f88af08ea02de2f589b4813f36c400b407f86b63cb2037c98519ae0392012c691060d007e1b883ae802f01fc18883b50772005c012800b09de340c037801f0a8a413c17588fa804b00942fd88ae804b098c0b2806f003e0edc2a28415004a09b41bc8938804b01fc03780250b4611bc38b8171087d005e0128017016e22540f38263016201bc03f88eb003e235c0f3831311ba1164280831118ea211c43783b5077207b4562809f22c50c4e1b985fc83db1ca4037801f11ae1b64280807f11d61d441f9831116821c220f3c07f062201bc00f88d70db2169c2ca83b50772002c4658ac506ee1ca4ae940b780fe0c440128017016e13bc005809f04c602c48b140b7a8d2079c1da83b90226133439887390e521a0468184af0c9211240f688f300de0c4c3848355016e140403f83110666530c160830d0b110cce16088be8627147c33381d30a021d4c03f83110b4e16542d1859d0d4a21d4425841712d6243c1b08b4483db01bc2d385950fa6098c05b806e83cf0ed41dc8113099a1cc4394806f0b4e1654ae3407f80de13fc1fc406f884a01fc4f884ff00fe0ee41db801f131e4bec4f381e713b611cc189806f076a07b41e190f683cf01fc21287df13e101fe212801f076e0ee403f852709f601fc28f87a128d101fe22585a70b2a19d403785010cda11dc2a087df03ce1b2c03f41e78626007c19983c303cd0cce1db83b9066501fe23b83110b4e165433a806f0a0219b42c383c70626150421387470aa21bd443e807f10a1161e7378e7d0ace390a2a0c311076a0ee441d84b5a21a159c87f444b889611de212894a88970d54225920f1279112e1b281e1119d1096188850100de256c2968417108e21bca7f87510d4a01fe03f850086271404189866d08962732189c4250625112e38b893511d2232415f89f8887f007c4c58921057e229a189c31300de007c2808311076e0ee44e6897d138a4bec29684171382211c421883110de20e421f858b0d0611cc0d4c4b5035249d221fc74706221a143524313862610964749468862713fc03785a70b2a19d400f8501076e0ee44e6897d0cda4bec89289c108e61f7c4de41ed80de169c2ca8675003e14041dc89b90b8219b4892406f8b4e165433a801f0626109403781ed07c2170a0f6c497003e0c441da83b910763efc09987df1dea0fac2e0406f83da01bc00f83b70772151c27892fb130e18744be844b03cd109618981ed00de109422485a70b2a19d400f83b5076e0ee48828423087e151c97d898712fa221c23b443f8a0215043a383b50626169c2ca8675077244141f084250846396c0378449003e0edc3ef81e7134e23744d4843f0d061864aae4541876a0c4c2d385950cea)) (q (ReplayFast.packedGroup 6 0x97a470ccb507ca3852463c30b118d237e32c856091bb010c083452397362e742918ba291b70bbc4c248d981fa04f246bc3e5006a4f9a46ac27123d9234e119813c91a30f8c1f28ca48917122c20548cfa84a0662466cafb15fa148c58148cb89c6136461648c9941a28242918a0a918f071c0dc8144917b09f4736473584a60e0a279c49109e64fd4253849b1a4622f472644f389e6147c39a872d0e0d13ce27985530aaa02dc46385210a4e2b62463c5550aa602dc56a852d15a5230e2de921c89e7154c2aa84f30a5a22ee2938bc289e722ec27985531186231c5e7855306fe2e72463c5530582291a461c5550a42291445d82c10a4213cc2aa8bc906fe2e6a460c5eb08dd038e2ab855501be038c2428e60917f1aec93d48bda81249ec35d84a51cc122ee45d84f30aa622f41c08afc917b22f429388bb0aa62f3a45ec8c1117713cc2aa852d0a422f241c08afa916f1af433c44f3916e13cc29685210aaa2f22279c8b709e622f429388c089e722ec45b851f037207040cd9409033a02bc2a98de31c66230420784f30de22cac14384a51aa6082473048bb916e22ec45f88c18aa615545e148bf8aa615642938c4f228e2a6245ec5530aae155462e847318c522ee29085550ab222e422993f0917314b454948b78a3e1cd4396870c916b34243628d2891670a0c32148b18d12546a457d3690f16456a44ec01d113a0aec15f894f25fe24ea456d3dd0a01229e36b94da914b1a3c36348a388d61d9c8cc48a1876a316244fc1bf036e503244dc5f9027d13465d384d11755018e031945c9133015c0cc48978122181c12e489583ba066a447c1dd24b6065a443c0c70055220e0ec924690c30c34ae7485584fa296a107c27b01a200cc10791b2859b16ec32b940684d309a4166947a907f019c015434386860e1a41dc5b327a5206e5988b95172e2df44f78b98834b1d4c15a830d0d0a069240ad39d08224bea1c7c38f29723a7a407c5ab10f217b2405c5d303e616ec35b919d29a2201e30285aa8bab175487e4009801234423f5c0091a6d1f7e00493488fab00245c047d38012315a3e5c00918511b7e00486de8f6f00248d6415f8012057a3dac00917c1106e004841a8f430024995479d80123d623ccc0091ee91e4e00494b28eef0024987477580124bda3b7c0092a3d1db60048aaa8e2f00244d146f780125162368c00926891b3e004946a8d87002496a46b180124ea2353c0092531188e00491e88c3f002491740578012015a30ec00924f11866004888e8c1f0024361460b801247f20d0c009034117f600491f28bf700248b845f9801245ba2efc00922e500ae004802a8b5700242d545c38b8645822e4c009073e307c8fd93648b8f0a9414c8a548b8709ec13e8f6c8b830034714423b8476106210ac1bf042916a63a68de48b4f0e8430745a586ee4c92168c1e305a1168e3a787748b3b166c496449d8aae12722cbc5bb1e41001613880048b2b1d5c5a3458b818e17222c4c62d0f25161e3b4876e8af3056c93245698eae306a175c08505d515260d68d1a8a8306b464d4519835a38fa27fc1ad1af513ee0d68dac89eb06b46cd44b3835a353a251c1ad19b511de0d68e4088eb06b470b4451835a38c2225c1ad1c8910fe0d68dfa885706b471c442580120a7c00e929087f314aca9540058b6600121f9c29129c10ad63a9933a8477107c29d840a816b07d40f882b5003a02d4228823b07e50ad605a842506ae114205ac1f703ea02d493e88a5056a0fe44ba42b588564cdc15a442b856a02d4906801d053e28c21fcc2bb00390ede3ae9326856b2d9415a844b04ce099421542b5816a4a4c15a801d16ca10fc47e42b584c607d40f88023002a02c45b883b703e207d45bb8fee816b07d405a845103e207cc1fc80b508a207c40fa82b507e756247f342b58542007205ac2b508a2098c37581f703ea0d8c1b383f3016a236215ac451003a1bac15a89a488a32d94225c425003a10fe15d8896885700740f881f303ea3f9c1508fde884f06b46ef44258dd624ea1fcd0371fbe09c4822430983be4c5a0a7c1132a7d0426155872b036a47ba00ec91b003a04241fc842708a610944604109913a246c084893b299e4ec2084c01d123610fc163832b074207c40fa8427084a04241aa8297029d042605c81d9021207c40f981f527620aac39c86190e6606f40e1830912da10ac185830d046e27cca4a953f1366135c4e9442b8eae0e443f78b0d29861fac28f84cf103610ac21483c107e2132c28d89d313c21a2408584f4887f246c16381f703e607d49d8921305561cccac28988884f04240f981f52426271a00ec01d123610944f493b1117a1cac16392e9133510960f981f524250fe600e891b021210941fc88bc884b007448d810908ba11544e143f988a222c21f9c8fd134a0d744ba414f9226267c1ab89888213032431b8c06803b078448d93b103ea07cc15581b5037a1ccc39593410b52009c01185a5003a102c29a85190aee13a4920401d92364ec40f9934103ea484c15580b3036a1ce418481c3037a1ccc39585a9004e00740a785770a36133c24483f9021222c446088a1116a30c4456410992364ec439581f503e60aac0da814f0af200749a08733037a522c2bb84cf0a3602cc39c830903ee0d4c30c83f30a9e10940e8810912c625ec4df83950d12) (q (ReplayFast.packedGroup 6 0x2f7a49dd3d70e521a542d589398c4e192249bd111148d24d62e082e68a27144c499c6030815144628882149263294c2298bdc925f3024531492d8dbe146a0f3c39b03ce071a0aec15d005524ae0e3870707360e1a494cb2116362c5426c8b16924f05740ac802a924b0fac42a4921805e35e248fcee507ca432248ec1b525a5246e1ce811103810aee0eb82c705760b045e98b3f1606246c650850118b22ec43a98bcf09c611649c7884710de24741d1891f18b22f3c5d884e329360ebc5c3491f8d02537248ec959294e0c2c1868b8729362f5434a86990492179c2d5491b858e17ac5e9434da8fa0d3248bc32909da07940888e010f1524561cf811303ba1d0c343813d00ee1e82489c7b717f116761eb859d282d243e92e8418921b4d8496292748a6f1d7429b85769217130c2828507038e0034a4549078eba14fc2bb413f8a6604fa481c1e5022631b247fc425056523f6030805d038123ee93b8e9f090d23e631188f782ee070247ac68f09d61b1a462c8c5092212947e848c5918a3f6a478c08d038123be366835f0c69077e0ef815506e2065a403c32902850c6e1cc831b0d6a170440346538cea23ac32986550c8a23b632381c691d74b7c33a40638b6607f2006c00d00c5202e006880a8bab00342ea4899801a2262407c00d101d0cce006833291cf0034a8145c9801a1722470c00d1b1523660068e1a8a1b003428648d1801a394a463c00d1e49002600680088c2f003430b48bf801a36ba45ec00d187122d60068c648813003420448af801a2de243cc00d12a91dde00694e28ee30034a2b4747801a42aa3a1c00d0eed1cfe006958c8e770034a77472d801a5342362c00d22911ad600695168c470034a39460f801a469a2edc00d28e1175e00691da8b83003499c4559801a4dda2abc00d0c4503ce00680f280af003402b4555801a2e82154c00d0551154e00691ae89e7003443c44d1801a175a247c00d0d691106006860e87bf00348ce43bd801a479216bc00d23190736006918a839700348c440e9801a03a20e3c00d0e85070600681cc827f1d1c93640e382961b3422040998f261b1a037c00d00c60f6a006c06f001a0b5c67d873f013100362ac813f00de038ca4a800d007216e40e08d1307c21b141df41c189e60f7ca0485b901c600e439f81c7077e1fe43d78deb23660a140e093151bd212346f141c78ab204fca4a800d07c20fa470241c18e7e502454e40e380de04fc0718cbb19c204cc67340e380de003409f8559292a038c68983e117d601bc09f823319f5038e09f813301c60b5c04c40e3827e04cc27983df0aaa154c0c885470dca1564a4a800d01c606e61f48bea81c700fc0068e6d1c3e381445e83e1237d026603788ef091a3562037c06f094212ac24b809905ae22fc6b440999cea4fd4726406f801a04fc2ab855917d60f841f493931c0a22fc2558e14801b003404c8d1d00de22fc2558e4681331cfc037400d80de04fc09d873f117e003424785590aae4e4c26883bd24f6026470a84ab1a25026609f85570aaa15640dc8dd924c633d469c80e30132176c2428dc30b4200840f7822d0816364471785cb00a60bbc03e8770837304fc2ab85550ab212ac24a88b51976348c47885db090a07bc2d080df004208b42058d011a32014c177807d0b8101be268806f11a239d2037c5590aae04fc9c984d11c0a072c0e381b9038216ec3968d290e76373c119822d1ab2361445788ed00dd1cee098813e8e5b13449fa84971c990b5e119813e801b134400685530aae13bc09f8beb118d0036268813f09e6154c0dc81c1001a0c2c09d8131064e22d471d8bab172a123c8f58ce706aa05a40cb8ab4801b04fc396873b11b21b1c099800d092e125469c400d827e1cec39688d90d8e04cc2ac8557272613442aa88e10132121424180df0042192c2d0822d08160b5c69c88b51a2634744788d011a32123c0f782ef00a632ec714803900190b5e2ac8557027e4e4c01e84ab1c2a391c6ec8dc31b2238bc24781ef05de014c67a82d7001b01f400648e19cc212ac69148d989a24fd42ab85550d7639345d384731751231e1198d5889a3231c1f184d0918f04fc2ac949511ce123447a47a386ca2c3239fc133027d0f9e2e587a2827f154c2ab813f135e231a09fc13f11b25024475413f8e7e0f9c09f830b24ae2c94a0488e107ca50ca39fcbeb0e7d0f9e39f88bf07cd236609f830b24ad231e463813e8e7f04fc18581c70372051409f830b038e06e446c88f70e7e23bc35d84951ad123de39f85530e762c9447b8cfb28122b1247bc13f061650c247ad3f51bfd23a657991eb15f91b163fc87af04f637aa09fc13f0d8a23a2247c4f308260f7a09fc13f091d234624a84ab1c9a5024694448f8e7e35641f3c8d117d504fe47483e711a204fc65a85530aae1af459a413f838e06e409f9409091e327a479c14d1be523c62ab85551a0d23be6a9940919f5239e250849f1a721234a048e6087cf0f9c268c5530aae13421f3c3e711cd23a60e381b911b2072c0e385530aae06e40e088e91b9e13bc68494091b9a1aec24a8dd891db0bbc6da473f84621cfc0e581c70e5a06e411391ef0562051493d85eb146123ae65a8495193d23a60e381b9099e0512468cb2511a2239c70246c58aa6155c36284ee91cf2c941f68c9291cb0a2452d48e38042) (ReplayFast.packedGroup 6 0x3c98685710ab202c206cc26708364d04131899b00b20ee40428279053e26548ca848f29aa03641408fdf1d4e3ffc2d884b1a6fa4f843dc40d984c60164133841b268226548ca81b5266a266c1dc8085091e08dc18594d50bd6112413c829f1fc63ac401a804f202220049be87b90f0201c416080d9180212c42368bfc891f06f44cb93648837098c4cd83b9010a09e4133839f016a0a8c1528557133e106c24785c91d4e0fb41f289731ffe0e9c4c4448f8836098c133839f13360ee41518557133e0a940428279016a0a042e48eb107da0f944b99011074e125c813441b84f2106c13180b504ce266c1dc808505460a942e48ea70846016480485b1073e155c4cf803d08d20efca5c87f91ffe1e0ca1c441b8846106c1158c5488370a0413c822b08363fea211c263131d106e1d18b9480b3266c1dc808504f2099c05a82631352108c020805926824d940f08a850c5a465432494c1083606f40da81c3292a123c0c885e70bc208d435f893b09de045c2ba892f1339161e00d841a80b3266c21180410772021413380b504c60a8c1528058884726a44cd83b9010a09e41338263134a4d044c6862d26e219242c389a329aa1d6c2f385e113162054753842301b629ca4c6c267268209e4131898d13560a041f58ea6935709e41f58eb0935309e48018281203d26961dc827904ce0a944d286492982161c3ad89a313163a9c80180db14f6298c10b822b14a60c347f9498b85023ac480f80db1315268e13c89a2934f16c423191fe934b09e44d185d304c6099c4cd83b9010a29b410b822b07560eb491a81b10e4e1d9405885ed002616442c994f9288d268e4d182811d4e0fac80149a39d620fac80f49a1837a06d40cd497384f240b414090068317062c0bf81c0902b181c20588150a1e181c91b881526160d3a1dcc27912e60ee24cfc2791ef60a047b84557810a155c96b499d9ede12ac7fe4815810a181c91b88150815266e13c948893331254793498b94fa0d8c531427984fa09e4132906104f63d3c133826317d626649a0898b1dd20f941f583ed219a436c87485d107b65354a659541001e4c3423791910ae215624c5d495219a0f841f190db21d2104c099898b21d92666042839f016a0a8c15285c91dd2174c04283e507da433487483a72996438c2a984971f69265e209848e932b46e453645c98082016602c936503ba17222abc0850aa6060c0308556931f1bac536498d94da483c542497b83ba1a1a1e3c39f054a174c1e3497985c216aa44ad0c707ca3b82247c041036a1094081819a878f17b418bc79308810bf602093650bf2231a135c8a90561099e13183c7062e123c1338399266a1da499b81b1291209acab1942f010a09648c883bd074a004c17e893484d70c5c4b983170771099e1358281062e0f1ca44826304ce3fbca1782351d62021412c848f2a6e16641f283eb07da404480f8895205909ae18b83c72912098c804826b1fce50bc11a8ea7010a096424795370b320f941f583ed1ffe400c80388958c8e22541de448f862e0f1c131948912f2099c1408fef1ac2123a4bcc31729120f1c1318d45201209ac7f3848faac650bc2cc85910c0a123c2f6497384ce0a047f74423a002108c7ff44c189820f6218bc27b04fa099413c83c704c641846f78f4f2ac650bc04285990b22181412c848f0bda08d477489732a6e0c5c99a8769266e06c48c883a5002624d24b9c59907d6436c32383bd07da0f9487490cd112b12fc23483d6878f0f1c4bc8263112a08dc2e9897b291250bc2c8898304c60f1c4bc8895046e25eca44808504b250bc7538a332a6e0fac8018647077a0fb41f2900712e63ffa4bdc2630ba609f413d8f4f1dd250bc2c8897b130731541d687650bd925ee131808504b250bc519953707d6436c32383bd07da0f9487490cd12e712fc5e8489584c60f1c4bc8973273e28cca9b897b285e02142cc825926ca05544c1841308d252347ff83e3200e04cc44a498384c60f1c4bd808504b24d940aa83a5008225cc4bc80b52006260c03a813300563dc407c8989892e40124c1d39f2a6e25cc4bc83e9200d25eea44897384c60f1c4bc897304fa4e7c5199537130650bc04285eb0b3216449b28baf12f62624209846921da523486683e321d204cc4c5c4a71f692626020808504fa258486d8b730582261e22c8b9c92f7010402c897a930725e4a75497ba85e02142cc897b04b10f1e4bc83c7077126069b88350878f25e41e3497f89a208824bec137024e07024bdc0b5005608840ac82db07490ade15b8b3092f34e7c4b983a32a7925ce4b9827905023fea4bbc7a1038125d6076802a92e73fcc13e909c92e3504c1728115004925be2fe870692db1b7c499496b913a02c44b4c5f92385259e5298a7b061a298a4b2c2db04ae00aa4a8caef120a2bca4a5ca1714260c34510493d92962542498c2ad146524be542830b18aa24f45b98459184a24c4186892e92c71b7c28a4961913a17ec183895912bb1ca439c864892b7043407d495982220092431c86303f5009601283070b9e17b24aac2331cc50aee52682bb1745252e4aa894b16252556aba844f163d254650d8a1c929f1cdc28d494b88a62c5a4a4c5b72909251e2d985b71fb9251665092ba9287177c2634941806e36da0bac5f502e924fe047808b0c1d24f65f28b73120a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc0e382272a6e12fc74f89ef056f2dcc16082b684cb016413189d08347130c0e3418984c6068a070c5eb0bce0384116823525fe28d4435807512fe098c02c8127146a21ac0c78195031254dc02094c5046601a404a823d13c225f439f89610f8202cc4e99175082a225c5b9826492ff01640c78041046a2274052896890d754dc131805900825314119809526ca4644040886b1fda138c4e989738ece0794a87486b826608f44be40e1a5fe03821c4c6090b5505f68cd886b12e503864e5846d01c229bc4e585eb146a54dc04a8263115201644e984e31fda05f4197823d04160d3609a823682fb138c32384490bce178444e8355069a06240c7817d1626247418594c307121cc43ce8a608713071c34089ff14790d3632385e70bc22274209840f067e18242d5872d0b8247641a68a08867f179c2f087310f3a26dc1c440e1939611b44e5864704c617ac4548a5f00b20bac0e386811ae60ce419f832b010a50d45378449146a54dc1aa89d309c625fc0c4819506f22a440708b13123a0c2c4ff94c3147925fe2f595371396191c13188a914be016417581c71ae60cfc53791912336003cac5923d142622fc11b897f15871a6c2774a09882647641c449cb8bd628d4a9b82631152179c44e805926e21924394872f0ece1d6c4e984e314122c547f68ac3071a06540c7817d014a02ac58985f9123a0c741c2834d239a2b144e58414962b17ac13188a90c921d6c02c8897071a065420a4b13923622fc539ca73046d2b0e0ee838c955b06244c84aab808a050a54bc5b50b7216c481a47478b761bec3a349a586a61b744d24a918b7619de3968676951312847ed4a87938a3a2253ec52f166d29de611921d046d29ce2e986c494df179c5044a61936e0e1252bce8f07ca3d4252ac2eb010a2ab430b4a4f873e2c0431b82eb0c2d286e1528236942752f413e8ef28e571ce439586c68dc31b7437087ca941b35348d84a09a43a01624fcc5d12a1126de1cd81c7077a26da4a4cefb04fa52ea254c73d038a132a1d6c6090f6d068e454805913a21922070c3ad095244f4816908f129203840d144a984fa40bc254902a93ef1b741a949f387da0fa476849f1a1660fac76a49e58e6227924e2c3e5138a0f94543827d1ea527be400828313db3b641f290a893d70f84806496ba86a25aa4f0c041024e04dc23489e093d354dc51a84e313a5279e25d80fa93b718144ed49e58c121a624f1c419083e10142a3426593c6416c1328ffa93c709f47f249e1a98a23824efd1b117a1276e1a0825a93b31cec92049d7827204d40cc49d5880645ea4e9d52305824b2a4e8c75b07190ae615c8b3a939f32448d149cd8e5a48624e5c00d038210ec47049c9801a0f724e3c0210195271613d94de8a2f1a1428b49958dfa26524e1d3cd036a54bc2cc86c4860b1cc419e83048b0f00642c349c184c60e0a4dfc7590d6926f625c9598937712ac89f48c5894e23124dcc8c5095649aa4dbc6dd0b55161e00785868d2f31bc34b85aa8b2b1654a538843061a1f6452792e314ad26d65318967298629da4d9ca97152229bc53092e3241616524d5c05906aa26ac1608bfd180630045fd86cb110526ae4b38a771356298a4d8cc4b09dd26be51f82c1172926ae8f588b98a4222e24d4d2f306a6269637085aa93473d541f28e92933f140ca0b499da82e14e420f499b892e12ac7b149979e36125478b49958e06071a4c7c195232126366aa8418931706546924989894e12ac861492f894a3e8a46cc5d507b522567de83e51d411a6634c86950b5521fe14f801d073e094419f85f903811ee62378a8514b9099e33c82670b85108e36f815f0a350ee630181c6875b3f5413e8f7685fb31bc92e4281882649a213fcf191e1e0a0c7bd427983ba2362133d4f317a60b1452640d9867e0e0a038c89507d60f8476e405980b2098c4c4807122be16f41198227046245e4999800f0022004c12e85990c0a036417e826707ca21fc497923d07ba10d474f925b0771099e03880590462108c62a953681b3098c038898922be01642de9179002209641cd825d0c0a1664a80800f04620364119828104fe0e8c748826707d60fb41f28f5b1ece3d4c16b83dd0c8e12fc0e342678dd62e52038c98904c6016414f83ad0b7a08cc113917926660bf49a08279001e00b491e804f125e0f949be87b90f0250e403882671e250eb64c4826300b20a0413f898b01b20e8c2de8233044e45e47489341075a003c91e8f5307ca2e524c5c23100b1262602c826312a521fe02c823305fa0fac43f4973816200648cd83da8e1b1e74386492fa19a0a0c7a348159d960f9484b48019d160f9479e45c9a1320fac76545759d720fac82b448f8112032a20dc123025e07021d6c3ab075a06d499840d3809e034a1dcd47904ba0d3c2d082e685fb3ba41418e8c84d709ac7a442799e620a0c822426b81ae034477042678506034477440d981b20a0413f8f4281b33cec141909c80b302d4131826704f2266c1dc808500b2106c247828101b20bf475340d984c6099c13c805908360364247828126820fb41f289731ffe53542e883d708de5504273826a891f099c20d8263133601641dc808504f202d42ba8eb105fb123c17e95188aeb098c133827913360ee40428059083603649a083ed07ca25cc80894d50ba248f423795412996) (ReplayFast.packedGroup 6 0x22aeada8019115525e61268979069d027e04f8b888d9f1d0436749ab8b42181419f81c6934f177c26443898c3a0e222adc55b09ba2cd24c5cab5172a0d945d8497f81e623424b5cb09061a2c1a1d7d26f075d259e3ce81c692c352e42e88e9f07ad257e85990a51fee256e1f08a5a8d2f1a5c0e348a9960622a4579494f902a1bbc25b49498e5a4f1a476c8ed162e138459448ed89ba137c58d48a986ca2a821d6c7310759225686b83e3218d134619784d0912706fc4a745fb8376024c2fd488b95660d8c56042d385a608f2435c2e728fd1c5e34989b6890312048c946cf8e2e00ac07986ce8f731e4c0f347358736070233ac4eb2b31175e02286228b87129c4dd42858a422b52139c3eb134d09be1378c2704e60a147f745958b1e4a5a285c40b0a16107a2c4caab0ed9118e23192068b0f17e401580e902811306302825a87e70fa44f543d39d163a941448ed8869b003426081c0867f173c34e42b9803248f215bc3eb2b450a0e1f08bea84cf2474155426583c6516a0e7c69925f105f6099834c81c30234a5a405984c603840be826527ba29b414181cf00b213ac27687b901924d042a1822d150d016614181cf01c2098c13293dd14da05f48b18059268208b41f68e8880b30a0c0e7826527ba038402c82630f72079448381e10719073e1418265065217a40be80e1113a01641318233044e4ccc13381cf2682247435d86b309da1ccc318861f055611bc20c8091081648dc20f833917c50a0e13283290bd205f41cf80e100b2098c90e8283149e13b42378a8520d60bac52a8617046e52dc153897c8507098c02c817d04ca17a4194921d01c24f745368283045a08644039435010a307c580946114250a0e11b94ab008225aa13fc98d083d09ee29a92ea84cf16f411993330285099613280e125ea4932132c26302fa22a4132822b056203149a0923d01c20c8c11a823104c611bc542894914d9099613d92e90ebe099413f80e104cd09fe13d8263115205f4070805904fe08b402082ad04520fca13fc26300b222a40be8c1f286a09ec13ec1e3132109ee070924c84cb098c454817d039f16f411982272666069648e82b082fb0ae4070c0e11c7a03840be8263046617ac2f085e7045a08d40d29195036a0164a5b9341039e099427780770266109413f81991896151433a84ab0b850996070817d0bd617842f3822d046a3c8c9a091952426227403b842504ca094c4d885aa84cb270402c41cf81c205f411985eb0bc2179c11682351e4606949c09341232a55048b181cf038606d411a822d060201dc35f80ed0849073e06081c3036a098c4548587113a1afc3e9911316e60b044af41a580b2098c909919501824d8c9a09541038622a42c3839f113a34944c594350082002421281a5082a191c0e3826300b222a42c3889d1a4a0024a5b8ac304c622a41cf889d09de1ddc3db84bb04a60b944ad41a5936249720bec0e11c7a4bfc0be41898ea249c49c7417d81c217840be8189046208ac8ca93412a822a1c4d74189831205f407081cf123a16240d241cf81c20e7c2f3889d00b2098c091812f2666459411b821905461d0c06c841a834b17ac2f380e102fa062448e925b2546098c45482b1044e3a240d28647073e227402c84ef12f60cfc0e387350f6d06969c08a5d01b62dca0c4c17d01c2098c2f588a90bce178444e805904ca4ccc8b29163031208ac8ca934101820314aa086a7071a0e0c3ad8253136e1edc5438b34831305f413185e701c2099499991631d1217ac9c08237042e0fb44b382c11802137c5fe417d81c20e7c13185eb1152179c2f0889d00b2307ca1a826502fa08ac90982eb0312191c0e3841309de31bc3db867b04a647641c2418980b2484c9a091952a82098c454889d0c921ca43ad838d070a065412985ab268213bc562847b282e10520bec0e104c601642f588a9183e50d41328a6f0bce178411b891d0416085c951805904c622a460f9435155a016417582631152307ca1a925b099e0e7c44e8355031211243238413081e05f40e3892d0d0206944d589b50e0e0b043338c01158e222c5fe41a5873e098c454805905d6191c0e386810826112460f80b1002608e42679435012a22741aa84ef132223443db81cf04a6282433381a500b20d54160827b05062b2c6078f790a5209f4865889485071d445668bf314f909ee13d8c1517d2303c3528e0725c509ee9c7884710de1a945668bf307a506964d981a50b2a2b2444941a594b206945354265828608ac8ca81b503861afa070c2630bd622a497f8c5901c2099411a822d0bd6098c11989e922c645949c081370266049c02c827b117a0ce493b82b684cb175c0f085d703ba098c07082651d124bfca9b85eb115217844f4916311da04a409a805904c645944ed89c504f622f44358155139109ee11e827b050635822ebc2630bd622a462c85eb25fe28d4a9b8263115201644e988ed06160e341c1875b0bae192434084490fd327fc3f49533140123b607082650bd64bfc4f4916304c63a24a9b88a9046e13bc1319165279a01644ed886b938a0fac25f88ed14b9099607082630bd622a42f382312666496c0a1826503ba06643e0876729f51f060ee899084cb098c2f588a918b2098c11885e7266617ac0a184ef04c6016411885e7266622042f588a9113a4bfc070814304ca)) (q (ReplayFast.packedGroup 6 0x81462b80bf0bc216f4132889d0b9226044ae93710c921d9c20f9215020e03b44f1498196e6358c2de826b12a64dc459845c984ca22745b38aab147e27cc2e489f1051a0e1c097839b18ba50dc4d24891994208dc4c5820518ae02fc2f085bd0286496c48e8881112224740a184cf1102496c6b18265113a280c61a8b7313020d54146838712ba19244d287450ece4734ac889b113d20f0456249e988b2076417d80d113363c524c0cb731ac6227413583a312a62acc9b8897913020d3c0e8824b2b2224d42fc802b0e8a1d9c03389eb0782116417d80d11eb627a47ae4a03913a2d9c5558a030b920a341c389a5239a56445ab4a039406294c5318a2b14f5313600681c100de030c0154b75801a0704044802a931702fc02c8c57189e2d9c508489192f618a65d784ee84d709ac06b80db1d1910de02c94d2817f2244057898b04ca02fc4488c57046e30d4147921316e60a4c2f085bd194219246b1876716ea4d544a984370c524104687907a96eb4dc41498047166325e4083498b84ca02fc4488c57046e30d4147921316e60a4c44e925b189a260465086491ac61d9c21b89530cf2284a4a9c3a3013f027c9e4443781b6116421b8b390c520a8475a45758eb61c32069cae3061a2b7a05fc237008e09944488293051e4dc406980bf0eb61d9c4c5857512a602bc9b882651316034c55589eb22ee116485884952409254e9098265113a496c6268981155627ac2d3845916ea2cc2448c953046d034e2e480d28d331a644484c5d837a188a62bc95d1121313e97f8950989b02a405185f9249123c604488f0986b30d42804c399862451261acb7f061a2e525c0c5551701018e30991d500c530c600994a0985b0f841f58ea898533eb424b90d4907f107c41f8418984f02ac05285f8984b048c39f92d68ee303b43b84c1ba3563d02532c67912921b9463e8ccd191637546ca85b101a2299213bcec704ed1c3644e870c817f484c05f4b6396c6192260ac79d23b1301e5a08c071da92e9e1f08e9a930f261c51e468d8d1a2e9a607d24116ad07b60f6819a82371b7c4b6954a818f046c0634c0987c23bd2474d1c1119a23a24d9c63b1365301e1f290a496c74664a3240c7818e2d8a3ddc2630c7642fc11b828f20b232ac3dd8bdb881e42b24c5c0d3133a4dd44c54aab97b628f24c5c98b01a524be4c4892f1f4d26ce02c8ed5217e3d0484d80d113662aac20690bc84d318ec76a90bf1e8208dc068828d04d1300e8de83be8bf7070c2fd4c018db20e0a38bc89d27b21c5c92e4277a18a417476d82771e890bf69ef82fc97ff181c048896d0d2d27e65f58ff88b0b1614a5849c593f216ac3db89c497fb1cec2414bfb849a16aa069d09920763b2c069909c97e742cc06d82b697d302b40254be58c5a1f7a5f1d20305f120fe1ff85468127019c5f180930dee20fa5f1c24f0055124e77f8f0509263c225f0ca5b1fed2f7e52d8ff2968f2d1c1ef4a5f83ea2d922a9c1f5008a021452f85f90aa52f760da9272867f16ac19f83b894fb17444e4425584aa0aca31cc1c70bb618e2310c62114f9144628881c0978f176c2d54bc38d320c1a5d0c63717412e9e34783dc974303241594b81a65216aa5bcc1c70baa1a725bbc49f09423e9a5b8c6010c0a0f7a5b2c6b70d5e1104396856096c314ac5474b478caa1be42b04b4187da0f8c7664b3b81e20ba2142c0b70a5a0a1258ad39d1629142620f84190a1224ca4ced3b5176109fe11d827e84df2dc4137418d933a10620c0c18d0302070259bc15f0a3905660ac89a893cb1ce44f249bb805603c607889ba937310542228d9c918b23144dc4b2997622e2c16f8ab4964b181414c4b219cce0a624bfc37d05391446288897e8e6b570c32c80f581ea03c439a82e4962b51bc1c34b1385320a741bb93d895ab225c1b793d8877317fc1dc430986f60c22566c93328ca1ad2564c50309092b1e52d902086cf09141c3436186ce0d845d144a989521a5a1a2d2a7068a2102487c5990b22243a556c24d02c52aae378816d28912a2602d948a933f10644cf841e84f709ec20f49c3892244c23bac6990ee91dee3e4877b1ad916762cd859c8aaf4f342ab41e78ec2079a4b2c1f512c9005e0da80168f6b02d43da474383ba1d0a4c7c291131d235615189c28ea716cc46a43b18ea60ec23efd3b10fbd1f562c887d4941f016450746b1913a1ac230cc89d0c310b2602c82c8950f0a3c9c14a7d83aa48aa36dc455255915e636d857889a3082c2684a6f8a9e4c82525c035149509de2fb827694db05646e842cb80b20b2a42cc03310b11eee2d887ba94d714a479b4a6188ae36ea108c2890421297607b954494b30d7c9804a5580b252924bcc15912f1293e24d8a4e93c7263433289e30b550e2644e8388949f127c5444a35891a12847cf490f8b42243a509d0dd09563eb2504cf9d095642d2285c50b083128063b38a7493df402c80d49eb979e2e741b28aba93d31bbc5d142158c8a191c10a49e1853209844edc29906720a724e9c61d0d690c06180830703ee1a623bad5650ee9274685383e51dad272e88683e51e1509a6655826920b126ce4d991c9217d271639d84c893830ddc1304979816a25e41a849bb81ea07024dacdb722a6472a4d9cf41217e42b42d880390c22454c6db49b1973a2e0c2808a2b157526be1718c4b05c9) (q (ReplayFast.packedGroup 6 0x1c5e9aa91670cc24dd21a4c1c106922cea364c6d71e6512b625686c88cbb1cec92246098cba1822364d02520651976252849b138518a6290852d179112de0ee84b68c1341cc24f848d2269172656c852715a512de0cf9239284512b625284912051124e5e78abb06be2e3207ac0f505cd0ad6353924884ef300c308426d8f9a09b2134c605068e238c45a40938bd6024a132c6df0a3906260978c248237266c4cb40bf820604140bd84250835024e0498baf0236133c0498629017e0994322864704d213bc74f80af03120a6414d85bd02f2064c1c085e104ee22045b9867908d2107415a8493094a33a40688ca6892733c40688cb0856b2dcc61a81dd113a1a1c045896d038e1a042494277812609a4314811b015e062414d83810cf217840c981790246041408181dd113a18ec13b82b5189a0bf625b84a513a10ad66e984a51bad06263148189051a08da0c4c0bf0c52024c134811b09de02bc74f810502062f9409180fd04ca19143238449053a16f42f08717083a05ec17e8c351102147c5b981d9099e157c423886f105620140ee853b0a8a19e40c4873d056a133423884ad0aab53cc15d42b596e6133c1e083ef0a02034424986a119e106265b9889d16ea234426686810a020624a798ba3056a2e1a249c501057619b40c4446b81a252a217ec11b017e024c13484ef113a191c3228629015e0a742de85e102f6155409181050206077413285450cf20bf423584b9189a372c24a8dd688d709944f6894f05750bf64ce865d147d09a63e080928237024c5d780930c5222740a1810503ba05142fc80a3017e19146fb8647129247d408189d922ae2f748ca921b14fa08dc132811b0536064c2c28c3516e622042ad8a5701a2124a08dc449051a0244223811b16e622042ad881a82371b244d940938c5208dc1028093023650dc93b411b817e191462c80930c5202fc11b820504ca046c134917705fa29dc27791770bc2179c322889d020e03ac07689a9070e1e743bb889d075a10741c492150cc90bf62f3829b09de048c322889d08d2103c44883ad099909a605f826504d2046c90980930c5237dc90d846b05fa17245b9844908d2206a2e4c88116e630d42f085e70c8a191c44e8113138a16848b389a5070e1e7427986090d0210348ec86670312140217ecc350bc2179c3228647113a155417e85c9123e1eec4a942fd8536191417e446b88d630d2440c501173a0c345c1446b88d62dca3ddc949130111ae56d84e30a0109a623584ef023618a405f88810f7609a414d488188d602fc2e486c996822cd2235c11b012602fc11b8629040a17842f382650c8a191c44e846b14ee45dc08380eb01da26a41c3879d0d921dde3bb85ab022e10b462547778b424f1c20691d88d9317842f3889d07120eb4532866488d7024c31480bf046e08142f38645113a0a6c23587bb22ee11a42078891075a2b12235c29b0c8a133c17ec9eb2802488a08dc11b09de02fc08d82370c520a3404982050bc2179c3228647113a37dc90d8bdd135615548ca942d04c1046e05f82370c520a341478093040a17842f386450c8e22748bb8107004203ac235811b05fa1c5c9a0896c82372274234841d0236539232ececb01a23cea235c5e10bce191c44e8981278e11a462540938286262c049433f8ea2524c19ec7510d49024e05f80931102050c11b85e10bce18a413286450c8e227419e83870f3a25248ec8567012602fc13286470c8a18a42f385e1046e0cf41c3889d0f3a050c44081c71292476414684ef113a10341d6433d851a220492d889d06ee26dc4d2833d139a19748e68389081a2312049c1431316278c44e80bf0c8e191431485e70bc2496c2aa8143110225244c0891d232a09944f48093049e13bc5b984cf089211aa127c1130eed024e05f82650c8e19140a18881129222742f385e1130218a492d855513c6239c4f4891d232a08dc10285ab0d920cfc14d824f0c0e18144d585f90126279c0e3433f950e0cfa364c26516e6050c2678449262211ae235881a867f22744c08953113a2dcc26784490d920cfc223881b8a022f6440d46c9899e26c45b9889d130227ac0e386c90a02220c15d49eb913a103c1d649e993d226742d389ed129e2e8a4f4cf970956427a4f1c0bf0c8e19142f385e1110225240a194cb027a079444086470c8a22744c085c9097e12e40e386df0a8e23122aac55517f62e02448d1e1247918a64f1889124b6220448e897b0c52050a448c89113c750fc11b489182862244132805912a2262e74f937b03ca13ba448c0bf08da02fc11b85bd266624748ca88810bc2485caa182650c8a191c44e843711220e0c4db80bf11021914323894909de12ec5ab48918bc219143238949113a191c4c0805904ca19142348890930317f43844891913a260444889ed129e2c2a4c0cccd191637546eb8dc501a21bbc511489187ae48f425f80190236071a2e4c46905f102fe11b85e1017e262c62b8205194222442e4810317ca278c6718265186a040c0ee889d12ba0a6c324872f0ece27a4091898093d3486c18891f514f9278e44885c9017e338c05f8b671316328411b88910b9208140818be503ba315c2f08a3f13e627c40918b67147e27cc4f8889d12ba0a6c3248767130326049ec841893031cbc8a78155239a313456245c99122262c6508d63046e) (ReplayFast.packedGroup 6 0x36f414f822b045a08640ff90791d921eac3d483a3124a34043eb91bb05962fac843863f0c7a0f94841830f062a2d443428853210a1ba4a414d0180b2011c4178ff085b3040c61841a5834a4252133c9412109069606880471fe2016401991b30f5a1e043c68d80808f011c0d2826305260a3484a8f3920aa08cc764802f01a24f8c3c2918305aa34020d2c047034a230c79c41a5846200e411985bd287e089c76491791f2a40e4008805914aa034478e877f0f12026c9f1807d20aa421430381a504b9011e118939f008e41fc118907900b2361a023c231273e0b6479c8743051e089c2de8233008e28c4118833b04cd0b6616c82331d91340e099909085b30b64680c22720710b6684a802f04c641fc068804f056e421c16c809d1b6e05b4842840d2125034e0698a20811f023c4be4cfb8bee17d48334cf5a3c6340c4d743338b761aec5e3929a8343071c1998957034133c64ab867b0342195c4d34ce980fa520c8a9932c99cf2e249708b9a8dab1b549834ce1816a1d642f185e913011c36386914099b7040ca43470d8b760e0405a870d0eb2178c2fe936c8e1b1c349b94cd78ce21f2a48cc729123133365ce8b8914ee2e6c3bc8b98978f1bfc37c872d178d1c363ad83810a8a1c323a1c2310e8525be2cc859112ae25ba070d44701c132ee38386d38daa1b4c3e540e181c2066265ac467282d32c63e6841a8ea725846814037806e35d4a134005800a1d4a653d3d122a647b228dc4cb098e1ca4398851b11a132960218140993f4d042374c9b8b76071c3ce8676992747349ce935e906b4d04a6a48098bd628ca0d4c875106a20240d44c91845a4d02645c4671e7d18e61dc863898fb15141c1466f8b6e19ba63ac3e317d523ae2dd88ea98e3457485c848d21792d462e88b508347191c32281a298db19b4ab0951498d317ac2ad84cf12e5156e2ad8b348e87089c11980928aaf0a8c2ab425f83ea17e412f415d8246041408181dd03ea097c00c80890e860572463c6f10c29097e12f825d084a231a632c5430e212c5e35d8652960b15140cf445d9632286422e8b1695bf2b7cab88b0480ab01540654c5d8a8a1c3a62dc7291abd2ea65d58ab5172a35445d4471b8e36555a62bc8c50ace0c4a627c4130e1d1a7645389330e0d196e26185d90cb61a7261ec5450339304e35d9372839705e40e54a8789c214023ddca870f7528d651a8c12986f138428b4c2d8ac21be41ef45d58baa0f72612c223051e0aaa601cb1308392c7678683e5221d2c2661b91b0954f53cc5814aa5954a14bc2968aa6960f141c20a4aa3960e2c2458d8aa30a2e2c72600c1f300ca00aa552cb2b0a662a920aec12303ea03a420d815d11792fee105832f26f6496c3624bd98e0e30043874baf9d3e1e2c2774b818f6e13325bac3e51f712d7e9df8310939b27342804905920a2e12454c11302810d861b088a8891703dc047850f09152bae4db877091d301644744a238e961592510c05915d5222e10b934086c30d84445493594aa28cc1cf81c68f73227401587b901610b8e1718934942b01649f744d5942a287450b8a2309aa2882262d4c315f912a63db84c509512d4e2a5854f0aa230f23c9cefd01a23d72204c7eb0f2610224bcc02112f2098253bca7717392d2678280d11ec922ee77380d11e99123e151848e8c5318a445d8bce8f731e8407d45e58bca1ee2599cc2d2975056635d93c6817f0e7c05f4027804e0562240c15b09010956060825494df0dcc68548d5837a23523eac89d0fa9144e047851292eb07dc4ba49ef89b64f524b8c65912e124ee44e893a878f07cc1e3431b8eca0c6a1d6c739075926ae30089aa8f731d843dc47478e021d1a47cc04511f1194e2dd86528b930e5453743f387e627ba142c2850b912cc60328236848301ec9e892290481218e01b886296171e840ce48ff842e23fa56ec05915b72b7457f4a87893e2d7a498ca551261099625d826494f7085c74f4a7783b228f2532c1d92a7128ae76d84951da526a6173897905c9190e3a786428cc7198c07c89a88f8328ac3e08bac889b1134a1594fc93531f34368917a889b29042268a48934b08644d446c384321b0a45cc8b913491a4e349922294c71b0c1104a5381de250a4fbc619055606f44fb4511947e2eb415f8b32897b12f425d85108cbf0dbc4bc44c58cbe131251bc7cd088928ae5158a4908b22f2a515c45b08ae291a171c39b05c5280e12389b293ab00ac3e689d48cdf19bc0fe49f3915e065a4f8c8910bb927ae2a8937e93d32d2451b4891960222422a1c543018a03241ec49e38c324bcc4d94891912252e42c794e893a31edc9a749cd89b22efa4e3cf09092a3bfa4e1cabb13fa117455e49b3884a0aaa4d4c2a50d85269654c8527151d188e8f08623138e041a0d1c73b034526765a980d10235266e0038a4a932f07d410d82a5062d1bce78080d10de5262e5ce82c71795254e05180a90055253e5c58b9506b22ad2471c4bb118922d65d88b951756544455a4891960252e430c92270555221e02482230675220e0de81b5032d20ae54290d686770ab430c82ab0e721ccc21280ed0675206e21282ae8b4f28fc5ca82c71759027e2d3809e8f9b030c443455b8ab613842698c5a8f8328fc22e8baa8f77408c24a902e830f061c0bd81c08347494428281a30cb91dde80a84952031)))) (q (q (ReplayFast.packedGroup 6 0x22740228c251602221c30c82ad13c652ac062865706ae064409a82d90652104c33c8b5f0ada253c59a882a86af4a7445b434183221c3a19dc6310da90b8605382e10e8628c414781b5064f089c15542e1844e0a3c3a18a31008a081c19d8233008a22742fc8c130289068639487310e72068216ccc8119e10b360be8100856703bc9e541c9839209e61cf83991461095e1968b2e84970fa490341c98e8618ec0e487410e5e025402c864919ee2a5c6f587a92376104c20793ed2396184c71586ed1c4107260e48743039208c41198c131bed08ee1cd839f07322d3c5148b4c8393072411d832f04164f120e4c1c90e6e1cbc39e8399049617ac49a424b820216ec3a0872f26d619ec2f6849d18d108ee0e481c50e5e06dc39e81350d7a0b3408084c905b24f2c2bb855a83931cf40e4813502021af41669373244631a20e4cdf9026601d444e8263012a33dc6f587ab0fae0e748ad874103921cbc0db873d049615dc13c823b2b1e11143e9825684770404197873d047509e60db872f026615dc080840f112609e49dd846f292a444c634427982661d040e4873d1126111c9dd8257a446117a125cdf90266098c04a8cf71bd61eac3eb839d22b610442098101065e1d040e4872f0e7a29d48bd823ba92a4d3c2ad8c690d3e2a146d58dc71b91087e10f869883bf2bd457b8a1115de2bfc9088af8824b04945d18b0306ae2e4a092c6e523820d741b18b88815702bc11d401f83ba007c0ef86bf03be007c403801f03be092c08681c304f2077455f8125045a26b439582e106e20de412b82b310d61a2c055425780ee007c0ef8279024a0b8412583710e56070c0ee889d0bf221fc12b85e514650b86092889d184e160213cc1df03ba007c35e814104962afc0e185bb0736227439a8c8f188229545b2424b83ba22741ba8e3724ce02a42fc41df86520e6c0aa824b0c1e077c0ee801f020604140f68081127e1072125c24b03ba0e6c0aa801f03be314c8ab81e706ea063c2f582e1160211bc20f424b83ba0e6c0aa801f020604140f681df010a0224128824b123609e417041ed913a015c3b641df820a040c00f81550736077444e819303be079c0f6834f239a456c17386930e560d0419387cd0ab229f408784e3088d0d060c88193020a040c0aa839b03ba2274212825113e61db2193c19303ce064408281550736077444e82db0ab227cc2fc824b05c3550c53942db97ba022402a41ed87361ccc4d686dd1859079e0aa87170695077e00f878b045a455a0aec54326dd02ae44e8a5503cd007e0ee889d02ba007c2ac8c2703be38dc35980ab03da079e0f38a3283db227400f81dd0ab205746138e3714a902ae275815d0736055400f889d03ba15646138e370c9a1acc35d93b30a7621e4055825306820ce433287ca81572954157401f82ba0c9c0f680ab0192007c3b28a32803f057419381ed0156032400f8a3283db02ac44e862b0bf502ae0ae832703da2274055876114aa24e42f240ab83ba05740aa80ab03360dc41938b58815707b429d80ab032a0e6c41684190a12519430b40ab874a07740ae8155032e0b840558425038613ac53682db064e23549ba8583913a1b82170c1dd02ba05540cb80ab074a10940e184eb14da0b84193889d14aa0ab412987ca874b07740ae8155032e029402a832912390c9e1ba935682bb07b40aa839b113a040c082841b0f9a057429d8191074a07b444e83270dc24dd21d2d417083105760f6810502aa0e6c20d8103084a22743e683270246077491c935911c20e9402e878b0e2e459c2d0815c864f063c67141ed82aa0e6c44e85b7064e16dc23481dd02aa07b41b8858306ea28ca2c1c5b709da160c2758c648bf71acc0f345b789da23022c1c1550736077444e840f081a275c0cc81330206041420d84250f9a022c065846f00ba024a193c103020a32c200fc327003d138e0fb93df012226ea12ac5ab0c3e095221bd0d910e10c560da81c30281099e02c84371442138c57342018bf6279418341a58b764fe204dc5b700660802023c1a520720c5413380471fe22fac04d908707d2340a133c09b210e011c7f88f9504ce3b242508833212235c4141908284cf026c84381a504ce40e218acec90136421c133c0db008e3fc402c883b2129026e84a80471fe2069481c80e50f5246ec3d6878d0f4a1ec48c18059007e099c207840d1e72424c16a84910936129c82a908b21223e5418a86132582160c374816d20fe1c5404d800704260a7c15e8ad5112e300c5384715834a40e406882bf1d924df46b890828dd303943d6878d007e16e402c809d265a0afc0038714862b0164299809d01a204cc7644267808e3fc407287a923761e948c28059210a520c13384132126129c37885330a4e3e5483f8d6d031e41541488aa084cf011c7f881a5207203943d491bb00b216e484291cb0f5a1e343d291850f623ce4133820f1a560afc764842126fa525484141a5862a3ce411681a51d91099e79c804704ce3fc218ac6e9062a011c5f58ff0862b08ac1f2908300ca174c1ee94b9062a01646df9079236217744f880c90c6e0bac042829110a650d47ca4853a36201a407e814324b6044c30b81c103c62542374c22d1d910c5684a85d3062a08b4764822b008e3fc45f583e5210601942ee91b107b90c560238ff1007e16cc83f80591b82) (ReplayFast.packedGroup 6 0x17d401b894107f6520c0b280d5057e13c4372823b0a8e29642b386e889ef18ec1cf839b0e6e08f404a829927b217ac27b86791043500c3c48cc10f7f34542558e2a89ef18ec1cf839b0e6e08f404a829927b21b9427b940300b203948eb87888e6f08f404a8737083a0e6c1cc838507360e6463e473d80ea01dc0154737873e0e6451987410e5e19241cd840d113e0e0a29ec39f07321d0c51942d3865e0e741cf839905de1d0c50342cd8b7200e40ff87a923761e948c187bf0a7907ae1cf839903d609e63a18a3083d7072439b839b0e5e0e7c1cc82cd03d6147c3838a8d070907ae02c81c9073e0e6413c863b142a0a6411c81eb19da32f4aec8c9883d700e416680591c1a072419781eb07360e7c1cc8a9705a6064c1c1838705321b949ec873d1aca35046b08d4b0c9e17d4a418cdd00fa46dc8df885d08420f143c68d4912425254641473d87320e6c0c983870dca016407287ad0f521e348dd873d1282520c0688cad1d0a04cc24f81008e7b01641cf83991c4a184c31d8a3085a71cdc1cd87410e5e1cf41cf839912561c1c6ad8165070a00dc14c93d91c410b360e4832f07361d041cf84e305a60b346ad80e50f4a460c73b82d51c92367a166c32f0416126c166481f897213ba169c2d3039208f23dfd1c7057e51ea3c4ce85095634c23bfc4b919191d867d984911f5d1cd63bf878901391c5e11c829a8e2b12ac52784a722751ba625081008af715ec1f58b748af72e9c74e42438dde16bc2fb91ed10ae460c2bd864f04851b567d9803b88263eb2018c03b1ee600c475546cf8d3a1072349c5750bce2f1c29546638892140479f87c084ab072447c4023804609520bac5b302e906260e481888cc316c48e543498e6e0d22134c72704d1138e66284e289631d74258464d821a336a31ac2a51155123e02e848e8bfb01140588183039223da13fc1db14c906764f9819c84f709ec13f45fb837a26e22f9c1f517fd17962dd8b648bb316ec4b845b7873e265a2c0c6bb152109de2d88276863707d418d4577953e271a2b6c1f70cc50d2633083488ab317445f142698e6609a2295c0b5130114262dd8a5e89c72d1c90a43098a7602bc18444c994b63c7a263c7eb29390e262d58405071113064b0935289631b5c48042dd85ba28fa229cbab174a114c51f449d816a0774585444f96522eaa222c0550d9d0d8e25f85428507132426385d907b500ee019803b1d39092e14e89c1053101ee03d83631fba16c41df87f90f06092c75182831efa01ec1b1822708890a0e02c8a5b00f701ec7eb83ed050511163de8f8686c700d4141407b80f63f247ee864106c61114125950b1d4501ee2278f7d00f6089c7c3407b893a113c7be824b1d4616f4105807b03e2111469a823107ca3efc2e894cb0bda009435984b1051a15cc26087330c02302c21989bd16d619941eb8245135d1306222844f1efa16f42f686c103e226047db824b1a6a0b5c3709249013d12c62e88a5505ae1b84260930d268248f224ec44f1efa3f741258ea30b7a013c03d85b12402034478d828f242d01ee7c6849d1f0e092c75180351fba16c402c82a109623efc44884e31e3601eca3d80d10f7d138e7ee824b1d4611142278f7d0b7a16c47c384b11f7e17442f69217088a0a4c2b98a3089630f94258449d889e089c7be444f97d612747e1824b1d4600d47ee83e51f7e17442278f1b08263f6c02c85f50b6207fc3d287a9230a46eca4188c50a4e12e41fa842107ad113e7ee824b089d12761258ea3093a0f947df85d1085a0f5c20684b9118912767ee8e590ff21ebc20791b31e3511962fe82d6889f083c751417580fa46cc0ba85f5051200dc29592c0888b092c75184451e363f742278fdb0e863df410789251f8610347e4444f8c763f742228f1b04963a8c22785b101a201648d994ed0f5214cc6694445888a113e3a18f7c888b092c7518059128e00cc0ff87a923763f7431d892523963f242078fc286c70fac141cea3049711141b18fc9049652541418fbe84973f741169341084203943d491bb0f5a20843fb80590b7200fc0fc83631f922154320824b07c233047f486130c223f5c7df8fc31f1a17cc6b88897118a104478d829d01ae0d54a76863508c90d8e02c82331efa08d4116836300ea113c7eb849d1f7e525422f8435103e044c48187131326137452d449d846631d47be444f9fba04dc093807500ee08cc7be822d1f0e03943d287b1046a3e9c44e8d35089e3c6c209873f1fb600ac2488fd1278203e47df88db008d113e1b182331efa08b47c382351f4e03943d291850f561f5c2278229026e049c8c18d35012a0b547c688f1093a13a4237934104ba131627c8a30893b08cc7be822d1f0e03943d287b1046a3e9c22f84ef1f7e315c4c2848705de011a227c69f09d613b46e3846f008e108424388c50826103478d8fc31a563f721d2c40d0e210d8e11686470c8a3f741b18fbf074a3e1a222c2331ef90e962e5805300b218ec69a8233046a17842f38f7d1f4e37ac66087a51f861ec44c2940b05de3e3402385c124b90d8e7ee863b04662e447be8cc11f850d7649b844f08b22ed215cc2b912d90d5e579895109890b8604f824514610b6695185e1044108be2988b608447088c8a890c28447454424a90b8818b50fc14986eb0e8628c4170822f0446081c3a1828f0526)) (q (ReplayFast.packedGroup 6 0x4040784181820206021dcc10107711e2e08089aa8d2f040434b4677820219da1a6c1010699161e08085868f1304044ca474782021d1a3b0c1011391106e080841a8e8304044be473f8202236239dc10112f51cde080890a862f040418b472f820223f2329c1010ca501be080806e801b0404006472d8202226238bc101101d1bc608088e68dd30404470450d82021432373c10111a1185e08086168dbb040445f46d5820222f2369c10118dd1b1608088ae8d87040439f469382021cea343c1010d89183e08086868c17040430745c182021702079c10101e5015e08080568883040422044d18202182a1efc10107bd073608081cc81d3040407441c78202071a0e0c1010381131e3b3846d0a6a4b421ccc6bb11d50a9e09d85bb045a2f0a142c101054a202a0fac679050a131c02284d105220a3c042810103ea2dc435b85bb0f96178c396810701d60e6450d82a70c1d131e33c84c703ea021402085f90cf2237c35d85610282195c0d880fb00ea00aa317c54708222cda142c0af09a102de05b828489a3021433c836b288e007c9769365098f1aec0a144818a62075498e91f90dcd0b4e25382d2869300844ab867b0902102a190c05915ca286415f8b18860b070c5a54261820223c413042a9855215cc2f5869285534f7408883210552007c182838d14aa26fa154c1110f164a3c44e8385070615140ee8349037a017436981010eb21a4444e86b509a20aa438384c70c5e2384467434982021d6459d83492aa11a4ea4f8a328bb70ffc38845c5820204ac02b45598022008421b44f3802213ca1cec39d070d14f608088f10b0d13de08081dd12ed13ce0108a02896f04040a180770b0d10de36187de87fb14c43d143fb808a398a1cfc05917c10e76080875b12cd0e6e08085e1113a1d6c2798692869704042ed41c5813e07141b04347a7b2103c14d432f881a111a16bc49f094201ea150c1dd0f6909e614587fc84d312dca1b41f9923e034e1f183ed1db900ee0fc8e99045a07e474c82351f0207e474c832f1ee203943d287b10696034c7d48269073a00ea134c1011f6a3dc407287a51f52014c2e58f9707363eb43d8940b1f1626141778f8f0b324e7c150829d27ca0d1c2ed8647146100ee0808f7101ca1e9402985cb04f23ec47cb87b1130a0bbc7c7940b1f160bb401d829d14aa09a41508c5505ad09e61f1939f05b900ee7cb8f7101ca1e943d8898505de3e3c176803b239a1d8201dcfb507363eb401d8c5504f10e6e1f0885480770b741f0803a85430e7c7da40d383f23a647c0832f1ee203943d287b106963ed422f85d1292a3a7c21080d305423e2c1ce898307360e7e507889719823eaa069c0d3073b179c3758a3081a707e474c9495084217447cb898300b20e6c40480d287373dc407287a923761e948c2805903f23a647da8297053a325467e83990bde181c7d58cc129060fd432085270da90e6605a85ab04c21b744bc434b9f020a7c9a0937d292a3ea2197c1f904663a620fcc06903f23dc419783e507da0fac7d48fb11f5a174411885bd044e024c2f680bb14624d042a184e708dd0cbe7da85b123fe1fe43c1803503f23dc411387bd1f010cb602795a284f33ed42b3841308de3c4c210840d23663eaca1487a483f33ed402c89251f5a37ac41787a51f62461419681f904f23eca0fcc101065a01644178fb11f6a24947d681f914aa02d42528a5b00f60f942dd8b171f521744232432d82023ed44928fad00b220bc7d88deb0f5246ec31d86611f5610347d984a50c2601ec3728b1683f307e47da8263053a24947d6882f1f6204046f587a923763ed42078fab29061b942098b171f660b4e252807a84f33ed42b3840d082611bc7d58ddb1e25096e1f2888c84af1174a838a1e847b01d409e423b848a278a0f5c62b0ab245fa0e4c54325990716122834b037a10da0dfc413053506de03a8077124d065e10c89b2820307140cb8101036e06fc04a81c90b8906fe14e839f073209e20dbc101053602540e48e5d05a608f2080c1011b2e0e7c1cc80590e821cbc29e8a33141e34f432480e51b421ea466091bb1b32184c20686f11b3d04061cf832f04160e641cd87410e5e4f6412d853d1466283c404864908da099c080817d12ae20820cbc1b7032e07ac19782a1046245546ea41b783d607146f74197847607ac11c81c5065e0e6c0db81bf073e0e6411e8059012a065c14a8aa105422b8457183591bdd08ee0f58239038a072411d8059052a0724197839b036e06fc1cf839905422b845718def06b20d6c5508c3d15d908ee29e81c503921c5a0f5c239038a07ac0e4829b0a7a071411c81eb0392016414d832f07360e7c1508ae104763974667832d199108ee1cd839f065e0a84570839915c616c401c82cd047635141ad8ca683d708e40e281b7037e07ac14b823d00b202540cb8aa104770cbc1cd839f07320a8416a8ae315c2460c1ac87a501ca35120f5c231038a0cbc1ce839f054239740f58dc5165a36a20f5c32f05420e6c1cf915504ae369a0e2c1eb038a08ea169c2311b260b4c6ca41c5846207140db88d284771cdc11e8095038a0e6c0db839f053208e49ec84f7083a08ec38283fb046a4ee447543fb865e082c11b83fd1af908ee54b823d012a107420c882128061e243df80e50f5246ec3d6878d0f4a461428f805900fa) (q (ReplayFast.packedGroup 6 0xa26012849708a200cc23b85b10cae00e42dd84a108561aec69d86e50df21bfc382834b016a109c2d581690516329c67484f50c0e11d20f8ce1d0a0639aa0d1cd3b08a104c623a8503096501ce02c805b88c2467c6b5404180b2509a019c0410066126c6754033913a010426780331972128c01281f119aa01cc1f68c7f00862e44098811f0256016c5449495089633642718435045a1e94668853d1986460c9ff8cc680e707c466a8041006632e425180250a9e152c2dd85d100e620dc272848d0d3e337c0d185ec80e71ebc2258c7f006a1ebc3c18073009e330c1138288889708cc144c0e5197d07c60198cb903e231fc098812b008601041e08025113a133c2468cdf27d2195c0778a5d0b764d3c30787b303da02241d641f180820f8c01a827110061e0c8ee409b8ca2039c6a1404199ca33bc04d84a3004a15342a7864b0cae196466f8ccb0922039c6758479081a209c0208cd88137056401240338066129c6754041901a55ca019c4a3004a125c2508cdf19ca195c2b385bb10761aec37c86ff0e0a13bc1a580b509761c5a012c04108d60a240f88025094a1254019844b1cf233ac72880c51aba026c3d287fb230a09c4ab98e090916388a020c46b004a12940198041089511ae14481f1004a104c2068cef19b217d4ab98811230a1ebc42b84ab197207c46778025092a127c66f8ce501de11ac65f947719a201643fe446b83e20094099809b18fd0a260f8802508ee128c144849f095610ac2a481330a82031420884b308ea55cc8d4809a864b104423a42898c7214620f8c025064a07c4252851883e30c940128477092a114424f842b03e212cc14484ab0a9203bc2818475159212e421f8a5b07ca11aa281c5510b5907c601284ab03e20c940128477092a114424f842b0b5e02542a8854d0a9203bc2da8049084e0a2c3778cdd08ea140c6398ac909f612e412184f5133e28dc9b7862b2af22dbc63382bf152516d60779476864b0094192844b064a16d401287610b5e1544255849f1a4e03bc3f9840d1c3a34ac66e88110dde1ebc6f38deb28ee355a3f9c2890516355ca3b8de68ec3127c3f943d18aa2153c1e84325864a1d842b3854b186614e45e747618c7200942da85af006612547288041007215443b083e51c12122c15c8e228ec300e441e83bf1c461fc424587fb04e23822192c639004a16d42d780950ec200cc01c84951ca210742458e09026632a41f2832504e11d86012876109d653ca3b0c567263516d601285b5093e39aa2dac0250b6a383c40e8e57097212ac2528d33248a39e49f5859b0a0e04bc3b0448b897210b41ec8b53091615c4006481d892a00922dac5b507ca32bc01284ab103918e625280248b6b00942da883d092a389c72b8639094a39e231cc54d0a96159c2818c2e8a0b1a4c32e9251097614140e3446b82661502225c49f18f50db61d1836c808304cc654403d89ce1d8c4524033894a12ac69640259d0e00cc6b38041089600f42358e2d004a18e467980d1065a236231cc46b11aa38b2235c0250066359cab991850fe227ec0204025807a00cc6b38233196616f40f8844b0aa216c401a83ed1ce608c4113809300b2009471685f52ae6461442b82b919e6104c74088c7118637d215cc05908d500962e885ed0d661b04a6580250aa2152c2168b5107720f5c15c800f0b5612e427386390cca2c7c11d89ae850f0a1cab948db9a560a1e8be8660808308cc659403d9c2600f402083e5196501060199586807b00cc6b3804119660a1c3fd87f1007a33cc1e7c039240d0a1e2a783cf044a363a01ec0331ace153c062807b007a1fc43fd83cf044e363a01ec03d240d01062a8854f00a20f343fd87f113f500ce02080331c260f9463b8270806700cc679828711c923665ad8d8e850f00cc6798551050e38b42d6cd2b0b5a2042143c0410ba20fb4739844b085a10341eb8e810972124472f42718aa2153c02883e5079900ce22580330f4a4614ab98270806701040198a80808332cc0208cf30512112c2a888d9081a38b41438d2a91b33a0446c849b1ce5236609984a700f5023e045808e8083112c0208271881e38b2020c04104e215442a685f507ea0a1e5f7881084e3098c13882871b4a37d48c8818f131e0b4c74048d5881e112a39bc4e924464d3c0f2876318a61cdc79f48d3899223440688a5b1fea528c7fd48d194b63a92467c3dd0876183a460cbfb012509861308298917f22742128247115d22f644e8105023e13da45bc89d00ee01d427b48af8bf20702455c1e5120d227e08981dd09ee32948fa489999421922449c30b1a5d2236006923c81e303c401548878eb6202a43fc5b3257a07fa0e9caa103a6074450b41a1972e2e545cf8b7d24222e62080c101034107b608081ec88cb04042324879820224fa047c101011d21c608088f090d704045e3451b8202146a199c1010665214e0808c9a8c73040431c41a38202068a41dc101162d175608085d4839704040e545d78202175a419c10114e520ae0808aea897b040425e419d8202067232ec1010cb9061e08081868c470404311477182021dc2127c101049d208608089c4901f04045fe480b820225222c0c1010b01062e080818a9013040462645f3820217ca3fcc10116f1179608085e48f7f04044ec47bd820229f2284c1010a111e8e0808b7081e3) (ReplayFast.packedGroup 6 0x6000815900e5000604d8001004a16ec2e886bb0bda18ec01984770a3201641438324813700042e880250b761aec2f6851f00e622643ad8491034501ce00080250b76174435d85ed00e6191c44e80010ba200942dd80330aa215342a5840f08da466c4b18c4480030004019843f013600040018e03004a1aec2dd84910d5a37f2039c159004a195c25c877f0916120c00d80f7255616541ee405b93be27c2001c4a10006016c01980ef016e01cc0c19144816f00cc44e80ef008a0004040802b00be126c21f809b88263822039c03300e606ec12a4073804a195c307924480b71524019841300b5001e2dd92b8800700cc246849b08a2104c7284001806602dc2078413013600043ff880d00060f8c73595731c39000e00180071c39000e3ff880d0aa21534001857f07e9001e24d8e22800300cc05b840f013615442a6854f04e20f4403983e3079a0f2c00380010afa0efc3f8918507ee325c1168d76816f026c019842b08ee0f8c0b484750822126c28c409b804a368c0a880b7013600cc1f28c9d045a395c6bf83d10ffe2034ab9819082a3026c0a880b7006605ac0c8c40f1c3105ae04d81511cae05a62a8854f0b6255cc0019185079a1fc4a7340838102020c3a040b7816e150401a83e502d102de05b87ff101a00cc099854908ee129cab983250a3102de1e880b682d309c43fd87f1077e16c423b4159882600ca04dc48d0066124404d842b01bf104c732409b8922125c0ac809b105220943d7877301bd05660198159008a05a42098191286e13ea0b4c0251b7216ec35d936882b300cc2a484131a59037e1e880df045a04cc67f40df87a209c46448227195e321401f8a80816f08b427f4073994608b46c140338066037c2068073094e02dc73284971ca205466d1802480e700940398d2d0922348432b80b702b2349a05bc07300b7128424d8d2c8067107401985350066037c2a8854d08ce2eca019c073006600942a8854d0a96054402d8ad3185e0eec5478097016e05aca0a85470dca06ac0b48d1719ba34ca0d5c5511be233746ee416b883a02de02d854d0a9630bc0a88ad30aa2311406f8033004a10c4216840d016e05ac14484a11c12195c2448e6507ca03dc3a08ca8816f016c2a6854b01be1034039815115a609043198551188a100423489dd004a34b405b8cd70e8d016e02d81ad0a7200942a7854b0cf232045de405b835a14e406f840d02a200942a8854b03e22b4456c846915ae06ac250839900b507c60d680250cae14e406f840d00e600cc0f88d171a66140ca638cf883e300940d6853901be103401985510a9612840f8844b150611bc04b863b11b609a20f8c4a1035a009432b853901be1034234842703e20cda213d4c7004907c60198025073207c219bc0250732355a144c03302d6125c72841ad835a037c23491d2848301cc019816902da34b20d6c0df083a0ffc23741518512037c2348165004a15342a58151081a14ec2a28c5f18c606ac250883b00b700cc01c8e6b00b638720d5c073006600e468b8d3300b7183402d415181be0a2444e8073004a4ecc20e842d084e10040a8846b099505462a680df0512152c1ff8a8f08d2317c213842d086210bc039819f06aa4ecc0b280330072009433381ad0e461c8438f81ab0e32133c39d815102aa2fc42308c610d4a21b443987d910ca0cdc32182bf116617dc12044618d1e1ae428684cc889701cc06f80251a66128441d8e6a85130a242a6854b0aa2311403980df081a3a0a144c54d0a961544622853b083901ce03980250cae158422582890a7210720d3c73b020a1f32039c289083a112c14492fb006600e429c81a700e6009414480df1c321234134c83b1c39069e22585390a3e09a414480fd01be00cc01286670e3e06ac0d387190a9611840b787950f361f6444286f517ea0cdc54c8239012e2cac29c8299037e531c2bc947688c309a42a58b8d04d2112c2a5853906be2f3a225c2690a9a152c2a88c45004a277406f8a8f089611a462f82bf16da18dc9a0821b0b76119441d444b84d2152c2a6854f18a200949dd8c8118c20a2401991a322b630bc2708e1d1c9636cc2309181013509a601285510a9a153c0f2847904d24eec61d8c8109d2241c33c4269804a07941348657248a13a422585370cf109a6144847901fa14d497d81e11cfe1454134873109d2488a23cc46701bd112e34787368513037c23c8467051109a601286670e3e15440d581a70e32153c5678c4304d22fb2144c479051200942a8854d0a9e12cc25193a714fe30ec26392f5089630fa259c1e123c1128e629936b07b511e68e9802508f20ffc9dd447981be10b4213911307fe037c2168427004a1004545854d0a962774012846b8b761eda225c2c71809109e2a6854f0a962d4c1ff8c508513103406f426986be4b92098d4250cb250dc1348379003e19e206fc41901be00941448549083e32dc228848d0d7610aa06fc02501be13ec073c659278d037e0198477083e009490a8427051616c42a8844b01be039c228865710b611d466e81310dca531a225c03308ee107c01282890a924854213828b0b62112c25994270f4a04c4411846b196e1142235c54d0a9e55f2225c03308ee107c0129215084e0a2c2a6854f0b7e19e433d86e50c96195c2288479104e46ec309863b22b10a2614484a70a31))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc0438ca1033206f402e883314c625d415180c922ee312c14b89f1004e133433d8387050225720ccc5eb008a01940c480af025e060c2778ca102461b0c20d80e9180206644ae8d63158a08242878b06841312242a385a10bf5066607486c30bce178444e86470826103c25e84cd1702258c55683ac8313048c09786c3113a06242fe805d0d4d060e032812f008a07844518e3d0c4504763b3846d1131021e022821d023a46c4361897480cb0824115822d17ba4bfc0c1805900ca08b497f85eb045608240438227143206644698e7b16cd066658d80bd12d5019611692ff0412021c11385eb0bce08ac0328c35041202f610b82dc80cb0a7413192ff17ba22744698ca105ba2f440328249048a245405e4183a5460b7205ec7b70739021e13480450bce08ac2f0889d04aa06cc0da80bd0306021404382d9075a4d4c8d191b112c215b431586471055060e022889d005603bc14189a7033211a462440bd84aa06c40c180450bce08ac11685e1113a006403280bd12262fe44a1862712ba31642248413081e24b41d693bb04720a441268c1518aa027c0fc844e84ab08ac11691f4830708ac2f08269015e05dc0c18045113a09541388a0d023a2022138c9f10aae177212ac18302ee1cbc44e935304aa18b434342698412089c116863b18d22f4402c82518482296c756902d201a00d413b80510bea568c80b80db081e4122120d16314b63ca4756902d201a0344a51420984a2090410485eb1942191c32e8257913a191c2f582571016305212bc6530c1109061288469297217ac1168ca10456178444e82410826103c12a801b00c2486c28d4255808a4d4c1108c1f14a600aa128c5eb045a328444e895d06222f44a5c80650482563c02289a701de00aa120c5eb1942016412092bb0bd608ac11682410622106444c94b900ca1d6c1ff843b083e227444f85468483089c11685e70bc2227431d86470c8a11a4a5c8ef3297a16cc01f81ff0f5246ec30885ef095216aa104c647233652e4206841308da191411385eb0bce08ac116889d0c7631a4277865d25fe08240fb82290bde21ac33b4209a2c60b7410b820884533bcc2b781f70bea125488b4209986a234a0fbca571de60844a5e41f186ba114a0d7c469083d04060d7810103e211b44ae41f18ece227435d88530c8a4b420d7c1010a7e06ba080ce550202178444e86bb0b761d6c38b88530cae36345624101913a16ec08041cb81061ee20d7c5eb0cf106b63ad86bb101506ae44386788347191c40541858d76165c114915906650456518824516b1039e07381a3022a0ddc1544115822a07dc32c80e70ce61c0437d81a30d6a1b4438281850839068e07387050df619641738c93022a0084aca83de833f106c3a0804a833712fc3fc41858e0a1c0432c82e91f2606120ccc7b708020a0a08ac659001204541bb8c3105ce1c0437d81f70332039c33989d28333002408a83771862196417383730e021bec0cc82ff126906661bb8373067224c20c8c31f046d045608a85eb01cd0456004865905d206442078c3105220b9408a801b29921c0437d81f70b760d2c4f285ab004a0cec36886e903ca11ba0c8c65905d21c1420a87011f2600845b1865905d21c147c982e50e021bec0fb81850e8e1dbc35a41858042102c5668591069105ae21983d682d3227430e401d853e007430f4159a4aa494c4d088b680030004918413180024eda070c001035d0306000879e816f0004392408180022142012c7010df6071a004c0e1004a002437d870101350096004870d0a8a0304a0881dd113a4a7496c813102ee02dc01285531236182c1578832804b05dc082810303ba020421286a700ae009205bc0090a8a02da098c5450012268492988b724aa02de19480b6818315143868009018208241188150818303042a2819f001205441948701101603863868a5481831c3452a870d02060414060812100120ca44ab80e1241a206c405875b146503860ee887104bd030606080090df61c04070873901350386060817900121bec38081050a8a04c408181dd113a4be40e380e10e5a21e420e40e1906616ec31686310c3e10248ac40c1820a151400481dd113a127400c80750eda1aec05bc57526e5026e1ef880a801345042a2800880e755e448c839a804b0464419400980124834519889d18290026012854501361c34004862d00e60544081810517ca206c10c923702b21272039c70d00e6002605b8545004a227490681e10e1e5114019835501c22c0415682af0432070c06082b500120894267846f150a41ac1ab40e1913a151404d80330e1e077491b8159045203820acc18f0839026e0ee8545113a055491d837904a2026c0cd914b0d4d05460ee8199276606f445b925a816f1514934949a81371b6438540338eb232ea012c033016e0e0404d80250a8a07740cc822b296d00ce01980b70702483451940df84ae117422c845b164d00ce01980b7113a55a43c48c14816f026c0128b04813731741c08073241a2d62039c75b113a30543ce941a80671514934402598ba06140818105039622743e68545004a078420e841f01161a743ad846e804b063c1a04003949e1c541698fd28003000c01980010856037c00180011cd600940018001085616c40198059081e3874ab985f5102246143d788571bd6231c6ab941d1bcd) (ReplayFast.packedGroup 6 0x57c25f8066813f17ac09c813525fe13bc3a185e70bc222742a38501182e027c25d8693097a071c4db85ab11062c941c2409f8bd6140428f8055099e027c34086ab10ea212c2ae899d148d00c6061805d0bd613bc08992ff0e8601542f385e112ba03c41158135027219e40188547013e299c2a38139026a4dc40f880f90b42189ca3180130042006c07980cb0faa0ab4487898f04a6049450940f9826a133c07c882d020209ec05594d6820306f49ab834f11d103e636e818b02a6142a04fc5eb09de044c97f87430bc2133418294d50316060414e8a148063257429d8031099a0c141a68161013e0e1c0f88c288063133c44e84b908f616ac2f7863b03e200c445a40f192ba17ac02a85e70126009ca5c8ac51a7607c450440c380ba17ac277811325fe1d0c02a85e70bc2227431d830b0126009ca5c924924b6151c039895d158a11ec2d585ef186a030c018cb331df600c41814073913a17842f386df0c8e19142068265038d01762f5805500e60c2c04980f108260172078c75b113101ce3ad85eb00e6112444c407380e614e4004889d0f3a1d6c2f592ff1212191407840f780ba024a078c1c70d02133c2808ba90fd226c2039c75b0bd60d5403988990c8a06b206cc8c9045e2a4c2928a98817f17ac65081aa811f1f1c3e187810f1a1e9c0fd8f2b1b023aba041c89724ba181c4f0866480ab01542f3810100ee01d409b81270466023c041829910e2036432487671ac608b405f93410532107c20c890f07fe29a42a340bf80aa179c080807700ea04dc0938233011e020c14c887101b219243b38d6312ba17aca4a890f04f62b12041c13700ea01dc02a81010bce020c06c86490ece02fa06cc89d0c5618b422240bf811e015408082330bce17ac2f080be818730d45b98459110102fe6b1807700ea2274041802b25fe4dc405780bf09de151c23e862e817f01dc03a802b082a04cc27788c5016303e423f80f70b5649746158a2e811f01544ae822d27ae015411685eb011e4bfc02c8899142a1d9c9a0893c811f4bfc02a85eb0a02251402c8af315ea254457e8b5d15dd0156080822d046a179c2f0889d0c8e191406c807700ea4bfc099812700aa020c207841308d200ac0588c150846525445b81590f42032c156940f0396030c4074055824e04dc099807500ee03642248101045a08d403484cf0bce227408d80bf0d3249dc02c818324260804047805501e1060e93b92ff047221c44b282592682060c1c282a115ea2be45788af716060d14550418380120e0c039411b845a08d474f80bf80b24bfc06c85eb12a202fa06cc2330236036414c411b826e061c11681330202191432385e70bc2227404180f50d2612f42d587d5030503d620988c481b317842f386470c8a049c0c3807700ea227409b8871005608b411a8e9f08da04cc97f8263089204041198069099e17ac14e81890b5617bc3ea824d0c0a03d40e38681097e12ec326895512de147c06c8a970c762dcc4408c3503b2157c08d8b431f0a211c0f4803f03fe0844402886f0f4a1404351833d0cd20f9a0c4d2ff0c8a191c44e86930b821b4c07d864d0f3a0d0a0c3c46d0bd613ba07ac89d0bc2179c32385c10b560b8c37880f500420ef41268055075903665ab892f0d2612ec2d581c708262c9205fd2ff046a11b4224822d099e17ac02c85e700ee03645108ae7030e062404780550e8202fc23485130d02085202ac43100a9062602c889d083a080428f8adf075e105a0c3c127026e227443886d5036e1d040c1c46900a903662f085eb0bce3284116864708da04cc0938077113a0ab441a9341232a1f7c0de84ef0187093c2d5860504a6071c67a89e6817f016444e807700ea4bfc09384f705ba288457381d329b90176a5c86470bd6328401382270bce08ac116889d0c76050c97f805d017e159c20680c30e6213bc34b869b09760eb42f7818304920b7406c899d16e5060e02c895116ad030e013822d0bd6179c11581430ace496c48e86471942178444e81c70dbe1e74277873b0a8d02fe02e8027045a17ac2f3822b028652e43238ca10bc2227420e80bf077216ac2368693158902fe20e891d0286328405f88c10ae2050c47184ee817f4a8c2f9846d09dd0176013822d0bd608ac0a18647194206b42c040278bd608ac2f08065004e017404380c3194202fc0d68652818717ac6508065010e0174a5c802725fe048c2f585e7045608b42f0889d00b202fc32385670a0a13bc2068ac50ea6093c1d6848f0836061c06140d9900227b410888768187478411086b112a203640398182817f52e4097812312ba4dc4324875b0ece13bc562898d02f6061c0c980bf091e4dd41c78686810f009c20f80c30c8a021a061c065004e08b42f585e70456089c02e841f08da191432392ff0bc2227460a80c283070d8457a838d1029030e20e94b9113a13bc12785f30b560a642028b0924a2088c02c894b119a1bca043c5eb0345017601380650bd608ac2f080c3035e048c04381bd030e0172043c8a3025e227404340c3818606f48b540c3913a17842f386df114618ac0138065025e17ac20d872f01920884277869b038e191c1ff8418810f106c39780c301921a9c11084ef00ba2c24467841c80bb228c8cd875b0a8d009e0328189015e048c09786c3008a4bfc11385eb0bce08ac11685e10306)) (q (ReplayFast.packedGroup 6 0x3dbc072840d0f4a1eb43d48f9b230a1e348dd807d006e330403d91b51282520c0e8863f1f42127c1fc40b1874a525a01cc03900063dbc7cb828b016a37ac16687a50f5a3e248c287f700f63e8451a8d0516ee195c7cc800701531e8c3e5407b80a602fc7ce9497084210346958f9a80733e5c14580b5007216c402980bf1f3a10347cd807d0bea08cc74b80d11242292c4da878f07da18ec42f8fa1030a09e403d40539f4a16c40588f1100b2014c74b80d10152266cad140a99d2e0f941f68f991f42174404f892e80a708cc0298e9701523dba029c0db1f3202c47888fa31f4a3dbc2d98059017e3e74116942702ea3dfc3d287ad1f36014c2e587b10fee084ca05829f1f120b4c6828897162620ec7d040db9f4a3dbc0588f111f4602fc7ce8b9102ea3e6a058c0db1f463e9405f8f9d00b2103c7cd80f11ede039c2fa85b1230e231c3768f97016201ea073c85d0fee08cc74b89fb07ca0b4c0738f9881e300fc05f8f9d081e3e6c2fa805905a621fc372883a81b73e8c24d8fa0817f036c74b8fa5017e21541198f6e81b73e941f580db124a0cb47b782271efd039e2e8809e819713b464f40c3913a163c2cc821e817f0fa41f08fa11f3217446b8809f16ad02c635d809f00061d1c2ca40a980b220bc52d8fa107d60f947ce8f990ba2019c04fc0030349019e2e88b57125e12e42b3816b00cd021e26f8c6c810b115c574406f87d63022033d3c10972006c3df86c109dd019637c86ff038d018e3ae930880bb17d40ff887f29e21e9202ac049298e00240834035874a11ba013c7890065008e3ea8774800717ac65080230e8600d401380031eee12ac0d5902e800717ac650811d00b2008c02e8035004e18ec6f585b90f5246ec0d58313000634348e586130dca53cc6aa911c8047009c4b98743076a01540778067004e00d402c806500ba4bfc2f385e10bd6227431d80630c8e11a43df86930dce044c41086df071217bc20281c7083a130c29c850700de008c3ea82530b8a0e1c0928f4b09a901be16e81f7046a0b6c3054063883e19243ad898c80ab018c323846d0892009c01a805925fe017402a81d3154203f42f5889d035601bc3ce88a70e0e1c2428f835515fa157c422879711122bea037c38d06c243ac24a90de80c701540338027006a0164032805d25fe179c2f085eb1402107c49d895d08321924911875b1546151c1ff893d07ae0c444a8823e80ab019c02e87430bce17842f582990356018c9b884191ac6024402a40638bd6009c3a181ab0f7611a40338743053a009c02c806500ba4bfc2f385e10bd618ec8f081ab07b601bc03b812b0c4608ec1c386e500c62a72037c027222611a43238299053a00d403292ff0bce17842f5889d0c76024c120831d024204b4114878b10e2102c4b6840d114e2c52033c0270e8600d402c806500ba179c2f085eb0c7630e48a280ef01d603b40428093194204b40d5806700de0944188841304ad021644e805d004e0194053914501da03ac077801b008a17e401a92ff0bce17842f5823502560214315862d0dd1021644e80a70bf206ac033806f0dd21f5415685ab0522316c29581c520fa432484d904301fe437a033c89d08d2466c4ae8c5b244616ac20081ea80bb1d0c97f802700ba0194081810517ca019c50a8079853a0a641ba81931c91017600481dd0e8600d42f080270bd6227435f810d021e044c1ee805d046a309c0a8853b090a19e4189405d83ba0594613804b22c6090444d8a57297a01e44314035804e25cc02e8075045a021497f85e70bc2009c2f5889d006a0f6c4e88059013e23b201ac5eb194201dc03a822d046a1d0c97f85e70bc2009c44e919b08d200d44ea87290eb6008491187d3002e25a40588c4880bb17ac6508059010a044c97f85e7004e2274476805d00ca021c410809f8faa2a52043c729269e20d454a405d8bd6009c0a1822b150e0172042c5eb0ab5020e073943a80e704ac29e405da5fe4b6c8ca82dc806b228c9a0803480ab0a7414c895d10ce0d9c02e4035a5fe099a013c0bf00b21d0c041803500aa22842f58027094a12b440f901280ab01543a18083152e009c46b8eb3095601cc74a40358e86015404180271d5e2a5c01a88d7201d00d63a18083004e178401a846907ae12e425640358e8601540138eaf006a40c42f5863b113240743b483eb01b6118c16e842129a9020e0418085004e01542f588c505a637ac3d491bb0c76296c309811d09de12e4a7989ca810b1d0c0138085010e01cc7ec4087894a02143a1802700e601ea042c0270b85020e3a1802700e7021c0be405d81060a62018c0a90095009e2f580270ece159c44c40278bd613bc3a180550bce178444e80310c5611a48cd858b26e21d6c0138135027201742a3807308221004201804b0b562754268843b022d01ce018919b0eb617ac277846926e201742a3802704564d0497f841900cf02bc50a405d88d218ac1ff843d097245fa013c03123361d6c2f584ef022601540498027249224748b58546806317ac97f84ef0e8601542f385e1113a00c418e87530d3646c453d896116122ebc23e847b0a0e046498586df004e0e24039890f010a00ac5f48a1480630154018841301ee0174018883b082619143238449018617ac27781130e8601542f385e1113a08ac09a804b013e1b7c03981c7037a) (q (ReplayFast.packedGroup 6 0x4f0402f841a80ab03bc32b805481531aec001936b034902762de85d100cd01764fe8a4d147653cc4774051aa9a48d42a3404f84fe00a4565403f809e3b54116809d00a242fc7fb803f000603943d287b1230a03e451983b308de108402e90bd18e2129425390c1006e4eec27883ff2ade42b202ec09d082610347a08d2b215900fe04e804f1daa08b413180511fee013c76a8deb0f5246ec3d29185217e00fc8528b91292a42b421085f5290634ac1fa8f410a4e03fa01fc051207e098c7fb8deb0f5246ec3d287b1007e42fc2d9889d03d2172c9be8cab020242b42fa948300ba0f9c37290c10c9602a4329410180a2098c7fb8deb0f4a1ec481f937d1956000c07c840f0c0e4f6404884f9022903fe20990bc813b027485f40f9a07e013c76a829f26824df4a4a90a481ef3cfc542409d809e3b5411690b30c8201640278ed5113a080c81f80511fee257c1068cc10ba2117ca4a9059215a019c21c934100064f6492e86e10da61d945184051809e08cc76a404f813a089c81f804f217e2fcc04e805101f20a3c07b40f9813a0144101921681ef2f6c85f90590bee02741138cab0b62016402887c90ef6460c2098857217a149c30a409d9fee42fc49290b300a201a402c8deb0f5246ec3d29185073e103c20983e5215a42f411b90a50bea520ca5c852708420fd2028d0bf00a23fdc2d980591e8201a4068820f124a096c85690b3214a2cc45a8405180b242fc7a0806900a2306c113903f009e000c01782b7065a03dc85983e520b2429404e8421085a0ae4856409d94aa42942e8820300ce142485982f9007a11ba028cf4100d2306c02890a501ee4164146909b0ba200bc10180f91b6e0274856816d24ba42f42ce840d084242cc320827281f300bc3c3877d044e384481f40f7805e4f8c3c29183044e0b5481f405180a201a460d83e52b4501ee00d85d3044208b4030807b0006006c09e803716aa050c0f293c1125e00d43e08a0880f7006c2dd85d3044201840f980f70c3e027c033807b146a1adc1ef93910dbe203a07bc5d30cae027c51a406180c2000c088811300b22d645778af914222bd49ee92f50d1214044ff8afc81e3176c237406181ee08ac2e98227037606cc11681111066070c086806103e603e4152809f01e2050a07cc0f70456174c11381bb036608b40888833038616ec358865500060f7c2f640f78456089c0dd81b3045a0444419810d01ee03fc21b40f78ba6000c07b869f0cc608b40f9822b044e06ec0d98111106617a407c880709da018408993bf27ba18dc23790a10b4d03fe2e980f7045a07cc1158227037606cc08888330bd22fa407cc1c30d6216849ee810d02461cac21b92f1062e04141fd40f78456043407b80030226456460740f78ba608b4113811300c208ac09180f7277e019c073820281ef048c11581b3045a07cc053858881e30a644a985d681cf4e045a088d281b716642c8806680ff4f1c037c06f16d1007e44e801f17a61d6403f8bbf029e23d42e888910f461faa03fcaff003e2f4c0048abd1492075c03f8b8501ee082c06d938d01e21f443e7863716021f6c3f385a504722e3c606814b2a420ea206dc0e7173e01fc5c28aff01b62c04124830d0a02007c5e985e90b6d039e57f93dd1a5e4bd49cf8501157a2f2c26c80e681b701fc5c28aff14922edc06d8bcb09ae2eb206dcbb707662e7c18680da81ef4d04078cbb7175a27bc06dc0db0a0101fe57f889d042e0444a4d807f25422f5493b87d50e72091434c82b123c61dc46118315006e0a9c5aa407f911603c40f08a8500fd03c64458bb712222e7c5ea8245171e29ec5df8239042e1f54950889d157a3034a4d92770d321ce41678c2305621dc41988069062a1f745d684cf100a113495340db94922274194949f003e2e145e9875902e22f2c5d684d7177e053c47a88910492335a00fd3dd173e0ca4524889d0dca007c5e581e118a607942768f3f082610341608aff01b60e1c1228299040e081411d86f7044a051206dc413065206fc14e8247040a08cc3b6401f8dca4f74a4f8b851492007c55e80f1099e13ac5d68bbf00b22d6426b80db048a2c045db401f8d3e198c9ee8b590652007a078d3dd293e0ca4524894d01ee01640789323171d03de34f866281e32e7c1b285310e9a292498e80591086211457f8115102621a45808bb7017203c437a86670e564bc4156822d17b903c638e86cb08522f141f886e280ff0c2c6978b9f149207845e581d900122f4c07b801f0a020c345c2821714f62f5493b89cd047209141678a2300fe2e3a00fc0af1a5e2e7c0048bd3003e2e3c1ad86cd293e2e1414f81e117961d5c52481d901e2211c4218845100a20c443480f90b521bd48e8866b020203fc5d6806909ba050c7a5819316910406524894d099e13ac5d68bbf0d12135c94a83c9026217c4312858c81ff2eb426e83ef078212540a788b1177d03e60f0852d179503de18580f39a5e28c2078c1e117961d2c296856281cf2bfc1be836f01b72f4c4a68621171d02fe0018b5880fb121c74f8c8680f7177414289f080cf000c2f64053881a267a01cc39507220e4c5eb40379f4a014c05f8f9d006e104c7884037800600dc74b80bf1f3a00e41f283ed1f323e842e881a500cd00e64728f6f044e3dfc068832c806f00e41aa85b100a602fc7ce823300b2) (ReplayFast.packedGroup 6 0x3446e40a38c361d5440c4073a6d603fa000c14b0d9a0002011cbd5048e008a036c043023e01ca02bc3d707b2166cace4051a7ba28c2026c0ed001a041a022c52f0a662f3a020c041060d00be5cf835b171d003600680af009a00340178105020607740288045161e07b2022c045020604140018425001a04d40794051808a01340ee81c3001a21c414d4045809a0114006802f020604140e681dd083607b4051939f0c16014416e84f3117e089c14a404d831e064c02640518836183c3de8310808b00bc0ee889d020604140f0800308de1f340e0800d039a069c3de841b021e03e431b80f2801b00bc0018103020a07840ee889d287e00349e58193008a11bc0d387cd0f7a07340ce891b006a20ca022c1dd020a002400681032796064c00181e100ae037ca1f802f0a7610640368051008a02940968124808b040c082804480a30784006819306460142096c003001a015c0c9802f020604141a881e70e6623fc56d40a59e92400c86d82cd20bd01b630185ff080e036c30b832903d9015e0c98103279650fc081810504de106448780458122097a006d43f001200bc0828003020607840ee889d009a063c61380a503821a9c02b84250f9a00342378a8500da036c022952f290101b619482a9106501169b98045154e01ba026c02f020a000c08181e103ba227420f841d08de1f3420188ae805f00240de81bb116e05540a9817902ee04140ee889d005e04b43b6823106460a74092402f913a04143d0804d037a06ec45b815702f205dc0bd81e102ca00bc0368059119901b60f081bd037622dc0bb817902ae0594082817b113a1e84026802f117209ac0aa81530206107414d91a1068e26943ef402f9e9a3b9c017805911761cd4036412d82ae05540bc817702f6000c0f08c13026a04cc9cf87c10c5250140968ccd147a13aca799386825b0d6c5c782c71475049e01582190fbd048e97a8bd881b3000c08040c3821e08f204dc00f032d023e18e80c2810f1cc404d891880ff0bb434f830b2a9a220203cc03f094200da022c6790259010693b8695284500564828b9e8027107c5a8841c8023004418e80128023010c0248003020a004c11b821700820114008801501b6131200ac041008a012414c829d008608dc2e98013002a17a403c8601049a0c6c03f838680f3010c02485e9002601040228237042e004400a89e1039d00b60018a308027004c97a8105008201240218045001e00b411b85d3000608840918b20805b04d400992f5020a01040248045000622ac5908a308027004c0208049008a000c115829d053200b49a08245064604140988386805b00b406d80410026000c022804900f200b4185801109f2092c54d899313d209fc043402d8652004e0218049000604dc2378045046e174c09c841d07fe003c224822100820a641228105053a05441c383a1053e0164016801301b2023c16440138022003c0218049046e174c1108041008a049c14c8245002604140b182a30472113c0cf8629150e2d2209cc1370892010c02482370ba6054400782210082011414c8245047204142278043009208dc09b8003001e174c110803517a20f04206851f08de10842248041008a049c14c8245020a0a740a8838707420a8c11c835501fe2a5c14f8059005a03f40f192e923ee183c2a38745099e4f040a484f1027207fc16587a50f5246143e282c90a02056406a80d105f62e3455d8a59179d05660ac866d1eda55bc7ab415995824acc5e74139952e04e43bb8159206a1254813415980b20ae466e94f31d6504e64cc8f2e826f000c0828151026e04e45424137808a010c0248127046e174c0a8800f0442010414c82a3000603fc06d8105027204da0a8c04900060104022897f024504e6022883e826f016400894b90262142c0cf8311025b3b1c56341278086012400782370ba608840208045024e091414c412780061f040248041008a4b7402180490006003c11b85d3044201640228127160222442378feb1e6a3af483185b901a2096a093c0430092003c11b85d3044204b402180490bd2010411b8127020a35ba073c0e7007d04c6237818c825b010402280490539048e0078043009208dc2e982210082011409185e90532049e12485b68247003c2e9822100820124022801126e60a642e382a302460634237853f0eba1b3a091c0490082011414e83970086456406d93730022003c091812d0e521c0c20e83ff253e49445628126825b002402180450026004445386e702c6106c2c28b73025730840688576824f4dbc01a860882474c449df92cc80ff1a442f484408083000c5ac80590086011400892ff27ba1bac08292e925ea1d7c1c58aa70cf22a948ac80db01be01fc2378041083a4e1c95a929f13962862020d2ff25ea4f74082804300924ba43af8059154e0114375838b0cf2048c8ac80df00fe11bc21080db152e0cac39380110a8e103427894cd0a3a067c02f80c9064209744d194bf163a010467d87a52306461468f83f520cd01fe33c80590092010c022800f158e01fc41f923c82474f74974875f0cf20164553804306464bd402291f712523c24a478f688243562c31140998ec617a41ef8098823b04644d6411b8c1622f407581068233178c2f241178a121b1a080c32316b103fe2dd806681f3161c2378403088d017e25c93eb0a0e)))) (q (q (ReplayFast.packedGroup 6 0x11bc06981f909ce077a01ac07101f6015405a80351dd602a403387a303f217443f581f4806b001c0018ee900b23a9c6f587a5230a00d2038c0071d1a0a7402c80071d4e37ac3d29185230601542b9800315fe283c14f85e314aa3ba4a3d8ebb0a123bac01ac49f006a3b9202ac0030076001c02a8ecb00ce3bac2528ee718d6040202ac0071d4e0c2c9978eeb01ca1e948c28055006a3ba202ac49f1dc900d601d84a51dce159c209846f1d1a10842068d2b1dbd001e02a803b000e027400180a91dd608c42528ee70ace00d49cf8a30800f01540018ee500e23bac00380d301f501c6772805504624ef476540558196201c06580fb0bc608c401d943f018a01c477580550d6e1abc14d81f900f6045a038c0cb0bc615cc1188ecb044e3ad400185bd016a199c39589ad02ae1d8c9cd80990d6a1a2c3ea8a07135201c20abc03b027e11ba065c227007615cc00180cb146101c61778ec2807700ec77086411dd100ee0388ea700760314001826b149100ee770803b01523b941f480fa807700ec2558eea82ab000c5e940719dc201c477580a903723b92038cbeb093e129424a84ab00e23b947738ee300be00ea0a9c275048504fe9a08a30814b03bc052406d913a01b209ccded092a12ac7e24137a2560f8c87f41098a760422095c6cd027d049e3ae846725a104260068e82813739a4513401b803601d421b8a1b013503ee07d80030b4d008e1028207042e008a07dd2ff00b22bd407d92e90ebe1bac97a83231a5e0dbc2888b0104721f0422740fba5d24bd437593dd01f6144454283231a5e1d7c1b785010e8a244455a8bab09be2ec40ea8b7f0aca210c3428ba5175a27ac5c540fb80b22bd207bc44901ed03d609b806e81db19b49bc40e9879e47fc74540e79922525205ec00315b9029e38d813e813f2274064853d1741024e08482ac80ff1d943af88ea80f710cc49140738ce2007422040678d7a01ca010c067012600840534067813e01fc0498e8b1db201ec60380030b76174403395530bca522c2198923003611bc29a8d3e80ff024c03f409f81261aec04f80db0b36167c2e6833300ff01fc20e40a7883e024e054803f00f2126c0628ed70826016476883e911a101fe001840d1dae16ec24d8491094e00fc76980370d7601549a5407b879e1fd48dd840d1d9e0164330863b113a23440c2803f00f2123402a8ed280433b4444e8b671db21904010800314f206141f4803e804300840018a7907d20f8401f8ecd00be28aa010c037004201ae2558eda80b7000c57f4021913a01e40c2809f0ba6024a009c5d300ce08ac074837d03e60084001807f042e086400980ad014e00ac2d3807b01de00142098222802701fc2de8299054a164c0748217043217a4116800300420df4386826300b601ac07380130f12196c2c2406b86aa133c035878901da0d8c9b7818c80d7132428089f9156a2e545bf81671689016e03f85bd05320a94116859301d2085c10c85e900060084002805b01da004c17e405b950e00fa010c0e906fa008400285e9017a30d2010c0e906fa00840018217146100862e985910b7a008407d829900d618d411680e90b261c3400185e901ea016a07dd285049503d6267837d05320d5407680f5096204e207acb73186a0054224888108de10743aa82c729220fc45ad83ff1566210c41c8b9b029a149427e88f30932272a076c7030dfa1e242b3819b0069016e2f480e906fa2dcc2de8021053201ac31a822d03e601fc0a182190ab2004401580ef0255008602d82170b7a164c2c88413004249a497c405b800603a4148806b0b260b9402d822d06fa104ca2285e914622dcc00a8b01055e11bc5ee93a7058e133c0d040e98b7a1c3c14e84130b7a01ac1158591053a0a5c9f282172a9a17a43868263000a253c61a8bde80d70ddc035957914de03b2035c3770e1e16f46358004804301ac17491e32846008407a824a80d70ddc62789da800b001403f94b908862244035829108221c3a035c07f042e000c1138397000a224412483c70b260b94a5c8443012218dc5e8822b045a07cc035804b024e177c0a1925b074e03ea035c003044e08ac116800500fe085ca5c84430c6e224412483c70bd202440648c4703e6004409380ef01d253642c2857718422dcc0358858804f000c0134005800a01fe001822b004f311c51840058006089c1168b3300de0b0c188822b188e2a5c2e9870d04c60e5c9b7802700ce0014abc870f00e20a7414b8c952b820a8c0fe87ab0fae1f8c05685010e9e085c1158c47045a098c372843701d201ec35083a306da510c5cb8b89061e15ac30d807f0a7257245cd400580064dbc113822d0dca054c00282af05220632002d36f053e2ccc151800482a7089c116822b26de0a7c50d8003044e2ccc3728005889a3bec00294f481d304bc0744027844e08b40378311166607cc13186e50d3e33842f486b3004e0074325866e829314fc0a44151913a1e641ef414995861e2209cccb5083904de255857a82634784061412d86461cf409e412580b244ca08fc00d249100c600684f7116e0814018410784364d0202bc4b900ad041616b8e0a8207291c51c8a3f2a6a27f207cc00d03ba030c44780770f6903ce3ac832909d6053c640800911ea195c33981190da22fdca3091e1028503b62d282dc811302240488446814b) (q (ReplayFast.packedGroup 6 0x1f451840438006010c0398b9480872e5c0218003172a322c01c4043972e01941858b95005a03240018067173201c49b783d500724c44021890280e32e5400184670071019e5ca802d000612bc0e4803880cb2e5c5ca80030072000c5ca8051156614040498ba311d628c429984e129e64d04115955a80a30784025cb95007b000c01ccb9f173a00f44c38a77147a2d6451884dd0aca0144423884301a221bc409883900720f04448944b048a2e5c5c4888b268201c45be8ab309022e8c01385010d0a1a94333801280732e7426e805100d200e45cc811300ca2acc025811e80cb28f45ce8b5914621374028803d130e29dc2b2884310262e7c0328b3d00cd01965cf8a3d173a28c426e8051007a261c53b8565108620e4409806500cf2e5c1f2944a80cb01945ce4039947a2e745ac8a3109ba014401e898714ee15944218839019e2e7c63c8b9711162cf4038936f16fa00e455980f1021655fc5cd405194622d645ce803d130e29dc2b2805110862e5c41c8b3d160208e40338ab300e300245188b592682086459e80c9020e012c03d815d07ba03c429195c480cf2e245cf898714ee2e7451e82df1746009c2808a61078201969b7871101e20fc45cd852519cd01465ce803d130e29dc2b288490f2228f421080b901ba02540018b9f08de028c1f88418807b28f43a8874b0a02009c5d14029825e188a013c329004e13b40024027804e01a400e87590d8e000c4d687070e562294004814317ba47845af868d065e038a013c01d0eb226b438380c30a3e1b1c3458691114a05c445380030f82120c0048029000600941aa801d0dca0c4c2bb8a9d01fa08cc30587bb00e202cc2f792c102e6036426e8aba800b016401380fb003a00cc00280250dfa185a002c01d288a17ac3e0800b0eb2229c518863701c60014279867528ca019420c80c502f9009e0048af515fa284422c80270bd62d62013caa103aa009400e875906e62bc44538afb0ef203cc57c402599c2007601e801d253a034a00ec051017619c433986af004a007437d80670eb2009c49a40518d5e036c012403d8df219c433980090eb2032c01e801d02d2037c8f080ab01ca3cfc07980430baa02a402840e58ce219cc0658169007a038a06fc0a90ce219cc0658169007a03dc06f80e38a7e11ba06fc047100d036e0058a5481b3270c5578ab715722aec136855e81971be41ef40c3836206ec0de81410d8a486a05dc6710ce605a40a840b583ba07844c840ab836a0482043c739010d01be18a806e813f262c523409d86be04aa049c53f024d02360338020803f0ca400f4089834228f2043c729010d020e1af80e280df030c04e404f8e66032a021c0430235012e037800303ba003411a823104561afc91092db021a043c027811d016a28c402588be80df002403783290252000c0f081dd045608c406d808308de03649a09359015e0982041c083083d01be194800303c215543e083290cf204ec09484cf00060c2c0ee808d011205fc209806f045604fc446408d8a3e0d540ca8181011a15a48f5855d108e211443788690d52306460e92250d9614ec608408d83c2264c0648a4708de1e4a044c003161e013a041c0af00ff000c027c10100062b7403f80bf009e0ecc0f1800314aa06ec0e1810d02260abc158822d028600440f685430112014203fc04f017e4f743b592e903c60ecc00180590e260514008822d00ea027c07d80df08de01fc91e8aa7026d013e05f92e90e4e1dac9cf8a55009e02f404982af045a06f40e1891d023e00441c5943706a5013e05f83b300b24e7c04183711542013c16893dd0ed6133c02c80030a022bbc57e87c10d0a2a9c19f4083817e48dc11c84cf25d21c9c9cf83550ed60ecc02c800315fe0e2c5088af115fa524442187d925c62c4457d40558022003420d808d01d6015404c816280fb085c26d85a3254e0c2c0348023046d01e610b8191063e008a027c1d503a22872014c02904fe055c0274073947a116c5cf4065808e03d2028c46f0231011e0018079008e019403393730bc61abc11685bb01a6014452a8073004d014600193730b76034c1b58a5500a24d0427980ab1ade09144fb40798006011c11980a900ce016403c93730bc61abc2dd80bb16b228c414b829d01ce01cc05782e1112901e652d904909423dca032c047045a08cc00181050b76020c02c80670152000c07d80ff2ab217442e783f3112a039403c87ab0b2a0e8c3f186e500ca0da4096832b00fa450a082c22d0b76019c4ac86590b7601c43d186190bc6019c2ec8a3115ba570c2c1865e808f08d45048105045a057c07281390f4a1eac6b887b10fae058447d8167008e4df20b3d0ff09563ee2023c29f0272000c8e68a310742011c177830e82c3412c2558f82808f011c2558f9082bf08cc81084ab1ee5056622d80fa82af075c505412d9f8e129c893411d855600b208cc31101f5008e44e802280e722740394117913a04b2018c89d006103ce44e80f281a7227408c40cb913a047205ac89d12a500ce44e8032813b227425b4099913a249a03dc89d1229005e44e801680e322743e54055913a057a026c89d0ed900f644e86d080572274015403b913a1a3c01e84e70b76178c039867d0cae552201ac0490099001e02a80030ae6001c01d805901f600d414b893115fe283c10b8b011122) (ReplayFast.packedGroup 6 0x549c42787ed00760d544308027108a1e5c0a6816f0d0a137c4218839006e110c1f884fd09320cfa01bc059006e0df4046403b8002137c297800103aa00340149527108e21bc0b287550072009c0f180a106160eaa01cc2ed001a00a418682c7020500de0068a4d002b0afc59f400d80f20034013805900b6000400a8155006e01441b7837b00c604940334037801a00c63758026802b003401380591f9a016a006c05900b60e8400f802d001a05540178031061600545ea8111042e526c426824900820c0439c85bb010e1afc0a4926880630e8400681550012016402d802f00d6007c2808001294e03ea017c377006100361d0805900b600dc033800d06aa00c40174037874200b400f805100b200041fe913306160054031801b17a900361d0802d003e000400681dd0a5a2c34185801526f6222c0258046803f01641d0801f005900c600d8018800f00744534001806201cc02980070616311c5e78039157600dc0008bb5148e4f749cf850106de2e3415f8b39160208e442087d910fa027201cc893000d00de52381d122da2aea000ca470172014c30d8007061600dc5c68d2f1576311c5e784930e9200045c1891100790006366814b0726000417a82f301c20cd2000c6cd072602dc00087e105e24e5a01bcbb90079001e003832300e5001e03993dd00e6016457e8d2f1576014c280874f148e074401b800700b21dac9cf8afd179e01141b794f3171a03440414037975600e4543803f00d22eac26780530052291c2808133006e12ac35488750fca0fbc15f83c1167202a40238089131100e60298a47006b4f74019c2c7004d00c602c8afc80030744000402980f61d3c0ac8079002629340148a43147e000ca288a4509b61a0c34f94f30a4e11cc0d493a4805301e4274815900f2004c52684490e9e2f9c0a389fd155614cca868a750a6a1ca45229223029a11c4320890c802714fc0094019806a0a6a009c013004a1d74387929d1015004e3ae930901524e64233875d261200ec38384b10026107449985130116106c018401383c21d74009939908ce1c1ca22930900760bac00c80ad055a00a4018401383c200e40198013003100e600e807080631c1c36488c480331d740914011845a08ac008800701a2018402c82270ba603fc10c80571422006414c801304720a8c1228a3b00622c844fe83b30136291a008c059044e085c10c822b0022006406b80cd01aa01fc28080fb0ba603fc14c829d002608e4151824506aa055415d8b8717260ecc69781e3072a2f3c560806d010a052cabd884f05e2030200cc5d301fe28440098a4c80230164113821704561b940088a1116e60a641d98d2f177208e403c80208023035c068807f044e08b414c86e50a0203ec2e980ff045653cc2708f09002202d41698b21007209f2007c00f003201d4026406d899e232c8fa806d1151024602481548007000ca0f402f800600ba00ac003002902360018ada803f000c00f4089800602c203ec00301e101ee001866280f3000c3e040738006027a038c0030e8d01ae00195c080cf000c55e406580062e12031c003171d017e0018bb680af000c524405580062efa029c00317950146001894c809f000c5e24035806a0a5a025c00308dd00ae001802a80930b1c526403d800628b452340358462000c11982930dd6031448e8a31051e0c9a015cb3f149a0afc5e9401b80060452008c1350022006c1518054805300340144021949a291c4fe82df1475001e76c8051000e129476b4007807a018c2d880ef00923a2c0108edb093e00ac01f8ecf0bea012c01a94771d82001c0f7864f0516014c3778cdd236e10841e280571d99012e02580498826018c1598419005710340318ed100be089c024804f011a28ac077802a80bf018c75283d300a2199c24f8a2b007e017c4ad8ecc8057024401540539d160a2c468822700c601242d880e90fea46ec0278e8b011a3b6c13c85f51d9e024451584a501de3b5c015c02b1592031c0294063806e0234035404f809e01460468eda809f3ae42528ed7095600dc0258667145600d42da8ec102a6001a025ce8b1d4a0f4c2d888e523661e943d491852376023476d8a2b0956129424f80371dae00fc02f8ecd07c23b4420685671b123b3a01ec08d145500ee2749308804f00ec0288027156628f401e809715e602540018a31164208cc0258b9509c2134c2808b9900870ca4988403b80a2009c0218421156628f401e809715e602540018a31164208cc068804b173e2e8c2998455007201e40448231007500e633c94f32a4a1e4a013cb95000600e40288ab3147a00f404b8af3172a009c280804300062e7c03284e1012a115429f841d07e21b6c40b80d1100a0fbc1e093a6807b2e5451e8003007a013c29f80270a02018c274806516b1013e0218003173e28f40288ab303a22e545d18749007a186c05c842103ca019c6298763122e13b4194853516fa04c40278b9b0e7e1b2c0a6814f0b922e62033c003173e28f45ca8ba3058a2bcc0388067007a140433c94f309c20194274913b08263da2038cb95007a28f40018b9f008611549cc8ba3058a2bcc79f85010cf253cc270806509d244aa033cb95007a01445598a3d000614a42998b9b174612c41db80270e8d019651e80430172000c5cf8b9517324aa440b886f100a115421084db0112))) (q (ReplayFast.packedGroup 5 0x3f342808ac10cda1b3492c8355273e0c2c18c95a680130014000851f0a5a148400a80090022002c5604009800214b4002800d004e002400dc2c713f9002600680270012012200ac0010a5a001402c8aa100122c0a008ca050dae002455c400b861218a2003c29f005a001402c8007142245b44fe4007857e0032002c0110a0200149ee829f0059001600081d5001a00a42979527109e1fb40028007004e0ff43f782c7017e00dc048400586160034014816500b2005400280070016284400d8387004208e400c401b80221404a4f8a3900b228441228b3d1482006c448814e803700040ea800d005214bca9388471062290c97e80fa8017009c163800c800f004445640058022140400081d5001a00a42979527108620e402c80250eb2001400e8007114a006c005837315f62be443d8af0803700040ea800d005214bca9388431072009c16380bf005e2914521887b147500560068a25002200d42804011807600e418580110002137c0b2800d005200ac51c8015004e00b41d1821717aa49dc11c801b059e55ec51d40158002137c34f8c47002a0172015c03b00720c2c008800103aa0034014852f2a4e211443482c7057e009c623803d0056027400a8b2e807b24445dc8b87013a2dea01dc01100b22bbc01d80be8073004400680590072284457782c7004e00ee48880bc807300e401d80110002137c0ea800d005214bca93884510d2211c43783230dd64ba41aa80a7170e4a84015403b9f9a00e600081d5001a00a42979527109e1fb401380392b9e0b1c01b4039801a00a400083fd01210046342800109be075400680290a5e549c4228797108620e4423886f10621d5401c803b0022028419f830b0cda311c9cf8a4d03c64ba41aa836f057e2e4c59f814b0cfe05bc07e849900de22c45918bc11792044c03e813d022e012c21a815b0e8100ee00081d5001a00a42979527108e21bc26f80390d0a1a7c000800d0eaa00a402c80a1067e0c2c3b58aa6802301fc01c8fcd002200561b786ea80231a7c00a80390d0a0e5400084df0a5e059400687550052016402e82bf00762cfc5c98bbb0296186c05c80a30dd60c8c8cb95c90ef60d54abd8a5105e20bdc04a8011207900ee26f81d5007d00e600084df0d3e075400680290a5e549c42787ed108e21bc01383b110c20b1c05f8555006f00bc1ac8a3a802b1a140b280370072009c01d800103aa00f495b80bd06de0df400084df0d3e00340b2805d002a000426f81d5001a00a401fc66d067d00f600084df001a00a402c8afb06fa0cfc3368bc8806f00040ea800d005214bca93884510d200ec1aa80ed0002075400680290a5e) (q (ReplayFast.packedGroup 4 0x9a001c005058e007c28080fb0002004c0aa81e100ce0d94003808f0012015426d800b0006017c1eb83c3002619e4a798533096a442a005c00103c2019c009815528a229ac0274009863a079427491a3262213044e7800f002e01dc04c891a800f0004009815503c2019c2808c3700c900160028329000a00040038a43008632040528902800f00040028c530a6a0014000891714721a240f089fd2a9e009c1c88057002629343a48a451916557430d8a40800b000497a80bf004e14040008013149a00144fe8679000e0c7451c851709c228fa003c5010002004c52694f3004e00040098aab13fa015c5268a3f09c2145c15e8a39144a222c53d802317aa2c84520896114860a441e190ce800b0784000c059000e28440028aa1001a00040048355058e009c1bf89f506e22c0c553935115e10026018800d00b2001c1638a10800f00443868015149a001c512800900020034014800b004e076ca93884510d2210c3ec83910eaa00641aa8375161a28ec2d486cd0c7a0204057801b23ce0424522401b8d020c2c16782f3179a28e200cc007002a2894008870d149a0024000800d0052002c0138019048a28ec1ad8b0d061602bc07c4015801a002c0194011800a002c013801b0019002e0038005001a00048b689fd155207645dc8ab127ba) (ReplayFast.packedGroup 0 0x800325ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35995 : (runProg 6 (evenMask 217) (s35995,get4 s35995 0) p35995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h42 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,Z7240,(R u1 Z3 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4757 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1900 102),(R Z5715 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),Z6582,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7600,(R u65 Z221 65)⟩,⟨(R u24 Z1091 24),(R Z4878 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2128,Z5959,Z2128,Z2128⟩,⟨Z3018,Z6699,Z3018,Z3018⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4276 u100 100),Z7782,(R (R Z480 u12 12) u26 26)⟩,⟨Z1388,(R (R Z5338 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2319,Z6108,Z2319,Z2319⟩,⟨Z3216,Z6870,Z3216,Z3216⟩⟩,⟨⟨Z707,Z4492,Z707,Z707⟩,⟨Z1546,(R (R Z5515 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u49 Z2511 49),Z6274,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7057,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,Z7277,(R u65 Z28 65)⟩,⟨Z969,(R Z4797 u72 72),Z969,Z969⟩,⟨Z1977,(R Z5764 u100 100),Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6614,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z3998 u72 72),Z7653,(R Z273 u38 38)⟩,⟨(R u24 Z1130 24),(R (R Z5074 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 (R u34 Z2151 34) 42),Z6010,(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨Z3075,Z6744,Z3075,Z3075⟩⟩,⟨⟨(R u76 Z594 76),Z4324,Z7818,(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),Z5404,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u42 Z2349 42),Z6147,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3242 63),Z6906,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z723,Z4544,Z723,Z723⟩,⟨Z1606,(R (R Z5540 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6342 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z7113,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7346,(R u65 Z62 65)⟩,⟨Z1046,(R (R (R Z4818 u26 26) u72 72) u90 90),Z1046,Z1046⟩,⟨Z2025,Z5826,Z2025,Z2025⟩,⟨(R u24 Z2875 24),(R Z6647 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4038 u72 72),Z7681,(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),(R (R Z5114 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨(R u116 Z3114 116),Z6806,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4392 u26 26) u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1482,Z5432,Z1482,Z1482⟩,⟨(R u102 Z2389 102),Z6182,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3261 127),Z6977,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4632,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5576 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2594,Z6447,Z2594,Z2594⟩,⟨Z3525,Z7147,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R Z7442 u118 118),(R u65 Z128 65)⟩,⟨Z1075,(R Z4847 u72 72),Z1075,Z1075⟩,⟨(R Z2052 u38 38),Z5864,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4160,Z7719,(R u1 Z414 1)⟩,⟨Z1280,Z5315,Z1280,Z1280⟩,⟨(R u42 Z2256 42),Z6080,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3165 127),Z6832,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4430 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,(R Z5469 u100 100),Z1514,Z1514⟩,⟨Z2477,(R Z6226 u118 118),Z2477,Z2477⟩,⟨(R u127 Z3295 127),Z7023,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4698,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u34 Z1819 34),Z5628,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6510,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3596,Z7183,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R Z7246 u118 118),(R u1 Z9 1)⟩,⟨(R Z915 u90 90),(R Z4763 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨(R Z2750 u118 118),Z6587,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7618,(R u65 Z232 65)⟩,⟨Z1095,(R Z4889 u72 72),Z1095,Z1095⟩,⟨(R Z2134 u106 106),Z5967,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z6714,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4292,(R Z7789 u118 118),Z512⟩,⟨Z1393,(R Z5363 u100 100),Z1393,Z1393⟩,⟨Z2329,Z6124,Z2329,Z2329⟩,⟨(R Z3225 u118 118),Z6877,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z711,Z4502,Z711,Z711⟩,⟨Z1550,(R (R Z5521 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u49 Z2520 49),Z6280,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3375,Z7070,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7282,(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z4801 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2001,(R Z5775 u100 100),Z2001,Z2001⟩,⟨(R u127 Z2837 127),(R Z6624 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z290,(R Z4006 u72 72),(R Z7658 u118 118),Z290⟩,⟨Z1174,(R (R Z5088 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u42 Z2155 42),Z6015,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3095 u52 52),Z6755,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z601 76),Z4348,(R Z7825 u118 118),(R u76 Z601 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5413,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u42 Z2355 42),Z6152,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3249 127),Z6912,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4568 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6406,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z7119,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7378,(R u65 Z69 65)⟩,⟨Z1053,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1053,Z1053⟩,⟨Z2030,Z5831,Z2030,Z2030⟩,⟨(R (R Z2909 u88 88) u118 118),Z6654,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4048 u72 72),Z7700,(R u79 Z346 79)⟩,⟨(R u24 (R Z1203 u20 20) 24),Z5143,(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨Z3124,Z6817,Z3124,Z3124⟩⟩,⟨⟨Z618,(R (R Z4406 u26 26) u90 90),Z618,Z618⟩,⟨Z1492,Z5441,Z1492,Z1492⟩,⟨Z2401,Z6198,Z2401,Z2401⟩,⟨(R u63 Z3266 63),Z6985,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4640,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1773,(R (R Z5580 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2609 49),Z6466,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3553,Z7157,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z7469,Z141⟩,⟨(R u24 Z1079 24),(R Z4854 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2059 102),Z5869,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u42 Z2968 42),(R Z6682 u118 118),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R Z7725 u118 118),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),Z5324,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u76 Z2275 76),Z6086,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3186,(R Z6837 u118 118),Z3186,Z3186⟩⟩,⟨⟨Z688,Z4452,Z688,Z688⟩,⟨(R Z1522 u26 26),Z5496,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2492,Z6232,Z2492,Z2492⟩,⟨(R u127 Z3299 127),Z7030,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4710,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u34 Z1829 34),Z5659,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6516,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3616,Z7194,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R Z7263 u118 118),(R u65 Z20 65)⟩,⟨(R Z939 u20 20),(R (R (R Z4785 u26 26) u72 72) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1959 102),Z5745,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2776 u38 38),Z6598,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,Z7626,(R u65 Z239 65)⟩,⟨Z1110,(R Z4896 u72 72),Z1110,Z1110⟩,⟨(R u42 (R u34 Z2141 34) 42),Z5995,(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨(R u127 Z3051 127),(R Z6729 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4300,Z7798,(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5372,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2340,Z6135,Z2340,Z2340⟩,⟨(R Z3229 u118 118),Z6889,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z715,(R Z4516 u100 100),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5530 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6292,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7100,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7288 u118 118),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4809 u72 72),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2007,(R Z5781 u100 100),Z2007,Z2007⟩,⟨(R u127 Z2847 127),Z6631,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4018 u72 72),Z7667,(R Z294 u72 72)⟩,⟨(R Z1180 u88 88),(R (R Z5103 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2205,Z6026,Z2205,Z2205⟩,⟨Z3100,(R Z6762 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z605 76),Z4360,Z7836,(R u76 Z605 76)⟩,⟨Z1468,(R (R Z5420 u26 26) u90 90),Z1468,Z1468⟩,⟨Z2364,(R Z6162 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z6921,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4576 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6430,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3498,Z7123,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7388,(R u1 Z92 1)⟩,⟨Z1063,(R Z4827 u72 72),Z1063,Z1063⟩,⟨Z2038,Z5853,Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6659,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4138,Z7707,(R u24 Z365 24)⟩,⟨Z1248,Z5168,Z1248,Z1248⟩,⟨(R u42 Z2243 42),Z6059,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3140 63),Z6822,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4412 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,Z5453,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6210,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7004,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1791 u33 33),(R (R Z5584 u26 26) u90 90),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6476,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3574,Z7162,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z7481 u118 118),(R Z164 u20 20)⟩,⟨Z1083,(R Z4858 u72 72),Z1083,Z1083⟩,⟨Z2083,Z5895,Z2083,Z2083⟩,⟨Z2992,Z6686,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4186,Z7770,(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5328 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨Z3197,Z6851,Z3197,Z3197⟩⟩,⟨⟨Z695,Z4466,Z695,Z695⟩,⟨Z1529,Z5503,Z1529,Z1529⟩,⟨Z2498,Z6250,Z2498,Z2498⟩,⟨Z3319,Z7042,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4720,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R u49 Z2701 49),(R Z6527 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3632,Z7226,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7271,(R u65 Z24 65)⟩,⟨(R u84 Z949 84),(R (R Z4789 u72 72) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5750,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z2806,Z6607,Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),(R Z3988 u72 72),Z7636,(R Z269 u38 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4900 u72 72),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u42 Z2146 42),Z6002,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3062 127),Z6737,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4312,Z7804,(R u79 Z555 79)⟩,⟨(R u76 Z1426 76),(R Z5379 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6899 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,Z4536,Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5536 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6318,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7109,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3733,Z7331,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1023,(R (R (R Z4813 u26 26) u72 72) u90 90),Z1023,Z1023⟩,⟨Z2015,(R Z5785 u100 100),Z2015,Z2015⟩,⟨Z2855,Z6635,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),(R Z4030 u72 72),Z7674,(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),(R (R Z5110 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2217,Z6031,Z2217,Z2217⟩,⟨Z3109,Z6781,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4376 u26 26) u90 90),(R Z7844 u118 118),(R u76 Z610 76)⟩,⟨Z1478,(R (R Z5427 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u102 Z2382 102),Z6168,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3257 127),Z6970,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4588 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5564 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6435,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3505,Z7138,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7429,(R u65 Z117 65)⟩,⟨Z1070,(R Z4834 u72 72),Z1070,Z1070⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨(R u113 Z2947 113),(R Z6668 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z370 24),Z4146,Z7714,(R u24 Z370 24)⟩,⟨(R Z1260 u26 26),Z5189,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2248,Z6071,Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R Z6827 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4418 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z5461,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6216,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7017,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4690,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5605,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6492,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7168 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z7577,Z194⟩,⟨(R u24 Z1087 24),(R (R Z4865 u72 72) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2109 u33 33),Z5935,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6695 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4264,Z7777,(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5334 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2312,Z6103,Z2312,Z2312⟩,⟨Z3209,Z6864,Z3209,Z3209⟩⟩,⟨⟨Z703,(R Z4476 u100 100),Z703,Z703⟩,⟨Z1536,Z5508,Z1536,Z1536⟩,⟨Z2504,Z6266,Z2504,Z2504⟩,⟨Z3324,Z7049,Z3324,Z3324⟩⟩,⟨⟨Z864,Z4728,Z864,Z864⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5711 u100 100),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2712 49),Z6574,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3641,Z7234,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7241,(R u1 Z4 1)⟩,⟨(R Z889 u26 26),(R (R Z4758 u72 72) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1901 102),(R Z5716 u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z6583,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3876,Z7604,(R u65 Z225 65)⟩,⟨(R u24 Z1092 24),(R Z4879 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2130 u106 106),Z5962,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6700,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4282,Z7783,(R u76 Z486 76)⟩,⟨Z1389,(R (R Z5339 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2326,Z6110,Z2326,Z2326⟩,⟨Z3219,Z6873,Z3219,Z3219⟩⟩,⟨⟨Z708,Z4494,Z708,Z708⟩,⟨(R Z1547 u90 90),(R (R Z5517 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2514 49),Z6275,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z7061,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,Z7278,(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z4798 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1978,(R Z5765 u100 100),Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z6615,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z281,(R Z4000 u72 72),Z7654,Z281⟩,⟨Z1167,(R Z5078 u100 100),Z1167,Z1167⟩,⟨(R u42 Z2152 42),Z6011,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3087,Z6747,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z595 76),Z4328,Z7819,(R u76 Z595 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5406,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2351,Z6148,Z2351,Z2351⟩,⟨(R u63 Z3244 63),Z6908,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4548,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u24 Z1617 24),(R (R Z5541 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2535 113),Z6346,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z7114,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7348,(R u65 Z63 65)⟩,⟨Z1048,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1048,Z1048⟩,⟨Z2027,Z5827,Z2027,Z2027⟩,⟨(R Z2880 u52 52),Z6649,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4040 u72 72),Z7684,(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),Z5116,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2229,Z6039,Z2229,Z2229⟩,⟨(R u116 Z3115 116),Z6807,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4398 u26 26) u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1483,(R Z5433 u100 100),Z1483,Z1483⟩,⟨Z2390,Z6186,Z2390,Z2390⟩,⟨(R u127 Z3263 127),(R Z6980 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4634,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R (R Z5577 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2606 49),Z6448,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3546,Z7151,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7454,(R u65 Z129 65)⟩,⟨Z1076,(R (R Z4849 u72 72) u100 100),Z1076,Z1076⟩,⟨(R Z2053 u38 38),Z5865,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2958 113),Z6674,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4166,(R Z7721 u118 118),(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),Z5316,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,Z6082,Z2259,Z2259⟩,⟨(R u127 Z3166 127),Z6833,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨Z1515,(R Z5470 u100 100),Z1515,Z1515⟩,⟨Z2478,(R Z6227 u118 118),Z2478,Z2478⟩,⟨(R u127 Z3296 127),Z7026,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4700,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u34 Z1820 34),Z5640,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6512,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3602,(R Z7186 u118 118),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7258,(R u1 Z12 1)⟩,⟨Z917,(R Z4764 u72 72),Z917,Z917⟩,⟨Z1923,Z5740,Z1923,Z1923⟩,⟨Z2764,Z6588,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7622,(R u65 Z233 65)⟩,⟨Z1096,(R Z4890 u72 72),Z1096,Z1096⟩,⟨Z2135,Z5982,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6719,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4294,Z7790,(R u15 Z531 15)⟩,⟨Z1394,Z5369,Z1394,Z1394⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨Z3226,Z6880,Z3226,Z3226⟩⟩,⟨⟨Z712,Z4504,Z712,Z712⟩,⟨(R Z1551 u90 90),(R (R (R Z5522 u26 26) u90 90) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2522 49),(R Z6286 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3376,Z7071,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7283,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4802 u72 72),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2002,(R Z5777 u100 100),Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6626,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4008 u72 72),Z7659,(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),Z5098,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 (R u34 Z2156 34) 42),Z6016,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨(R Z3096 u52 52),Z6757,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z602 76),Z4352,Z7826,(R u76 Z602 76)⟩,⟨Z1447,Z5414,Z1447,Z1447⟩,⟨Z2358,Z6154,Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z6913,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4570 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1653 u88 88),(R (R (R Z5547 u26 26) u90 90) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2540 113),Z6422,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,Z7120,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3762,Z7382,(R Z87 u98 98)⟩,⟨Z1057,(R (R (R Z4824 u26 26) u72 72) u90 90),Z1057,Z1057⟩,⟨Z2035,Z5832,Z2035,Z2035⟩,⟨Z2912,Z6655,Z2912,Z2912⟩⟩,⟨⟨(R Z349 u72 72),Z4128,Z7701,(R Z349 u72 72)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5144,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2240,Z6051,Z2240,Z2240⟩,⟨(R u63 Z3127 63),Z6818,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4408 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z5442,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6202,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z6987,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4646,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u33 33),(R (R Z5581 u26 26) u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2610 49),Z6470,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,Z7158,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z148,Z3854,(R Z7472 u118 118),Z148⟩,⟨(R u24 Z1080 24),(R Z4855 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2064,Z5870,Z2064,Z2064⟩,⟨(R u42 Z2971 42),(R Z6683 u118 118),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z437 65),Z4176,Z7726,(R u65 Z437 65)⟩,⟨Z1287,Z5325,Z1287,Z1287⟩,⟨(R u76 Z2278 76),Z6087,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3188,Z6838,Z3188,Z3188⟩⟩,⟨⟨Z689,Z4456,Z689,Z689⟩,⟨(R Z1525 u26 26),Z5497,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2493,Z6234,Z2493,Z2493⟩,⟨(R u127 Z3300 127),Z7033,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4712,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1831 34),Z5661,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6518,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3618,Z7195,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7264,(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z4786 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1965 102),Z5747,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2777 u38 38),Z6599,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z244,Z3886,Z7629,Z244⟩,⟨Z1119,(R Z4897 u72 72),Z1119,Z1119⟩,⟨(R u42 Z2142 42),Z5996,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3056 127),Z6730,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4302,Z7799,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5374 u100 100),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨Z2341,Z6136,Z2341,Z2341⟩,⟨(R u63 Z3232 63),Z6890,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z4524,Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5531 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6298,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,Z7101,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,Z7289,(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4810 u72 72),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2009,(R Z5782 u100 100),Z2009,Z2009⟩,⟨(R u127 Z2849 127),Z6632,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,(R Z4020 u72 72),Z7668,Z300⟩,⟨Z1181,(R (R Z5104 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2209,Z6027,Z2209,Z2209⟩,⟨(R u116 Z3105 116),Z6763,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z606 76),Z4364,(R Z7838 u118 118),(R u76 Z606 76)⟩,⟨Z1469,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1469,Z1469⟩,⟨(R u42 Z2367 42),(R Z6163 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3254 127),Z6935,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4578 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R (R Z5561 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2548 49),Z6431,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R Z7390 u118 118),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z4828 u72 72) u100 100),Z1064,Z1064⟩,⟨Z2039,Z5854,Z2039,Z2039⟩,⟨(R u113 Z2940 113),Z6660,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z4140,Z7711,Z366⟩,⟨(R Z1256 u26 26),Z5183,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2244 42),Z6066,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3151 127),Z6823,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4413 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R Z5454 u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6212,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7007 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4682,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R (R Z5585 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6478,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3575,Z7163,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3862,(R Z7484 u118 118),(R (R Z165 u12 12) u20 20)⟩,⟨Z1084,(R (R Z4860 u72 72) u100 100),Z1084,Z1084⟩,⟨(R u42 Z2084 42),Z5903,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3002,Z6687,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4188,Z7771,(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5329 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2300,Z6099,Z2300,Z2300⟩,⟨Z3198,(R Z6854 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z696,Z4468,Z696,Z696⟩,⟨Z1530,Z5504,Z1530,Z1530⟩,⟨Z2501,Z6258,Z2501,Z2501⟩,⟨Z3320,Z7046,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4722,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1891,Z5700,Z1891,Z1891⟩,⟨(R u49 Z2705 49),Z6530,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7273,(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R Z4791 u72 72),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5751,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z2814 63),Z6610,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3992 u72 72),Z7638,(R Z270 u38 38)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4901 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u42 (R u34 Z2147 34) 42),Z6003,(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨(R u127 Z3063 127),Z6739,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4314 u26 26) u90 90),Z7807,(R u79 Z556 79)⟩,⟨Z1427,(R Z5380 u100 100),Z1427,Z1427⟩,⟨Z2345,Z6143,Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z6900,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,Z4538,Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5537 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6323,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7110,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7332,(R u1 Z43 1)⟩,⟨Z1025,(R (R (R Z4814 u26 26) u72 72) u90 90),Z1025,Z1025⟩,⟨Z2016,Z5823,Z2016,Z2016⟩,⟨Z2859,Z6636,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),(R Z4032 u72 72),Z7677,(R u15 Z315 15)⟩,⟨(R u24 Z1190 24),(R (R Z5111 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2218,Z6032,Z2218,Z2218⟩,⟨(R u116 Z3111 116),Z6782,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4378 u26 26) u90 90),Z7845,(R u76 Z611 76)⟩,⟨Z1479,(R (R Z5428 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u102 Z2383 102),Z6170,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),Z6971,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4626,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 (R u34 Z1726 34) 42),(R (R Z5565 u26 26) u90 90),(R u42 (R u34 Z1726 34) 42),(R u42 (R u34 Z1726 34) 42)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6442 u118 118),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3517,Z7139,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R Z7432 u118 118),(R u65 Z118 65)⟩,⟨Z1071,(R Z4835 u72 72),Z1071,Z1071⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,⟨(R u113 Z2952 113),Z6669,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4150 u100 100),(R Z7716 u118 118),(R u24 Z372 24)⟩,⟨Z1273,Z5190,Z1273,Z1273⟩,⟨Z2250,Z6075,Z2250,Z2250⟩,⟨(R u127 Z3162 127),Z6828,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4420 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z5462,Z1504,Z1504⟩,⟨Z2454,Z6218,Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R Z7020 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4692,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z5606,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z6502,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7169,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,Z7581,(R u1 Z200 1)⟩,⟨(R u24 Z1088 24),(R (R Z4866 u72 72) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2121,(R Z5947 u118 118),Z2121,Z2121⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6696 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4268,Z7778,Z455⟩,⟨Z1366,(R (R Z5335 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2313,Z6104,Z2313,Z2313⟩,⟨Z3210,(R Z6867 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z704,Z4482,Z704,Z704⟩,⟨Z1540,(R (R Z5509 u26 26) u90 90),Z1540,Z1540⟩,⟨Z2505,Z6267,Z2505,Z2505⟩,⟨Z3326,(R Z7051 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4732,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z5712 u100 100),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2717 49),Z6575,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,(R Z7236 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,Z7242,(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z4760 u72 72),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1905 102),Z5726,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z6584,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,Z7611,(R u65 Z226 65)⟩,⟨Z1093,(R Z4880 u72 72),Z1093,Z1093⟩,⟨(R Z2131 u106 106),Z5963,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6710 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4284,Z7786,(R u76 Z496 76)⟩,⟨Z1390,Z5341,Z1390,Z1390⟩,⟨Z2327,Z6118,Z2327,Z2327⟩,⟨Z3222,Z6874,Z3222,Z3222⟩⟩,⟨⟨Z709,Z4496,Z709,Z709⟩,⟨(R Z1548 u90 90),(R (R Z5518 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2515 49),Z6276,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z7062,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,Z7279,(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1980,(R Z5766 u100 100),Z1980,Z1980⟩,⟨Z2829,(R Z6622 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R u102 Z282 102),(R Z4002 u72 72),Z7655,(R u102 Z282 102)⟩,⟨Z1168,Z5084,Z1168,Z1168⟩,⟨(R u42 (R u34 Z2153 34) 42),Z6012,(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨(R Z3092 u52 52),Z6752,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4332 u100 100),Z7822,(R u76 Z599 76)⟩,⟨(R u84 Z1438 84),Z5408,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2352,Z6150,Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z6910,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4550,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u24 Z1623 24),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2536 113),Z6347,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z7116 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7351 u118 118),(R u65 Z66 65)⟩,⟨Z1051,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1051,Z1051⟩,⟨Z2028,Z5828,Z2028,Z2028⟩,⟨(R u116 Z2891 116),Z6651,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4044 u72 72),(R Z7687 u118 118),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),Z5134,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2236,Z6042,Z2236,Z2236⟩,⟨(R u116 Z3117 116),Z6809,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4400 u26 26) u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1490,Z5439,Z1490,Z1490⟩,⟨(R u102 Z2394 102),Z6190,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3264,Z6981,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),Z4636,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1771,(R (R Z5578 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2607 49),Z6450,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3547,Z7152,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7456,(R u65 Z130 65)⟩,⟨(R u24 Z1077 24),(R Z4851 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2054 u38 38),Z5866,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2961,Z6675,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z4168,Z7722,(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R Z5317 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2267 u12 12),Z6083,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3177,Z6834,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4440,Z671,Z671⟩,⟨Z1516,(R Z5471 u100 100),Z1516,Z1516⟩,⟨Z2479,Z6230,Z2479,Z2479⟩,⟨(R u127 Z3297 127),Z7027,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4706,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u34 Z1822 34),Z5642,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2684 116),Z6514,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3613,Z7190,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3665,Z7260,(R (R u1 Z18 1) u33 33)⟩,⟨Z935,(R Z4767 u72 72),Z935,Z935⟩,⟨(R u102 Z1952 102),Z5741,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2768,(R Z6594 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3882,Z7623,(R u65 Z237 65)⟩,⟨Z1107,(R Z4891 u72 72),Z1107,Z1107⟩,⟨(R u42 (R u34 Z2138 34) 42),Z5986,(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨(R u127 Z3049 127),Z6720,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4296,Z7793,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z5370,Z1401,Z1401⟩,⟨Z2338,Z6127,Z2338,Z2338⟩,⟨(R Z3227 u118 118),(R Z6883 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,Z4510,Z713,Z713⟩,⟨(R Z1552 u90 90),(R (R Z5528 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6290,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7285 u118 118),Z35⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4803 u72 72) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2004,(R Z5778 u100 100),Z2004,Z2004⟩,⟨(R u127 Z2841 127),Z6627,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4010 u72 72) u100 100),Z7662,(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),Z5100,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2159 42),(R Z6022 u118 118),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3097 u52 52),Z6759,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u76 Z603 76),Z4354,Z7833,(R u76 Z603 76)⟩,⟨Z1452,(R (R Z5418 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u42 Z2360 42),Z6155,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3251 127),(R Z6915 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4572 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z5548 u26 26) u90 90) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2541,Z6423,Z2541,Z2541⟩,⟨Z3495,Z7121,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7383,Z88⟩,⟨Z1058,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1058,Z1058⟩,⟨Z2036,Z5833,Z2036,Z2036⟩,⟨(R u49 Z2920 49),Z6656,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4132,(R Z7703 u118 118),(R u24 Z356 24)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5146,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6820,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4409 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z5443,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6206,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z6988,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4648,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u33 33),(R (R Z5582 u26 26) u90 90),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6472,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3559,Z7159,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3858,Z7474,(R (R Z162 u12 12) u20 20)⟩,⟨Z1081,(R Z4856 u72 72),Z1081,Z1081⟩,⟨(R u102 Z2070 102),Z5872,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u42 Z2977 42),(R Z6684 u118 118),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4180,(R Z7728 u118 118),(R u65 Z440 65)⟩,⟨Z1341,Z5326,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R Z6094 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3194,Z6849,Z3194,Z3194⟩⟩,⟨⟨Z691,Z4458,Z691,Z691⟩,⟨(R Z1526 u26 26),Z5499,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2496,Z6242,Z2496,Z2496⟩,⟨Z3317,(R Z7036 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1833 34),Z5681,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6519,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3619,Z7197,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,Z7266,(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R Z4787 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5748,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R Z2778 u38 38),Z6600,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,(R Z3980 u72 72),(R Z7632 u118 118),Z247⟩,⟨(R Z1123 u88 88),(R Z4898 u72 72),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u42 (R u34 Z2144 34) 42),Z5998,(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨(R u127 Z3057 127),Z6731,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4304,Z7802,(R u79 Z550 79)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z5376 u100 100),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6894,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,Z4530,Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5532 u26 26) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6302,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z7106,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3722,(R Z7292 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4811 u72 72),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2010,(R Z5783 u100 100),Z2010,Z2010⟩,⟨(R u127 Z2850 127),Z6633,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4026 u72 72),Z7672,(R u15 Z305 15)⟩,⟨(R u24 Z1184 24),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2212,Z6028,Z2212,Z2212⟩,⟨(R u116 Z3106 116),Z6768,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z607 76),Z4368,Z7839,(R u76 Z607 76)⟩,⟨Z1470,(R (R Z5423 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u102 Z2376 102),Z6166,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3255 127),Z6939,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4580 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5562 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6432,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3501,(R Z7126 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7422,(R u65 Z115 65)⟩,⟨Z1065,(R Z4832 u72 72),Z1065,Z1065⟩,⟨Z2040,Z5855,Z2040,Z2040⟩,⟨(R u113 Z2943 113),(R Z6666 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z367 24),Z4142,Z7712,(R u24 Z367 24)⟩,⟨(R Z1257 u26 26),Z5186,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u42 Z2245 42),Z6067,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3152 127),Z6824,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4414 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6214,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7008,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4684,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,(R (R Z5586 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R Z6486 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3581,(R Z7165 u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3863,Z7485,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1085,(R (R Z4863 u72 72) u100 100),Z1085,Z1085⟩,⟨(R u42 Z2087 42),Z5907,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3012 u106 106),Z6688,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4260 u26 26) u90 90),Z7775,(R u65 Z449 65)⟩,⟨Z1351,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1351,Z1351⟩,⟨Z2303,Z6100,Z2303,Z2303⟩,⟨Z3200,Z6855,Z3200,Z3200⟩⟩,⟨⟨Z697,Z4470,Z697,Z697⟩,⟨Z1534,Z5506,Z1534,Z1534⟩,⟨Z2502,Z6262,Z2502,Z2502⟩,⟨Z3322,Z7047,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4724,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5704,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u49 Z2706 49),Z6531,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,Z7229,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7274,(R u65 Z26 65)⟩,⟨(R u84 Z951 84),(R Z4795 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z5752,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u63 Z2815 63),Z6611,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7641 u118 118),(R Z271 u38 38)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4902 u72 72),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u42 Z2148 42),Z6007,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3068,Z6741,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4316 u26 26) u90 90),Z7811,(R u79 Z557 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5381 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2347,Z6144,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6902,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,Z4540,Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5538 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6330,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,Z7111,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3739,Z7336,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1037,(R (R (R Z4815 u26 26) u72 72) u90 90),Z1037,Z1037⟩,⟨Z2022,Z5824,Z2022,Z2022⟩,⟨(R u24 Z2863 24),Z6637,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4034 u72 72),Z7678,(R u15 Z318 15)⟩,⟨(R u24 Z1191 24),(R (R Z5112 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨(R u116 Z3112 116),Z6786,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4380 u26 26) u90 90),(R Z7848 u118 118),(R u76 Z612 76)⟩,⟨Z1480,(R (R Z5429 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2384,Z6174,Z2384,Z2384⟩,⟨(R u127 Z3259 127),Z6973,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4628,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 (R u34 Z1727 34) 42),(R (R Z5573 u26 26) u90 90),(R u42 (R u34 Z1727 34) 42),(R u42 (R u34 Z1727 34) 42)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6445,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3519,Z7141,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,Z7433,(R u65 Z126 65)⟩,⟨Z1072,(R Z4838 u72 72),Z1072,Z1072⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z6670,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,(R Z4152 u100 100),Z7717,Z375⟩,⟨Z1274,(R (R Z5313 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u42 Z2253 42),Z6078,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3163 127),Z6830,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨Z2475,Z6219,Z2475,Z2475⟩,⟨(R u127 Z3293 127),Z7021,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4694,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1815 u100 100),(R Z5609 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z6503,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7172 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,Z7583,(R u1 Z201 1)⟩,⟨(R u24 Z1089 24),(R (R Z4867 u72 72) u100 100),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2122,Z5954,Z2122,Z2122⟩,⟨(R (R Z3016 u90 90) u106 106),Z6697,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4270,(R Z7780 u118 118),Z459⟩,⟨Z1371,(R (R Z5336 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2317,Z6106,Z2317,Z2317⟩,⟨Z3213,Z6868,Z3213,Z3213⟩⟩,⟨⟨Z705,Z4484,Z705,Z705⟩,⟨Z1541,(R (R Z5510 u26 26) u90 90),Z1541,Z1541⟩,⟨(R u49 Z2509 49),Z6270,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R (R Z4754 u26 26) u72 72) u90 90),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z1897 u33 33),(R Z5713 u100 100),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2719 49),Z6579,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7237,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,Z7243,(R u1 Z8 1)⟩,⟨(R u84 Z903 84),(R Z4762 u72 72),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1907 102),Z5728,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2745 113),Z6586,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7617,(R u65 Z227 65)⟩,⟨Z1094,(R Z4881 u72 72),Z1094,Z1094⟩,⟨(R Z2133 u106 106),Z5966,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6711 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4290,Z7787,(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,(R Z5342 u100 100),Z1392,Z1392⟩,⟨Z2328,Z6120,Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R Z6876 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,Z4500,Z710,Z710⟩,⟨(R Z1549 u90 90),(R (R Z5520 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2518 49),Z6278,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,Z7067,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,(R Z7281 u118 118),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4800 u72 72),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1989,(R Z5774 u100 100),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6623 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4004 u72 72),Z7656,(R u102 Z283 102)⟩,⟨Z1171,Z5087,Z1171,Z1171⟩,⟨(R u42 (R u34 Z2154 34) 42),Z6014,(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨Z3094,Z6753,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z600 76),Z4340,Z7823,(R u76 Z600 76)⟩,⟨(R u76 Z1439 76),Z5412,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u42 Z2354 42),Z6151,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3248 127),Z6911,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4560 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u24 Z1624 24),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2537 113),Z6402,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z7117,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7365,(R u65 Z67 65)⟩,⟨Z1052,(R (R (R Z4822 u26 26) u72 72) u90 90),Z1052,Z1052⟩,⟨Z2029,Z5830,Z2029,Z2029⟩,⟨(R u116 Z2902 116),Z6652,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4046 u72 72),Z7698,(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),(R Z5138 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2237,Z6043,Z2237,Z2237⟩,⟨Z3120,Z6813,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4404 u26 26) u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1491,Z5440,Z1491,Z1491⟩,⟨(R Z2397 u106 106),Z6191,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3265 63),Z6983,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1772,(R (R Z5579 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2608 49),Z6462,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3550,Z7153,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7467,Z139⟩,⟨(R u24 Z1078 24),(R Z4853 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2058 102),Z5867,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2965,Z6676,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4170,Z7723,(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),Z5323,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2274,Z6084,Z2274,Z2274⟩,⟨Z3182,Z6835,Z3182,Z3182⟩⟩,⟨⟨Z686,Z4450,Z686,Z686⟩,⟨Z1520,Z5486,Z1520,Z1520⟩,⟨Z2491,Z6231,Z2491,Z2491⟩,⟨(R u127 Z3298 127),(R Z7029 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4708,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1827,Z5643,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6515,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3614,Z7191,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7261,(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z4784 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1954 102),Z5743,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2775,(R Z6595 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R Z7625 u118 118),(R u65 Z238 65)⟩,⟨Z1108,(R Z4894 u72 72),Z1108,Z1108⟩,⟨(R u42 Z2139 42),Z5994,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3050 127),Z6726,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4298,(R Z7796 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),Z5371,(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2339,Z6134,Z2339,Z2339⟩,⟨(R Z3228 u118 118),Z6884,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨Z1553,(R (R Z5529 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6291,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7096,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7286,(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R Z4807 u72 72),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2006,(R Z5779 u100 100),Z2006,Z2006⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4012 u72 72) u100 100),Z7666,(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),(R (R Z5102 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R Z6023 u118 118),Z2189,Z2189⟩,⟨(R u116 Z3099 116),Z6760,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u76 Z604 76),Z4356,(R Z7835 u118 118),(R u76 Z604 76)⟩,⟨Z1464,(R (R Z5419 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u42 Z2361 42),Z6156,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3252 127),Z6916,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4574 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R (R (R Z5549 u26 26) u90 90) u100 100),Z1655,Z1655⟩,⟨(R u49 Z2546 49),Z6426,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,Z7122,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7387,(R u1 Z91 1)⟩,⟨Z1059,(R Z4826 u72 72),Z1059,Z1059⟩,⟨Z2037,Z5834,Z2037,Z2037⟩,⟨(R u49 Z2921 49),Z6658,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4136 u26 26) u90 90),Z7704,(R u24 Z359 24)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u63 Z3136 63),Z6821,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4410 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6207,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6990 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R Z1789 u33 33),(R (R Z5583 u26 26) u90 90),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6474,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3572,(R Z7161 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,Z7479,(R Z163 u12 12)⟩,⟨Z1082,(R Z4857 u72 72),Z1082,Z1082⟩,⟨(R (R Z2081 u72 72) u100 100),Z5883,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z2987 u26 26),Z6685,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,Z7729,(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5327 u26 26) u90 90),Z1343,Z1343⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6095 u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3195,Z6850,Z3195,Z3195⟩⟩,⟨⟨Z694,Z4460,Z694,Z694⟩,⟨Z1528,Z5502,Z1528,Z1528⟩,⟨Z2497,Z6246,Z2497,Z2497⟩,⟨Z3318,Z7041,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4718,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u52 52),Z5683,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2700,(R Z6526 u118 118),Z2700,Z2700⟩,⟨Z3620,(R Z7200 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7267,(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R Z4788 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5749,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R Z2779 u38 38),Z6603,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z261,(R Z3986 u72 72),Z7634,Z261⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4899 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u42 (R u34 Z2145 34) 42),Z5999,(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨(R u127 Z3061 127),Z6736,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4310,Z7803,(R u79 Z551 79)⟩,⟨(R u84 Z1425 84),(R Z5378 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2343,Z6139,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z6895,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,Z4532,Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5534 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6306,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z7107,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,Z7296,(R u1 Z41 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4812 u72 72),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2013,(R Z5784 u100 100),Z2013,Z2013⟩,⟨(R u127 Z2852 127),Z6634,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4028 u72 72),Z7673,(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R (R Z5109 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2214,Z6030,Z2214,Z2214⟩,⟨(R u116 Z3108 116),Z6774,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4372 u26 26) u90 90),(R Z7842 u118 118),(R u76 Z609 76)⟩,⟨Z1471,(R (R Z5425 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2377,Z6167,Z2377,Z2377⟩,⟨(R u127 Z3256 127),(R Z6944 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4584 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5563 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6434,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3503,Z7127,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7427,(R u65 Z116 65)⟩,⟨Z1069,(R Z4833 u72 72),Z1069,Z1069⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,⟨(R u113 Z2946 113),(R Z6667 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4144,Z7713,(R u24 Z369 24)⟩,⟨(R Z1259 u26 26),Z5187,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2247,Z6070,Z2247,Z2247⟩,⟨(R u127 Z3153 127),Z6825,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4416 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,Z5460,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6215,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z7015,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4688,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z5587,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6490,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,Z7166,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3864,Z7573,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1086,(R (R Z4864 u72 72) u100 100),Z1086,Z1086⟩,⟨(R u42 Z2090 42),Z5931,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z3013 u90 90),(R Z6694 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4262,Z7776,(R u65 Z450 65)⟩,⟨Z1355,(R (R Z5332 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2304,Z6102,Z2304,Z2304⟩,⟨Z3201,Z6858,Z3201,Z3201⟩⟩,⟨⟨Z702,(R Z4474 u100 100),Z702,Z702⟩,⟨Z1535,Z5507,Z1535,Z1535⟩,⟨Z2503,Z6263,Z2503,Z2503⟩,⟨Z3323,Z7048,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4726,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z5709 u100 100),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u49 Z2707 49),Z6570,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7233,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R Z7276 u118 118),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R Z4796 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z5763 u100 100),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u63 Z2823 63),Z6612,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7642,(R Z272 u38 38)⟩,⟨Z1129,(R Z4903 u72 72),Z1129,Z1129⟩,⟨(R u42 (R u34 Z2150 34) 42),Z6008,(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),Z4320,Z7814,(R u76 Z593 76)⟩,⟨(R u84 Z1429 84),Z5393,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2348,Z6146,Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z6905,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,Z4542,Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5539 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6334,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7112,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3741,Z7338,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1045,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z1045,Z1045⟩,⟨Z2024,Z5825,Z2024,Z2024⟩,⟨(R u24 Z2874 24),Z6639,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4036 u72 72),(R Z7680 u118 118),(R u15 Z320 15)⟩,⟨(R u24 Z1192 24),(R (R Z5113 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2223,Z6035,Z2223,Z2223⟩,⟨Z3113,Z6788,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z613 76),(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7851 u118 118),(R u76 Z613 76)⟩,⟨Z1481,(R (R Z5430 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u102 Z2388 102),Z6175,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3260 127),Z6975,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4630,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z5574 u26 26) u90 90),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2576 113),Z6446,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3524,Z7144,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,Z7437,(R u65 Z127 65)⟩,⟨Z1074,(R Z4846 u72 72),Z1074,Z1074⟩,⟨(R Z2051 u38 38),Z5863,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2955 113),Z6671,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4158,Z7718,Z406⟩,⟨Z1277,Z5314,Z1277,Z1277⟩,⟨(R u42 Z2254 42),Z6079,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3164 127),Z6831,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4428,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R Z5465 u100 100),Z1510,Z1510⟩,⟨Z2476,Z6220,Z2476,Z2476⟩,⟨(R u127 Z3294 127),Z7022,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4696,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R Z5613 u100 100),Z1817,Z1817⟩,⟨(R u116 Z2678 116),Z6507,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3595,Z7177,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,Z7587,(R u1 Z213 1)⟩,⟨(R u24 Z1090 24),(R Z4877 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2125,Z5955,Z2125,Z2125⟩,⟨(R (R Z3017 u90 90) u106 106),Z6698,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4274 u100 100),Z7781,(R u42 Z466 42)⟩,⟨Z1382,(R (R Z5337 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2318,Z6107,Z2318,Z2318⟩,⟨Z3215,Z6869,Z3215,Z3215⟩⟩,⟨⟨Z706,Z4490,Z706,Z706⟩,⟨Z1542,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2510 49),Z6271,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨(R Z887 u20 20),(R Z4755 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5714 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z6580,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7239,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35995 ok35995)
