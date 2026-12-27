import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s31686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 1564815) (lf 702640709391581200) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 9150512901047276126260) (lf 1663051) (lf 1663051)) (node (lf 1974507) (lf 118756651761676) (lf 1974507) (lf 1974507))) (node (node (lf 2885787659) (lf 107212048072720) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 819740897712635932) (lf 16040452263) (lf 16040452263)) (node (lf 50033618231379) (lf 1117012567778066522) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 112163272884268) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 837768490630152232) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 12819251250) (lf 14564384969) (lf 14564384969)) (node (lf 17248788669) (lf 115461874925636) (lf 17248788669) (lf 17248788669))) (node (node (lf 972878685320429704) (lf 102265520816186) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564855) (lf 1116994970222805036) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004418179181199434) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 8117513249515194957880) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 1080943082922639376) (lf 1368227) (lf 1368227)) (node (lf 51132727140427) (lf 1117002670965456950) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 9002839847275296391180) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 109964250284060) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619602099) (lf 9150395794262824747036) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995625029) (lf 981902372551442516) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077785) (lf 9003056024455457079316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 95668450885678) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 5637668904) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 14497079384) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 14764703824) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 117660831105088) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1080976068271767596) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 1099000919389798492) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 972880879511273532) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 927820693310537744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 113263120072768) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105585) (lf 8117513225325939146764) (lf 2105585) (lf 2105585))) (node (node (lf 918820095555379338) (lf 100066497314856) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64324987412501) (lf 981894680399265820) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 122604673957896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283577) (lf 111062083518506) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838659603) (lf 107214463828020) (lf 5838659603) (lf 5838659603)) (node (lf 138001394393259) (lf 1080977167783411752) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 860290894329774122) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 6936804527508742930474) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 136352864952440) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027664488512300269574) (lf 6863008549512073887796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 111059801817096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 972885277557784644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 107212047712272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 9150512881256066826256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 981896882375311436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306045013) (lf 134150351650836) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706439) (lf 131952334995496) (lf 13892706439) (lf 13892706439)) (node (lf 846777897163571348) (lf 1116978477548601372) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804116164807) (lf 14966489108) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 107764488110136) (lf 2056427) (lf 2056427))) (node (node (lf 14563860617) (lf 109964250497078) (lf 14563860617) (lf 14563860617)) (node (lf 33539064438813) (lf 98960341893164) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585317652275527712) (lf 1044940129259290680) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3293449) (lf 7453367412465659838520) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 1117005968225271886) (lf 221207) (lf 221207)) (node (lf 119310502125765) (lf 1116991671687970868) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117020816129425608) (lf 990866690986868744) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359055) (lf 8117540281008563880010) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 7526974222785304559632) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 1116991671688134708) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175112397) (lf 6789149493632830849036) (lf 16175112397) (lf 16175112397))) (node (node (lf 10403029131) (lf 1116999919636250640) (lf 10403029131) (lf 10403029131)) (node (lf 16174669969) (lf 918820090991181852) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020455122562727954) (lf 8855365009061525962828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 7748542319452104507412) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 13086916652) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 98961684070440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 12819333180) (lf 1794139) (lf 1794139)) (node (lf 1810621) (lf 134153572876356) (lf 1810621) (lf 1810621))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 5637668908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 122609640030288) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 9003002001051137835064) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 918813493921415184) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 1116992771199762486) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 882782498147827724) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017446539126980612) (lf 927848736091652124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133603213631667) (lf 837755296893321244) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 1117024657037197396) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 103365233573926) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046450943836164) (lf 918841538044854318) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 113263120072744) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 15570821224) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 120960372670546) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 131954482479168) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512599404548) (lf 1117005965339246636) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 630578719991365640) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 7969939299124273365052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 963880281084444688) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758931085) (lf 136352864600128) (lf 13758931085) (lf 13758931085)) (node (lf 7986896947) (lf 9003001976861882023948) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 10939269160) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 918820091528314908) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 1099000913752653832) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 127554758180906) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237127) (lf 927840490224205876) (lf 1237127) (lf 1237127)) (node (lf 138001260044443) (lf 131948912214056) (lf 138001260044443) (lf 138001260044443)) (node (lf 51132995575837) (lf 1004410480989077554) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018097) (lf 8117513241818613563434) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386137229) (lf 112163272949836) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 837768491032854580) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 127552476479496) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293509) (lf 8560235113882099269700) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292462395396) (lf 878297594512916496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1351112876580225036) (lf 1116971880478834704) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5436465229) (lf 963883583377424462) (lf 5436465229) (lf 5436465229)) (node (lf 112434528969722038816768052) (lf 6936804515414115024916) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361882121) (lf 95668450738220) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675319574676) (lf 102258474057768) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571270) (lf 1004410478975811604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 127555697705016) (lf 16846315707) (lf 16846315707))) (node (node (lf 14563942549) (lf 963877534855512118) (lf 14563942549) (lf 14563942549)) (node (lf 33538661785629) (lf 963869282075574316) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 122608700489796) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 8117450199120411656248) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 119857706909780) (lf 1319067) (lf 1319067)) (node (lf 119310502125705) (lf 963880283500363828) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960523) (lf 6789068428839538032652) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 990910671452045392) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 532513) (lf 8855139796094808195088) (lf 532513) (lf 532513)) (node (lf 120410416455883) (lf 837769591886659638) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 89620667007004) (lf 13624270987) (lf 13624270987)) (node (lf 16107552912) (lf 981870486713892892) (lf 16107552912) (lf 16107552912)) (node (lf 981902380672499858) (lf 1080976068271833164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 7969939277134040809492) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 119859854393388) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1116992771199516712) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978123) (lf 13289119814) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 13556645962) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 112163608428588) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 134155384815696) (lf 1597603) (lf 1597603)) (node (lf 3375405) (lf 882808886426894396) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 810727102059282448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458639373) (lf 1116994970222854202) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662138960) (lf 9002893890470824935436) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112710479093899) (lf 981874339434151964) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 9150422815860589019164) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076821) (lf 1004379691844468744) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554793) (lf 11140726822) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925139) (lf 107214061338670) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487979) (lf 136352864600104) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1004400584578973734) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 134154915053656) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 113263121031246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 918844288368394372) (lf 1117010363385823276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 7748299118475156291592) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8560262131081817030716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 13086556195) (lf 10134560903) (lf 10134560903)) (node (lf 58827026571307) (lf 7600977371862391160848) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535523139655) (lf 1080976068271767616) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 103364025614356) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 112161125400616) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 9150503880653881835548) (lf 134702591025331) (lf 134702591025331)) (node (lf 12617969311018801217558) (lf 1004403881369075724) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445854497302812360888) (lf 108863597101106) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 981891933230809140) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 1117024657037197352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510666272924) (lf 1004418177570586674) (lf 121510666272924) (lf 121510666272924)) (node (lf 3219847) (lf 7231970454783723536440) (lf 3219847) (lf 3219847))) (node (node (lf 6936696433977169445004) (lf 1080976073842098252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007083520135) (lf 837768492375031860) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757368004648) (lf 828737103596027912) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342663) (lf 9002983993249698086980) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110510650499207) (lf 89619861864464) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810471) (lf 837755296490520604) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465169) (lf 117661166649428) (lf 5436465169) (lf 5436465169)) (node (lf 16443662517) (lf 8560117993903508357140) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389081661512712200) (lf 100066497314860) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796951) (lf 113254932512808) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 1004418175557320724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 12617121852) (lf 2056437) (lf 2056437))) (node (node (lf 12416458889) (lf 102265520652346) (lf 12416458889) (lf 12416458889)) (node (lf 12685058205) (lf 109963377033260) (lf 12685058205) (lf 12685058205)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 909828285167910968) (lf 3522833) (lf 3522833))) (node (node (lf 1826977) (lf 136352529055828) (lf 1826977) (lf 1826977)) (node (lf 128106595131529) (lf 7600977391653600460852) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056427) (lf 8117234002149041668108) (lf 2056427) (lf 2056427)) (node (lf 3342675) (lf 1099005860212703312) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 918813493921382416) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 1116992771199598646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 7748461250260765179916) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 878304192388087836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30240126951443) (lf 6862999529118679597084) (lf 30240126951443) (lf 30240126951443)) (node (lf 51133264076883) (lf 981897974504915022) (lf 51133264076883) (lf 51133264076883)) (node (lf 2039929) (lf 8117540251321749930004) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 136352529055788) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1116994970222805032) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388745191374874) (lf 1564752) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105591) (lf 127556905664586) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 112163272884288) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 131954818023468) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1004423677678944344) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 9002893916859104002108) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298439) (lf 7896017190651223769104) (lf 127005875298439) (lf 127005875298439)) (node (lf 121509793849541) (lf 1117002671233892410) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 990868890010124300) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479093893) (lf 1116999920441557020) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 1116978477548437532) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 14966390792) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456441) (lf 127554489745446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147925125) (lf 1116999921649516590) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648939) (lf 981896874993221672) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 1004418176765280294) (lf 6241869901) (lf 6241869901)) (node (lf 8658034801) (lf 828753596270444582) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 117661167542358) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 9150395804158429397038) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 97865662087176) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 909834882237677636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 113260637044803) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 927820693713305616) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920481182758551566) (lf 136347495596096) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846315731) (lf 115458653700116) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 13086916648) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447573) (lf 8855364982673246896156) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415315) (lf 122604942393356) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 120958225186866) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659209) (lf 837769597188259894) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026797) (lf 95663149137964) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241853521) (lf 122607895183416) (lf 6241853521) (lf 6241853521)) (node (lf 3350935) (lf 7969840217733447778360) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 963883583041880142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7896134315035445444742) (lf 918833285130879028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 9002893888271801679880) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293515) (lf 972888576092667978) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490069641) (lf 918841536031588368) (lf 13490069641) (lf 13490069641)) (node (lf 11745452199) (lf 85767544438812) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 981902379933450326) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443547829) (lf 7748479269057321205780) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520417976457) (lf 13086752812) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 136347495268392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 12819152934) (lf 8120901719) (lf 8120901719)) (node (lf 2105589) (lf 127555966140476) (lf 2105589) (lf 2105589))) (node (node (lf 828750302433935496) (lf 918836589504331834) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516155) (lf 102258876825644) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1004423676470984774) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 990893079265935416) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 1080983768276009050) (lf 1826971) (lf 1826971)) (node (lf 1044945627757707400) (lf 8855355988668131672116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 9003056058540317540434) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 702640709660016656) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 963869282075836468) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175161549) (lf 120955675049996) (lf 16175161549) (lf 16175161549))) (node (node (lf 5033271307) (lf 963877532305375248) (lf 5033271307) (lf 5033271307)) (node (lf 16040452239) (lf 837755296490553372) (lf 16040452239) (lf 16040452239)) (node (lf 47834460741651) (lf 1117024662405972080) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986667575) (lf 8117450179329202356244) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 113260637044780) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 98960341893160) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 14966734898) (lf 16711885015) (lf 16711885015)) (node (lf 2007261) (lf 118760409858116) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320413320) (lf 107214866645050) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564847) (lf 13422297132) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1004421477716131914) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 8560235107285029503032) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 1116971880478474256) (lf 1400995) (lf 1400995)) (node (lf 44535388921869) (lf 918834385179476022) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 846753701128798220) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 918823944650850332) (lf 42334217707533) (lf 42334217707533)) (node (lf 133602945179827) (lf 6863008536317934354460) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 1080981565829988436) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 93469628776486) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 107214061174830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 119852807749672) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 14967046232) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 15570108496) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 119857706909760) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128261) (lf 113255335444524) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876165) (lf 1099005865245966440) (lf 1876165) (lf 1876165)) (node (lf 3227955) (lf 990895278289190972) (lf 3227955) (lf 3227955)))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322024707295297670) (lf 918844284810657808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 13422460992) (lf 13758980237) (lf 13758980237)) (node (lf 1990771) (lf 9002956940865608237068) (lf 1990771) (lf 1990771))) (node (node (lf 918820095354028164) (lf 107214597963816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538930286613) (lf 1080973872201596956) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 1004418174752014344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641238745) (lf 11409162282) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838659591) (lf 109963243708468) (lf 5838659591) (lf 5838659591)) (node (lf 102816351084699) (lf 1117005965339246632) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 1004410480452206634) (lf 6241820749) (lf 6241820749)) (node (lf 1056833) (lf 7969822195638356869162) (lf 1056833) (lf 1056833))) (node (node (lf 103914654638221) (lf 136352865214584) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736546106338197510) (lf 819754092523339828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 9127460872) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 990899676335702084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 89619861700624) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 963849490866536464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 1080976074177642572) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 7231871355800711905300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 131954482479144) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675520925874) (lf 95660598984744) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 118211661586583) (lf 1004393986301149204) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 12348686392) (lf 2056411) (lf 2056411))) (node (node (lf 14564139159) (lf 918841538581725238) (lf 14564139159) (lf 14564139159)) (node (lf 35738221977645) (lf 109963242799148) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337443753328672) (lf 1098983324787834936) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3326217) (lf 882806687403638840) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 1117005970372755534) (lf 221199) (lf 221199)) (node (lf 128106595147973) (lf 918844287226576948) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465800) (lf 8117513223126915891208) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408207) (lf 972892974139195472) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 270365) (lf 7600761199080276983824) (lf 270365) (lf 270365)) (node (lf 99739700883462732043010058) (lf 9150548929844295155764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974477) (lf 765688907835981836) (lf 1974477) (lf 1974477))) (node (node (lf 11476770955) (lf 89620666974236) (lf 11476770955) (lf 11476770955)) (node (lf 1425552) (lf 927827290380140572) (lf 1425552) (lf 1425552)) (node (lf 133605361377491) (lf 9150512914241415659596) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 945837291111841812) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 117658683621420) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 100059853537320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 14966816828) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058959936684220) (lf 13288210502) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 117653516058668) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 122610042732624) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 9003056044246666379320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 927820693310373904) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 109963645550650) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855513644349823500462) (lf 7748515293456293724172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136196747268) (lf 89620667334684) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6863008549520194945170) (lf 900822190524940316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158293) (lf 122605479125012) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 107763280150566) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981059645083369476) (lf 927837191689322542) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 13422460968) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 15571083368) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 134154512400466) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 136352529055808) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 117653516222508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 8117197971152999383048) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 8117513251714218213436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 981894679593959440) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738445) (lf 927853678659469376) (lf 14832738445) (lf 14832738445)) (node (lf 7718199347) (lf 91269397528596) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 13086752808) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966136852) (lf 7896125283639350624284) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426781003847) (lf 1004384090159480844) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956054201) (lf 101167015591986) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1499287) (lf 927848737702264884) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 136347495596072) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853197) (lf 1004411580500721714) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 8560118010396182773810) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 963882483530252364) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986823) (lf 900822192135553076) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642281) (lf 134149546344456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 9002956971651933814852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292932182022) (lf 878301992559493136) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 164930771066892) (lf 9150548910053085855760) (lf 164930771066892) (lf 164930771066892)) (node (lf 62127843434573) (lf 981897981886939214) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724904574675183108148) (lf 7231952420594004721684) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44532435656717) (lf 107214061027372) (lf 44532435656717) (lf 44532435656717)) (node (lf 1098981675520925844) (lf 4295327784) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8191327264458147414166) (lf 1004411578487455764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416360585) (lf 981891933365026870) (lf 12416360585) (lf 12416360585)) (node (lf 103916399665309) (lf 981883680853491756) (lf 103916399665309) (lf 103916399665309)) (node (lf 827459) (lf 1004418178778546244) (lf 827459) (lf 827459)) (node (lf 3375377) (lf 8560172056890246201400) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 119859854393428) (lf 1319063) (lf 1319063)) (node (lf 128106595147913) (lf 981894682009878580) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255266891) (lf 666609716033650700) (lf 8255266891) (lf 8255266891)) (node (lf 3211601) (lf 1044953867785797712) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1319069) (lf 9150287701274697891856) (lf 1319069) (lf 1319069)) (node (lf 8634058124478226456770) (lf 109963377115190) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 7231952416195958210572) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 85766403620892) (lf 11476885643) (lf 11476885643)) (node (lf 1966224) (lf 1080949679992438812) (lf 1966224) (lf 1966224)) (node (lf 1089988771729391762) (lf 1117004865827668044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 131952334995500) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 102258876825640) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 14966898758) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 115462277578826) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 13423108160) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 113263120072748) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1004421478253002834) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 7748515319844572790844) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 7527082309176361648144) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 918844287629230138) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657395039200723024) (lf 909804095912099852) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 109961632284700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610181) (lf 1004384089891045384) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554777) (lf 115459861659686) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516339626131) (lf 963877534318641198) (lf 99516339626131) (lf 99516339626131)) (node (lf 67623924949035) (lf 927853678659469352) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 127558113624156) (lf 1827007) (lf 1827007))) (node (node (lf 86322065875085) (lf 13423108180) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 6862999539014284247086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 9002677715489687502856) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9002983988851651575868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 107214061027363) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 918813494458548240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806791) (lf 1117004865827602496) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 107762072190996) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 113260637044776) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 927827290783072284) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788950) (lf 1004410478438940684) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445854497302812229816) (lf 11946033202) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159239) (lf 1080962877555081268) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 95661806960684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1004410481391730744) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 7453331383668640809016) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 1117004870861127756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 8043618184630142189620) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 7969822176946659196936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162443) (lf 9003002007648207601732) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004103) (lf 107212047908880) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 85766202261532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 119860189937748) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114405) (lf 9002839851673342902292) (lf 16712114405) (lf 16712114405))) (node (node (lf 79724190736521) (lf 102265520603180) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508531) (lf 5637505064) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 1004421474092253204) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 115461338054716) (lf 2056413) (lf 2056413))) (node (node (lf 14563942537) (lf 107214866481210) (lf 14563942537) (lf 14563942537)) (node (lf 103916332548252) (lf 918834384642424876) (lf 103916332548252) (lf 103916332548252)) (node (lf 106994141370981130044981282) (lf 122608834707526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 7969903268128231079992) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 128107668906121) (lf 918833285667848244) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925323) (lf 91268860657676) (lf 1925323) (lf 1925323)) (node (lf 3424597) (lf 8117540285406610391122) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 927820693310341136) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 918844287360794678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 7969822179145682452492) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 89620667170844) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 810733699129049116) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369477) (lf 1080977167783460942) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393833) (lf 8560262109091584475156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 13422297128) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191309338) (lf 1826896) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105583) (lf 134153975529546) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 113260637044800) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 136352864600108) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 1044953873624399960) (lf 1908965) (lf 1908965)) (node (lf 3440943) (lf 909830484191166524) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 8855247882485865283600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980293) (lf 918836584202731578) (lf 13758980293) (lf 13758980293)) (node (lf 1974511) (lf 1044912086343876620) (lf 1974511) (lf 1974511))) (node (node (lf 702640716170477700) (lf 10939105320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864371) (lf 918844285615964188) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 1004393985495842824) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775325369) (lf 134151559610406) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810733704834072708) (lf 819754099167117364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916399648923) (lf 1080976068271767592) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 1004421475300212774) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 7748515307749944885286) (lf 1056889) (lf 1056889))) (node (node (lf 121506572230797) (lf 119860190797914) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 837765193840148526) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 7969903274725300846660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 13086916643) (lf 11208417415) (lf 11208417415)) (node (lf 837765199679471754) (lf 7896134284241535614992) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920481182758518798) (lf 927853686846767180) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846315699) (lf 118757188632596) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 117660831105064) (lf 11745222795) (lf 11745222795)) (node (lf 134702859493557) (lf 963856087936303132) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1004421473555382284) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332443) (lf 127555295051826) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416376981) (lf 100066497396790) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026781) (lf 1116988373152940076) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657805393) (lf 1004418177973239864) (lf 8657805393) (lf 8657805393)) (node (lf 3482023) (lf 8117414170323392626744) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615890572) (lf 981897979403911246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 98961684168756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 909801896888844296) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 990902974870585418) (lf 3375437) (lf 3375437)))) (node (node (node (lf 900799099506311300) (lf 927831143100301328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 1116978477548240924) (lf 11745452175) (lf 11745452175)) (node (lf 7583965201) (lf 1080981571735781462) (lf 7583965201) (lf 7583965201)) (node (lf 1117027414004498612) (lf 7969840197942238478356) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731940489) (lf 13423108140) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 109962840096808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 14966636582) (lf 8120901717) (lf 8120901717)) (node (lf 17248985277) (lf 134153036005436) (lf 17248985277) (lf 17248985277))) (node (node (lf 972865490509791368) (lf 918841538850160698) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 516151) (lf 109963645501484) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1099000917913403462) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 1044936275599687736) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 1080983770423492698) (lf 1237135) (lf 1237135)) (node (lf 8560262138234951729288) (lf 9150503893848021368884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250187) (lf 108861046964236) (lf 16846250187) (lf 16846250187)) (node (lf 3178841) (lf 9003002018643323879512) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 8191210140627507527822) (lf 6641530507245635469328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829174317131) (lf 981883680853753908) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925325) (lf 127552744914956) (lf 1925325) (lf 1925325))) (node (node (lf 5033517067) (lf 981891930814890000) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 85766202294300) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618214931) (lf 927853679062138956) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 9002893894868871446548) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 113262784528428) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 109963242799144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 12819300408) (lf 16711885001) (lf 16711885001)) (node (lf 2007229) (lf 120959433146436) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 963872585778118714) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 112155286831148) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 1004423676739420234) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 9002956965054864048184) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 810727101253910544) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 9150503894947532996662) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 7969840193544191967244) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 918841536836894748) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816485367955) (lf 7527091322972686172188) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995624981) (lf 1080983764853276756) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305946681) (lf 97867675353126) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 109964250431534) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 136347495432232) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 14765514844) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 16375513168) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 119859854393408) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565911115702338) (lf 963883575726948396) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 1044938474622943292) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 927851484065415184) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738501) (lf 117661166649408) (lf 14832738501) (lf 14832738501)) (node (lf 7852679251) (lf 8117540246923703418892) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095555379332) (lf 102265520603176) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325524332597) (lf 1117002669220626460) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 1004421473286946824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238713) (lf 118758665027626) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 109964250480692) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 117653516222504) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 1004418177033715754) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 846770193803214890) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682637) (lf 927853684363739212) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 900819993112264756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243881) (lf 118756383326216) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195205) (lf 7969939303522319876164) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188959098322862084) (lf 107212047745040) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124898317) (lf 981863889644453904) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998018190) (lf 1117004871196672076) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316500) (lf 7748380189865518874644) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1187857) (lf 136350381572136) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 98959536521256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1004400583371014164) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056379) (lf 118759604551736) (lf 2056379) (lf 2056379))) (node (node (lf 10805747849) (lf 927848737836482614) (lf 10805747849) (lf 10805747849)) (node (lf 35738221977629) (lf 918833285130780716) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753263136) (lf 1004410481660166204) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3178765) (lf 7748515317645549535288) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 117653516222499) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 927851486481334324) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621449416) (lf 9002956938666584981512) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457359) (lf 990907372917112912) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 702640712344371216) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 9150566944242804670516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876173) (lf 7969759128750899150860) (lf 1876173) (lf 1876173))) (node (node (lf 13624254603) (lf 107212853018652) (lf 13624254603) (lf 13624254603)) (node (lf 1966254) (lf 85767544471580) (lf 1966254) (lf 1966254)) (node (lf 120410953375891) (lf 963882476215369804) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 990873288056635412) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 117660831105068) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 109963377033256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978131) (lf 13154902084) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056891) (lf 118760544075846) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 1080966176089964602) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 119852807749676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 120959097602128) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 7305793462074738245692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 79170474704912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 102260219052090) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 107212853379100) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 7527109337371195686940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076869) (lf 1826879) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950812216) (lf 108862791794726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83418980840616371454885892) (lf 927848737299611694) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475188) (lf 119860189937704) (lf 136351858475188) (lf 136351858475188)) (node (lf 8191345281055680184474) (lf 16376127604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 120960775323736) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 112163609403468) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115943859833552900) (lf 119852807913516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 9002956967253887303740) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1080973871396290576) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 112155823800384) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 97866467393556) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 13423108136) (lf 5301723147) (lf 5301723147)) (node (lf 103916265447603) (lf 8043699236229295472668) (lf 103916265447603) (lf 103916265447603)) (node (lf 47834326425623) (lf 12818939916) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 103366038880306) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1761431) (lf 107214463991860) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 1117010363385823272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1004413779524010034) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 7748479285549995622450) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730837) (lf 981896882039767116) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 7527109350565335220276) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 6789149491433807593480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162439) (lf 8117540277710028996676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188972292932182020) (lf 837759150552727568) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1433647) (lf 85764860084252) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 1080977173689270350) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087123332661300) (lf 7748461254658811691028) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10035389081661512728588) (lf 98966985670700) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 13422133288) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1004413777510744084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 108864268189756) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563844233) (lf 1080971125167358006) (lf 14563844233) (lf 14563844233)) (node (lf 12685107381) (lf 1116991671687872556) (lf 12685107381) (lf 12685107381)) (node (lf 876647) (lf 1004421477313478724) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 9002893914660080746552) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 131952334995540) (lf 1319055) (lf 1319055)) (node (lf 128107668906181) (lf 1080973873812209716) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 7748299120674179547148) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 1098997064119550032) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 79167790317584) (lf 10805813393) (lf 10805813393)) (node (lf 8043708269824413548682) (lf 918834384642506806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 7453313345080875483148) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 783715955829489692) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1116978477548273692) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 9150548943038434689100) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 8560235087493820203028) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 131954482479148) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 109963645501480) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191374922) (lf 13557555274) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093889000144529899582) (lf 118760812511306) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550627475) (lf 13423370304) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 13422460972) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1004423677276291154) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 7969876248729490063420) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 7600869285471334072336) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052440094493458444) (lf 927851486883987514) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161132323209296) (lf 7969903243938975268876) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 112709673787525) (lf 1080953531236483100) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 918820090991345692) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9127321608) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554745) (lf 118758396592166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312389) (lf 981891932828155950) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 112155823800360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 134155183489116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 13423370324) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 900818893197967406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 9003002003250161090620) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 107214866432035) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 8855355968876922372112) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523106831) (lf 1080977167783411776) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 111060607123476) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 113262784528424) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460787) (lf 7896134290838605381660) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104419557713690646) (lf 1004413776973873164) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9187586568371679461560) (lf 115460666966066) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429642887) (lf 1116991674574110772) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 109962840096812) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 846777890384609336) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 113260637093966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 9150422829054728552500) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915977) (lf 8560117987306438590472) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 8117513257211776352326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9731907717) (lf 109964250185744) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594819598) (lf 109961632088092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965261) (lf 131954818023508) (lf 7583965261) (lf 7583965261)) (node (lf 16712114357) (lf 7231970434992514236436) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 107214866432044) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 117653515894824) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 1004423673115541524) (lf 5973401685) (lf 5973401685)) (node (lf 2056381) (lf 118759872987196) (lf 2056381) (lf 2056381))) (node (node (lf 14564139169) (lf 109963646361658) (lf 14564139169) (lf 14564139169)) (node (lf 1564735) (lf 100061195714604) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1004418178912763974) (lf 1892581) (lf 1892581)) (node (lf 3227925) (lf 945857082321141816) (lf 3227925) (lf 3227925))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1269903) (lf 1269903)) (node (lf 1044953874296258756) (lf 7896125296833490157620) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925291) (lf 101164465455116) (lf 1925291) (lf 1925291)) (node (lf 3408215) (lf 9002984000946279481426) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 79170474672144) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 927851486615552054) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 8117396131735627300876) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559947) (lf 107212853215260) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 900818891990007836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610195) (lf 1117005965339295822) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440295513) (lf 9002983966861419020308) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 878301994572759086) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 112155286831144) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 14094426194) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 14093533264) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 113262784528448) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 927853678659469356) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1098997069152944216) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 7748542341442337062972) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 9150395787665754980368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 981886979388637242) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194345) (lf 1098955282677628940) (lf 16175194345) (lf 16175194345))) (node (node (lf 7526974222789667537028) (lf 98966985670696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538661834773) (lf 927851484870721564) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 1004403881100640264) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283625) (lf 101166478721066) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 878304193998700596) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 1117004865827602472) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294605) (lf 1004423674323501094) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034753) (lf 9002893904764476096550) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730843) (lf 131954818441328) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834057990151) (lf 918844286823923758) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 103363220307976) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 8117477227315245695044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 878287698908119056) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422562) (lf 8043708236831480463376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 112163608494156) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 120956211920916) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 119857706909736) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 981870486714220572) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 1004423672578670604) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 134152364916786) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563860629) (lf 107214598045750) (lf 14563860629) (lf 14563860629)) (node (lf 33539064504365) (lf 819754091852234796) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241787937) (lf 972882535221231672) (lf 6241787937) (lf 6241787937)) (node (lf 3178761) (lf 8560136028093227171896) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 981897981551394894) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 963869282075672628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465828) (lf 7748542312855034740744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391821) (lf 1098989367538090058) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 927848735286345744) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 783712100156801052) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220432) (lf 1117010368754810966) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 9002857866071852417044) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 13423370284) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 918829986595848232) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 12819185706) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105565) (lf 111063828348996) (lf 2105565) (lf 2105565))) (node (node (lf 972878685320429716) (lf 927843788759089210) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 516143) (lf 102260219002924) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 111063492853834) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 1098979471933440056) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 1117012567442522202) (lf 1564823) (lf 1564823)) (node (lf 1044953874296258696) (lf 927840484922605620) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846250155) (lf 111060070252556) (lf 16846250155) (lf 16846250155)) (node (lf 3277145) (lf 9003056061838852423768) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 900805697044971536) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 1080962874132299828) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974501) (lf 134149814779916) (lf 1974501) (lf 1974501))) (node (node (lf 9597722763) (lf 1080971122617221136) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 109961632120860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 7896134317226884448332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 7748524305053594992660) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 10939433004) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 918833285130780712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 14966784056) (lf 136354006221000) (lf 136354006221000)) (node (lf 16443482301) (lf 127556503011396) (lf 16443482301) (lf 16443482301))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 113254932676652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 9002983986652628320312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 109960826814480) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 963870381587464246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7453367388276404027404) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 927831143905607708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133603213615283) (lf 819740899725983772) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 1117012562409111636) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621024345) (lf 101166210285606) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 112163608428584) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855771) (lf 14967079004) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 118761349382226) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 131952334995520) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868503918561476612) (lf 1080977167783411756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 1098981670956695612) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 109960827142160) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 131954818023488) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 9002983962463372509196) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 107214866432040) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 7600977378459460927516) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1004423672310235144) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 120957688315946) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237139) (lf 918841538447507508) (lf 1237139) (lf 1237139)) (node (lf 138001260109979) (lf 119852807913512) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241755165) (lf 860290894866645042) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 972870983906623530) (lf 2105585) (lf 2105585))) (node (node (lf 121508719763613) (lf 927853686511222860) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393167559) (lf 819754093865517108) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227497) (lf 120955406614536) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260741) (lf 8117513256112264724548) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 783715955024183312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 164930771066922) (lf 1080943082922999824) (lf 164930771066922) (lf 164930771066922)) (node (lf 8781650092016033906830) (lf 113263120121934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 9002758786880050085908) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 44531361898509) (lf 136352529055784) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098979476296319124) (lf 100059182366760) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 1004406080929234964) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 120958627840056) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416458901) (lf 107214598209590) (lf 12416458901) (lf 12416458901)) (node (lf 35738221912093) (lf 98961684070444) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337443484827680) (lf 1004413780731969604) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3244301) (lf 7969876246530466807864) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850932691550222) (lf 117660831105108) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 128107668906183) (lf 109963243061300) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 81373255860236) (lf 1925227) (lf 1925227)) (node (lf 3490127) (lf 1098993765584617552) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 270353) (lf 8043483056850111528976) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 9150666023434607001652) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957100675276) (lf 7969795157547918180364) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 11476787339) (lf 85764860043292) (lf 11476787339) (lf 11476787339)) (node (lf 16107552912) (lf 963856087935975452) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970954113218) (lf 981896874993287244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 1098959680724140052) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 119857706909740) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 918834384642424872) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 14966882372) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056879) (lf 120959567364166) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1116994973108994106) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 136347495432236) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 122610311200848) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 7453367414664683094076) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1116971880478507024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 981886979388473402) (lf 51132727140365) (lf 51132727140365)) (node (lf 1657395039200723048) (lf 8117450174931155845132) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112709673787531) (lf 963877533110681628) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 837755298235498524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672078421) (lf 122609103093823) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445145505848) (lf 111061815083046) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312403) (lf 95668451049518) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 131954818023464) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 16376389748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 127557845188696) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 113263120769102) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026932878649893058) (lf 136347495596076) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 8117540273311982485564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 1117002668415320080) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 981896874993221696) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 101165002326036) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 13423370280) (lf 5301723143) (lf 5301723143)) (node (lf 101716973740181) (lf 8855355975473992138780) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788998) (lf 14966423564) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445854497302812360920) (lf 107764085456946) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159251) (lf 963877534721294388) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 1117012562409111592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832738461) (lf 122607492530226) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 972875381953134642) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730829) (lf 1080976071694614604) (lf 121508719730829) (lf 121508719730829)) (node (lf 118210990497927) (lf 7600896326860307644468) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040680) (lf 7231952413996934955016) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 8560262135479863541828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907719) (lf 878304191582781456) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 810733698323644444) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 1117005970708299854) (lf 7583965263) (lf 7583965263)) (node (lf 16712114419) (lf 8117396136133673811988) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389081661512728584) (lf 107214463729708) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 112155286667304) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 122605479264276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 111063291478076) (lf 16846119099) (lf 16846119099))) (node (node (lf 14564139157) (lf 1116992774085738550) (lf 14564139157) (lf 14564139157)) (node (lf 12685107357) (lf 100059853537324) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 7969885253729721565240) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 131954482479188) (lf 1564833) (lf 1564833)) (node (lf 119310502109321) (lf 1117002670831239220) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958123) (lf 7969660049559096819724) (lf 1958123) (lf 1958123)) (node (lf 3227987) (lf 1098999263142838352) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 109960826781712) (lf 1319057) (lf 1319057)) (node (lf 8634004080183119200394) (lf 100061195796534) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 828739302619283468) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 783712102706954268) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 963883575726997582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 9002956945263654748180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 136350381572140) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 918836583665713192) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765561280206010400794) (lf 14966931530) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105595) (lf 120959835799626) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 112161125400640) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 117661166649388) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 8117450201319434911804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427527) (lf 810727103401459728) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249052440094493409292) (lf 109963645714490) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657395039200673872) (lf 8117477196528920117260) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 112710479126669) (lf 1080971123422527516) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286643) (lf 85767544635420) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610133) (lf 12818907144) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775456473) (lf 120957419880486) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12147990677) (lf 1080971124630487086) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550600218) (lf 963882476215304232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 122606687223846) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 134155988795496) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 117661166649379) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878448541828) (lf 810743596075876398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 93467615510536) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 9003056046445689634876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 112163272884259) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 9150503874056812068880) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920481182758551622) (lf 119852807913536) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577880243) (lf 9932767252) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 10939433000) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 8043708243428550230044) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 105012756348940) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 118759201898546) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429905047) (lf 1116999922052169780) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 918829986595848236) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 1004413779926663224) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 7748479288848530505784) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 113262784577614) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489772093634) (lf 109963242897460) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 7748515291257270468616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244363) (lf 945866977925791818) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13490004101) (lf 918823943845543952) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943849737030778894) (lf 918820090991149084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436448785) (lf 136352864600148) (lf 5436448785) (lf 5436448785)) (node (lf 136905641205941) (lf 846758099175309332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956873) (lf 10939269164) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 119852807585832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 1099000914557960212) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846135485) (lf 120958896275516) (lf 16846135485) (lf 16846135485))) (node (node (lf 14564139145) (lf 109964250529850) (lf 14564139145) (lf 14564139145)) (node (lf 532543) (lf 1116992771199516716) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1004421477447696454) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 972878680488017976) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 1117010368419266646) (lf 1564827) (lf 1564827)) (node (lf 972888033719779464) (lf 8043699249423435006004) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 103363488743436) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 9003002015344788996178) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 963849490866176016) (lf 417827) (lf 417827)) (node (lf 44535388921925) (lf 109963377279030) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 8560117989505461846028) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 109962102800412) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031319405306755432466) (lf 810733700471226396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369429) (lf 9150548944137946316878) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621122665) (lf 9003001981259928535060) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 113254932676648) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 14966997074) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 14496235600) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 13086916672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 112155823800364) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1099000919121363032) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 8117477222917199183932) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 918813493921579024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738507) (lf 112163608428608) (lf 14832738507) (lf 14832738507)) (node (lf 1974505) (lf 7969939272735994298380) (lf 1974505) (lf 1974505))) (node (node (lf 918813498284261508) (lf 107214463729704) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299827) (lf 109961632448540) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 1004413776705437704) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283609) (lf 103365502009386) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691175955) (lf 98966985769012) (lf 3691175955) (lf 3691175955)) (node (lf 103916399583387) (lf 113255335444520) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 1004400584847409194) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056881) (lf 9002956955159259398182) (lf 1056881) (lf 1056881))) (node (node (lf 88521223348365) (lf 131954818703472) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504854511682) (lf 981880382318870574) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 945863679390908484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 89619861667856) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981793255562) (lf 8855364976076177129488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 963882483865796684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 119859854393384) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 1080949679992766492) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 12819005460) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056435) (lf 103366441533496) (lf 2056435) (lf 2056435))) (node (node (lf 12416376969) (lf 109963377926198) (lf 12416376969) (lf 12416376969)) (node (lf 33539064504349) (lf 837768490630152236) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337443753328720) (lf 1004421476508172344) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3211529) (lf 9002857885863061717048) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 1080977173353726030) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 981883680853590068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 945830694042075144) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457357) (lf 8117513259410799607882) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1812045835) (lf 89619862028304) (lf 1812045835) (lf 1812045835)) (node (lf 11745419407) (lf 810733698323677212) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1080983770759037018) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7748515297854340235284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 112161125400620) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 819754091852234792) (lf 135802102669491) (lf 135802102669491)) (node (lf 136903762043081) (lf 14966669354) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105533) (lf 13153992772) (lf 2105533) (lf 2105533))) (node (node (lf 972878684649324680) (lf 927848738104918074) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564859) (lf 981886979388424236) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 122609103142986) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 7969939296925250109496) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 1117024662070427760) (lf 1826967) (lf 1826967)) (node (lf 1044953874296242312) (lf 8855364995867386429492) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15772246187) (lf 9395896332) (lf 15772246187) (lf 15772246187)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p31686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe441d5513f8b06006c84a513d87021a2c0a58308a2771d0c2b14a5188ea2942748ce91093a12dc2598e7e9e770d6c89b4e919d2212ac2538e809d233a4425f8fc49ccb1b8c2a6870a89270e7c2494e639cc6399425f8f3a9cc712ac2538e62a2730d9c89bc545221d44d6104835b030e06ba899c4ab1f8d44c625f84ab1f9144be0cd80d3040944b639d912709021ffc400884b108e20243fa90c32257077426945e18b361782894c73b09f615148888781841620540d787c10f01443e108910ea24f062c36e84810a31449603c9123842e05e2890c6e5069943b68768f011ca6129478243b580760ed288fc5550a0d447630d86190b25446e1c0814b060944660c68026a22f082c2a291158e76430c3559113901a20ee41e883aa223082c2a28562a18f16d42ee4f3f84f2097279ece851fa2127c7e54b819d3e3f4c2548ff695730e4401a812b218e0eaa249c65d09252ac65c08ab915620d6454a4e679cce3cfc2548f3c89270484249510f8e86158c841838aa21b06242408516a21726ac1ad899098630e742ff8592970330c45c7835b170144262c1801b04810ede01f83b6869f0dfc1a7510783d207cc0bc510583e207fc0bc5103a1e6440610981f303a943fe08b8494a1fb43d487c50fb8566009c12a819906a143e60298240a1ef154c2aa848ea1eb16f42dc8734853b087c14e50f3842605e2618c36106ce30c2878c39f022e124a877c6e5069d43b68768e5909423972876c4bb09523ca283bc74720ed43ae1cf8492a1d316a402485d100d21d8641088070ec1404e396872b2025439e10b8180a1cb052c1855045844216d411e4797a08a1e5a871c21506de153c86f435186fe0d42870c37f0dca0d4286fc19103ad43762ff809704c108c610d80470461436e2cb85d0a1b3189c311859289fb132427e43a787220e9a86bca431576027c5c850d58b2e0eaa869c42f085a108c7de50d18e421c5c36b50cf829a13b2866c1e903e605ea129c21d010a094a3e4c8070f91432e0f481f3030143264038778a18f1f2c3bdc7b30ef540962df9024a18b049c0d750c389f6158a860c6150eb542fe30a837d019209ca85ec6150c6542ee39f847b0ac942e63d08772a16f03143a28734a16b0e6c2ab855507bd1b2635c86c90e6942ce143809101c6105a3d0c8430f4142c610b818381b204020bfc17f03d6060a857c121092d0be61bd82f8a15b00bc1d480650ebf1d7c3e2507f86ee41fa855c02f075142a61cd805901c60f7a11fc22100be0a0411f50a785fa4092852c08d0829428e0c9818f082940b62aa902d004e06341024a5188f611bc52850a18f6a427e4258796a13b07bc1008100a137202c3bec8470ef942660a68180a12f41143f040c58dc21b7c2c940c1818200340625095844208fa849c08d082d40961109024a123167436285dca11f078c076508d8312146a845c615045209d2231c55701c6118a844c08d0831421e108907f210b1594841c7bd1023204c408508186f60c5c83fc211071941f601e8111004d41ee36e818b066941e61bf86ed20ef186439a50758aa60dfc3778734a0e7197409082ae83b719342c986870cf507660ec81e903b541c616084bf020a04b2837c5ad009a0f12836c217020141ae04985850b0615fc1318195004d1d7e422875ea0d300f40e4813aa0cf0124034506581ca0a3a36cc6e50e691b5636c87190da9418e0e580c2a0c31d343e1505f897a19aa82ec03701f602fa82dc0bb036606fc10250598c5a0a3a3aac755106619aa82bc69502ae0c2282ac015001a01ea829c16502b20812223c599006a12fc1d643b7888e0eda828c4ab020e04b2827c69502ae13b23bbc8230eed413635787a9109620e2418c6e30a5d1d461ce87508eaf059c0ad82048ea317fc04b84168adf16543af87610ea21d5c41888210cd215bc2e8504387320fb41da4113811609e412f411182260444102478ba0861e2a231c62908c5412e2ab862908cd0ec61cc83b0a093089416b901aa08f052c19281788f1b155c23147598eb21e32822c84b10491f4e42187d28f9b0e641db474d8e9a1f32821c84310391f7e41487dea06b0e6481a50418f9e1f5281fc14d040900160028001207b16a41e1503b888a0eda40fc751103d1f3e3a887cea0731f5c41b87eea06f0e641da50358b4a0eda819c11502751f663ab87d88f47210c3c5478f8f4620dc3c75031822e04ea078c0f1205f203c3b6c8290ed940b60a88155004d054e0a9814f004d40ae0a48147004d40a637181930a5d409e06480eea04b017c12050238aa61044231438b86ee0e2a810c61508ea30be39f820f183315943adc80f0eb6209c3194b11811e09ec1314b0b96160c7c188831d16212c2e5858c1906262c92585c31506422c2a5bfcc2f06c60d5c5bf853716f930be8108c2f06ba14dc5c64c2f8a6e30ba810cb89203f0d74616501d94d213e4531501b822a194c157501983d607cc0eb50178426052c0c05015831e064c20c5013836e0704102500d8442006c2c18242a01707b40fa81d6a0134024806900aa0233b8c77882b71da540368068efaa013402416282b71db9403e24089caa01b0aec766500b9dbe402677582bf1d95401e23d8a42a00b11dc526500380ae016c1025001807a04ea7ffc49b095a3a4a6f3cfff200200ac6f350019b5a3ffe01680311b49) (ReplayFast.packedGroup 6 0x10462088530a33b01e48585199a33230028cdc41108c5466610780cb0c2618cc41588110ede1f9c2b380ef08b613cc03183b907ed465e2089195833a1bbc2985193878e119431bc72909dd18c631b870f0c61464610491838e820e2a811d18317f6182c811518f8c9a19ea811c2932046460c5fd836f17aa085405b860b17c20d541088b6d0e860e2c3da909f181e462c080918d80f22fba8c5c0c701ae2ee430a9189849e09ca8c3c76f0f79460e8118be116da0dbc5ea8355042246141278bb9230628f423b9180a3070a248c1518584221d0c1c587b704cf1e4c133518397c208446078475230345dc8bec543181145ee1c5917984d61e543dd5023954245cc81151578e860e2a811caa104160d548119178a2a7426c0d850239542454c51e917b17f6082c1aa847108f630046078be10e860e2c3de877f16da0a2c04f80e30362408c8ab517b84160d5423b9178a2a72fbc550917b1542082c8be8079042e0d545f0874307161ef43bf860b0416303c146846f01ae30040808463013610448ab81b0835f01e410b820b0a963034604818917c21d0c1c5910f22a61ef427a877f181606bc0a6917f824a05ea8becbfb1542082c1aa8b6d014a09ac5f087930e861edc1c5517b84160d548bccbe122ef1d0c842838aa2eb208c31a51738a8a30228b8c08d018545be0d8909b0ac920b63df882ca2db45ac2b3405180a201ea8b5c811105545a630b8274a2cf16d487c5165884e3bfa8b1c80d0fee134a8b0c1fb0301457e81780eea29b0ea4897c7c90f0d44b640b8808a22f064c60651158ea6202287ec08f012e1e32078c20f08ee028c078856480a3013c0288204a1f7166c2ee50e588f603c485d50d583ce20623b8c0ed0c661dc441650c38c3a1192859c599229942b62cd90c6a1570f1c2775087819603ba840c1210cba0ac283bc00b002e04ea838c22521f5416e01e905aa07b14e481050278cfe44b279fc4fb22293cf61c090e4909f088487e484d872242b2425c39d2165212627d9116908f3a4479e48458e76430a421c377210d20f62a9912e906f00bc86a46e18dc241da419c2211e7d20a61c890aa904f0e4c81e48138e864202402c03520e1044e1118112871b0ddc1c6427386fa09ca3e0c20d204d0efe1c983be878b0e4c1e242fb86f60bea117c21b045d08b610d822c84eb0df413a440d872a103217bc37b05ed09de1be8276853f087c14f429b843e0a6a1c4c37707110e1e1bb8386870b0ddc1c243a987220ea21d2c39107490eb61c883ac890f0e5c24343c187260f021e1c39307851e163e087848f7f1f043df479f8f821e7a3b8c7c10ee1079e40981e68eff204c3bf47e790261f9a3d9c81310091dbe409876e8ed31ecc3b447638f661d8a3d2c7b30f49208e41488268fcb20a43f2479590521e523f9c83d0fe51e9e41e87a68fef20f43fb4801908e20023eec8470fb91ec642387b08f27211c3c948179096205a3a9c84b0ea51ffe42587fe8fc3212c3f047af90961eba3d4c84b0f51206e41188328ffb208c3fe47d7906e1f5a3b3c8370ecd1fae42287ea8ae7210c2b9474b90861d2a3f6c8430fd91c5642787149033213438a481790921c522b9c8170ae51e2640d85728f0f20642b941e78f0e079a3c2c78903cd1e0e3c281e68ea71e0c0f340098ea600223a7c74f00111d2e3a58008a2bb01043e6433586f20cd219bc379066d102e1ca840a881f0e542074409872a1022244c39709113ffe25a8ffe84f7088c13d503b873240ea8a2c553228944ee108913aa2430dfc89043b587320ed2418c553106143e611090f8876f0e641db50cf8aaa433a618c223186143be1bf90eea1c702dc87150ff873e43fa853c5bf214d42ee10790baa2b71d0c83f42538bda094a851c39d214542961ce90a4a15f19748575089873a4222223c391088d41ee1bc907aa1270e74849506f872641ba8a1c59f208540a62a69028850f0e0c14344678aae119a12dc22304b5097e111825e84bb088c12e43b387320eca295c5530a550ebe1cc83ae88370e7420d4415873a1052209c39d0825406e112901a88c3155c230445f8aae117a232c55708c90c1e1c0830686170e04185430d87020c32247c39f091d0d4e1bf8352869b0dfc1a6434b86fe0d2a120c221048108f6110823c84870884121426184460982588c22316210aae11282aa855f08941574497873e125a248c39f092108ee110823a87bb0e6c1ee44f18aaa13c2277c55509dd13b62aa84ec860b0e04182430987020c22159c22505650ab611282ac8563089415842638446098a1efc39b07bd0f6e1cd83da87af0e6c1eb43d987360f6220bc39d082d10661ce8418892b0e7c24a44e98aaa13a2275c55509d5408e30e90228a67154c299452f8aa614ba296c5530a5914c62a98530a02b0e7480a513d8736450a884c329227943de1cf90f6a1bb088c86e45918b224422827c555209d41ce1129072a0af0e0482b5159808240d211fc5bf047d455e0c48c0c900f00d41d54779900e1de409551558f5a1fe640987f88f5720f43d5515389e644dc6045151832207428a7c16b02de0ffa8a6c6690756452e3e488349ccf041455c4e639cc6399a13dc27b011e097a8a4d0c9106940ee2d1903aa28f18043038592a28b066c418514380be16fc1ef5141844a1b9436f82b281bf037c06d80268757)) (q (ReplayFast.packedGroup 6 0x93c1ac82690f221e5484f87bb04e61c3c1c55023949e11c4637501b88d211dc5224cd7832243ba607c6530cf530360c4853f2189179640b91ee8bc7178c2ba85e48ee31cfc10787709817051434181e70f5a0be2604c037017530062fe826097f711643f2880e97df0a5c83d4be1822a0aaa5dcc15709dd2db60a684ee8a5b0e7c1ce852c947b1a0c17c4957832e08124aac03d01751e7e0a690aa8e23207c3e241af835e1c4451e902312ae255466b82150f3e300406c861d08ca2fbc1e58b6d015a02cc013818d025e07525b6c0d9042a060c0ec901903ae00e40fb818f16d91e7e0d782150f3e1c44811895712aa11a45f78bfb016e01c60ec900b03ae01c40804b6d8aae119410283cb223128f66078bb9147a2db460081af042a1c443cf902312ae255423a8bfb17de02dc0c181d903ae01c601c807123ed2db6237879e8e2306bc3cf853516da2fec80d8a3d211e2f842a68c0d181211a4108874317de300406c861d0f1a119420083b9078e302c24084f50ac6203440487f70ffe133c3888514a11f1e7c5b68bfb08ea303a80dcb6d17f611dc3cf4bd5807e40ea5b6c54f035d2a861bf91e088233ecc73d84bf1f2906be0d78be11542408c2088bfb0a8e476c77b4411a38a2f845508cd717aa2db41b380af016a026c3a181af04121e7c2378bef180203648cb92050a76303480d841097ab47143cf846f180246045f743b180760ec20d7cbe11542476c0d78bfb211e026c5f087432316303c29a8aa10412408c902917d030a061c8708bd4a11f06bc5fd908f17dd06be5f08aa123b62fbc29a8cd7035e2a828c5c79f231611d45fd518b97c21d0429a8aa104121e7c2a58c0d08de06245f78c012302026c8ed9204a303467466b517d8116335c3cf846918020a2407a861d04be45de2ff878ca22f16ec1ee508f99ae1e7c234919d180110463718410a037255c4aa853b181a110c0cb84610796009a66bccd714793d1622580c099af2ee4607879f08ee423a5dcc47b0f3f335c80d879f016e2fec5dc917d1e412ee666b8be120361d0c3cf80fb016602b44ab89550a6a072c421830f205643ca3cfcbe116da335c80d82152046445c607828917721e7c86f81d717aa063c1ac824f04b63d123cfccd7222e303c1448bb917c2406c5b682150a6a153c2a691cd17f630341ac8bd50dca46343cf511797c2406c1088b6d19ae0854811862d22ee437c5ea8359239a455c88b87b517f6427c8c55177a2ee2f8480d874304222db466b902312ae255429a91cd0aca0d644078bd51046064487086330c2a2ee4037825523f545de80d873f19ae085481181010306031c8058c010a9e15345fd91f3181942fe0a5817c8fd306741a7479f99ae408c0808183018e07d4600835123ca09343f4879f235141662bb85870cf5406e5b68aa120360d9c5f0501ba0463bc266bca3d16da41641078be1217e2fec66b8193032230345ea853906b245da66bd0bf20b22f8480d8cd716da408c8c0835917aa1b941a8808b017e00f48e8c21303a9460651e820f17c242fc8c08bfaa17f182c60790bf17c21d0c66b809b147a083c8fe50bfa0b2335c04d8b6d147a2ee48f691d1177242fc8e2c60b181d42fe51e9059041e335c04d80c901da1dac84f8b6d2046471485f8bd5049a47aa80dd20917c1335e811905916da2f849068e2306b22f540c886e512aa255c90481d919b2335c1a782930e8e1c2c329901b0c76451c3498734a41b28f45b680a317f6482e3058292a41341643a18a3d041e2db481185350a9e15348bb856517f60d6440780a317aa1db48f681910dca0d440768bb904ae0954065841908c6300282ccb6d147a408c550809f20b2303c5f0836722e6388a8ccc59d0cf545ce30580c0a11f182c5fd5059a11e41640608a3d0e7e110c224846323322fba847cb6d154228f404f908f22e638e2847ca3d1542423c5fd905916da027c10385352176203c3b680ed0196300421f8462a05f40bc8ec52079002202a902c38b240706c4900c77f0f7947fe06580eca3fb110c2318c010ee3184c0658770a3f7085403a8027031a04bc0e851f9829a13c2845c6570d2d40b6059902c8f2f185484587970c6547de0c6818f004d445e81185350a72445a8fac65121e147ce30984030c66425c22c51f190021f8a8f7c8250c6547b61079023019203b43b5876d213e203c2b2870f04e609341278bd523d7064487051e98772116a8f3c68d0e69479620191e38c2e11628f0c6e9069e477e32b8734a3bb185c13947d98f7a20442b347878fb21e1a88bd11703ad423e2a380a1040e42ec405880f0efa1db48478be123b70d9c5b651d9819203b28ebc729050d47562fa825ca07f155481f51d3841a028c8da51ad826a46b28e8d17d17f5473e3718193082147361089176a2db45b431951978312061c606919717a9472e01f83b0a3671d048d951c983ea20c28e3d02f0acd4716064824f01da42fc8e1d09f0ed547060fd8178a37f1b74201851aa37b034422d51bb8dde14ca8dcc47b22ed46de0a58308a36b0e2c8c380eca36746448d8c82d0c6546be0c5851aa35b04bc01351ab83da07ec0bd51a9818e036413986171801469e0299094a11f423c0d851a58b460eba8d1c1930a61078e0f1861308b146862df83dca33f07d4080518b981e2db45ea918b17de085405b80790201) (ReplayFast.packedGroup 6 0xdfc1c0865305a20ab22d3c37f0706499a202c44324ad0bce2d480490b9e019c23983c2810311441e1400599f2487c0028081196e00ac6664005880a0204002883708923432040c2f324be001420e8cf91ac60dfc1c08383047608f402280150afe098c6948d1119fa34342248ccd010210ec68c8d1508a217b4413904108190bce92f8d29070633e41c0823d0476169c2c08017008a165c002841d1ac6487c1d487c5103e1f0c3a68d11196e0f1426390431a0a458c31685cd0d3241141968cdf056a0bcc87584a91a39458e1c1828ca08b0e0434c832d02de0b7469086a11a59410e3e58763049601a2806c65121d5366e2ce904298b31b0c0c0400599f241140024837805e32da410c105020e34049218d1c903b00bc1d5875f00cd1f46125802f0f071f2c3b18068800b366c0028d290b2e34322f3c7ab0f05113e33a86d0800b33e46cd8004880b487c67c43a38aea15fc30742f186fe0e0408a82b2800b0bc46b18d0d1a52344400287d10e9a1d8c3e1916319be0e8c69682dd1a0a487c65b802f08090e8e66f8d631a220e4490f8cb7005e20dc83384b3049634840b78d04800b3434913800519be0e8c69284bb05e50e8e2f3800519be343491384bf05e70e041c1823d0b020e8a002c2f11a1a489c1798d29000a358c688844f1a4a207468287031a5a1a8c918824b24c120766b18d0d1a52487c16e8d2d02de34841fd84b30d4231da227cd631a2248842278d2d09720eac3e3881b103a34141678d010c8e19aa40ec3810d4648c462c83171851113e9108d631a220b748068d050f961d8c90f8cb7080b092c83340059ac63444694881d10421d343e4916319be1014692900d1a5a12e41d583a5006600142128ccd089e3454912c5f3212540366b18d1107020e0c80682210b4248841d583a9094210942188d1d1a2a333432881170be6023401e8593004e01149325221805e4982202cd2910421f248b18cdf103a10142f3c7031a5910166b18d110b520e44202883724c110163a68391094e12cc68e8d212486340410f86470ae61014414926e880b358c68883810706179c121858121e243fc263851d077e101468a45e78bce011400a83c3089e101420b8d14a2c700d41d58be3897e12ec6968bc58e0634921d1c37f07022ae4081810505663402179c6991ac63444694832b1a0a487c65b802f049643a2178d2271ac61c7c1c0872d24d234346948d111a02489493686992442341436b84f30a0a140c5eb8bc517c62f9c5f482f1062e0bcc1d1916321d2337c937c16d196d48869368d0d03fa07bc90f926f244149b691381af0b42358c6868d2924d234041bf8381070649cc66f926f1a0a1aa4690816d0cf616042c387050486342400a926d04c633f2939c105157212a433d86511a39489669492691a0234b491281af0d421a8c6908d0502de49ca912d2691a0234b4912927399be49c625f8e66a4db0dfc1c0833117922f045e5831907f614140d752279a1a0ad49348d0124da34149388d2d0582489c66f5271856a49a4680926d1a0a49bc66f82bd24d549be6b18d11243e32dc024802f1a5216a40fe872d02de13bc69087031a4a12b41d587c30e9a0f1426491f51a3949b615d82b71a5a49ae3828d08a44f0e04913526986fe0e041c182ad0556160400b8242a4cf022c13152658afe169c849844f0785498e04080a8a4c3487c65b4d9b99f20e041c18d9b0aea08f292fd04519f1497600583b2a4b717b42064da380161f326cdcd9b19f136763a185391085366e1c083830f9a002c11d4d6387020e0c6b0c5bf00be090a6aecd5d1ac236743518d9a9ac31aa43528da29abb35746b086a11ac541161c08383208949662ed86cea4af17cc84452558b461f32929c041207549462cf915ca49f01541ee524d810a17b420746698d4212dc334524b8b4a0eda924c4490f99491e0fe81ef02f149161f6859f075d490e1bf83812483048432e82b2a47f00ec1d9523d807e1f328a1c041228548d61bf8383246948ee1bf838323a9452609591490cd148e60e48372a46f072c8005155a2aa47ea91ac08b04b548ce2d283b4a46316a486d522f89ae43c2916c5a524570fbc1da5227a44a0cb21f8c3f1244d48a6584831717b5489e2cf83b4a2c712ec25491632275489638f872d24471b440b786cea4431b1c0bd521f87020e0c8dac0530475293610691b48e2b1efc38a4a45949a11ec2378a44949b29342388c6ca3bf196c8ef51e381a2478a90ec14d02f52fee10780cb17f6159a90dc0b7243308540eb5217808e00bc03492158ebe0e9a909c19d0dde14ba908c0d301aa009a907c18f031a483603a806f004d461e8c3838ca4131a4c18651ff8a72100c2348fdaa3fb083c23891fea3f71a0c0a282faa3e7046c013507d8116088c83e51ed990611bc63751eb88de2b0a8f0c20b031214ec8a9d1530ac537be0d481ab1bdd476e0ab84f0a39f19fc35651c5831a074208dc11f02360812838c11d20e146a68db814b05a605f28cbc19106d60742530c47708d229828c6c37f032208128c5c19106a1327664e847114d145de12f862122ed460631480e308c9452e2cc83a92296199251ec1451479455e15a8be120111ec6108824f06b21b740c59157066e1ec43db517d811644662fa825e84e74284139508f86de47aa3cac21122ad1e462a591ce84d3))) (q (q (ReplayFast.packedGroup 6 0x104a67ec05507b133e603c829299bf1bbc0ce8350996b017c8d04c17a2261ab2608c36d21dd302e8f58abc97c71d2436b46d98e8e1b625d9c1050c8e0b0409590b9053d1fc638885ce8fdf1aa412385d08faf046c875477583d2467a334c5950cd1039e01d80e71b951dce2d983da8a27161c130447f88a22962073c47f01ce107401d80290c8a12ac21d8445020e370c6e08dc70106069c28584890fe21fbc3b487d7014e11c420540e781ce11fe01d80411b5903ae23f85351821039e01d8041005200340838bb30c8a12ac65a8be319f237040418cdf19fa36f41648c170ee61dd43f68767090e12242898dc308462fcc05580a705d60ba413280e701d60c3c14a8db7181617d413082a1184533f63848be299bf00ec5f181a519bd33e62558645020e17cc20c850909121fc43bd8c1719bf1c246de4c17859206948284be3807632e4255800d08fe371c0d38c1719be10648148be31591337e6e3847f1b82142c2148c8f187b1b8c2954c179b8e11fc2f885f31b823046295850b0852323a607c50b191d2f8e2178dc2978b17d43074bbfa0a2432441a866a977709e488c4bb38076372a589c62d0c1d2a8e2f984169043097c3d2c57f21291e862ff8418821b09e484a407f872e043403f874a8ef305d40b182048eab0dbc15845cd8b5201241e145698b521742297c14d09d50bd634a91da853b0b5c607429b803a030a131c20924090806087864b0911042e1bf8b5f16c20d6c53f40078f7e2102001c2631a02343466680030402001c14d8cdf1a120af4002837f07020e0c91a8cfd06622ecc0858bc08537098c6868ccd000608040038d091a0a34041c0829b02de348414e82f5052e0d5c60b42f59a1a05bc690829d1a120dfc616836316f90a7601e849b095a34746928117039604ea14dc37f040234241318d011a1a33340018007246a33f41988381178200141c18bb3021708a458040079a020a7466f852f1a0a0b7469680070c8e166415a8d090e4e1c7c1988569021619ac41787a105360bd40e5870a85eb34241988d05000a0dfc1c18bbb185a2abc137820906560bd22b4c3310c8e1d5414f40078966001a14ecd0103de07dc09282e90ad20a72263c29f0f4a1e2214ec29d09762f12207caa3045229c21bac8410f7e0e3217ac00506ea0bd411481e70f7a0dfc5898b1905e31cf41c6429d9a120dfc91a8cfd06620a74557836718590a761bf8b7c8403098c68680031a0a3334680829d05e2098c6808d0d000634141008d1d021e192c666829d06fe1ccc91a837319fa07240e7902919be3494382840f24ae34b468a82c10a163012100cccd0b9a08042e68ccd053a1de441a87051a5a191c16084c6900b1f2c3bd81288ef343243bc87051a591de61bf880503420dca2e6cccd053a0bc616c82db05e2337a263c5990cd50bc669686470b3200d408282b50cd61de441a429d85e2347414e82d905b6337c25f8d2c85e312a424d8cdf000f05bc6904003999a001c001429d86fe0a7469281cf06e50a7625d820199be00f40e49030800f001c5f18cde800f0c3c680803d000e34b425384b91a3a34940e590310e120b8a003c00505de001c68e84a11789001e01e923519fa001411381fd0e4e0dfc10081f707020e7c08b8651092a1c0c3828d250a623424256808d066234844ac922f02da018401340039a0200141778ccd00061664696923519fa001c198926a800f0dfc1c08c108007340466682f119be000c1bf82b5056e48e4684400399be0014177829d0006001c00284c7196e09143c183aa853b337c00282ef0b9a00141778647053a1d563d0882f0cd5131e187871f07021cb4263816d1a5a1b4c69086a51851173669684c786fe0e045e38c1718220b7c09b8d0906b62a9a178cd01020a0ae455c426386fe0e0492184c71a1a333468e826305e234b416b86530b9a0b5466f82b31a0a12a4007801d0eaa02ec00280e501f632dc023824510391d560f781f70ad31c0c0ea452fa46a33f2178cd0d098e3334131852f05e2337c01a837f07020acc08192431a3a129c15a8569083a111c2d3c7cb0ef604aa2b4d2431a3a19142638ccd04c60ad468684a70a5e0bc466f837f07020acc0078103003a00d42b484050a1212243f8877b025a068406145699a3a129c68a85690f8e111c20f8d188ad300d43bb812a8a5f490c68e84a70c8a0ad41c885870af2169c67e852f081e19ac41787ed091214248448d150bda15a2207c41d0896110c6928d15010a17b428584892072103a297d2431a3a129c32282b50006208466f852f0ad71d543e3452f8b0e15e468e84a70c8a0ad41c883ad083a19ac417803d0b4e33f439381f70ad217b468a808d24ae418c2974569800a086c2b985ab1a5218fc3074263a4860dfc1c0838305562f84156800f003a161c329826319fa15a468e8d0d19be12a41bf873307060dcc0e790291a4a101468a850b187a2efc1278bac8ad334b468e8d0d19be12a401a86431a120b24393871f0e1619ac2258835018643240d09050898f131c2cc8d0c898f490c1bf83811a1a34b432982b3055a0b5c0818d1d19be12a401a85970ad215ac002821b06fe0e0432982b3055a005c15a8d29199a48d467e812b0ee61fb42438489098e14242028d15010a1d2c023804d196e34442d983eb07b920de007801d017d209e00a80be8b9b) (ReplayFast.packedGroup 6 0x32ac2aa85530a161444678839f215e339410f86470e9e1a6c34f85730bd2101c40c87f9103a133c269804b078520762aa85570a762b523e7c5550aae16ac2d48ce3227a33aa3a7c6470cc9143e67b8cf519d212e4695871d0e56154c67986cf0d42143c653448599ee34ac38e872b090a33cc36786a1095e2074287c53b15c1132e29d8ac4890b1214678850b0136080c0f8855319de132c2878ceb24ae32cc0808a4a8a1f154c2ab845118d5132e677809b040607c42a9855707c20fbc6758cb3020248e2242c39901060e542aa8553215e339487b8491043e16042bc8103002e48ac85a8cb319d633bc015845100921d3c3e785cc88ab03ac04d820303e2154c2ab8d27090a3474265850f141e11541f083ef02022eb46c48d75198611440748a590a6e29725d6c0eb1a4e1214265850f141e11545d684a3195d115638e872b08aa447a657cd910136080c0f883e107de35ec0808cc914b711440748a5a975b03ac69384cb0a16143c6578a0f9a3a1c7439585530d9e283c531850b0932329a507c5531b3e364c2518a0e8a1f349c0758485099634746ab850e949703a4525450f8aaa154c2878d9f1b2e12645d6450f813634ac3508d930946143a6abc6991a3a026c69582030aaa07c42a985570a0e05bc0b683e10202355c6cb8cc91b2235ec28592389aaf154c2ab86a31ab635646aa84a30a16114464c44cb9a56361c6b684cb0d461a846ab816f1b0535b638e872b2445132e6c38d1d1b02128c04d820303e2155c2658d831afe05b40808c9c890b12146b1cd1d1a3d12162428d169abf092490b4d3d8aaa155c889448581d612146974ce788e2032c10791c701dd33062288d1a890b03ac693848519821284285855318e603ac693848519821284285855319ce14146534ce79a561a8c662c16f1a0d33066958d671ade3304351816f1aa533066b78d1d1ad6128c2858caf8e3a1cac22a881c890b349c0758d2b0e3a1cac36784851ace35bc6b686a1095e20742858a1f9a3a35aa40ec553194d121639580eb0e3a1b3c6938d2b0b2e00cc50f91750f861d3469784850d461a846af8caf02d633141248047103a03a46c54caf9a5632bc6c1816b198a17342288d8a995f15542ab8d3b227a35da5d6c50b09f2328250fc4b9095a367a242c4851b0e367c2568d1d0aa6365c507c50b194d19b62aa85531ac5121601985970e4a1c742a984b922ea1f1c40d8485194e14ec332866d15c2190c3238645056a1c2c1b78d510a1b045415844858972165c2aa8553022e125c321866488ab05bc36840eb99ce115469384851a5a1c942868a0f1a3e12840754a0f885234b404d872503e207e42a98d6b0a1603ac2a292751599143604d844c890b34b404d8d811b0a359c21884a1089a07c40fc8553191e14ec93a8ac888ab169402090371a5a34ac22a850d141e36646ca84851b1e366404d8d2b040615540f8855709ea13ec5d68d79227a495c69e8101198e09240748a1e975b1c742aa872b0aae0ee422883fd193e05ac36b44859b1e020c1ca85550aae12149368d78890b363c04d82030aaa07c42a98557227a495c69e8101198e086c023824920c600ac074806714ca1d74242874a941f34b45078d9314c715646c44a0f8136143c24c8d228a1f142c10181f10aa6155c64c850f0ab211442388d7724ca2992287c5530aaa328469585571b1613246b9913d24ae34dc6608249168d14366c184cb9b0a15646bf44558136169402090371a5a080c2aa81f10aae48b41f08101175a32bc6c08d851afe32fc6b88a0f01d2143c286853714b2298c2ad855d08a6115426584cd21a92eb604d820303e248b408085a5008240dc1f08d2d0aae2eb46ca8d8f198e49bc6bc4bad8136080c0f8922d02021694020903707c234b42ab8a0f0a1636246618d7501d2114429b8a58941f026c0f881f90aa6283c5d6870503ae2a425d6c5530a8a2eb2507c09b040607c491681010aa6283c04f854514c9283e04d820303e248b408081f90aa6155c507870503ae2b5c93bc4711a35283e0f881f90aa6283c93ac70503ad339e696809b040607c40fc855319ea33b40e98cf10a16339c56e84a1093233a4679922d196633bc08080e9141d339e67a81ab0e0a339a100c50b040149ce329811505ae0ac2692d24b03e207e42a991591a4949be074845114b62962936c4c908a2325a2d6c04d0b5a0f0a935c64b090d2efe3228bbea49300fc2d19248a4d3154c2ab84510a162b5a933c5550aa6124487b80170b0242d252dc5550aa6155c52d848114b9499608092578aaa155c92b526188de329292fc44922b1495e02a83e507b148e6074845114b948c604d81f103f2154c09281a703a6142c2528adca45f109c1d6456b8c8a15aa913c5510e120742910d03b001e1242902c5530aae47ae04b85ff0835477632982b0a3b710e420a51a181d2283220ac5530aae1054209800d0aee1f32067c70f0ac9033606680cf0e95467e2aa85531a2945d621883aca2c703448ee511387d233f2864c5a322b942e621f8d10a0ff082c31a8564a0c715542ab8c9708e2298a828c74320fe09ce068861704e54106820838ca08b1cfc23d90bb0c6b45ac31a50438e820e1a820d1750f75358e08b84969a3b15542a98d1c9a5b194487b4d2583a2154268ec117092134561cf90ae9a23154c2ab8d018be6)) (q (ReplayFast.packedGroup 6 0x85405b81828ba3184c8224453a05605e2096c49f096e12d40968d6e888b06240d843c589ea449c90385608363082c0d843958e76473a094c8150f7e456a082c2c11a05012e0f881f90aa6170c094804b1a5a04141ca8cdb1b26029c092878b03a636640d383c5088a34446c144458a1610a456643c58b86029c6cc92310876360a1cac04b1a5a0f141ca878b1b290e5622a804b020a0f142648395088a0f1469343958aaa07c40fc8557072a45640e984530ba22b542348d8e88a715542ab8c871b1e114422945d199ba15542ab80a51b1e11a45d244539a2236121e2c455020a170c2298499099214d42aa81f103f20f1456d81d3024a029c2ac8cd8878b14ec1e244539a5a298a1e2c5550aa6132424c8ca0820b4924025c5c30462343c09484550772170c5a283f5020a467c02581071a3d0e4e16882ae8097467c1db8597006a0eac3e387fd0f961dec3e1804b08a903362378b9280971fb43a6839305da15542a98d1b195a347c26484fd077e0f1463c89b7090e1a74066804b0ab21b6c229410588aa2d1468783b70b2e00d41d587c30fda340c0828d2d0ba12d160948d228ba3347c264926a882b041c0828d50881313e45a2412d9a5a35aa094c12d0252343a096c5d1082a48b40968d1b076e115410181f12492040464d84511966102466a4c9b8aae29640748cce8a1f141433d4415a45a170c20a80a719c2497c65844159a5a48b466185a5195e00fc6588c9b072a10542874caf8f9a326e9248445087632c4287ccc7246232fa204c0e9143904b6094820303e207e4096850f024a0edc2048c9b1a1e48b40808cc1199e346c65c80e90e0e074c5064c9b82524924687450f8252170c0538ce102de354c9248cd0881304a4696845503e207e409283b70812343c68f850f2496345c68d8d2703aa326c934440983e207e409281d10406343c6858ccf245a069465c81012342346a096c24b1a1e48b465c4129825232bc65584090ba2165c1db8035020e0eac3e5877b1a16333c161812c825332ac20485970b86333c0538031076e041c1d587cb0ef604a2660c707198132be65584090b2e341c0b78ce1076e00d408383ab0f961dec65781298e0e04a4660cccf034e349a657cd0702de338401a8597076e0eac3e5877b19561b1c2048cfb195e041c01a8ccf1a16299c096c1a5025910262048caa8ae3358c67044098b8608c401a84550b2e0edc1d587c30fda1f4c083840909131c0c69344098aa6101468b850b084a12242b88cc10811332639d91e0995f0b443c44c9b9a4e06a46854a679a060af46854a5b993611c453346a7a4522f1a229c12909fa1a9c0c4820b03ce1d4c40c880908a615921e1c44507850ede1db8a5b1a1e12fc6974a5b94b632ae6968d1e94b70edc2548d0e876f168c1db922b007640ec65543b788aa15542a98caf076e488452d8cc309561e2c6644a5ba3b6080c0f88ccf1a2e347c0808a5b1a3532be6578d27094a347a659c43b082932be6968d27097a34ba655ccab1a5a32bc6d084b71b3132be25e84b11b3d32ae65584b1094a364a655cd95093e3662653c02d20cd2f860928a5d83fe07c40bd44558aaa155c22a478b888a0e52268d15509a11e2617e832c8ebb00dc07d807a8eb3072c2a845d18b8608c2242c125220908be3d1875c845b338411880a71a56333c69782ed045e17d48be826d022633ec176859502de05ac6918cb90d42092402385d10f1608b2176c5550aae1212117c553080a345c67f85ed043a16548cf8d1f0c8a0e5c16781150f121d6483482cf022a1c940fc835117c20ac417682fd0b0233ec52e822f04922eb252ec045009a42d4689423199c2029c69585531a3a347c667840524be1c0c68b8d0f1a4e165c21284a1074a1f0c3d187ed0402340c939904914ba0bf467d85ab04621c940fc917d0e0a0d42607c08b04bd08c682482fd19f60bb41368231175b05ac65c4a5d99c2412493980a7199e1c940ff81f90e560c2c38283510bea044a525c4a1084a303a507c16d07f120760b683f48f9f05dc1fa474f8b461a7e01f90368a1f154c2ab843d2149131e10790e481d7043c32584c6814f03ac9028d11087633842878cff1a36029c85c8d27197205b4288c5591a45029e688843b083a34ac05387690f9617a468740a7814e0bce0748d1a814f34442a985570be6106c03e843b083a34ac2aa9263014e09940d085111a36343c68583a90d3e1f0c3e587c51a0e1d343b1881f04960bcc0338d13008e44f467d47118e22436a34fc5530aae17cc20d801d001a0b6409d45ad88a216b2332c5ab008e092411645e98b2e0ea21d6c681102d03ae67080eb24a6143c2f48d1d1a3e34ac92985110e060eb469787c7094e191440d86650d421a8c6628d228d3705ac68345e9a4a6343a288c5971a1d143e0198d0e881717d413043ad875a102c6c084a71b0d0eb691783ad085a35fa242c5ab0b52115667d913d1a25102e21383a8880f08443a1838d210644ea1e1c1f103f2154c91343958e0e3492075c09b1a5615540f881f90aae03ac22a8cf519da074c67b8595090a33a401984b922ea1f2c3b1850f072a33ac89e8d3d19c632cc023824900d10e5667b8cf519d212e42ca803322ea1f0c3e984290106026c0f881f903a613cc1ca840b08a233ba1cac7cf0972165401991750f8e206c3e1874d072a) (q (ReplayFast.packedGroup 6 0x45b298dc7290b6e4a3c96753199d26129c741530da61a311a98bc45113614c563a0838ca62711bc62d53118cea0baa8b5c7410c6518c68b58630a61f17bc39887230e5e484408082050886112c057819f0a56135c24591f30b72164a986c46f18814c2e237916ca6131cfc8b653078e160b740ec530584224c0e3a1856721061e52980cb9915864bfe89c8c748c5f1d0431752fd8e361ca422752fb8cea1b4a97cc7410c5e20b48c152f7849e3d0297ac19f04090aa689082a921dd4bce0f581fb02014bc60bc92cd0272030a977c67f099d3e7e7cf842b08423e3a7cfcf9f083e3e5a976c39b07320fda975d1e505654ba615982e89ee3109c7b852e7802e067a972c1f303f60264815433583c20cd28b7c20f0142151c8b751cf8ce20ba2003c007239d3fb67bd86a11ef93fae7bb8fed0d463faa971c2110acd42163a190848f3f14043cf52e182421252521d01b14850b8609b90f2854f0a9c17051a18d020c648d052df87aa0182951d2a3136149f6391872924f906c60c381b0a5bb0d7c61550db8322436c1a751e58e621cbc08c91e4a5b716142c5862a989f14ec62752d98b6e0f7a96bc653055d4b5606c8460a3431cf48d052d381aa0182968c53b0a8a31ca967c5b707ad3fa62ba92ce9387270c27c89b89f833f647e08fe314963fa2634c4f918be11a46344c4589f23112628cc5108de11d462552cf8aee18aa951c4691359480e104836524064a8a8f9c7310e5e1ca403084f1073e47ca966c7310e5e354604480870409286e6a88a1b08d2286202cc05907b54b2e2fc825e947b0a5c51e52c98a8e2cd2963c3f907fe14041ef5171a0c645c2962c0930409320e2808b6c98f713cc5b68c8309f231ea950d02b2542009a93ac4fb24e94b0e0d980c2a583163c24a52bf854230440f98308a57b002c00a80c2a4f749ec61f52bb933211a44ce52b9827a0c32882d10515a94ade33892b58e461c6c225870aa567089418652b186ca3032957c8fd11f6164a956c22923f54aae1ab8ae8a5531f9c3de52a78b5e177a952c01907b54a8e104836507114a86098817885470c94151529f841e11c42b351e1863e478294ec5810b0e18aa94dc4691b311fa615387e8a5334a6453f835b16bd4a661b2835715050e5e1a68397069d0aa60cc825e843f1c8c39482a925320c32075c21f01d543160c3835f21894a660f98352a52f16dc1fc529583220dac150834ea52708841128306a52316bc2ee4a638bde183a41cc62514c51ea63d48838a51f13b4274815507b54a36112839f0cba164a60bc663182d246648b89190b25439618c90e4a517052c19490e685470a8c8db528985923cc2943c6510cf54a1638d87290cee0cac36852758e76198c2a19274a10b08441b29084a50708a47314445841611120d8c1b10ac111162b0880b014a1df4222523189de48c42745281811e097a93fd0eb0a6547c66ca91f11b3149f629981f309e149ee2348c40a4f32e4c2348b90a4eb305c2af526f89023f9a8d1c54d234549b62348a0aa4d71cec2b3526981422a1a932c2a120ad497e0ab830c9aa311dc6a852578a8e028471c5239828a134a3c0c7810ac9426e72f92391e6d38f67928e5705823b4a0d8d09b036138ee71d86a31c7948e61608eda9eeb12047ba523182a21252917c2a1182148ae298852b032e43aa914c3630fb142162a39084a44f1d0c842d0851ae5488e39f855ea4431cfc31a8566a3cb047410251e186ca4432229c57d0af6114a8edc19d032a12528e3c1570615413682691fa845f08bc33251bf88d22cea894c6cd0bc50ce619c82e6824f049c8944a3b97fe11c451d47a98f5247ea8dcc05b04813156840830c98a331442348c54a353017c84a4a5f94be11a452a51a18712001c35744df80ba137c1ee512da25a2ddc1888b8ea2eb002c420517182ee057c27747d984221f62420c0890372030a17dc83910821ea43df82fb03ba0e228aac33f04c144b618a831f16dd444e08a82aea21b44ec8418d728fb31d0c3ec8d72a20b1b7489650f78236125a872c6810d5d436e16781d08ebf00bc3af477387d601543b9475f80ce1d7c41450d58882424a85ac08b017d42be01780470cca08bc03350a5806e02fa833c21503a1418e02a83da8fe31fc41d443978126097a075c39701d52efe2558bbe878b14dc1e244d1828a13425fdc47117f51dc62398770a0530c948d4502789f2409a427d21f109d212e1c1884a9daf12cc6924cc18b5e330263cc11d18f12b561058ad4888b14ec2224da181f63022403c597100d1b661bf86d89b3303448f24d95831646fa6c7c20f2371361629f910c9af30d9c8c84d738e860e1a6b8c0d9218535b62a990289ab306441a94d578b2e20a221ec03f087a45c26a8c471166534962cc83aa99eb147420c4cf3822204ea038c21500e12ee634a8bb899e316bc2d8873499cb194c168867a821b16d40864cdd80ba0f62663c1f303d6074a661c5f7083533062f7859b0b2532fe2db83da99631cc4394855502aa13bc657c0590409328672d82bd1dad326e10a80d50409321e87a9003048131e60fc81f723be0ac25d2c55701b208125a2c221073616fc0624ad58a76158a1cac4f90729298e310859290871d0c42149b7819611cc309845a92af02542918418907b022c130478b8e8a1b3a3bdc217107a48342a989568d3b) (ReplayFast.packedGroup 6 0x37fa9a0c03b20754cd62d183b48b5f014c2d74e33884a38ca54bcaa704522a5a98dcdff083e37f2989cdf304ca3a8a985c90906ce267a859d0b326823982859c4a7097e39625a0cb4108ea42ca983c0fb00894bd604684430185011631d8044a5b72af4561846b1575424e849873f253b1d6c9114dad9b5a371a82fd05f26294a5e39f8c18a51b2c6c5988319161937666ec9314a4fb0a848904c6996624cd463440cd819a2e6292dc843163546fe5758af906322b9a587cb3d163a0c64587518384fa0a325a0d1bf168142ce2378b32a15f0dc4391871b260d41c6594846f165d417e416862e9d6f2c6c576836714e93abe6ec91829ccf1f645754de5861e4c6c6f287d904162aca72ed31318c5379630893089bb320b48b54085810a496a6ebc3311505372e5c48a8d06b62df26e4d14515452ae683882e88faf1cc439787d6808b011455c828c9b7f36941328db69b77168c5314db99c0a09246f94dad9e66092475b49d593da11bc4ea4cc19e5239742558f349573035c83648e7a056448a465cf1904923aba44fce6b1ce6129c736483586460c6c5b740458c760112417c10709522ae23e4c2eb05fa0ba2333c6671b9236d41238dba8ccf199c12582451d71199e75382491dd116e647388c30632232a2d7c5b921290bbe2dc828121290116985889f0e361ca45318449008a0ffc2d7927d0bb90116985889f250a03f402285af0a0a1772022ca6325e2112444f83f90b6e0e6c07a844b088602bc05b85ef01ca330413680450ce2164c00c92c6808b0fe42db839b083a0ad438d8729256a376494684d725b2011400c805d0b260c3432187c905b21b443338dc71b9236fc6da8dcb1b7636e425c86a305de30a2333c82f0cce20d42cb884c906b3c243518ee08f931f246e38dc91b7e36b46e58db9097a165c73347c98f9220be79b8f070b3221323e4c82f109a1f247298f0920be3c12333c667105f165c2ca8f08905300bc85946678f92199c7848dd71d751f2641788350f461f2433288291d5537661b683f90b6e1c8c29592c70e621cbc00b805d25e933062f7929d0c564b6c66092969baf09248574db39b6612fc2548f849b673db42558f649b5f375c6d78db1094e36ca6ebcdd7097e12a46f24dd79bb212ac6eb534189523caa14dc00f05354c2e07e80f5113e0a3413e862926820dc498553418c1a168c2cd8575257a4b1a99fcdbd1df20924754533d9cc60924898cf372262397a997cf011ca612ac784532d98ea11bc633532788d22ca261ac359186a11a4619531b8fb2311a622cc4518914c3e2d7859b0bbd4c069808c46a6171c8c38d86790e1615f42bd85790e621cbc84780b3015a072c0dd82e9040a04640a982b2a3f347e428352f18c520a32966cc65064630fa95bc35b264d49f633a91f386561b4a849c843188d31be6378ee29ba3443c5754c6f9b8609147584c419ef63ce41248dd0983b310455e8c6f183a30d410485cb06b64682658c62121124b52636d3331b8531a65988b1b165e2ca439e82112615270e2348c6c913f18ec3948c690c1a424c96686270bbe227c4e0c6750f15227e634860d259a03f405b80af212632c405a85ef0e522db444f858d0b1e4adc815933105b205ea44fc89f138643644e084fb1365227e31392af113e26544da9139114132c6314862707360f5c65f931b0032005c65890d9256e122c1b6819ea1ab2cac2a28a74a12731a4306863b051a189c2ef909306564bf244fc627255e43644d989932272227a849c63b01fa31a4146828109e602d405780b701ea141c0a6909323e626cc4c9889f227223ea849c62709be18a405a80b70c1a03f41cd8cbf0032005c86c930f06da4ada634d2490c7617bc391871b0e52183c33c859b250a43543c592f124fa1c2c1b892bd051a18a48498cbf265a2db4634527da5e21ca431d85ef0c1e166c33c80fd0aea4a1486a878b0afa15ec2bc924901ea1cc43978709259a09f43149093265e49f40e581bb211e02cc05682e9040a054c975527d8aa24cb493e8c6998d24cde62e84fb18c931a699b933318d247b2978c7290c7617bc307859b0cf24a1486a878b0c224b3431492f126772cc499ac4fb16554cbe1eb8cbf26364cbc2908cb0a59b18ec146528585020a3286ac63b21aa17bc307859b25094356279863b0bde183c2cd8679249203f4391871b0c224354385850706e2053414692cd0c522a8c978932da65a2e4461f8c5d22722aea996d337266611d4980932ca5e34cec593854316554356279863b0bde183c2cd86790af2492407e80f501361cc439786110a6a1c24146827d0c52435499d92f105d60ba4192816325d608148478185266a318c5c88c3f1576319439c836704c54cd699a9336a5e305bc0ae813725e14cee58d8b2f16522c9c235916b1056204489d5283983631749418bbca6733b241248ea2a66f370c6e0841f1b7d4cd6999933504923abc20f8eaaa66b3c6420f8f06a6673c8c1248eb0a66340ac0c0532f997e4c6c00b8494a5c319749704c2b8632210a5bdcb7b15662e0c1b08c2aa65b311c23a8c3ea657140484c4c8f8a76323a5bdd32b06ce0d6c5bd532b950e0d64555532989f62b22993c18704c54c9610491a0a4fb1cc481f852124f94c8e0bc817f029a141a990c36d06a145b639f916ca63f046c248531d8022007c061516d88ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc34192834718f147ce33a91f2a73f15542ab83e303354c5631f85dea44f11d49135083a33a420c98a47f590021fd29cec3830c4e1cd28a9c20b22a5066e2d983d6832f066c0cb4a458c1629129cdc14d2733084c0bd539788be14cc3c65395833a1bbc1a753938b66493a855c68909fe42aa9c2c3f5270a0ff29c1c62507a61192947c39d0b424e0a0cbc197004d47ce3a291f2a403122c346928e8a6707d422e8532871348041c45321a642164a9c8c61d2186117c048938f8be610629c6c45f08c21ca40fd84f0a3771b8c29946eb833a46ea373c6e70dd6164a9c5c61d0f194e2606c8464a70f09e4610538580761f329c1c5f30b251fae31d87348fab1fac3ea53818e921a24367537f80760f948575371807a4dc2046c08d007a02fa9bec05302194dee04490528ff71fb43fd4cf58be633d400687cca6f300ec92a5377810e02343c6537587ca475a9b9c117004d4dc60e492f48f0700bc3c183a88a43148424a84910d1a2db29b7c06f21cd1f4602387d0a6db140c03552278e7e159287ec61d21fa446280dc211244d290e521901b08e2316a9b5c3810d161cd23d0c0970f414d9602f9364a6d3175c2e98592a6cf004400f80bea007400c1215269814649a29b2c5bf07b5300634884ee86830d046004ecf9ca60b0476753638cb2195439a53618d1a1cd432c84f09e03128c780535f894e3ca29aec5b50481193e327864d0e69001e106873d000e0e329adc6e506a50e2e106835907154d661a781230dde1ba4247516981a245a29abc6870d0a164a9aac5f510794d4e3a491470d0a19bc3684f878c2611cc31942f9841a0be27b3cf7f1f0e129c7b353518656178a9a7c3291e79461e2ed8be285f3461c077429985320be2983c5d5260d4d3637186df0e4213fc3c5867324620f34062519d8e7e46721bac73b063e0dd41ca53078bb20312942c3c723014676107847b0acd01b6305821501b246746b8806d073618743c685570c7e180480a934b02da4c1c396838106fe05ac097813717c60aac9a681d70e0a357494281aea69b073438190091aba06ba9a5c21520ce4d1638481d2a643007c20c5307a0a6483c2c59014a33b03ec036d19d01b218743c68d710aae0854080869d00da155c30e9307261f026c3a7c74f000501b639685bb0be64054844820500da35b2983c7470dc21cd43719088a60319bc3c5519d8c02187430580d90f1a4c046b6908923394c066b8839b0792181c98380c50c02164c3a3861d0aae19549808734a60f18746b8860b01b21e3430083c7003e10646b6858f004643aa980d19d09c7492427152fd83a6138e04d800280db138c02e83dc80d71a24277400180da000403552f186d6462a975c03f0b3e40da96dcb8306462e6a20dc5f308354a961eb92cf251b16ec39a5285961634128fcd0cd03a5478e22691d78b4640da8e3c135025e0e0c06f8205031e46b28dec221050d46c68eb830ca353052c0bc501f8ca2123a5bed01f23522d9c1ab8b7ca3530d8c1ac8bd0a03f2e2480f8bdaa347161495250938c26424a47ec8fb11fa009a8c1c07b009e015423250af80aa01ea83fc83d20fe098219ac7b90f6a1eac3d7833505f131560ab8bb9209e308462a479da2c6478c3f3879c84e709cc3ca404b809634aa849c74123620e1a83fc09303ad409e2cd857f0be21b242ee4fe18e7e41fa76bd02b0ef5379610b8137241e074266bc537204d330e37293208fd31bbc3f44c7d8c2e46f2629c02f1dad0a8e34782a2988b1b8c8d14c258d2a471a610c5bf235130761b78cd68f2f0df43cb4c15983a311427a8c7c982718a430e828c961f2c3c60a8c1318a5305618b83231849304e18d8c1485df4a34168cc2106360c8c609404585de0b449a5873125fa0114394863b051a4a14313862920c63cf45b68cc31bca4cec6228c209bcb37949464cc39dca3b8c62291ec9843308418b8c4885df4d2c17787318c724c3a177c0450bde4d2c16887310e5e1ca497e9307042e05840b6806f1e5a03dc31d828d05de081431386291e7a418c7f08cc30c1e0ed42264c7f8b9631fc29d8ac299871ca404a8cc30a4a47e27f0c5790cf20bac173836d25d53cb6384870305d5379679782471d6931ee39d856298e33f3472284271fc131a6218842b1c2d0b4631d82d0988b13ec60ecc7709f231c25bacb7504522d625d0cb9d08de2e824e0ca77162e0d6c58e47d7965e11d459342d1a5e21ca49a2934b261e2704187804520be2db462287d7269630749a290af061e1c8c38d86111dea2dec168870b0a6a424c203930c85a31c8c16891830699307639480452696417c9a28b6d261e27041878c1d188b1844394933b18f631141088f2d1bb130761b68355064a1ca49a593450fae42bc98789c10c2231a49808de508de3072857c54f016e42ba82fc055197d3cb68f685cb20bd1f5e53180450fae4bc410a857d0af61cc43978fe901ae483c55cc15f04091f5e9788a630cf215ec2bc80450e621c8c3978fe901ae1f5c10b807502d6057c192806f157208123ebca631fd2035c9a580450aea168c33c857d0af615e439493450bde1cc438482d9042e45c40af877b0fae104c796934718e631748ff8c669e5b3f0496d8f2d21da151c62e534b80f201129a4c3c717714d1e4238e91096a126c74b4c57956e14ec62b534582ee01129a1cec304ca) (ReplayFast.packedGroup 6 0x82c2198561101a202440587f30fc21d4c3be845b08b2200c4a09401134213340a2895d00f2411c09281ad084e130a219c56503e6267c1cd839f09e613d4a01424d883a4aec4ce80ef124614e42018d9923e21f8c3f0897310022024219889d211e09343ce4433a11a1c349e4429181de0a44012801b0042004c219860b1ec110ce21994048acb0e741cf91ba8a2b13cc9a3443390e626a410780ef12460e741cf88f9014647648e1876b049e1f844b98d9927fd033e29e8d9908061f8c3f080cf1002202421985650ac2126c3868514a80f083c07649a988f611c44d49405933a495e1cd839d278103be077940724ae2694236854b2809495e92b889d0a76082c233899d01de3f84a029407851226a2a02c57b0b122c4a7f0c60b1fc226a292bc0ef051215ec2c48399073a183c05b854f08994456180824093770e741cf89770dd626ea7f0c61318331cfc2378c1890d721ac17a88829db3172c7f049ab8e76157c27c88752802220a31ac6350abd266639d873f13fd1f7e238847b13bd1f6e79a8ed905763b9a236c39d073e30f221ac613261103be21a861f01dd10d61cf839d086a2694375897306f2154c92b853510e6083c233899d280a266423680ef01960e0c3a38d6d0dc6227439a899f030e1f6c4d5873b09f64fc447c47dba6d61a244ae89a109ea051488a8560886b495c29a8873041e119c4ce9405133211b40658403019e10d405188f8819f1f6c3ef87e1101e033c22c525788ce2674a028873133211b40108013073a47fc4d2852d113a02f492b54058c1603ba05dc0210732004c1ce80bb0899500e27589a089071d2c0a0848309a550061cd839f275f053428084ea81df03bc9d789948ba3172c2e853af87320e6c97683f90a0a4eba077c9a910e6119c4ce84730196018ca0089a5041e03bc3b6880f217614dc4cf5401873a0e7c62286e3113a14ac29a854b1332028426344678c52119a9ffc6eb1349119e1cd839d01c6119a9fec399073e4fee7f98fcd094e3fea296c1930a59412e456904b066a064c4f593fb11020e641ce844d1212272429c80a308ee38e29fdc90920960cd40c989eb0322260c4cf8399073a1ec44988289089a4fe62bd85890c1d412e19a819313d606444c181f507320e744cf904b110202dc4e489090a720d647cf8fa2a0971d0c04d904b27f2275c238890906b229329fcc39b073a119c31489310f6224229e0c61d08bd470e8fe91c322c5412e1cd839d0192032c8254335866a25349d3c213026e07528c5c2a1274d437e4b382f513cd412e4eb904b12610cd615a858d0af616241cd839d066a27c433d90df0dca1c2c39b871b0e8e24244f7860f133e0d8c871845f063e35cc44093c113ad437e15a857b0b1a0cd433d89f1004a0e6c1cf89830562084c0ea900902de056c27589e709f2267c1ab8ef4866b0ad429689eb0b1a009486f8967055e30744c186dd052e0e7c9e5899f13ce0c441ab8683066a35ca86fc2b50b1a009400d910905621b948c590df0f4a4d3a86fc21321bd04ce0c6813303a94e062ed84ff27014fde19490be86730ce41754edd84264632726c5a10c1d0af615e8e61057e393215ec2bd05923b729fac6fd0de61cd29f9c5bb0d2a493a9f8c1870a8e0d840529152a7df414c0e953ed88de2ca29f5c20b0a761e0256ec5390a8e150c56e4ed780ea3b5a9f4c5bb0d12493a82fc61d20bd3b3e7678f088be317bc2f88734a7cf47fc46e53e59f3e3e8c7c884311c454f8e3a286d69e63497c090904e9cfb1ca438d86d68cdf19bc33985929ceb3cbc3518f30882310449f18e75096639f29f1c4b5096e3e6206dc38301b602541024b4d89f613d45a653e19eca12747b653df9d0a12bc7414e47a76638fc2538e46a7bb16ec34483dea7b710b401983a8a7b31a2427652258886489276dc2bd1db54f5e06c80d3082d4f5601985970b561fc29e9cee90d423baa9e8cf311dea0b7c72d53cf8c3a4b629e6c0d927154f2e0a686890a0613b29e4c20b0a761592935c31b178542f6107926a88f311e485e53c7829646e292fc69524bd1c463888d56a4d30f1c9c44a27a4d2289a2ffc0970bfe097a9e2d36309294d3e345934ea78713dc35745a7806a169a9e0c7bb10463e1a8f3c55523cd481e8ef82b2a18b40240d748038a9243123f2c4731d5d098e052826283bf100c36e818b1b2a481c40181df0fca11628a4c645020e45229dfc27f21294ef627383dea0ff0cec159500ba032402c109918d20fd23564ce88d50646278a9b9c03926e51e9613c87a502254eee0f781fd02f54ee60f9834ea58b14e420192078aca481c28d516f88ee45ba082cce1020a34ba3cbc0d10f2d18c623d8631217502360c98c450a9a07540eb84430119096e12d808f25894ede191915aa183185439f919d08f618d26d9c73f233a11ec860451f8a3e123a44fcdb3113d4a0e9418b26a2cb4b8417a4f7187de0ec27b0c999132e009a788cf6122ca3c427b0c423085a3bf26bec42d084e35f270acf611c26385c20f8e149ec33dc47b184231ec13dc62168f70a76b106c22652c1823e4b048fb53b3893612cc72153b18afe15dc2ee53af8b0615ec2ee53ad8b0a15f42ee53ab850e0a328dec22323794ea65dc8c2118494e9e3458308a74b47dc0e8440f800a0dfc1c0840ea74700c40d280aaa743052c1c087351e7a)) (q (ReplayFast.packedGroup 6 0x27fc40189310eb525762c6857b0b12160c48c49318c1627fc23d8930929b27c421989fd0a6e182c4cc89ff03c646742af8931911211bc12689e292530e641cf8fbf097e3f9a491c39b073a0e7c7448e8b08a23a1a48ec289127104a609492e2886b11bc21a48c383c6230c4928db3121b182c4df48c383c642f440a87bf0e7603bc1c5879522b625dc1b383190dca2284461929512c123f643a847108f626c492b89be9187078c012801b0042004c4a2831f245223f2222c367088921ae39d8ad48fcb1cec56a880b0efa082c29d818919920b0c0d647e38e323cf23efd3b703d11d561cd839f12ca0bd44ec463187360e7c435452d87360e7c48e82f51265146e1cd839f11b60bd4461447993e60bd44b541e389e6268423c84f50a5a22b428d853b08f2078c1cd839f1e1e1324794451b88f213d40f1892888f3279c29688af03c600941cc8013073e146c2a2863102761d547e384b31fee0b7c16b84791f551d56009852d004a22bc2a286310276146c0f18399093612747e982df05ae11e47cb463183c60e641cf87e28a5b078c1cc839f0a5a18c43aa89f313ce14dc3ef87e39ffe3a0c24f8fc68fbf13cc31881e30eaa26e429689f313ce14dc3ef896911b604dc4a783130fc605ac97647e383c60e641cf8f8109363da23efc8db04260ca4345934f202e4fdc8c3913f00f204dc23380ef1106253c3ef831d10851d560f181a10b1a00943f2813709ea412c3f1875522111f96279821327ee13d43f1c1e303421634012904b12ce0dbc1b889830562253414b89a48c6318c428d47818c261f920f1cc7103c624c43c044c787360e7423792d51361078e3f18c710f0213d44f78c710f0213d40f1809b0a6a13cc1cc839b07ee018c03c84c711011f8e27983990736248c63886310f0307a428d87e3129e14d4279858d004a1e041578969121a0d5c1b28987183a22ba3c0c7450d32078c27983290d16257436988af0e0e1e024aec1cb038a4fda486c90d13711f8e2798399073e146c4f3832b11b61f8c33a868b0c960c5c4b4464ba7c212cc24d8f8484a7192c12947fb842607440f9817c821f13f4264810f0c961fec243463189ea13e44f8451b93ce13ec4fb44578c22117a198c3990736146a0f1c4f307320e6c198851b1262078a198c63108ae0cc2498c4f513690cc60f184f509e60e641cd83308c63078c27a89ee88af170c0f1853508ae18c427a888088af078c27a89b509e6115a0f1c4f31342078a28dc63f07e9115e1cc839b0a35078e4f381e3052a14d427984fb13ee26e4884896908ae22bc23c81e9121b38b44ec92ed00f2220c46d8471062e406a23cc35503d20d944a7867506560b8a22bc45713ce0e641cf81cd0e0e14520f1c70918e2363c0f188af08af14d41cc839d073e153c62289e7139627cc0f484571c5a27642018f9d09363e3a22bc1e908ae04dc4a783631219115e27d89f703d2084c1cc839f0a2a074433a8191129e0d5c4c341e39b1e078c27a895d1159078e27c839d1b1e3a74622853509ea13cc1cc839b13e227ac4da892303d21d0c10889ef244e11d4404880f0fc21ffc411893108f2275c0f1845688f307a410889ef244e203c411874308f124c620189d708f3119c126893108f2220274ec4f51159363e6c784f91b1e31c427d89e69cf3119c4984d8f834231c43848535004a004c1cf87811da23a746c78ec5093612cc7a68e791f5a0b5c09d4d8f89e60e641cd89f1136a07a41fa83f70bb601e44f78d8f11013b4627a930a8f0314d44f389f7137207a43c0836712191e060f4874309e60e641cd8e2d13b23b143c089f303124fac23783f50bb627d23c0c20b073a0e7c3758987030e1e04234843313953b161cc839f093e12d47c94e9d87320e6c1cf8f9309923e32716c39b073a38b496a88829c5b363c92b89f48a3701e41fb44578a36145c38984c908ad31c627989a09353261c37589f2934b0e6c1cf8ed509923b424d0c39b073e14ba4cfce0104ca3b124cec28900f526560fc87348f1f391c716433187ea26d214fc39f1e4d094e0878331053e1e3c12949738896030a4aec54f1391250603d84a8925311b44f548f9851244fa475cc7111f23eec2148e2c90cb0e6c1ce89290b863c547868f1f08a22414233824d24ae23ac43290c1122924a601080250036004c47e839907360fd2491c5db07e923e621284311c6916461508307060a1c849dc44a9a5da15ec2c184a90b22371498a8f2f119e22761248eb489533714254832525da3b94467857b0b060e6c1ce824b1e2a3c3479785df1e3e495c98b44a987323c0c9768945095207a418e88ce89530e7c79384a9094e26d2254c39f1e4e0e7478a8945095207a41ab84070a1626ea254c39f1e4e25140f484a905961e9c3dc8794895312a44da48738c2a184c4948467138d200e30a861313c6119c49c48018e421c5c36947e38e8a4bea3cec50b24991d4e74e84a91fe91336010858904be423a148c53923e107a61488025003600840098995049a07a47b0870d113a082c266470d886600841cc854f016e4ed2266c01b002600940108995052209340f48f61086626944ce899f0a6e3f8222ccddf109a3efa219c54b08d909361cd839d25a907a620e829101de248c1be839d073e267495d861701a209344d286eb1ada11b42b28973113a14d44cf818503d2) (ReplayFast.packedGroup 6 0x1b941b7908f042606441bf841d03c600842c4801304be11e4331894b026e4a540e88965017e1a041d680d7207e276223cc39f1362500493789d8888b03244bf833504c606c42c680250af60e64009839f0dca1d1c222867b12961c2c331836f02762e02222c1e306da07a44828445115206449d3445783621cec0f1855f101a20ec19a82630192100c23c898b0b7225ac22b86e50e8e1d54385865f0d5a0c640f4475588f20db43aa475b83221634012836f183a4e9c157445792d603244c581b1083a078c2a88457099916e620185b90f0a06c439d81e30abe203c3b6875b11091d563aa81e88f0b03244c5826303621e140d8847904c610741cc839b0aa222cc401807907f23f0c2e184a71091200e06489ba8f0b1b9423c9295099a1d563aa89508b73100c1cd839f036211e439d81e30abe203441d841d01920e644dd8785110a01e47f283f90aa2170c2dc86ae8f0b078c20181b10e76157c407876d0eb7244431ac0a323f916e60f481b1061e0c7c19185b9117e052c1704127819206c41aa81270c691d5618f92748c6b23d41b688ee866b10749fc4263921206c40f4873d073e0e7406489830dd627ac0f18189115a06441b783350a6a23641918406831306242a0836704c5133607784cc8ac70c8c46f438b863235ca064c0c908da14d41c581e303d20d6c887438b871603242b2839f1ada10cc450852d8042004c03c80c30ee90e2e064846d0a6a0e7c6b681b103c60e2c42e873b041e158c40a87bf03d24edc446438b83c624741c5451b88ee11a443e438b819215940c2843303622724440873b22de0d6c0f4437987320e741cf8fbd1f8e100c24089d883bf06c41cd839f0a5903260d880c903be27ac48883790c1627321bcc73b03c6150c1bc888508ee083c28d8567126a205407787bf07150de61cd8d7113ba07a423483592399077e06481df06f207a228dc477041e42f4051902e86f30f140f1913b10121ffc28d8d9524ae0de22b0d3b711b1146e1e281b103c60e6c1cf89c919ae272c17a845712c50f1629b853913910de60d881e313ae335c28d41df8c1603260d8839b073a0e7c4cc81df019227bc4fd8cd70a6e27d417a896d06f20f1407789370c2e4e344ef43c583c60c64886835912290de61cd839f19ae27d417a896d0d021b7429b837903c60e748828817116e2024422820f271a1c3444340c983be26640f180c9078a2774233824d126a36cc44243c5878a427c2b0463183c63cea2b0c46f0c2615840f1821126111586077893501a2462448843c588de184c8f743ad890248e2064c9990362078c06483ad049a0f14309861513ae24b466b853701de146e3aa84578632101a1e2c99901920eb40d8839b073e0f1423784570a3614b633f868121bd146e36e837903c6205c40492e303d1115e4cc80c9075a0f1423786dd06f206c40f18cd70a6e157c40488170d02115c2e5851a88af078c31a43c5849a0de40d881e313ae335c3aa8681220a1c3445443ad8dba0de40d8839b073a0e7c4408cd70a6e220c3188681075a205c40489ab08de4e3443e43ad8c26185443e846710d103260c586dd06f206c40f1820f08f6467440480c90cfe0f141d640c9819206c21d6c8170c26185473c89d68193078c8ce880901920eb434088170c2618544ec846712650eb60f1919d101e208c23d852d0c6503260f1919d102a2024107839b073e0eb429688170cfa13c409e87850192032c22b452d8c26185422bc75508ce14b21d6c1e3233a20241078681102e184c30a83ad01de0c6484143ad87360e741cf938d1259077e4cc837903620e6c1cf880303be27244e88873139a21e466b85370dba42ec1d689ca83bf06c41cd839d073e077c2b0845713de27ec66b938d13e9115e0ef856108ce1d6c36e846713320de40d881e307360e7429c84750abe204445c8457103122e633f86810a5a40f4318475b93d624d444285432041077e4cc875b01de22e4309846b03be27ac4428543185d247679d81e8917327ec49b888988d20a42401c24d0ac2222440188b90c26185c49b48b99332078c0ef89eb13f6150c234929c88f30e6c1cf867f0d0211e2444c99906f206c40f1839b073e27244e88873139a335c29b846f0dba272c1d69222900726641bc81b107360e7c07788031392274443989cd19ae084429b86dd139621141d6c2f510120eb44b1480381de09342b0875b9332078c3ad81df13f608448b641df8a7211a40ef475b8e26184c4fd821108d2062c962456193320de40d881e313ae277c4ee89c719ae11d429b86dd0eaa157c3408811103218544968c2b01dd06c60f1875b13a606c44ff847513e2150c911880f1046200c49841b183620e7c2b08d6d13f915863ad89d3073615846b889e308d227c42a181e303d244ec40487e11b3224720d8c5610eb6274c1cd839d036215444fe88891ae247fc4f148899172082c4f8875b13a6150c2c6857b0b12160c4ff9227102a1efc0f48d79123106c645c875b13a6078c2c6857b0b12160c1ce839f0dd626440d88999111106c64c889391172082c2b089f10eb6274c2a181e3073635c44f18469221606c249cc8b90eb6274c2c6857b0b12160c052891891134fc448c4561911225743ad89d308ee27c42a181e3041e1584407876d0146476449c846723fa278a498c9990c651d6e4a6860b1332))) (q (q (ReplayFast.packedGroup 6 0x52c4a7836d054249f4192810d0609049e0048433004202ec126870d028207a4108839b073201e41fc85c3036219fc79f81b10cfe0024219802101760934386814107360e6403c83f90b861cec0f18143101a049c41d86af0ac607a20a1c1e3227607a2093c4810362198433f80090866008405d824d0e1a05041cd839900f20fe42e180e504c6078c1cf880d10121fdc3f9883b0ffe133c26986af027a07840a1830f224a145c09284c3109a377c22888d4813b008405d8009049a1c34072843304c603240d881e307320e6c1cf89831132262c0a2897f0e764444a008079101a20244c383f90fee1ffc33f85c3099e361442483bd08a2198422c4021801210cc05d80c90362078c010858907320e6c1ce839f013a153c0d081ad10aa262c437814504c21cec29b820f28023f7c7ea8fc71e9221144c385ed101a202433f87f70ffe134c0f085190db6049c33184bf127a04dc74941dd8cc60c7c00341ad801202742a781ad1a4e00842c4908f04be06441b786e506fe06840f1858d0af6084c3ad93a7201607540a5867b20b64ff4385828502de1f8a0d6c009013a153c0108589211e097c077821103220dbc0d08433017603240d8853728024e9c22289510cc60dd20d0c1a10192260c1b7904a813b0024219809d028227ac29d88ac828314dc2a288b2813b002421981b1013a02f40f1873b108a4444107885c817b06c40f189eb10d622b204ec1b1102a1efc04e856103d102760a0809d090202f20a0c1b1028202ea0a2c009086602ec064898313161204a008986813b20543df80c9036202740f493b7118d049e41d87f304c606c40f1838f024d02760d880bb013a050640a87bf280207a49db88da824f1aac26284c10b52165c01a914c813b027405ec009086606c440a87bf0fbe237a04ec09d017a20340f187f7036219fc26981e110121ffc28b8141097e198439d8143028a077409e84cf10161df441d80bb07320e6c0f281ad2786170c5078126835b06c435181ac83cb078c14f41ad81760e7c0d683f302da3a520d6c30f04c606c40128013073e06b409d81e9064607943c18dde83cb06c40f4832308a221841cd839d08f6235492b846112da07d491741ad87360e741cf8e8b124636c40bc884d03da03a423081ad1151050632f81b10e76078c3fb867f09a604f4267883b0fe602ec1cc839b073a0e7c7e284c3024a24a422881270d5e3f2418783f302f207b423088d4824f197c1cc839b073e170c35183f902ee227a05ec8090ffe078c40687f7036219fc26981e10a321b6c28b85eb099e20ec1cc839f110222b405e8fbf08f611c44f7925713ad02f642d81b10e7619fc13181e3071e16641d287c30f8e1f4c2b9881b0b520eec33586af081a020c3f2409d90121ffc0f1880d0fee06c433f84d303c2146436d85170bd61cec267883b04c60e3c35585a9013a216c05e8597225e0e9205ec399073e3f2c3818fc6813b078c0d8867f101a20ec39d87f7099e1aac2d488090ffe134c0f085190db61c4c28b85eb03ca20543df909f0fe6098c1c784c5098200d42cb83a90f8615cc10d821d04ee214c07793b710a1002605d8263019206c40f18021071e0e64009839d073e25ec4e48857086e1bac1e294011396115c33f837910f2083c422880d0fee1fcc1c584d3114a154405e81e10282050c7e38e410066027c04e80090e96049c3b387c31f560ea49d1859909890de605d82632802115c4e58437078a03244bd81e306f20e2c406913b09990e2e13180c912f606441b781b10cfe10dc1e2873b1392078c2c6857b073e1fdc3f9883b075a258c917867b128e198c7d686ad058613121bcc0bb04c601e407281b12802272c33f8457086e0f1439d839f073a03244bd86eb03c60e641cd88a50aa221ac7ea8fc71bc62034024884d107616642cb86aa8177098c06481b103c60e6c1ce839f08f202ec4bd8437114a1bac1e2886b0aa220541bc87bf05ea258c23681e906ce0e2a05dc47901762284486824d136211bc30981b1019226ec4da853f1db2233a23cc0bb08f20934386447984c626b205dc26303c60e6c1cf80bb08f2219428382f5135a03242a7875b11e911e613181b1135a21d447e88c28177098c05d89ac88db098c480437983c60e7c28384571fe502ee0f1801b002602ec28389408177268405d85350c1606c41bc8875137e1744467445784c627248078436888b0e741cf89a8886f098c064839d073e25ec37589cc86f30e6c1ce839f0a0e4e344d84335937212044dd4263866a10dc92b841d01920e741cf826306f21bac2a8908f0a3600842c4828904bd0de6234897e84c711b421b8445066a495c131841d254611a44ee8457083e50041bc445788da0cd421b925708d2277420e92a3088a098c1ce839f1fbe1204a0089d8888b150c1314437886e098c1cc839d073e3ee47eb844509423f743818fda888b0e641ce839f1f72129c7eb443784c6150c20e80c90362078c1ce839f088a1424375873b0abe203c3b684571ada15944bf8437084e26ec2968478886f0e7c0648d6d03621cec0f1855f10161f741cf839d0dd6226447a80a5086d11e68fe886e888b0cd492b844488af495c19a444584c6107406481b103c616342bd873b0abe20343fb883b08ae25fc4ee84450aa2133437284790cbe19ec94a89650b731a0418c86ac88f3) (ReplayFast.packedGroup 6 0x51446442f985f20cd40a283bd0c5a039414943bd8716032c470874311760d648e9860b11a10be619a814505f208941108223077a187c462828703ea4d6a1dec14511c10e2e1cc88d285f3083c1cc822505f247343c0897d0176276c29d8c1d114d0be61aa834b1189062e11182651d85051619a818b04420a24111861f050e031c17c838b044218fc99982cb061e051430588f7132e4d9c1cfc0a31bfd0e2e17c822104460cd40c5861f050e07d4144822510e2218c9ad886d06b2473430588770a8621fa17cc33503160a241cc82f910f611a4305887686ef0dc49d34307a6b60dca17cc3350732062c23b84710c1627120c5c58b03160e7a165cf2304423b8c1238eb08573032c17c426b9da63b8c15c8e5683170a4c0c580bb066a035c8de87230e360e64022854b06ee10cc1b9870b0cbe09ac4cd89a708de3bc2135c3350866035c8de8729044a088413582cb061e0c7418b830712750b2e19a843301ae46f43088221077a410c2e187bb267e208c19a8399071633e44d7426b922622d44a98795063a1ee43db8ef70f4e1e4c16581a704d50dde2a5833501ae46f4397838306ed0ef6317882d20850dde05b821503264fbc080418b866a035c8de87230e5e18441cc8383088a02dc10a8101066e062c4b8899b134e23dc4d1873f08de18cc41287af008a153c49f835d17de4fbc1e2895a83170cd406b91bd0e46111419b80b7042a040400f83990afa00440c58535276a33e481b4337844a088c6ac418b866a035c8de8611088a113c1de874106ee10741cc82190422115c3ca92f910b2276c4be87bd0f6a17142e3818b0dba1ecc3d78817235e41ec19b8649010a17b43c343bd866a0e641aa834b077a115e1088c18889f0cd405b80d7042a040467c89bc888b0cd406b91bd0c2210cc2228437089e082422b89f90f2a1ef43bf804512a630344f6445784120cd406b91bd0c224be42e591910f7a1dfc308820925f2170c8d983350732443c23784f313b627840f1867513aa4ac44a4444f866a0e6445388b508de4732222c3350732266c4d3889b134611bc29d820b252d10de21b88b10a6e22aa21bc53b0a8a27a2219c3550696102447b889b06c225c2204c40911220d6c479440986b20d9c44b43c5844a088411181f303ea46c21dec90306b225f21a5c22504460d2c1a681f50e4646f21ddc221075b36e46d2439f8afa183a1cec57d0b16183a1cdc57d0b162c4a1ccc0e30c5246f21a9c7f5224d0cd6146838f124e0d4c4908335239a150c497433580120e3c49388e91242163c2be858b0b0a1d0c23b846910ce24ac9e6806d2642225405d80a506690e3e305828c8717184c237916a86f30844757435391d224841ac8363123e0d4c48d43758b1e15f428740bb833a02ea1a9c22504460db48904335924e225448f8547256d0cc63118286865f3b94197849b093e39aa197cf7f1cda12d47b2429f8e7a0be2142c009042e04d48d69211015a0402009c5cb002509de0048775016647da131c00901f63792009c21108de184c009424d84f20a3210ec6b30d7e1cd20f4c4fb0811079623d8a3683c71ca438d86ce83c31a1c2e041df806a041c40283aa835b3a4442385150ea505163a182f88287002437486ed26d103be259849d1f8d032625784ad09323f2a05ece231f46069c73b40bb844a088c3778352804b00240fd80dd01c206049b9817c80271d0482040098176002428281e9002600940d640bb802618b4146857b002618b42c4860f03c612a405d8399073a03bc14980fb089a14d42034025898e23f2010c24118d9006e99e8dae8027051406481450026077c01281e90736258443a8d71051226c449280d10c2e08a413a909f0f6a204a009c0bd004a25840ef8143004a004c00d80e500f6160c120802101de24941148db48043039401041df919e238c064c0c90011050e00481e300c612a42828143119d06b605d81e30251050e0f1806309520024282801b004a160c1208143035a00240f18063095214141cc839f0d8e1b340b7933d1369050e0f180630952050c00441b18a86210a0d6c01b0b06090409388ce83431d2492c41298e8604a2012c0090d16078c00d801306524d3c0a280250952461c47c807a804b0024345832922124d3c1cd839f05ea02ec2c680250a0a44fc30f89b5035a0684158832f066a356c36c41a180120ca49a7814b0342462c17089770c6222820d6c0090a0a4d3c89f801b002626720d0c0ef227d05160a28cf9137d051600481e30952050e28289be82831a0c1d641278c7e199a086c7e72535008643a820d03c623f43a185670042203c4d8876d08ce1f0449240bb8176006c00980bd00f6233c0f4800903c626d4187831d062e25144b0910902960a8417089771e76228205ec009017a03262828330817b078c004850519f212a205dc0bd0176233c4b0831703d102ee05d80090d160c3c2bd8583017a233c9a7831d227e251414485df013902f600481e300f2141425440bb801203bc89f934e813b1d142274021819611c48af929e801306c439d802101760024126870d0866078c1cc839b00f20fe42e181e9013a077c05e880d10761abc19188d8813b008404e81e9042202ec004839b073201e41fc85c3280206c439d824d0e1a10cc06481e30036050489d880d101620ec3be90e5024e111445789692562)) (q (ReplayFast.packedGroup 6 0x23c40118218806300c41154023803e008a115c1450452007c112822111e2086688d801f11da033c1aa814504da0c3c194828d11ee245c0c3873d06e622441c380bb0f7a243c075c77f04ce241a018c01f028a08a4011c33511e1007e0a2826d051a061c00f80110046182c0614023828a08ac07583250866115c01182290432111403c895e8047051413680cf04560a340758457030e0b6c16c802302ee0514112822104463a8c7528e4b1be63aec75a824f006212dc5d94023828a163c1128023044211141dd8de7049e09447528e4b1d7602ec5d984ab092a3aca115c433028a088411582291d4e0c5c22b866700f2264a115c2250442446c075822304323af422b822a84330514127845881d7051413680cf0b1e0894011857d044603ac146828b030e0dcc05d935b0e0a182c98e877500f205ac0bb923f092a06b44d940eb828a09b4227828f0c7e0b2c137801100320884333807b044a446c06780eb0e0a1b5410c893b12de0c849e98ee48433051411082291d723a9c75a86a9062606ba075c2210cce089488d858f0046141428083ef07d243ac10c80eb12760c844b7444f828a09b4146844f00f2033c112818706e6250c05d87050e1210dc3ed44678e0a1b52227c14504da0884227866688b3033c1b6895888af0514136844f8c7e0a32222c22104464ce46db4251912e182c05289788457088411184448433033c0a28225043208841118ecb1d7a3a9c6fa8ee91dc2094411587050722165c77593db0c8e44ba075c145044a088411182291d4e3ae47518ea51d563ab4759831304a2093c2cb85a901d5111675182471d91102603c923e878b001469482471a090ef62ed868909fe2f8a1cec63b0c820e6e0fb899480270c8c00940ef895e03ba1ccc58124010a661089082827f04fc14c438f8e864b8a1c5c5bb27790df632c851e8697047483f429182924dba13ac6852601037e004826d028a037a139ccb1271109c61b590da84cf0824958418b8e7a43920c3c0cf06aa05140c3843300da062c12788f7120608443ca87430c2e03443de81e7102208a447882670ace11a422b4267844a088492f890b0b1e15f42c5858509f211120c5c43300da089460e80cf06aa0514110897112fa084430b80d103ce08a44ac925f130a062c98184f9269e263a0c5c225183a01b4305838a830f0514136828b019e0d540a2806d030e23dc1398902830f01b40678355028a061c4cd916304ce1e620c3c0cf06aa4612067c145019e062c0c3824f0695061e1cc818704ea01b4431827111fe11dc0678ef084eb061c2c58271003e105c622818b028a23fc4818889121d09c63058398831710cc1cc860b073a0894111912112f2033c0c3801f0b1601b420b838b12e231144c485392399033e0c382250446448421980cf03160a4405b827106b209d4036838a84e310cc0c38291016e033c138899700da11a44cd429185220df41128223224225d21bec29103160d644c9429183160a440c380cf086608941119121003e162c1cc806d082e31141be838b92fa11a44bc437d8b16007c20b81450446093c1ac8ec1077a266a148c187052210ca0c5c433030e062c47f838b016e0df21c5c58f0afa162c2c292ae86fb10cc0c3818b11fe0a462a7921b00f21dd20c5c187019e10cc23a8469122601b448140cf830e10cc0c5854f243602dc112822322420a4447980cf0326243c36e873f2032051430a837d0b1e15f42c582210b0a18cc2f2882b0cfa1ecc18688f10d061a044858919071642ac45d879712050e2e1128223224223cc36e81870a9e00448f18907080214dc8d742918866061c0c580b7071d062e1cd80cf8866061c11282232242007c2c5818b016e0e2c1ce806d019e105c6228291042225c2067c38b030e10cc0c580b7013608941119121028a007c2c5806d082e3114148897d12f2262406880cf13010e2e0c38433031602dc11282232242051400f858b11e6244c47f806d082e240c622838a852305141ac899713360a444d1418b83160e3c45d438b8522243a0c5c38b044a088c890818b08ae0e3e1119342831705141118913131a093c0c58e0a871715f42c5841d0c1e061c20e8433003e162c111806d082e311431f82cb26860c3c47b8d9d121d0cce06c878c84eb263423a897884e3269c23a8996836311dc0d8426f8c164d9a0f3c795214209d20c3c38f030e08941119121081223da0c3c38f1122082c1128223224223cc0c3844f044a088c89088f31d9a0ccc0a282211d5209bc138838b11e223dc0a2837d044a08843a187950f7a1ed40f383c5102d0e2e1c5814488af182c47f438f889e115c112822322420514127838f013645e43ca8970871f08941119121112e05141368df7014a0e3c4bc4457844a088c8908145049e225c1b38970889f113c11282232242115c47b444f844a088c890844f12e2115e204834a889f113c1b0834a889f0d2c1ac889a888b4d3c48c4433828a09b4145440382960c321e2c67d25710e660a2826d05190e2e11488ba8697088c75f4337a236230219ac325044a088488d42f9829a4db20a2c335028a0be419b838b08e2217a19bc3990512234c23788e085f3051419a82f910be0a2406b91bd1176232447086110e46084419b88c506b23aba19bc0bb06960cdc46e8355111614ec8e643bd9346100c4cb42f985f2) (q (ReplayFast.packedGroup 6 0x7fc0f8810318b2079c2ce8cfb218e1d4e30586ec8207079c36286ed0e4a1c742ce86170cf6182c16e873321f616340818ce28c2f079c37685810257182c848410383ce16743628ce5005a040c3828a668207079c2ce86c519ca040c24c82310dda107409587770f8e182c1d390c71a69144611884010aa6185a24cc4990a17144468d4249849232e224cc23103ce10042a9922d09320fb402582270a1605bc333861794f214ec5a3450b8a16079c24c83e10e5e0fb4395804b044e1704376922d0b4a08c42a98401086e07fc0f88ce102f2339430b8605017619c453384148c2f079c91681f109320fb40ff85a50a1605e467281e703e207fc0bc82db0096089c395830d0659142e0f38505093348b42d281ff0aaa07c481b850700821b1c0bc44499a9a353c2288d4a86f334ac02587d11aad08c60f38d2d1a3e1bb40f384010ea6129424c84a106f2142c0078d0f089208c4053939f1b36360c6c584511aed142e25284a106f2126437684010ea6079c28584490462029c9cf861719de33b42288cea8c2f0fc40ff81f10082450c09d82dd030108c666d8ccb228608c2285c4a11a1d0de60f3870508021c940fc8557240a489465983511a8635946748cd324e609940d58dd71a91079e2aa85530aae0de420d8cb3003a124428581e71b2e12846b741e78946079a285c6ed0c16142c3b38d1a8a171004376860b0a76155c5698adf08de346a1bcc40106f2142c30b875308a21e1429b85450aa62b023a9c7530a7e1e1a30bcd870946185a3c3c5530aae151456b47858f0a128c24c84a11af6367c1f08d6e8c2f360468e86168f0b1e1425784b90c2e34746c98d7507c235aa3c2cd9724ce35ea3a9c5530aae14dc56b450b8a16362468e8d910c2f12f4670450b894636421bcc4010dda14d4392871d0aa6155c385860b06aa142c5698adf08de184c1bc8c568a171c9438e853508021c2c1aa86ed0c16154c2ab853b041632643b38ca50c263abc62b44158802154c602853b153d100620087851a2d100620a850b0dda14d40fc81f10c2e074c05b8557080204145fe9277146d100620a84010dda14d40fc81f10c2e074c05b85530aae1d4c64c927714c91e0e0828d1e882b1e0c2528cab08291e1630b853503f207c43b881d28f07185c670477b83fe07c4361911f07e605e220ac53503f207c430b81d30dda338425e84bb0829142e1b8850a882b11246b741038aaa154c08184910829185e28581c90c2e142c0e487050c7e080c0f8877b052604043c0ccf90bc51dee31f82030e3a07c43958293020205b40b586d28c2f14d43bd41e7897235aa068c0d10c2e079a3bfc80f0eda501a3b8c5572449142e29a81f103f21bb40eb84491a1e1bb429a81f103f207540eb844924363474221860b0136142c6b184a10ea61d9e2a9855724c23262285c5530aae35fc6b48d890a16128464c8ca50ee229923a9c7531a2d1d566918cc519c11d4e2858d1e8e7f313c55a46ed8a6a07e439f83770aa61bb43aa8767020a34443a941058aaa154c68e919f203e04123b3c73f0a6a1d9a3bdc1f103f2074c6678125014d1d9e0f881f9249243240e9475b81f600dc413807a8eab2fdc29b8bf28ea7154c68f8d0f1496345a39fc6ed0aa61c4e3898545191d1c4e566853715911c362c385790c1d1bb668886ed084210946b48d110dda10a4210924919b11bb63768d67085635fa376cd7f085e492466a46e7808e012422a46db8016209a355c4fb22211a0e194868b269e1b5c2da91a7212a05fc80b90768cdf0c2c1868325056119869898ea888d711ac84946498c821faa319c553008a1d1437187350c0a18342544631812605c455c454b858e45220a8c54b02a213aa317c19d0dde337c1a785ff20e61baa19bc22504420cda30ac02311ad17b601188ba84d3034413445eb83ee07bc97e45e581d605ea2e8cbe909ea2f9a2e3c05d195d17160ce86ef2426124c1a745b7898e074a2d4c213220e07422c9c2b12011163611390f50b6a012a2c5cefb05823b322c4c0e1004d160e19290be8af70dc40c9854d274d15ce1b391cc8acb02cc8334563842607cc0e88561815a02cc075454f9842118c9b2454b89d22ee434682ae8a5b008c46440618b0a16d42d98061004d147e2eb814309a6067a28dc73d03160c6434082fa8a33022496145178e521c6c3684285825e0a1228ac0af020112062db928c86a713dc33f8537090244ac422414186a60502004c0091dad143e004866e8a13002496044ff80124c82269c0090dcd065e0048196899f00249d244cd801240b2263c00923ed13160049306898700249a644c180124d4a254c00926ad11e600491c688db00249b4445980124cc222bc00911cd113e00492e4888b0024950443f801220e21ddc0090ef501c60048070870b002490643358012483a165c009242109be00491ac84cf002483e425180124362115c009228d0866004911c83b7002485b41878012076a062c0090189054e004815281d7002481540278012009a05dc0090b2500c621f8d00804710cc011801f00620c5c47b4031803e00c405d8023019e0d540a2826d051a23dc0c38891008a08241c287b90f6a1eac84f91fb22d2242c481926911f502ee011801f019e0d540a2826d11da0c4c14688f7030e0dcc44880bb0412243c1c280eb0f79008e00f82250442) (ReplayFast.packedGroup 6 0x155c032804b0ee6346c0268d270aaa154c14a8d151aea00c40ef82c10b5a01fc9be8d388583346c2aa855303be021422484510801040e09581fe808f07fc2cc804680ff01fc6a2404b809a349c85c804a808f011c417404b9a2e346c0ff80351a5601a42f487c30e9a01940268d27009616b46898d3d1a460f040ff80351a5601a42f487c71036011c0818668809707fc01a8d2b00d217a43e3881b0b2e011c02583b71a5e040c33540699a3607fc20f804d00d2349a124c16d00c907fe032804d1a4e4d0468741f994c2322c2388a5683e305dc175419b809a42e4693412d8b0215e42ef408189f22fa2032c065061e07fc0f881811972013469380811a5604b467085712286343c1e0802f008e129c2cc856b1a4904b6032830f09090206032830f03fe07c40bc8cb900ca092c17685c3009a349c09280a7199e2f541608d0f083a1c441bc86a31a5d0196683812d0102333c0cd8d0f00ca029c09283a8833702046678cb9025a341c0268d2702de0924695819b1a2601240fc859907831c0c697424982de33841d0824883f307e4074842d10990ea602683c31a4d02060408d1a8583013469385530eb109260238d0f0b2e20bc68f8d2d233e34bc0958d0283f333bc023882f1b1234b48cf8d910256353a040c7711a2e01346938bd503f234ac1768cb91a1e00bc040841f0b2e0ea43e187c50e9a1e8c3e9881f058211cc22885cf04921152160ccb90b9a021422a8cff0cca022c1369118845b16d411841f99a0e04b40268d270896079a040c59705da107c6ab86e70f861d7c3a68249010211520f3c59b0d9a18fc9d8860e825b348c65c8d0703f204b40f381ff03e205ec16e8d2e83cf011c0d784fb058104b611681e7008e341c0fc81af0cbe04b4160c0470aaa095e27c8c0283cf341c0f381f9009a349c2a98a5d026e1544929860b0c1a453c1fb85b30bb9080e2bc85dc83f31a6410186c503f104b609682571ade33dc24d8d1d1b2d095e09684b3093a287c674422d809a349c9298a5c83f3011c0268d271a5e040c5f08ce11a3a347c24e88291a1e2f540fc420383fe1c740f8872b0d9e45fc12b41e79a0e011c2aa8c150656174209fc4f9035d04ae2cc82c0821316cc1fb41058b0219ea03fd19f1a7d01a685c8d1680cb155436683ed0a0d011e22384891a5e342c20d82030592340c116878308fe343c1648ce10406340c20d812b00d21f0c3a6806519f616d417e90f9008d01a620d8c5317590196164812b0f06155c023877303ce344a023ccb90f0611fc687802f094e0b2467082031a0604546568645020a106c03482b5009a349c2aa9237199e1d5462987c30f961f1c3a687ed0ec61ff4023845519f60aec02484fd05fa27946138487078201fc0328681021204fc065820f0bcd11fe1648ce1083601a40268d2717aa333c0b58755014e12740fc441b80d2341a179c0410275080e10182bf056f12246974257809a349c69685531a563384053804b1a3e05bc6678d232496072c6878551093605ac20e8cb90492485a101c4471a15011e02382f300c907e665c8ccf009a349c10181f10aae494421c939f1a36040468b8d1301d211fa095c75500d301a409581f91a56091c02541f982560c3c0fc877b093107e6095859d061e0ad40268d270e661c940ff871d03f21cac15b870725260c24185865324e60a742c680bb06a21b0c12b86828577347c26484548257144415d811500d20c8415a804d1a4e34bc1628d0b039a013469385530aa204ec20e80290082347468f8d2f1a1e04ac253914a80d30ad40268d270aa6106c24485111a3a0aec08a8d1f1a5e11541628d0b039a12640b68551027632e420e8029008201246878069094e485224cc4890a2201346938d2f058a342c0e682bb022a0c3c15a81ff03e2126215dc2bb1a051226026848888370c3c0268d270a16106c38385119a5e0b1c670450b809a349c187872b03fe089c18582b71a5e0b143848d0a899700e409d4499827600e40c04447809a1c2469342b7809a349c82487071a060adc68542c1858249c220dcd0719c20b0c68542bb857634ba20ac5b307bd100668a8d74872316d42ef42318c7e43ea10dc4cb1901079e264906e833715542ab83e70335040e32286470206347a0efc5550aa6353468a8d808257190c322866d1a3d040e8cf8d0280fb169c223404d8a16079c0268177020604aa026c1e70206012c69584150932354c0f38103009634ac11886ed083a01346af8cbc809b040c69584991aa6165c1c881e71a5a356c285804b043608c42008d3d02da35546708807009a00d408381df0f861d2c0d3807d1b42334220ac2470a2104ae0258d2b04921442081c51103ce167424c86ed0a6a1cbc10181f90206089c20a860b0c0a04ac362861719ca4664608841b089a20f49d5441b8dda182c397820303e2154c2ab920508360a1c28a828e882b1d4c0f3812b0d8a1e02095c103044e1cac0ff830b0462079c200855318ae341c18e8323062e105433a8c288207079c1188553080210dc37687330e4a1c74081812b0ece19d420a86050a1e315c2c6831d1a651d9e0f3859d0dda1ddc376860b0bc60fcc69b85591a7504ae0f3859d0dda1b1430590c719f5040e0f386ed0e661c9438e81031976163409581e70b3a1bb43b387778c16431a3b3c1e703fe07c462c410383ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81437440f981e603e401b8335015a1f92435c4a90d9d21a602a88638e8e218c0ef441f883e38da266c0ad09991c760cd81190e39030e20d80c290cf1834302868e90cb00c41ef486389020f74346822a90c31034875485f86e245ca42ec6f50fd9216e273845d0335216601883dc83d3100433d85750d2d040e0f4810290af173411d4701842a074a1e0c29507811bde37b870084931d1c42a86f50491215630f826d028a0e0c429c6010e8e214630386f5109f1a3c0ef484d808a0dca424c5012735211e280817a908b09b40a281b901661eea193c68b064e027241cc745076d20be30f826d028a0e0c3a484a903bd20b619291b690570a54120482983be0a543478240904f0c040ef4151a0e60542412c4bb0b19208e2c684bf17011ba637480ba903f479c34880ba90370f342e0481988e2312a40bc61f04da05141c186070ef1204e1c184812151201e2378a58900b1034401c11b21d51c0638081de8ffb386c3508e1e8feb1fd425d84bd1ed91fd67b484bf1f111fce25c8e6e8fe312fc25e8fcc8fdf12d425b84b11fa51fb624083da8fd70dcc37f871d26b51a3e349868f01751f9e13681450706095419f87e581d6066a3f1c4dd22791f7e130858705651f6e52887da8fbb17ec0ef47db88ee297a3e9c6b50d82077a3e8c33f06e51f1e19f87c58126102a3e1c6f50dfe077a3e0c6bb0d96077a3ddc38301d6185a3dbc1ed03f618840bc44e780ba139a3d9c48104551e663cc87b31f6e1a947d847b38d461aa47d947af842607423d3c4a90da11e9605280a3140d1e8e0ae816903351e7671d8e168f333d7c7ae86a11eb11e5e2e080c48f2716f488a4787844e001417683030f0b144405d44259f3e10947c847838482131c0a9819a8f031c8438b86d0838b07140dd819a83cb0794603472b8e56395a3bdc213207d10967cf8fa3084a3e6a3bcc4a903b5166637c840084033afc77b8eef1d9a3bcc77d84b90b3240e410047778b2e1fc23b8c17102be106a3b3c16102e6066a163c2c71df502fe20d80be8ec70a54121475f8c3613023accbe30daa1d5e2d084a88eab38143518e068ea7131c0cd474d81fa03d40cd474b83ea07ec0914735a25a2d745b08319035d1cce5b686c88e5f134c295472b858e3c92393c7270a61020604081ae8e4b025404883a886371a0418d471d85da0aba28fc017003200542e9851e8e23149c1cd46ed9fc63d3c7a38fa104a63f620a1c37f0286077a373c63f0bc51b861dd807e8db32fb42378be48d932e6c27c8b968d8b066434dc195004d1a0e5b18bd717d62ed43d88bca89cf139c88b466d812a1062284c1930a1119ae1d292bc8cd3084c03783350336034c079826f03a50c6e114831b209919961ac93048c9f0b2c0804649842a05ec2b181cf25e5191e0f691c08c8b0e040a5819a8c870ca434585050e8a4f8c36985d50bb2143c0ed86230d0518c666f92e08c4304c409c80de8c2f085c06b819a8b17162c728400981ee025c00491ea8be3067486e45e9965e285c9c493ec8bcf0c9417045cf81be0a1a2e6c05b00ae066a2e3c1f5214640543108464829f48240a784968b67446c61284928b5b0eac2d3c1b3033501ae277806b231d1666212879c8b1b16342cc8e97097239fa2ccc4a109463a122c6d3191d3d15c630e878d08c64a022b6c0e3218515ae049819a82af1a540ab8c551e62009c165819903350cce39485bb06660f6a2abcb0b15fe06bc18c8b02806300c42e34481806212022aac0310c61154e0188648843b00c410e40db8062036a288c0310be1142e01893c489fb00c476e449980624fd2244c0310ef1096e018825a890f00c4903448580624e7223fc031274111e6018937a88ab00c498f444980624d82223c03108f1106e0188d50881b00c49b144018062193a1e1c03125490f06018900280a300c402843bf8062409a1dbc03126d50eae0188cf2875300c482943a78062321a1d2c03119350e260188cf086f300c436c42ed8062477a160c0312319099e0188266823700c408d42bb80622a8215bc0310dc10a5601890f4849300c4427420980621b220edc03103b50816018907883ff00c43ab4111806204420efc0310e69066e018820482072d345a540a784120d6c1c4913480ff00c49b190f680d30c8c27d840680cb2ca45938afb162a2224596404d88c645da025c0310b8e0f6a023c03104421bc437c860521ea02ea01ac5f504ba17fc8ca403180fe09242ab8065006a011c053877303fe346c2168033009a349c2a980310096344c69185711a2e0e9c264808308a21f0c3a687d3077e15b4206404780d2011a03fc03519c101a601a8ce100ca05b4025c03503fe15c424d8d22808f333c0ff80470b320ada023c771006a346c0ff8065008e34ac67082ed1a3a01a468b83a50f861d34025845508a20efc15d816d1a45012e0ff8d1b008e34ac01a8069074a1f1440f87c30e9a1dc468b82ed19c201942d68d131a7a348c3f7869a808f155c03287730ee2346c0ff804700a601a46898d17074a11443e187d3010a1e9467f40478aae01943b98cfb1a261dc468d81ff00d2345c1d290610b5900d615b8d1b03fe011c01a841f0336040c0ef403583fe166401a84bf07561f0c3e9874d0aae019402587731a3601346938553052a040c6a5803103be0b042d6807f26fa34c214ac7d30e9a) (ReplayFast.packedGroup 6 0x33c07f80f700de01d403c83b10c02057c475844f9116113a477c6070c8218ec06780c50456077c32b91ce91d72314475819a91db007c60a88d08b9301e41d886410c7618fc144801f019e180430384a90b921bc41db81df11d7343413480028ddf1bbc93f48e98702054c013819b023a0c3246ecdf51d7a099476f48d1933e3bd2134c269000923160cb866c916f0074551488b9e2223446fc4865819e01bc03a8335099e075c0b5816d02b2404c36b482d85d2465c159401f8c16007a3a7c3c91ae11c4e1e98d708dd322dc2a9453180f214141ff452d8eea42740c1886488a310bc210842b1c4d09a668c842d089d00a61149168803f00a43a4863f0e0a180430386f5105e114404d917d01f618ec00f886b0f4e14143a78762803f026c0088225028a14b400f931d10824d6c0368211118a09a446944518e121bd430386010052085c3748101030642743ba93d70aa614c42548451003e4f9c46946e98c0e180438280290e9218fc03c85c9116212a22e4c6d102ee1e2a014c60b005100d6150882c80531bd43a38217006a18fc01483810b921ba492483d900da4c7442846e98e121bd430087750202060c42893d708a2007c469853127cd172637480298e121bd43008747006a18fc01481cf061e0cb41b882d92492157610b909d25e61dd4080818302f60e9c9eb84f30a62156e2688dad0a372b7438944d191ce0bee2038b1d163e47fc59141cf8186492497940c3a192448a014c63f0e8e0a2438486f50e0a085c01a835511ba026c1e081cf07f20ffc28083b909e6222c187832d229e058c15a836d06e20114001841b0e9a0a6c06183d903be06140cf8029279a19f429288e318da36b400d855d0ab623a454b8ac915c22b6c5538ab705f6146c268842b0b7217245df8e5291d3026c2a2854722f63132471c8e311cf239c53b854314f1239e2a292c891c7101c5928a730e76454a445c0350c7e0fe404d87470dea1c24303860111164f3430e806d07924dc4202931d0006441c41880bb0caa077a445c09b00060f661fc821711be0cce00588410061073e31f87470512237437a82170782026c384803506aa073c187832d06e2011495e931d0006218c6b8833318da36b493d915b0f6a427c1ec84690a8e2af21ecc44f177a45a462d4333a676238a0e7c8dd013618fc3a382890dea00d41aa888b2676238c0e7861d00da4af498e800310c5073e1aa863f006a1c2437a87470512222c99d88e311ba48948d181cf257a0ccc65f837907360f62471cd71164e4c9c45248dd8c7e1d1c14487090dea180410b8035213a1dd40808183074e03549eb853111be2374196836d06e201946368dad11c614ec29c8aba91c731842348c6a91bb222c46e48df87f2120496348dd85de385459348d9a12a002c42085cc91971cf40c4484190821dd2459c5190ee900d601a80790dd322c442840358c1601e4458828900f20ec401a806f01ee03fc320863b0e121bd437488631ae22a8c680801d012a451481f88608dd30ec4370cd0d000a113c0018431085a3632227cb2711662ef2042cc5f09f2319201ac0fb00ea18fc144863b0c8203fc07b93cd006a113c037823b00f21c2437a808502ee1b8404c85068dc307dc1bf83c507b314c403240998c0e1804431844911b202ea042c7090dea1c1407d8075051218ec32080ff01ee4f3401a844f00de08ec03c862d01ca02641ec82ef010a1b8460a8d20810b3054475808502d64a0a04cc44f119640fc04c872d1a1a348401384ed0dd235f499b48cb8c0e1804320863b03ee232c46dc449180202ea01ac06f047601e403a923b0bea21cc12d88bf07521c14384803500fe0bbc70a9282810b3d0c7b98f6f010a3dda46cc6910b81235e348881a91ab091c75548d19e224c6a467cc691ef210b470e48cb8c8218ec0fb839b090208ac34683de90a30e04320863b0c022142068c22901a1231e1bf819a911b2c2c44648c3807a0eaa460c57f1181211e4608267108e0f7a460c05d029a0f7a2f5d2f3065a085c0bd85eb020122fe12f8093207d22ee4658dc08fab108c04245eb82620104165425b844601bc0af819b04b6024c34d454b80f20bba23ec25f01261d9a22cc5eb08b100b6016854a88a3007c468408588a211f43ea8084917302d401348b5816a22d245bc0fd0e9a00c41c548b5815e03aa459c229183522c600f88cc915f03ac013811102f922b65938c3f062e4d3c60d48ab880e2f62454cb1d1666414457e48a78bfa077a452d305163522860948b1a91372c1458d831116191c761bf83430e3922669828b1c912f3cbc1258dc4912b08f411d857524b9149e0f984f10a4e1252446c557035e0c8c935425d84ba15fc2fe888d03bd0d161a282e2911b097412d8587029a1a5a445c667078a0a5411e488785c2030a442c3490735220e2d88696910308cc013487f88020bb4174487d8c02181c062884e8ec71d2437a86070f8221aa1e0c227000a1d8c8ba83c090f731845de8c3f0f6230ca43cc843189921de0948c3e86131a3c18448758d1e46da439c09322a901f625f807c90e3024c13046698b36183a2f5c03d02fd073e05681cf039202cc2f5845701d619a2437c7390d5d21b605a80af08ad1f963f78e9e888b04e42224519807a1462369c7290e361b4a374c0030235129e78193d1094e3c9a102c37f03be)) (q (ReplayFast.packedGroup 6 0xf146ae8af8847b18fc11e433382f21584979423d801217b40a1809d89821a1c04e41438c7e050c1998501081200242f6823d09a10e4e00485ed10a10cce00485ed0812134420483c10a0e050a11ec325008a050c0bb84f30e8e0c3c14480090c161bd41998393044e08f414ac00505290cce10b8d7121624c3c19943c18c7e050c19282db081205bc0b18177042e13cc2128747061e00242f682890c16180438486f50aba026c1e0924900060f642a9874d0a96061432a88e31b5a006c5cf8547151910260a1842506561aec1b9863b06f1050e21280090bda050c20484d0827f04fc5b4455789f6125e27c8baa881318fc19282d9008a00242f684250286085c3a3830f0512182c30086070e121bd42ab840903be0ccc40f8d710d92125a204d3bb08121b82199c6f5001217b4434833310c5155e03c855d07fe0ff49dd90cd087a4f34374414386560dcc1bf81430aad159633982188aaf18ec30087050ec5152e3a387b31ae1138e13a874700f21ecc1fe4425801217b41b8842509a321441964425884a141403680090c1613cc1878497a4f211f63ec8b82884b00242f6842501f60cd40b5934a884b10940e481b5050a056c84e83a4889f04a45c1442b83721d32212c21702f619242b08cc687a3120442c4393a4f231b473341438e9218f435c814285f710b45c8429b985a0d8455b42779f86434c717425b8ef21782004c60b0011093e362876683af033c0eb81d90072131a11cc1f70e4d06ee75f8df71de23bb43ea8eee81fb380c1328ec680b70a14833400981fa4924004401f819e09dc0ea400981fa4694004877501fa168c02d83810c8218ec31f8289003e033c0a9860110fa1a3c3a783790aa612648ea86f10dc634040c481bb21921f2411c836306ba0da4554423988fa09a4100c361153506ee03f85c110360f840d0810311a1062628d8ef682a7033c10a807124a6074207ec05b07020024320863b0c7e0a2400f80cf0c02181c43e868f06f2154c24c86e30312101407e84d110f610945bd80ad0166054c3a68277047231b41008dac81fb016c1c08601003e033c303868f0aa61b8c0c48405279a03d407e863b09320a241bc864110fa002431f83ff07f213cc61083d10376093c12d89c105360c3c79e429b85f6080429c81291645096e6368dad04021cfc1ac83671559093e05680b311d1080621584211df906ee212933f15fa2c7458b87b11671062600f863f00120a2431d860100b6033c303868f06f247541c084990aa61b8c3ba818909a201fc6108d711a0221ec9f2921916f5062600492f3003e18fc144863b0c02016c06786070d1e0de48ea83810aa61b8c320887d07f21d3c6108d0100fe0c2c187888b15fa2c5c12788a880ff4cfc6df933904ca36e202dc07f234a01fc004863f0512007c067844f013645f402d829b0cce2bec5938189000609720c4cb1b05de2cc439e818904b5016e00f8289089e45f403f8641044e08ec11e9025000a005400b805b0cd64af42c082950b7a35c455185190376064c84786f12282149c17484970d060af41008ece8537007c144844f22fa181c300807f0c76033c14d8b1b15f62c9c271832b09520e4c582837906c62c541278d4089c72c6c598873d03122c5412783591d7d06268478cdf14ea062459643938c0e180431d8289019e12a41bc85530dc6134214dc01f0c7e0024144844f22fa181c300807f0c8218ec06784e306fe423c1bc86e50552438466f829b103e12a41768d150a320e4c00d8c772506310c55f88cb18e5113e10b860100fe0024144801f213a1dd4080885704f64f5c227866084b7096c58a44e380fe002431f801f267e31b45bd806d186a49ea268cb1516362bec3d88b2c839f0ba4099c493035901fe004807f09c6427203fc0090266073c00f80cf0266097400486070c7e0a241ff83f909e63084333854b0de21b8c37980c50e9e0f44680807f01ea1114891856305d6155c268444591661e8a03fc66707fe13cc10b80cf25e601fc08091230aae034c222454b819e0974320863b03be1204115865708021c2c80482e30a6a2c0c2ab84068267181c004801f019e04cc2a5832d0aca1bc42ad816f05d21f3400791408acb007c06780090266152c196830f0c0e180410b86410c7618fc0ef881f0b9205bc92488ef0f9a1dd40808581001e15949eb927f0aa215722e4c01f019e156e92485ea8a97085c282924921924bcc0bd4133861e085c00486410c7618fc144801f0a620ffc1fc914f065a13cc61088ef0e9e16ec24084990de21b8c1748d01228204cc03f4347868e0474159447d97a62f348ff8bce84d30d641b38a9884bb181c30086410c7e12a43d386f10aa5096e1ac92f6826704cc14d407f819e01c42ad40098c8218ec144801f019e03fc07d80f700de01d403c85c90c02181c12d80090702052c322887d0d1e21d41dd858120d60de42a98f3d18f21bc461082eb02da48c4476400980f20ec407d8289001234341348ccc8013096c30085c900f20ec407b80fb01fe190431d8289003e033c46e90fd001211f412e88bf05520d0c38e83a91e5a152c8ca8e1500fe0cbc62e48dd84b6172407d801f0a96237212dc6070c02172403c80f701f603fc31d8289003e033c0bb825b11a223ac347832506f2315460a425b80ea48ec12d48eb81f6007c14491b50cc2) (ReplayFast.packedGroup 6 0x14d428d87ab0b8a02642a28dca827301e469083ff07fa492409c415780f204ec085821700660d5400485ed051201b409b9047049e00a209dc10b00120e4c08583cf09e6085c00485ed051201e41ff83fd1842199c1e9832d029605ec020813b0376005c0ab43d3801217b4192855a879f13cc00480a907272e5427d8b9a870b0c7419181ae815301e405483fe8287085c13181370ac605ea085c63f001200cc1c285ed013a042c5b18365150d0276195809c82170e1400485ed051201e4282814307fa0cac610823b0216141401980090bda0a241b2835714fa2a0c20783878dca138a085c0090bda14140198b67021613d427184c316d10e163a4803306aa00242f68385070e0f3c1c983d30652050a1e9c06d001203fc18e831716b90f3e00485ed00660d543a48385070e01b414484f325160e4c1ca831d16c50e565aa8b711726456c1148408872702a42984387865604dc2b182e0870b085c07d80f710c902a603c803306aa02a217dc747006600242f6861d0e2608ac303868d040a2dea07fc0ff02510bce2a382858c162e1204cca8f14fa4ab45404029a2b6101c3da8535213e01c404c80b70a862d5c5ce802916e508ee6e2889d1e5d054e90d80b70ee902a6924877502a502665ac8ba316ea45a2025c6ab15e500ce019800915da012c019800901522be423e8aeb0e7a02642f68dd10f2a14d43de881115e61aac2a18a6d15de02dc03840a98066002405485db15d902a6019800915da002402585050725012e31f803300122bb4019830f00122bac0548af904761ed484f82fb0f7a20443dc883b0fee1cf410b804b01320a146e8853505e63bd40b7816307c24b4c579801f0d5629b2179c3f907fe0ee42808af515e60e5425192ee850b2be427d8af281530cac004803315da00cc0048217009602642f685310a0a0ff477a80a915ea4f2c90e83cf022e0a1417940a9801200cc27a8af280970024019807915d900ce31f83870c7e01e41c2800925b601e407d804b0132002414480e51eaa38447ae80331ea201648d38575076900ce21680330b2e4f6c3e587690152498c0418f410bfe3d4a1c2c63f07090f1636182ea870f026402580d0870b012c2124143878a0972068cedf1df2092c6de40599dbe3aa41238ef8809718fc0a1804b061e0a240048059044e30846b880d080b3016404c933e828718fc0a1423b8e7a0e1a0ddc1bb0aae13d45d841bb892e2eba09cc21725e61dd4080817b0062034c09c8131004d050e02c809902860fe499f8d09042e49246b88099051218b40728775020217340699095104215fc30584170375050e144809900b2050a0abc38102ad01660bb805881a32e6c5c18b5517261cf48b490a1070d016602c8d7100960264004828900f203445dc86c91f4203fe305927880b305dc02a8289184203fc0258099001217b402c832d00f201d41c08ef502ae1b2202cc07901ee03fc0258099001217b46848ef50d92057c0b5903f0776016483185810b76433c0d9c11b092901669e683d3012a0e1408e811f05d2433c326928e8097026414480090652012c366850502ee152a025c329013200242f6828909aa08ec31e85db1a12143410485d30bb6085c26883d707b60164025921d020206cc28f44d19a1242c49bb93cd0bb603642e985d70656085c10484d10d3a02d41d585e48477026414480090476152e99f8c210a191356194863f051201e404c80091a121354286cd7101a1135603c874920be4fa40ef86f10d9d134e0ca838481a32e0c5aa8b7101a22e4a268c4d30bf613fc20c90890cb2005497993d907b91026850916884770ff40a1cc21267d02660a1823b0012102457c847d01322b942f684d110a22b9a268c00915d60c7c39e83870f7220ec2dc866315e511f610b800909e613e457a8aed00f24262204c009013208ec5728aeb02861e543da909f05f64d3c57384090c7e0e4a204caeb06221e543dc87ab09e6140c6e88af315ea151451e8a6d06de2ba21c9c5ed17c61cb412e42fb80120a242048ae2847718fc04c814305f6182c33383c5042e00242f68289047623640a591a90aea15fc2c0861b0d260c241bc850c85f70e4c30582fa889f13cc39942fb80f2026407d844f0286002439a8df51dc60bec1d88ee0848b00146828245196d113e31f8143084b0f1400485ed04b910261138c2122d235c457843d98c8a02541c2424f906a2e3c18b8b76847b0dfc12740998c7e0e4c04c413d8d1e170204cc60b028604f404c83c109e608f21e0c3ef266902663058099027a13cc0a1823d8512002411e82170477199c1e2823b10ae002c420423d95de37442a3837114d90266305813d00f20a248da84f3047a050c00483d908122c3c1e0816100ea01bc07b80ff001217b40cd824f066a21343a386f50131102607b84f3028600242279279279a35c426e840900ea01bc00485ed03ee0adc46244099a0a1d9a1ecc13d00f208f428343c19a1a0f1400184311ba104f630583c1047a050c144800907b204f444a866715d904f61fe83b91842199c5758af915ce1e5434087b90fee085c99590e715ea04f427c84d487b301e41d843c18c1608f40a180090e8e011437a870507820ffc10b90e7219642640fe86c907a20f621e0c7470c0e180400485ed0782154c40f807910d21b241ecc0091ae249e4177847c8783))) (q (q (ReplayFast.packedGroup 6 0x2282335c72d0e3e1b3a0e1c1c30372066a131c469174d046608c82628b1b235c06242858c361702086c10d0b1a12f4142466195da2e6c2e58b988cbf08d40f0465d861a06648ee465b8bee104a32cc1291605195e0948bd682171c4408546498e8a0e22321d2d70ca6047608e8119118e0ab231ec1af160a172c5f646378e8a1b422fbc5f70fb918be2038bda86fb0df409146179c5210a47dc45ff94a229542388c888bfb11dc23a8a208bf72ccc59d8473143117e676d8ef88bdf2fc42378bf88bd728ec23d846f14690afe15f8ed28bcf11a45ff45e197fa11bc60345d7876e20aa2e9c27504a201c22e4c5fd0bf21f4a2e2c63711b5152e2a585fe8b731d143d345978aaa19a22b1c381109d15767d18e39034a3a322adce45034a3a621a9c3530cd1155e34991a68aab15fc2bb85de8a9746043a845319f9e3a6c25f8ffc872b033c04b839521b9148639087170d9d080e2c082028a3f12847fa4395872a009a038c74500e1145656c84711421143621f846489c72cec23d8a1889ab2c9c63285cb18c5134656785cb15a1133e2d086f90a22183a262cfb31cf612f47d744c3808a1f0a24bca2d08e22e8a23fc3810c85011e3068046805b12ac016447d829619ba0eec4f703b900960f6802488f3021c23c4451819e133a223c213088d09a694c836304d1109e25b87f0884b180440b441f815a2112207c0cf0ac51026069851487d71314261404b8cb6012a1e9c3830c2d0f3e0a585e6878b1cec35543478cb60d1a1c5c3eb2725017602e838a877f147421c8577083200742bc8494873b181c3008009086602ea14ac22705290e560ca9358823f047c2904387842647e21a9c5ef077d0d2e40c8a3e867b28a45c28b9d08e204a217bc4ad05ed0c86642847114a50c2618487ef27bd0c267e68fd1097a3a0217dc08f0aa90bde25987e485e71cac77142c19f4e3e4425f8e7685530b9c1a582ea85430c241108304851303fc7ed8e39084e3f0a07fc45101fd0a1625288251f9509de32e91db2101050e4678143085e384a131c11d033508ae06782ca84531d243684157960a29d48428b1a82a705345b6872d11b5050e4678f68814f1cf4053413b99423bd209cc40d0e5d026604c90ce821b2e0441191330b19042e08d850a81ff09dc869841e81b3181c3a3822b018a479a061c81f03bd02a69e382170b9a185c84a409d85ce0db415940998e42207a038c4a910d601b637881de80b70c841c28b8e80970cf41564033878a05f2014c65105d10026004828900660d540148aeb0096016c536835b06ca2ba4572860100e1016e1c083550bda036402d8ae503224aaa025c029001200cc5758ae70bda01b4536835b06ca2ba4572837f01322be418c874322b61ef4408804a81330cac12e406d805200240198aeb15ce0a24571835500da2bc404c8ae506ae0c44574915b21c618bc3de8aef021a2bda04cc5ed026e098c0a1857b0ac643cc2798af7061e101c29a853902a62bba014c0ff015200240148099013a2e3c0618b610642042c5428b8304161cec004850105e62e2c5c48c7b0cfe305a085c381051200245a9803306aa17b4036805b170e064c0c88b8d16f2222414240ff80120a240198029013202745c7873b01862d841908b5306aa2dbc11480ff0f3620348b48b8700da2a141af8ad516f218bc5c640ff8d021eac41d82f7057e1ab2054c63f0151016e10b814b0c8a0e943a680f700b5030e31f80090052030c5c140d98296098c2f340c3815200240148747013a2e3c39d809905122d4c01983550bda14043058b8b1712181c30080c3049e2dbc06c82290cbe47ec3d688110ff20d4c8888b8d1cca2a12054c009005202640548b8281b32e3c33f824f16de1ab411487a881530a2403c8156813b0024014809d16c22e0c28280a8813b00242f6863f01390266004802901322e3c27d8b88813313cc004802901322d845c180a9851200245a980330bda176c03c80a925162a145b7835f04522de4002838681330cac5c484f517160ef45c140298c7e00a2038c2a1055100a60858217001217b41448747027600a40388385027203fc8ad840701b235c430e87b91842181c30087ab01321914347847e81330a246b88c2100660024196866705f603ec04c81ab1be904e60858071070a00a409d800900da03fa038c10b00520b042838071008a04ec3a38033001217b409c8381064a21f4932871315620c8c07f41398c16042c01482c10a0e01c409d8009049e04e407f840703ee35c429a851b09ae20c2160c13b1a4201c40228029042e00cc00485ed0512182c8d286070c0204e40a583250546160c43a868f21ce4ea495f90f105ae126407b83bb1b96146c9fd4139808a181c3058071005204ec0858033001217b4144824f079e03fc6b883d50e26031443140718052042c10b803306aa00242f6828900da04dc1319047049e0e52014c13b021600cc1aa80090bda04e41c28029080e182c038415787fa308411d40718a6a1d1c28d86e30e16181c30081870cf60e7432888308053042c09c83850276085c0198355001217b4144806d00520e040a58355080e14d403880f50e9a0b040c98b7d16fe14dc5b541398276042c01980090bda0a2430586070c02055c06181390a020f3a061c07902960c943478f3d018630841fc43cf86aa093c8ad84070f72) (ReplayFast.packedGroup 6 0x227a373c00908661d7a1a5c34b216916ae0a185aa8d37280c2388a8a82ab1ec453b809f143103860aa80e125bd192e3fa8e6b0fe639ca2e0d235114e20f2017c02f1c3d16ae004862d0b822864325802f01d2373c9ea8dcc805f369c709802f0b563822325cdd501d2387a301c091033516ae2d586028c932c7453b836715dd180e70f87771c2517662cc86f109020e722e0cc411ef63d8c79c93d51c2d14b62e0820489cb2e742388a2888cf101c590409d813a0baa22cd2a918f910c658e8a77167214ec4214409959231341ad8c3a87f7192c7b343c58f9a003c2854399881a123a15dc2bb20390d2e01e82ea861710c41a542a188e20a8427d84f5193d0aee27d84f514d50a8664e847109f2325a12bc1af09f6095a127c24f237d0a7661882bb21b90a4614880a501462832148cac9013e294a12ec4e5100507760e580c083034d9418540a982320aba04cc25d0132119c05482910012097404c86d50b42434473e8181019e01c43a285f50f9502a612e80990daa168473e8181086601c43008292813302a404c8aeb15f20774873814b029a2b9c57a831909f23b920eec0a90132285414e80a901322be45758181021205fc865877b026e2bd457981dd15c90a7604c80a915f22bac0bf8125219629b457984fb0a8a0f148f0880b102a2b943be87bf226a2ba48ad8319245e2b9a04cc28b0132439c0a580a9029a040c12e817f04da051414e90c907fe0bbc772429d842e04240808217081102660c08109015205fc865829d0526026437f86f5086609740c080a902fe1804303860b0182432442884330c76030c1cc409983020424054817f2196026414ed0170ef604dc081888d1dc9026614983fb029610cc12e8181015205fc30086070c161a3c15080c121923cf414e809902060ffc46882790d350fee14983fb086609740c080a902fe182c06090c901320e6608183ff05de1de204cc60b21921d1c303860101321c8c30e82190e160ffc1cc85508133030c04c86df0dc643fa1fdc25d030202a40bf82930b421bc437c84330c02182c06090c90c761004061839d02061cbc14a83fb0e9d10561ce829283d307a40ef43f79d6e22921c9c14d17723004120425d8c7e09740bf829321ce42c401e81ef25ea0e16231828a84bb097431f810920da0a4a12ec25d0fba4a2c148935d042e06040bf810904ce18fc1c983850e4d0e4e3ee829121ce053420a924907ed07be0e480cf0ac106060f781fd03010976084863f0bc60a2c149829121ce052c0a6935d04ba0a1c94886830b3e0fda12ec63f0526085c148828d02fe04241338100821307b48b040a981520a340848e7d21a2199c12e829305221d142eb425d80460972122c745074d04260548109051a166c31f82450bbe200432443858da6167495342d1982a30e43328c4881530a2c22c828100460a34054814b046a439c14981538c8221f2054c3850ed204241c990cb051a04241c2828b08b209fc3b4852d050209e40a982d1001202a42ba857f0b0216f430787c3008e4384068871d0e662ac2168c15302120e1414584590ed2409413c918105a21c747748ee30e0a3bac350902282a7432c0bf828d02120e14145845904fe1da42968023007a054c00480a90f7602bc1d1415388b240941c2876905160a0401181090526030432086030c12054c60a452d8ef6305222cc667070b0424373422da2b20ffa084c22d02120a348658385015216fc1fe4385851608b41408109051a0a4c3208762845b0424333405b870a016c5b04109821216d4865828d0152197c116810982120a443ee410982fe0a2c011828d0212176c14990e7042e035c0a3845900824bcc0138267015e1c9c8ac86d288b3008c08485db05260a2c06b85d90baa1ecc873814d042e14b4204c40908b104260bf828b051a04242cf863f05264a44873821701ae4bcc13387268213042411847dd8c7e0a4a12bc257035d1f563a287cb8bae1c9a085c10b03351ed61c480ba8a5b14b41fb430b984a0f5c66e85bb06151ece5e28a63050d1ec605280a314011eb6314873e8f532c9c23b8a168f37290c7e047799ba63ddc70d80e9142d1da644b8ee48ec7002421983fd0b7e21f4812474f8476002450b8a75013e380239fc0e3050d1cd613c828a8e671a943548f368e5f077c24086968e5700540cf85cc8e4f0a2c14980d7050d1c7e8c0828e896b12cc25a8e72825739c47b58f8b02563d2a38ec0d11bea099475e471782320aca389cf87212e26da35ec7fd1c411ac62d0870d0cf519a69d8866889d709f496541db8d62076a274d04f204a13a427585bd23710916122806d8b3a1af435892a700d91c463a4829285630464158469b91a243f45218f1e8287050c4678f62887f10fc22f434f88f6288a1a6c34d069e095434d428d87060a2e146828a8bef1a2c2fb42f785ee0c22374d0dd08c517de12885f68dc3064420546cf9892172c62346b9880e30fa356c407188519768a0870a8c2f1974474443188ee11a45204289a1664cba07fc0ff051210c430b46ab8d563fe424f8ea08d57127425b8e948cbf176c14943318afe43e419845f78cbe076a27fc5f709fe0f2432d428d80120a3232ec01d0cba066a2c5c49d1c550af615e858a8d3b1a0c143468d8f42118a341cc1325b110c62188e32838f118c89e41bd838e06f40cd466f8fae)) (q (ReplayFast.packedGroup 6 0x12121aec36906ba29c240fc81f035d209628784a90909208e1f0846084a7094c71241f182da07c2410c46908ee296240fc4f91471206e7d98fa9095639ea40cc2471e45092e7718dc304963c8a40ac0b11b8d1d2e143874b0b9d1d6631f87588ea320543a8900906fe0bb240bc0910a19094e7078e0d1c7e094c71a41538702054a40ad15705850bde27982f6901710cc00489ce8f0710cc00488e087b7211c1ed425b8e62096a293c2210f0511160b6844480670cac01942158e42149a00fc215003d0f6610b83d88f0f08943c345ad807a16b2403c72d10b51ff6004885e8f632a7c5ed83670f611fe652d847b100d1d4616191132011071e85681c681fb03f477b451586b22aba0d5c51508f61d420d4c6ef035606a46f447518ea214523bdcdf11c9212ac720475f86be2ba22aec36904d20d7455440bd817a1572377ce691eb6069c708468d814228b2301c0a115dd147e8e2882c892b20dc060908f0565123e34687ac86c31bf4379875f09310d2e5378ae506c22c0208dd2e1091e125492f827f023508061348bc904022d8218cc09f16c90b260518a04858b0abc301938e82830b2412b814105890b26377834a858f057c03b80be8283095c1638141025206bc18c866517810b1e3bd862e858b2d7c5b48b6516ce2dac28f8b5c84cb37fc76182651de10b0e16482c3058e3942161c2c505863982164cedf1dd60b2472747f580ee1c66039802688cf1c6423346a59fd63fb435286a91fe1094612887870b9d0aae08c82aa8fe73bd49448e5a863736a40738dde8473003c02092e88273160411c813883fb14fc0fe924306351fc627c8bf48c4b1e34230862507b91f963f284bd09463a2a350cfa11f4a1a847d347ef893e12dc7d640bd8b1a02f23f4c7e51fca12ac746414197922f7c5e1814117b91f967478fe7094a3fba3dbc0231199136e3db832c8217136c26c810a8fbb162423247db8b76422a3d2cc750b9631da3bfc32b200116360d481ab1bd5157e1bf86fd0aa20bb49ca45498f4a11d480245418efe157a29fc58d018514f629e8abb18ba14fc630453d8a7a31cc2a08abe8a7b14f42a48ac08fb308cc19641c7838e0fe20a7c5811a2a053a077c49301de0ba23ebc16f05d11f2e64984f919191efe72e847513851eee109826f0bc90d6e5e58bd706b62a720abc7d702ae2c9a3dbc68f08051ec63ec8bda8bff1f6c2ff45fd83ea07b40e844e38bfa138a315c62b03bd162606e85888f4f015c232435786ae2aaa3d2d00718c51df623280dd271d1de627c8b368eef0464243475188de282a201c40306591ce66e48d0089db123c87588b724550c6e23384ec857f2c246018bb7180e0c6c5e341c1857e3bc20dbc1c1036e066a32cc2bd0db2195a315c2950c550c6e39c831a847f409411f856287130e2487d44b38cb212ca39fc4d707311636391858c8a3f14f40a044a18a3e128439f40ef881a43c2064c0c901dd1cfe7808f088a3f3cd49af8f048697301429c8bf28193032428f84b90695147e064851f1fa11bbe2a1853717ed196632c84ad095e3e6232ccfb309723e522e2c14d09da13be38c86588937089c812800509de1c642e240efa7f603bc7e9849b1fed12ce7d78fb509663e5a318c3250c620ba2373cb2116922cd423a81288cdb04a459046598e421ca40614631859e0d1408644a18972128479545ab8d42381215fc2bf1e49119e39087290e5a030a157c5f30cd9047608e82ae86df460481287ac8697128c7e243458c62490205dc48101750c7e77b8e51034e37da014d2e100521252172cef11e4a0b2472b42e1a4161542152d167204a0fd214ecda50496381202dc05b063d06fe13790f2817306fc05f40b184963cca017c009086600bc3a4863f0dce1304303860103c21e9c14685d8805f002421980b10c0e18043bc888d001200bc109860b053a04d431f809902ba0a3405f86670b5600bc14e8099051a02e214ec02f0426441c14e93450b510a7601780b10012084c323924702fe13cc883903f0c7e199c14e910306de4d54382860b0cb2286c31d873e853b14d42a6870308aa227c23340b18e8e00bc004843306e20b841e78137220616a40fe814701621c0c37982e506964bc431d848681730a2c0978135036e037c3d1402f817200bc00484330c0e18043bc82ee8173182c30380b9053a002421986010ef200bc3be863b161e03fc446836d21ba1dda05cc0090866181c3008779005e223414e80090866181c30087790c1600bc3be8b0f01fe18fc1fc863b0e8e0a3414585d901721c2c1a290dc853b002421986070c021de4017888d0e12182c31f8551053a18741fc83c905160e7405c84630fd2437214ec60b0132154428086f30e121d1c31f8127051a0a2c31d80b911be0054205412799be1fa43a8819d272a0a94377402f824e1df431f828d0516182c017861f0e8e16ac3d28e150c0e180424c884b12ae152c2dd829c805f0024316802e8f4b1c242d5402f95de0554017477d801245ca3bdc1af17b60c645e34449829a112218fcaeb15f20c7c57247798d1e3cf2053cabb014e30ca375c37f10c21baa32ccc6f05e619622b5c545080d023e047856a8eef0a2c05cc7b7050d02c605c80b101d51da620d89548e9f1d3c86b402d8d4616540164763801e21823afc4dd0e5d1d3e3d28a268e7f1cfc145471da1d6) (q (ReplayFast.packedGroup 6 0x1414280819524920fe404d80030e9a03d410b800906760a2c10f81c7214e0c0420284430a461494294819d099e16ac08682bd0e6e2fcc5b38a9f27e22f4210fc28b019e492404d800308361c9c8d887ad0e361c8c313868323ca124c912800b257a25cc295819f043e1834128433b804214141964195a4920fe404d80030e9a03d40238185864a1102023c28b06e60cb437f86f5067610da010c5e72492026c0b7800309e600240ca818506560c94145836f04160084225821b0c6219c402380448437310c63b8c750026319a0c2c1950bce058c27981850652086c2834185832a179c924809b02de000c0b1874d01ea13cc10b8009065a1b1c0c287ce832b179c924809b0006058c3a6821708360a2c0ca832b064a141c1b7922509860db402286f50e1213643c9852b25cd065614585e702c61d3407a870906e61bfc37a819d067606541a3832d086f16ac8d84347880a118c37f8705042e058c20d816f061e492407a84f30012140c35d84d708aa18ac969810d086e1ab20c2c1852492026c001830f05ca0af408e82ab068e1c3466f844b08864ad4385878d0e6e1f1226ac22100be009a1aec3f9042e46a40bc81490516409434e434b86960d743af8a6c88830cb4812804487ef4b4c26a43a3a3961a7c2be886c85ff0d54004828b04da0dbc0a2886d0f7e0e8a17ec22106da18cc39542cda2422dea13bc00901ca17a41fb421b851a1d3418780f500120a2c13b84630f5a1e248908b7b1df210248cd84411dee0bfc63f821a84ef0cb434a87cf051600243ea82fd04ee0a1c16682f5197e4cfc2bd83f68fab0a2c00480e5061a4484140936516f63bc477c930d181647b406685e90b964bfa21bc4371172146a3e7ca9d16c62f5c89c8be68f8b302c98692d1240510d6333820b94ea2cbc594820b08691e161008b6714fe44dc5b047798012178a3a5cfe9254d1cfe0498223067e1f44319819e8d6b025420b462b844e0014288862a8d53168414686bf0d661c143788511019e2094145466b902a3b9a32fc529083118ae37f86f50f860a04315431d984a4d3c2834313863a0c4c5b74045801201143934657851a1f52082c57502090666371922a803709b40a28198800344c46d7801b0002398a30bc09302320d0c3ef45ef84ca02f41728a7e8bcf085c11745ab8502209a289c0930686144c15840658f7e31b403244d5a56623a2204c66f09aa1024367910f0a8e2b0c23a8aba8b1319bc3df8c6c86d34b7455942cd86d20b34636457ba67e0384838455d8aba2a1c1b28b828abf43bc5bd436995da0da453a455d86c60da455943a384962292010c3a3257a1efc010453b8bc622347748edf09a61982290c5e309aa2c3c03e410781ee1d9a04bc625012e0dba03ecf6b1f163e0c738810700f913fe1b9828b072a09b40a2433780460cda1afcb7906be2a120ccc199065913b659e87791131006600c83dc89af32d414387ad259d06661b9833f032a066419d88812361134e2ae8200859b302c1b480cc81031b54166808105e6426c8f686a927a50b3636a8f1f23da0ab673a8ee483ef13f415681d503ee0634158832505650ab616681b90c8a0ab224bc05f07ae4b3c2bf82610e9512562f784750bcd11f671e8656881304a4367422f8202035c1454001845e0002131cba108ea098a1cac19909a50d861c0861685ff2cb429d8a74824707ec0918588858f09d445542a5a0ea0bfc9ca42758fe206ba0fec40716dd05465dc8150827b181c300813d02a5078e2768738839f135c08640b98b56381a054c0c1007a02e2021c0430cbe010c21980a90b421b1c36086b50de209d41fa828d0177144405d40a98086141433581e30a420ca4195914f07fe0fd4152817102be01cc03b829305161d249c081a103fa204c143868527ba02a43c687e7072906262038b60829f101c5184043852618ec31f8641051a010c2d0860b0bb24e140bb83f8808718ec0218433051a053c429832c829f18fc146814f0086182c30386010e8e10cc0e7853f0f9e0fa402a883502e201dc1638451065a136c347856302660de424c86e316fa06220e7c63f051a053c30380530f26154c5a287ce829f18ec0a786f50086181c30087470866158c196414f8866053c31d86010c0e119c3a3828d0c7e154c1fc8b450a7d053e31d860b0c0e18043a3830f08660a3431f83ff07f213cc0ba816f039e1a3c2b1815306f21b7c3718b45029e11f427f8837238a10220e7c32d008718fc02186070c021d1c21983f507fe0c9415281cf06da1bd40fe863b058b0a3406141fd80aa4f3c146828b1082204c14341cf80860ffc19282a5229e181c300874708660ba40e7863b03f9073e021914f07fe0ba419283f500aa182c303874708664f3c0e787db06f20a34420887f0f0a12642a984950792076437184970a3603f2021c1770c7e18ec146860b0c021d1c1fc850102de0c941459025058a0db43fe86f5059a1f0c021882d0e5e19543a542c587f20c94812816f02c605d4280855f091e0b141b086db106e0ba48a088de86c31cfc279830f0812076443f83608813146c2a8870b021a03fc3728c4d081244322afc3250dc615ec397870b1026157c14387c50911125e24b81bb1e3d210617d840a906b18fc8a7478590fe1a5c3c2482d8f8e2c442444693881a1cba163c1710136000c16344858d26) (ReplayFast.packedGroup 6 0x9341b787be83d3085c11783730dca079c0c2c001042e01341878009243a05ec866814b065a0a2c3db8745116a0e9c1e891810309079e07a88c2809b000402683fe830b1efc6368184833f2cbc594846f033d071e0a6808b27b106ce0f98373060e19cc9f182230952096445741a39c8e162a0cfc89b030904668778118832b12041ee400598ea310c0028c5c816b14c405a4185a1aa496a0a4d25f24120f7a08cc35b06d20d941ab4113a26e2c6a001c0030ad61b3a01fc0950cbe0e6a001ca75158a172c5614001800203dc00140338b0a15f42ef40038066000c000807500de0a342f68767047a044c36186b7000200cc146803f098613fa089c00100ea01bc01985ed047a0a343b3800302da05dc08986a9007f05b40bb84f303e20b0c3c24033800203dc10b8001051a000c281816109e601e4458807500de08f43b3816d02ee0024145811907e21b0c35b838b2302052409680330586134c15886d922120b0401f4149909a1f0a08cc00100f222c403a806f047a00041468767000605b40bb807902264c440b6817709e61aa40c241138e8a0a3410b84ff109a19d417383270eed02ee3d28b2a80070024000807902ee05842838003017613cc0b6831d01f601d403787b701ee08f433085e30516093c0668f7b1c3e39c49868c0b23da068c0d381a5234207f2001c0f7243e088403783bb0006090481285810b7a022c2784003a43e088403c821720ae000c08c83d90a9d02ee00080f702ee01e418e816d00ea01bc2798009051609b40a2823d017603340708113261a44e460541139dc6395c77f888d09763cb479040e184362caa066c6e906dd02ee000807500de01e407b828b04da051411e828d0ece05b40bb8009245a40dc2bc82a909fe14ea045c217077606ca01fc2a90d4e1ec2001d16520ad000627982170012179c07a8003246a0004133816f007e140c28087790e6a038421a403f842e179c07a8003246a000446187a3022211140b7808b09d61cd401f8195269e185c17192350e7d00fe000815d0bce000c91a80f5042e099c461873525a61e8c0b78735011613ac91a93550f8e0d0c2c882e30ce20afa000c5e7000648d407a84f3042e0024000803f029a140481f91232252022c2759389001209dc12687c7013b31b4066933e807f179c001808b0446027443684eb00024e242798009007e14143df824d18de09da01fc09d0006179c045822308ae00fc000850707f221b40048668813b000c2f3808b09d6000410b80f5246a12240e3804d0f8e027482386170012141c1fc82030fae220c37c820a813b085c2f38003246a03d42448513011613ac0e3804d0002088c004850707f24ec4126859b09b5013692485e68003179c00180010a0613740a6912301ea48d410b903f0f8e4e1c04e90470c2e013204ec0f5246a085c81f851324be0cb2026d235044602ec17440018226179c001808b09d648d411180f509e6085c02691a902f2441c4368149043e079c28283e704da09e4333809d033e000415382bf0671000610b800901ca223437390ef0c86124c000419fa1ba09843c688c0813b199c10b8179028e46a42758341033e07a419c82610b0e02720f4c6fb0ce21cba0cfc21702f2051c8d48009111a1b9c0cf870d0e39067e37d81e8809b179c001808b09d603d491a8489038e058c089821704a20f9c0cf804d208e185c10b904705d248d48e782bf8de21be4397404d842e03d49c392350446144c196830d24120a2c433808b257a4b1c02685f1091d067e91a808b067e1f4443990dd208e15fc2c3878d258e200c34b8017033d09462f38003011613ac07a92350912071c283411387c2044a0cad2350d661afc0ca821c843f05340a4808b196a337427381e7009a123c86e90750e8a141a105c1950735067e19f86f721ba30f40cf41e7a46a022c60791770afe0f6a05dd1cf0cf21bc437c80ba838f48d435d86cb0f8206561a485c08227179c001808b09d648d411180f5087a00fc34f83a30f1a03ac2ba85770b4a122441e8c0f022621cc1a48343069a1f0417492d3065a100c34a83d6816b310c60f8abf264a31da057c2ef056a0bac17383550926227c2908c4318ea00162358c668007179c07a8217001200142cd8003007a057414681110836018487d85050bbd000e00285e7001202d405786cd000642b402240b58cd214142cb40af801221b405780478a0a4eb2001c5e7000a034404d80030b36170c07a84f3042e00240b1912903ce1b34244841b0a020f9c05a844b0bba42b410180212522011c2d883f7100604740868287057a0652057c217001202bc05a886d08a616142ef4195857e06ba068c3ed25d5008600482030b3a46648638044800b00142808505051a00842f3924901ea085c004828b06ba00f446192f5038e0112002c0050bce087c01e92f5004213cc004828b08c6082c12580d1019b033498683671815001614685e701ea087c10b815d083600f40888445032a008416f80050a2e0a34004828b0e4e46f417e8026800b065410f828d0bce03d42228507000a011210fc1950042179c279821723524c8c35482ff05d5065614680210bce03d42798217118646a40bc91072646051c3548517051a1fac0c2c2c30f9d001611380050442130c302860d09dd00862f39249004214141fc818509e6179c0b781630042))))) (q (q (q (ReplayFast.packedGroup 6 0x242f380b3016e02b4002801902c61d341458193204a123c279830f0b1100160258001026e179c00f80b723960c3c004804d081e03d43a6828b09fa07140c681932302001401490ec800b2e546218c3706b20012026c001008a179a025c01f0002085c02c804d009604d4097806d0169012e00090f302fe012c2c284de809b016400f8001042e019409a812f02b6013405ac1832346193a032c059003e000410b85e7016602b400c8163016a033c03286c70a0e03d43a684dd099a13f40c6805f23ba100a032c0b5019e085c00f80010bce02cc02c80ad0032058c07a874d09fa07140c68193098e0194281832909220a2c15580cd092d019600080b3015a063426a80cf098e064c10b8019016e472c0048065091e141c0e780e080cb141c1ea8064816b085c00f80010bce02cc02c80ad013a006202cc01f0002085c2f380b300b2024c057c12f00d9024e3db804a80b300042f380ad016e02cc02c812f03de1464834816f074a033c3dd405980b2007c2f38001042e058c05786c70a0e024c06780f5016a1332057c16309e60c3c00f85e70002085c00480af01760ca414580f5230213f41558658817702bc06780010bce058c059874d098e02d603e92d2815f00042f3809d82c610aa049c42b000100662f2921d0b0a006203ec7d9051501860e6822b036d007e0008217003e14141fe83b900b204dc09a812f00da00042828059025e04d410b81830202193c084814500460c3c3c188d31192456c237845880b3000410b817b081e0114979401f8002085c00f8059026e04d4097806100db07bc0264061842e060c080864f0212008c19b861506ea22f43c188e511a6198c18a846f1ef9016600f8001042e191c0bc8101081e011620f828a803f000410b801f026e05bc0ad8135025e0ff4022804d8b5a41a41154045842e060c080864f01aa088411281490659007e2f392490bce03d400080ad01660fe41ff8163091213f40c684d5003e4d54022401f87f200042f380f507fe058c0e181c5003e0f2c05680b30912063426a81931092124427980b7061e00240268263092a2d046288363267d013663690ed0cd9012e0008217066500f615e810d0bc238f40a0400380960df2000c28d042e0024001828b01ae00f403a80790bc601341d586750516035c10b803d00ea01bc000826d028a01340b588af0752024c001800900f2178c36988010cad01361458003007a000406b826d028a002403c85e3025a071c1c5821710060fc403a806f27ee459c02c88af00da00749fb91810da606b4143825505660b9c0264059800600f4000800900f2178c10b93f722ce0a2c06b826d028a15540af83d3072a21c43988286807b000414582170132000c06b810100b2044401e815b0efe106c030823080b30024001828b042e000404c826d028a035c080817b116a0d4a026cbe7265a09aa001c04d00ea01e48eb8001000601640998001009a01f40ac828b01ae085c0378075000609b40a288af01b6118c05a807908f20ea41ca83bb024a0164004809d0546046c17a839500f22dec09280010012305425380e0813b051c1778e15013a113408f870307f501f61458059042e013403780d700ea0004001826d028a22bc00e8079001205f42c1814d012e04cc177807d201a0cbc05d8ee880fb0bbc15a82e7025602bc24980bb083a01f202cc217009a01bc14580d700ea0004001826d028a22bc03c8009075605f40f9814d0296025c08990d10daa067c32181b30232091402c41138002085c0be814b029a0074004888d01164034089408b82fa05340458493022504ce33a86d4825704cc1734113865e4cb477140a7860a155c8db409d987e319429e80a6811704ac31e80bb1dca12d4767401b90e20a1a001c009009a01e400d832b064a057c14583d300ea01bc1368145032e0e5406681470002035c05a808b0a5e2dec187809d05b6044c60a80031f61051e5ca8abf18ea31dc60f8c4318e630dc6338d790e820dec34086dd0c261c5204ec001009a01bc03a807902d6006c0af828b07a609b40a28325072a033406b81970116475c0d6408b82be01e410b808b08aa160432a917080370134145801b0002035c0af83d304da05141ca8329019a027417c8373042e0aac0b5830f00f200240a386c102ae0cc42d086f11049055e04985c904c1051e15e85d10cb1006e026815f05160f4c1368145072a01d403780d700f2000410b800900360cb45bd814702ae1be42d086f10b561ecc433836082af057c0b58079042e002420883b50af2022c158881b057a18f4355414781763be205ac07920c615d403c8cfd20c6468c2bf85810116171204ec07919fa418c8d18581038d01360008099042e08bc92480b5019e085c0a3822f064a0cac026815702b600f416e8131059e106c165802703360a2c000800902260274126902506de086c1668ef50966305408f84e8813b0024969809d04760f5460a411394ea2cac99d8eb70225055e00080b5019e085c0a3822f064a0cac026830f001248740bd90cd116a305433781f104762dec1268cc2816b085c0a3822f064a0cac026830f000200241aa82d905b648740bd828b04da051445a91cb182a102405a41478bce085c0f385e703d2033c026830f0002085c004817b219a051c0a588b502ae07c42af9141030907c6145933f1de2) (ReplayFast.packedGroup 6 0xadc0ab41cd807240ca01ad34f006a08d41454035839a4424026934f006a1f243a4800108660a8c33b82190f0d00d6146868b065201343a49109006a0a8c000843324e61b44288846c839b442416a868b06520004149863f0451072e09b87fa83931efc0048a42838f0a341098752838b00ec9ba41c394d211ec65441bf897239820ded379030d06561468194837300041f28042836700043a741ad8aba2d8c5eb83671539024e148809300d9020e04182ac830710e40c141a98b421d6410c821c83470c2421382f709763fea0cfc4c5096e12c47da41958ee24172024c28d01c61222010c0490041061e0008042830b1e849ca90dc83070efc67a418184c60024075417d851a16b2014c72d005104ce0f5813280af015c9df417b8b3a076a0bcc3810bed058e1c185d282af166c12d4155844208fa0a4c2210935039607282a0828f0a343b441418e8e1762099c1fb04b904b602090308257055403686031429049620c88170825048e000920a823f1dec08f8e61094a390a08fc4a3097a37b208eccc1023a39842528f2a823b128c25e8e58823706a43778e1d034a39ba08cc51b1e41044e146835280970a540254107a0ae1e1c612410186aa16340ec806c81f7072c7a240f9a492010a07bc2930516187c14340f582a2124a079c213000210cc3d791c50fea4332076c213000210cc0ea81d9219a02240c680370e3103ae272847708d228aa070c3af005d036e46a8ee0817302e470040b38be602ca06bc2c3035d035612085810e2d02fe175800103b902a60fd80a9017e00dc8d540d3948e11dc62e40d18efa3402061c43b234902ee3b187cc816f07e41858323143502d652784f9149102ce2d1843b0c1d02be000828e80f7000403d4095812a1d9a056c0c3032902ae0ef821d20b2061a04ec21308a9025e0c082f481271a345cf403380661e3a045c03902f9020e39993d2810343ac064401b83ea064400d401f83b2007c03640798e8e167437886010c7216643da4075a70a0eba037c62d009901b65468001140601b403a84f309f613d454a8a8f150e4f2c344806f11221d141f591f3076e077c53f907315020dfc5428a8304d20dcc14b8d4680eb2a1403c8a6d071e04a440483230ffe01d454a407994da2a045428317025101d6884806f10721b943718a8d15062a449708537224e4f2c547406f950e1ca444880791526186430d806f152a141428781a080df01bc000869b151601d450140798c5a02040378a8b0002280c23980758196083c03a807901d90206549808301022a32041ca93152a1c6c30887290002141450186d7061e2a14106847b1bb102060008a030b861844394820f08f6411491084f5095a2a3c64183e31dfd01be30e862920ca01ba03cc079041e01d484380cb0e76184485e8bfb10121f8422d83b9009242f440687f7010600ac3948893111e320c5478a8d0cfe020405584830ec902062a18a8500d229b203cc4fb151901d606586110e521dac3b687e1101e116c85e83b909f2320c547406f8002280a036c47b152601b43058a8880db11d423b8a930012280a033c5f31c99019611180eb04c2097c06f84fc80c317d42b8404d80020a4a025cd610f4e090a00bc00f002e01ea023c65d05d101160fa8122807b378c0738daa80674ecc0d18e30805317343c9402180ce1d842b4401f803e37bc2ad401f9cf638940d38fae80331f943f4400584d2134c1af8200800713842dd86550d2d00061468001042e000c0598005026e02ba002c01f0002000c05680b30052001406780f908ad00160018001037200140798766800b0004001801f000a006405680b3001200cc22b401f8032000c0028001042e00249a88021007a05ac09781ef20d216b4067801e807b0084014c001000602b405982170052033c07c85e48043001400c80092251006600180050002002403c80190042033c0e4804702fd008600c80790002000c05680b70166085c2b081bf08ae221c06a85ac803301e40008003015a02cc10b80210052033c00c85e5003e169a014c001008a000a010c0790002000c05b80b3000a085c00480d107ce1414280816f02c64eb410193b1005203d43a684fd100607140fb8193098e21c413992d300420a2c1748233007900a6000809d000700040258005001200a4019833500de0134001806107524d2a030c001042e07ec069805984de05f2001c00100120014014803300960cd403a85e3042e05ac0af935106521ebc380819b07a62e94165874b0ee6082417c8002809b00040048005005200cc0258335020d012e0048005005200cc000821725e604043ba83a501a6007c89481be805301e42f3401f8002034c06a826f23550066000815b081d001600280fb000a01d40378001042e00640ac812f00c2075c0da80f707510066002807500de000410b845106e200140378217000201d400c80790012007c1da9233076215e42be83350b6e10e407b87670c8a40fc312811d0101007e002806f042e000403a8451003e00a438385b680530514136828a803f001407b806f042e000403a8451003201e4004801f02fa052c0a686d5051622341368145115e025c045401f800a01d4037800102c21d9c0de83350a12043430a4019800a085c000815f00f203dc0cd87b706690016000801f009604dc049800100960f3c09b801f042e)) (q (ReplayFast.packedGroup 6 0x4e142a887db272a2ac2154c6010c0e1c2406786f30406119c151818f0552305477242a98c02181c38480cf0de6080c23382a3054f063c28342a38c7e0132150ce3d05ce06ba057d181015d0a7e0598dbb08bd0a6e50d93c109c50a061f091a484ef48fc2ba924e845b09dc14d421f856a164a102c8d708ce0812082c6ff0dea08840828303050208f2107c6f10df2076a0a9c641003905362df805f041d04a62ca90e8810f1d1c3718e65010e076a048c61f0e8e12140a94007829a08b410f8091159600245048ab5053e04a42388ac722b61ee43fb8407000e0a2c2b683b925de128c564421f8122087c565414d81222b2c11682a1045a1a6453b84d1159e0a7c0488acb0cfe21bc41f88110002053450442a189ee2b2214fcab5054208b2048c091157508b6116804c831f130430086070b02063c2dc422d845a2b1c5688abb052f0a2c2b683c9084908b60048a0908e22ad45688a77157614140488acb045a087c094422d861e0c5c8c3868b1549087e27a8ac882ff12a40fe414d89f24672048cab50122140455a814d15a20a7c9c085db045a05fa0a6cab505421a64151850116da19f499480011412083439e838d0f7220ec34c85010d5e170c15183fc812329dc048830f06462b441de829e81230004504807700c61404219814d052e2b1c855879f078e2b44394852f043e0a9c3ee845f012212349c7421fa65204a20bfc501114605fc8d590cd061e2ad41538129108614d4564851b095e12c427d86e31062122c7308ad10aca087a153c501000228240a6847123262b1a151cad10e7a0004504820d071a1ef440883c7158e4ca494f42a1864629da14fcacf05f20ee40008a09029a0a7c56390ab15750a7e3a08712852f083406584710572421c14f870f0ed62b443f091e905f10a463e584fb09ea3252141c2471d750946128850683ef0b9c1b581f6820b0a5484a408d8de21be404381db040602bc140827d0506000407b4087809a19343948705019e1684300814108ce01e61ce8705019e01e4300860b001216843788703052204141478087270a023460a8296811b033c622808d03c607b428642978012049480f93c1052d021e1478507026e0fe404381d8852f4e143cd42918ce61bc438280cf009a18042548202851f492486481d8843300242198218851b40d4007900c850f056c0ac815d0131097637886f900f20972134c15b088d0196109808f00c9098e1b882ea80b7016c131803506262bac1888ae684c72b945b0805b062e00d45ae41a3948a290a08fc2f70612068c08f8e98833f1e04120401d8c76067c00e81fba3020a2a05bcf71016d00763038009086617cc37a82c50e12105c39c801d048906a61d9802e833f181c00484330be608f425486f5058a097c384902504c61ce422e819f0f4203da0cfc7090dea181c00484330be608f425482c504be098c39c9213019a0a2a0c7c6f10351047610186850d0e0e72079c63f00e90256048809481bb39443f7881a81ab067c728409da34a0274929809d042603742828f710a020f8407985fd03a245442d4818f0b8e208c38180d5023a0b940d781d316d62d7c66b8b6883a7102c132411d800210cc2ff832d0c0e1804379868f04050356109915103a217f400082e9079e147c13485790f9a002c06a80f681e71c2404e40dd813a4d0404e90cd0e121eba04ed1a526f2084c92a804103a6076442481f5013a1c1408e40b7816e036a02cc7af031e03ca027c213000210cc0fd804f01ba0162045c14d0426071c045909884ef372c1b385148487076c3718242803f113c00f40b7800205dc05b8273850e3b8a05bc28b04ee0fa48c0827302ee13cc0b6850506420c2c05b8e4f0976101a13bc17704e613cc0b682771c9e317425d86b884ef09cc45692cc84e705dc20e8f7101b6021c1398277085a0a1a139c2731be9036e06d8f06850f206475842779dc610b46fa4087a0ba021c044822884e738141238df283530a340d440d5851a0352137c28d0e4902ee14680ba812b0a3404a408f851a023a054c28d015102ae14680aa813b0a3404e40ad851a02b203cc28d00f109ae14683c484d30a3430b4267851a16aa131c28d0d25097e146885282170a34085425d851a0e22077c28d01dd06de14681b684b70a342e24259851a1dda12ac28d0a7d09461468448849f0a341cc4141851a0502099c28d02650936146872e82f70a340bd4245851a2182121c28d0cb5090614685d6847f0a3426740d9851a036211ec28d0f8501c61468070846b0a3443f4233851a0f42118c28d11bd08be14688ae84570a3442e4229851a1d9a112c28d10c5088e14687ec84430a34415421f851a1f4a10ec28d0f81086e1468856842f0a342cc420f851a149a018c28d0061082e146848084130a3417d4203851a154a100c28d0a2107fe146850a83fb0a3424c41f9851a12220fbc28d090d07ce146845483e30a3420d41ef851a10320f5c28d080107a614683c280a30a3402841e7851a0ea20efc28d05d9077614681fe82230a3408841db851a077a0cdc28d0335075e14085ae83ab0a3440241cf851a20a20dfcb4502a905e602a875c82af0b5c819411f897606fa04fc09f023d00d6194868b02ae18dc33991090ca60004219803508fe4d3c9f18503196a05e41454157851a0004219803508fe4d3c34585b5009a) (ReplayFast.packedGroup 6 0xa4c06285670cca203c58c876d211e182c3d08061167a18d45a140c580020a4c51180b9169e2be4592874309e6026403180c50c1603c459e40c58a6e2d2a05cc00105162c941088a230526187c04383550f2a473498287bd017213cc3b78b3d01321e440319087168502e62a18b4a813f0c3c0048a230c162cf459281b1169501e62a28b4a80e3001c02140198e8e0a2c2b683e9037e00ba003c04d0c5a202c8d280070c7618fc2d186010a0a01c2003c04d001218fc2d18019013a01d404f804d0012469400c809d020618b440586410c7618fc2d18f71249243243338601027a095405c81eb0e0601e40038b0f023502e616182eb160d027e00c92492192168c3e6800f02060134004862d1016190431d80f30de61b9437186df0de20a3c10f826b05d6001c5198bf3013e2d9204ec28126fe026200cc04d0c5a202c32085a3003202742df8c21204a0314133409da34a0064140804d00124dfc316880b0c8218ec31f85a30c02050412a809d052208ec50c8b3d01f602e204ed1a5009a002407c4019809a18fc2d1801900e901fe31d863f0f2e080a00cc10300320134004863b0b4649243e6800b001a01fc3c98bbb040607f414786e301a24f0428d80fd01d501fe026863b00fe152c2f9884b051501fe2d180190f9a003c00692491ee2040c02680090c5a202c320863b0c7e4f0414d80b301d64cfc03f85f5027e102c23386eb06160d9c04e80068207006402680090c5a202c31d863f0b46035407a8103021e3dc414093c10242047414d80b30e120dc46d68545000d04869e080090c7e199c50d410f809a18b4405801901ea00242d1863f021e071403a411d827a0cb2087c0d50516118c50d823b0e1215646d64103809a1bd408e40f58dea03ce320863b0b4618046d181ce80330134316880b0c76168c00c860101e61bd4145870904be20bc19682d906e21ff40038e571bfe069c79040f3809a180432085a3020603cc0aa810e81e703d42d180f30099043e026863b0b461904316880b0c02040c2b182c5040618fc07a807100124dfc0a0824d0fb631b438581c1160e494c11a4103809a18b440585a30c0218ec31f80f500e2469400486410e42031437286e302060954142937f18da2cf459b8b171672335c59a410381ea013430091a50c8218fc2d181bf270903d602686010c5a202c31f85a324920a0486480f50e42031437286f3050a20cc05ec0bd03b2099403640f58032013431d821d0b461904316880b0c02158c16290c9050249247b884f3061e002431f828b065a460411a87cd02ea0e74006800f067a0a5455181d318da1bac138843081cb1b6c0ca879318d9006602691a50c5a202c320863b0c7e168c86487cd247a0034007803b0132092c1408aef166a18040c7801904ca074c5dd854b040a1bac09e8b37048a2ce45878f7480331bd43848705058a091400c40dd83b217ba06ac5f302a6183a059c821064102be2a493c1148501160228123219101ae24e810e808b00ec81d83f1266a0fbc1f2806b0076035c2d280cf01aa02bc059843f08c219443298044815f00ec1f8933500d60fbc06b80d51de2492405740d785d6035a06ac60b206902be0ec8001063e06aa035c06b266a013403983e507de0fc43a4828b0c3e02bc3c982410de20682057c61f03c21092035c0af00d600ec0b582e9024640d2057d33507de3bd4778933507ca00ec000806b064a01cc05793af05760a2c8c080e4815f033c1a281210412009a035c16b1ca24cd40af83e507de0fc401d80d50b4a40d4943806b19ca02bc09d85f902063bb47668ef3093e043c26485cb0c16328a057c0d50b4a4cd41f283ef02be01ac01d90350002095c7d0860b015e17aa06ad33502d60f941f7800107e200ec09886a101aa168c30587cc81ab037415e81e52076035206ec0f501ba1c7c3fc4131835e0af43f982e502a203d415d80dd0386327423b85592782324c21c8ef681af1e6436a80d6822b04c408a90c4831308b46e541698e9e37fa0aec07300ee1b120a7c20104f6023c205827d110a066a09fc6410c7618fc5dd852d04c103ee78f80e91b89028605080a300d902fe026800385461c2406786f30012182c303818f0c02080c23380bf01f6000c77240fb83760a4405182ba8007000c05f86010c0e1c2406786f30406119c347863b0e060a8c0c7860b00121bf429a84f303961d4416381890146053a001c0bf055218043038709019e1bcc10184670d1e1c0c151818f0c161bf400180fb05d60b8c92987db103a0fe207dc63b001203ec7728751103e09d4051813e81f718ec00480fb24a641dc0b6815d02d215441fc82310a664e5c4ab819a81f7393c16180bb034a3d7c7ab84ab012502ee00382c900d9000e05f82a90c02181c38480cf0de6080c233868f0c760a8c0c7860b00121bf40f7800301760e741fc83f50b7a02dc09540bf801202fc7a28df4817f02fc07d8df483971c0c09b826281f718043038709019e1bcc10184670dfa18ec2a6824f09e61c0c0048535249203ec161889f04c618ba05fc2a90c02181c38480cf0de6080c233868f0c761c0c151818f0c16002437e8ee5055615349c2824f0fb630740e580fb058602fc12b41cb9dca388470881cb1c3212745be42ab855218043038709019e1bcc10184670d1e1c0c151818f0c1600247a28e110d7a))) (q (q (ReplayFast.packedGroup 6 0x2ac17887bd10222cd40098c91006a13cc85e80b3000e01c43038601003100d6649800114a6083417887bd0ede007c9a48291006301c477240139926004c14c8c8509e64d24148401b800200c459a801b22b61ef43b785050002294c106801f990a02cc00f91fd10f2018c04d8535012600541c34031852e0a4a00fca53190a02cc843401b862e00d4611400580360c3c00084330e8e182c3038601018218fc002832b003e0d5400e86f50e120e140d1863b058a07a40148c6d052a073c1ce800b076609440544029818204ac27680651c71007e3a38005064a031c145863b046a0e7400f9181019a1b94105401f8e8e182c31f8005018e000400d83250c7608d41ce828b06560304300860700521cd40df827f052a16f437886f30dca0ba412c81a302ea099400f40298002030401440058c02181c3058747000210cc145863b009200c400286e301424602002c6010c0e006c000843305160124372800503463bc2024c091105e0cb2018c0b704be0cb2014c74f019d006e00d860b0062031c109830f00020234145863b0c7e46040e4802906ee0dc429a81fd03a2039492d40298c7e18ec14586010c0e00042198029027a01fc254832c805309fc014864503f21e2c19640318c16006c063830f000243340c6819103260abc27980af0e8e023431d803118f211f2018c371064a0ba411a82b28037031c14586410c76181c30081bf003600c402480da8063084c018822b04461bcc03b40db842646ac04f939b27161194403823303fa1bd488040c782de18fc0b38001002a056c0a384330e8e182c30386010e9e0a2c31d8163018e188415a832505ba0b3c16c81dd019e1cd40a4836f01de305435a88d104a5033e1d68eb71bed031e14581ad065a21546fb40c58c1606f205dd255030d02de3038601095208f2055cb350646324a053c5770b0e17cc21f409f802a4e62043c0870a0a026401a91670bb6027c3698726813f1754219850f0c4605ea043c5050e2210cc36b86d50eae141404c860119f1010e02191b480df02ec037809e80e701cc1fa407d883a030407f407380060fe2032c0650a8614e40398b4680ef00548e840738002287423b8d6d03261b8c590874305260a2c57987470c3e028c04381db06aa01dc52680c70426066a032c41d11cd016e00a800103b2440407686db0eba4e6200ac287025e04d4109805b002a06d405b819a80b70a1c09781350bea019200ac07d01560a1c0978135026e084c0008433018a01cc8eb805b05160a4c06f8447014e066c0db8015029a064c0a19181276a2e42062c287025e04d409b821302fa02de06f828a815702ac039c287025e04d4109800108660a2c14980df088e18fc053801500e605341fc920b219102ae145813523ae0a1c09b812f0426000421980df088e066c0be81b7002a064c07b8265029a46049da81c880fb04bc09a8137000210cc145829304d2029c03e8237084902a622680ff07fe072499b8876814f187c2e7404f809e0422028c00100a100fe2c7803e812f0f9413b40778caa04ca033c535020100f601d803c80a307b405440438296029a01fc5790271000e0b6803f07d20134021828b0ada00041f7817700c613cc02880770a0a14040308067012e000c3254097851216cc24982e7111901de028803f009a010c31d817700a619041f9819f00c20a2c13f83e90ada000421983ef00c613cc0b9816100ee140411481d5038e065c03382e10219019e50e8b21167e1cf46734051809a010c01f86410c760a2c000843307e60fbc0bb817302c201dc039850100ce0144139827f0452071c0ae818904923bc2033c28903aa09fc0558067097e036a028c03f07d20134145856d0002482c059403f854600fc0bb8051009a002490580b680a30a2c02680090c7605cc01f8051019e025c0b68177008603840624051a0aa005c01b8c0900a21b842e740c58c82002400b863b241600243d480c505e607640fb8b04819f00fc0bb831c812f0134145826d028a05dc37982a7009a080c31d828b04da051434880d8807f0134004828b04fe08a431d817700a61904021819f20aa2eec0b98017019e141c04b846323020dbc9c185f327e6041c304803e812f4d9404b8251042a0882067c10b0a0d02ae77582831e6d019e7278e5f048e392a021c04d00ce182c02140678002014c37886f904420a5438280cf0b4205dc20a85870ca621d2021c00100860a4c31d82168087010c38280cf01c61bc437c85a10526180410c82c50a0d010e38280cf01c60974378808d0df21c0c2d08f7107d2000402180c1016e04ac6fb80ab0ce203ac0338bc5087e03fc57785fb04c903ae06786010432095400c81e301fe1922055c0cf0b42416433d80ab0d620d2c329861f072d038e38280cf0d8e1b0c359818f047d03860048433031d0316004806102561ea43ce40958c0e025455180e30be6181c04a84190dc62a8c20580c501c1025600680950351038e3d6828a818b067411480e3250203541a840a1837e123a04fc319146501be03780ba80f3028451780a5142501be05080a51449018657c806114f601e404f8b5100c229ec000834f00dd02e60ae90ca813f0024511806114f62be43058b3d08ee151c037c573164901860378b510012288c03084770c162cf2030c06f16a2027c59282110e862be405c80011446) (ReplayFast.packedGroup 6 0x242198005164e01940518b1b031e018439e8540802300440048433000a181c30587470c020a04009861d002e00bc02f8b45039d005e0018010802700443058281000a004c001802e8027004430387e3168a080a008c0050022182c00c863b0026005c04c805507be16ec0fe805a802f004c31d80170c160044004801b003e4ddc8524013802e002431d80110c7e10cc0028747031e050400983c9073a077c1719009010606ba009c63b02821d1c00c860b0012001404c8055012e0f7c2c085bb03fa090c01480128033005c0048433079a18ec06c401380fa004a00bc019000a0264004801720be015421986070e8e180411286e303fe096a00cc011000a002404c8179215e00e43fd905f038a18fc92785810b7605040fe83790052062406b401588660304028808a8023001404c80550e8e1bd41058709073a0024305801d0c02181c219863b037e036401f83df091e0a2a000c3ef24920004008863f000a182c003800b0e06008450d4011824600142ff809d053d003e0088eff000a00ac0118041049609cc0e28053000205b40b2801500f60e4c01680450032009c0ab800f202209fc13c81e7045e02241378265010e06ec376402780a601ec00a816502b205b400081d7044e018c36a86a5022a1f74013808f03e209945d4806d145e081c843876b213e45a45ad827f03ce02e4558402d8056092c139801502ca05b401681f500ae09fc10d85bd001e40a40e6402d8056092c020827300a600540b281c50046079c08881970996092c139816d00a60e4c0b282df05a61a940f98f1f1e3a3c2c769806b1e4900ae1f8914301310066023801880230a2c77f8011000a0fc4139802b007609e481d92490e0a02f2015c03b07e209cc029807b07de0bcc36a86a5054206bc08282ea80233bfc0028c6f0496167c31f801b07da0e42007c04304e500361fc8a16801749248648f710022002c81d800f06363694006800700b2108c016400b8056002a016c0e71bb900ae0088f71000e4924015842f1b4900ae92485a30f9a0044007803c804319ac2178048801700447b890c9000e0a0492485a31bc236a42148ddb01aa152c0054011a48a3dc4864800705024924002802d00ba0044015842f1e663cd4058802080573c8c1258f251cae3c8417986a3006212f42b74011800a492414090c91ee24914003802d00ba00ac007801080bb379c0248e051bf6381c3aa812880574924003802d0b461f3400692452192108c02c8f19001e00aa02cc0010b4600140c1938f01aa3cb46b682c300dd00b60028df51dc610bc05f8ee680233c8c7928f1d1dc600b472b400f80b2168c3e68011001e1d1c300863b04d6091437182c480b346942d187cd001e1c3428090ea80573c6c789802d1ca900869248e0300560a0478785950d4600840748f2080930a746fa4047a3ea124c1714035887e14348e481248063370c7858ca71cad00a604080c9022e047a00fc01500b1006e002809880330054096400580020014149400b9de2099403340058c1618ec1458005030e19040058019002a084c00d81fd030e168c00084330c020234379868f01f2012411a851e8037005492481d88033002c002801b0516061c32080190232180431d85a3000210cc3718203058a1c2c0a0864d051a06648c09145082d006600080050016180431d828b030e168c320843303fa1bcc00c870322ba1a3c233804905d208d43ed91810f9a1544093823880170a8c002801b003e19040c385a300621bd410183550c7600042198601016e1c24162802918da1e4c00580ba8063061c2d186f505160004219860106e2012200fc0c5000b182c002800102ee006c219875b003e0cac01886010c0e119c78f86c9010a0e7c05a40318c7619041928001000a05ac00b820f047a07f4023401f80360a2c002875b000210cc00f87210c02181c024401f8c761904002817102be05ac0a7820f047a07f406e401b8002006c31f920b0225006e14580010036061c2d1804d0c3e007c091807100ba0f8492491810f9a02cc0c08a1b0616002c0068aa300ee01a401a87350f2607f407e8031084237f2034c071030e10cc37a80f5043a0eb403c842f00d101de00081230036061c02e83e1009a187c21980770dea03d410e8371023901de00d818700ba0f848c081230b461f340068aa30016007c000924900e2013430f8035051e1e4c0fe405d8246013400f801b00020ff403f805d01f201da02ec6410c3e061c2d180d50dea118c0ed805d013d01fe00d8001024601c400f804d030e168c21980c100ee035407a84630302286c1d680a5014649b203bc01f00360ff4000812300e20134320861f030e168c219860102c606fc12a8035109643743d0818506f20a943ed403588c6286c1d68423117500c6211842f1e2d007e00d81b9000601340c385a30c164e1200dc04d0c1600042a481c90c3a006c8c18004803700042a481c90c3a1d1c3038601234a10cc005801b0dc602b40fd401b801e003400580d30a921d1c0e4861d08664e3c0ff80af044a050437984a08033181c300817e80273174626801b19260004529820d01560bc43de876f0026007c000803105224a1414540138026308c00d8c930002294c10680ab05e21ee441d87ab166a13cc280818b191a170c8fd8227000601c433340138036324c0008a53041a)) (q (ReplayFast.packedGroup 3 0x1c0c28e80c3009e01440d9803301a5001e3058006801b00449c84007800600440e4861d001202bc06880050e8e02540089181001210cc053861d0c0e1b8c2b1804a800700440fd80070012182c04680c102d2000c31f80070c1616840089384800f000c31f80110c0e182c9c28007001a00dc004860b216a03048478003000a1b6c31f86d50d4a00541688b9a801b000c31f80050daa1a940088009001a0fd45cd8a4f0c160e7c632400d800618fc00286d50d4a0e8400780608007000c003c005001a0e8404c860b000e002c00780650e063c82006c63f000a092c002809909e600441fc8009001a182c59480cb15da) (q (ReplayFast.packedGroup 2 0x4438180050c161bc4162828d006a0002003c00b000e18fc3058011001a0f0403a400d8c7e00140088072801718fc002860b00220ff400583f8800f18fc00280110b4601ca002c60b002218ec00181c908ca00340048005000e10cc00781f5004a20c2007c00303920034008863b08ca00240578007000a) (ReplayFast.packedGroup 1 0x9a18fc002801100e6001400385a10c7e182c0089385000e168400484330c8218ec0f586010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31686 : (runProg 6 (evenMask 217) (s31686,get4 s31686 0) p31686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h76 h82 h84 h86 h88 h96 h104 h106 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4751 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R u126 (R u118 Z2781 118) 126),(R (R Z6912 u18 18) u82 82),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4024 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R Z5075 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2084,(R Z5781 u36 36),Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z7132,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4280 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1376,(R Z5223 u84 84),Z1376,Z1376⟩,⟨(R u76 Z2277 76),(R (R Z6182 u18 18) u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3219 126),(R (R Z7251 u18 18) u82 82),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4486 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6608,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,Z7674,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4781 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,(R Z5615 u36 36),Z1926,Z1926⟩,⟨(R u127 Z2846 127),Z6981,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,(R Z4152 u36 36),Z262,Z262⟩,⟨Z1262,Z5113,Z1262,Z1262⟩,⟨Z2141,(R Z5838 u106 106),Z2141,Z2141⟩,⟨Z3085,Z7171,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R Z4326 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1409,Z1409⟩,⟨Z2328,(R (R Z6214 u18 18) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4532 u96 96),Z671,Z671⟩,⟨Z1712,(R Z5387 u86 86),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6700,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3553,(R Z7713 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z4851 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,(R (R Z5709 u36 36) u96 96),Z1959,Z1959⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7023,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4202 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1298,(R Z5152 u36 36),Z1298,Z1298⟩,⟨Z2157,(R Z6004 u104 104),Z2157,Z2157⟩,⟨Z3110,(R (R Z7194 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z525 15),(R Z4380 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1482,(R Z5289 u84 84),Z1482,Z1482⟩,⟨Z2357,Z6306,Z2357,Z2357⟩,⟨(R u63 Z3273 63),Z7423,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R Z4582 u36 36),Z710,Z710⟩,⟨(R Z1787 u36 36),Z5509,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R (R Z6756 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3620,(R Z7749 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R Z3984 u84 84),Z139,Z139⟩,⟨(R Z1074 u86 86),Z4881,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5756 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2979,(R (R Z7052 u18 18) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z344 79),(R Z4242 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1335 u82 82),(R Z5176 u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2229,(R (R Z6104 u18 18) u82 82),Z2229,Z2229⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7228 u18 18) u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4432 u36 36),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1508,(R (R Z5329 u86 86) u96 96),Z1508,Z1508⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6482,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3357,Z7644,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4642,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1846,(R Z5540 u96 96),Z1846,Z1846⟩,⟨(R Z2697 u84 84),(R Z6865 u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3680,Z7808,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4759,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,(R Z5570 u106 106),Z1892,Z1892⟩,⟨(R u118 Z2791 118),Z6920,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R Z5079 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2108,Z5793,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z7146,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4288 u86 86) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1390,(R (R Z5228 u84 84) u106 106),Z1390,Z1390⟩,⟨Z2295,(R (R Z6190 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u126 (R u118 Z3223 118) 126),(R (R Z7256 u18 18) u82 82),(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2535 113),(R Z6632 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z7684,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z922,(R Z4790 u86 86),Z922,Z922⟩,⟨Z1933,(R Z5636 u106 106),Z1933,Z1933⟩,⟨(R u127 Z2852 127),(R Z6994 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z270,Z4160,Z270,Z270⟩,⟨Z1274,(R Z5127 u96 96),Z1274,Z1274⟩,⟨Z2145,(R Z5850 u106 106),Z2145,Z2145⟩,⟨Z3091,(R (R Z7177 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z481 u12 12),Z4336,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5269 u36 36) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2341,(R (R Z6222 u18 18) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z4544 u96 96),Z690,Z690⟩,⟨(R Z1735 u36 36),(R Z5395 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6724 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7718,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z4862 u36 36),Z980,Z980⟩,⟨(R u118 Z1969 118),(R (R Z5715 u36 36) u96 96),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2927 49),Z7033,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4210 u84 84) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1307,(R Z5158 u106 106),Z1307,Z1307⟩,⟨Z2191,Z6028,Z2191,Z2191⟩,⟨Z3115,(R (R Z7199 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4390,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1493,(R (R Z5295 u84 84) u106 106),Z1493,Z1493⟩,⟨Z2366,Z6412,Z2366,Z2366⟩,⟨(R u127 Z3295 127),Z7475,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z714,(R Z4596 u106 106),Z714,Z714⟩,⟨Z1797,(R Z5521 u96 96),Z1797,Z1797⟩,⟨Z2662,(R (R Z6761 u18 18) u82 82),Z2662,Z2662⟩,⟨Z3639,Z7756,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3992,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4887 u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u48 Z2032 48),(R Z5762 u36 36),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2989,Z7107,Z2989,Z2989⟩⟩,⟨⟨Z366,(R Z4254 u86 86),Z366,Z366⟩,⟨(R Z1339 u82 82),(R (R Z5196 u84 84) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4448,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1517,(R Z5334 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2511 49),(R Z6544 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,Z7648,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4654 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1853,(R Z5545 u36 36),Z1853,Z1853⟩,⟨(R u49 Z2712 49),Z6889,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3688,(R Z7823 u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4765,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1899,(R Z5591 u106 106),Z1899,Z1899⟩,⟨Z2806,Z6971,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),(R Z4126 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5083 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2131 u106 106),(R Z5799 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),Z7158,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z5245 u84 84),Z1395,Z1395⟩,⟨Z2303,(R (R Z6198 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u63 Z3237 63),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5373 u36 36) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6652 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3527,(R Z7690 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z4815 u96 96),Z943,Z943⟩,⟨Z1942,(R Z5661 u96 96),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u54 54),Z7000,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z282,Z4170,Z282,Z282⟩,⟨Z1286,Z5136,Z1286,Z1286⟩,⟨Z2149,Z5956,Z2149,Z2149⟩,⟨Z3099,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z488 76),(R Z4344 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1452,(R (R Z5275 u36 36) u84 84),Z1452,Z1452⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R (R Z7286 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R Z4560 u36 36),Z695,Z695⟩,⟨(R Z1760 u106 106),(R Z5406 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2622 113),Z6742,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z7724,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3906 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z4868,Z1027,Z1027⟩,⟨Z1978,(R Z5722 u96 96),Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4218 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,Z5163,Z1318,Z1318⟩,⟨(R Z2211 u47 47),Z6056,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3119,(R (R Z7218 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z551 79),Z4404,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z5310 u84 84),Z1497,Z1497⟩,⟨(R (R Z2396 u106 106) u112 112),Z6428,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3320,Z7633,Z3320,Z3320⟩⟩,⟨⟨Z718,Z4612,Z718,Z718⟩,⟨Z1801,(R Z5525 u106 106),Z1801,Z1801⟩,⟨(R Z2671 u36 36),(R Z6822 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3651,Z7762,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z174,(R Z4006 u96 96),Z174,Z174⟩,⟨Z1142,(R Z5061 u84 84),Z1142,Z1142⟩,⟨(R u48 Z2039 48),(R (R Z5768 u36 36) u106 106),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u126 Z2998 126),Z7115,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4262 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1344,(R (R Z5200 u84 84) u86 86),Z1344,Z1344⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨(R u126 (R u118 Z3208 118) 126),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4470 u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u126 Z1545 126),(R (R Z5342 u36 36) u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7660 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z746 79),(R Z4668 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1860,Z5551,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6897,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3706,(R Z7831 u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4775 u84 84),Z811,Z811⟩,⟨Z1922,(R Z5606 u96 96),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z6976,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,Z4144,Z244,Z244⟩,⟨Z1238,Z5103,Z1238,Z1238⟩,⟨Z2137,(R Z5818 u106 106),Z2137,Z2137⟩,⟨Z3071,Z7163,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4308 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5256 u84 84),Z1401,Z1401⟩,⟨(R Z2318 u47 47),(R (R (R Z6206 u18 18) u82 82) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3249 127),(R (R Z7269 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4520 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5379 u36 36) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6676,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,Z7696,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z963,Z4820,Z963,Z963⟩,⟨Z1955,(R Z5670 u36 36),Z1955,Z1955⟩,⟨(R u118 Z2886 118),(R Z7018 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z291,Z4184,Z291,Z291⟩,⟨Z1291,(R Z5146 u96 96),Z1291,Z1291⟩,⟨Z2153,(R (R Z5964 u18 18) u82 82),Z2153,Z2153⟩,⟨Z3106,(R (R Z7185 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z499 76),Z4364,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1478,(R Z5280 u84 84),Z1478,Z1478⟩,⟨(R u48 Z2350 48),Z6272,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3269 63),(R Z7336 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,(R Z4568 u36 36),Z705,Z705⟩,⟨Z1765,Z5429,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,(R Z7741 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,(R Z4876 u106 106),Z1069,Z1069⟩,⟨(R Z2001 u47 47),(R (R Z5736 u96 96) u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2955 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4228 u84 84) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1326,Z5169,Z1326,Z1326⟩,⟨Z2218,(R Z6076 u104 104),Z2218,Z2218⟩,⟨Z3123,(R (R Z7223 u18 18) u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u76 Z593 76),Z4422,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1502,(R (R Z5320 u86 86) u106 106),Z1502,Z1502⟩,⟨(R u48 Z2465 48),(R Z6468 u104 104),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3328,Z7638,Z3328,Z3328⟩⟩,⟨⟨Z722,Z4628,Z722,Z722⟩,⟨Z1813,(R Z5533 u96 96),Z1813,Z1813⟩,⟨Z2687,Z6847,Z2687,Z2687⟩,⟨Z3668,(R Z7798 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4016,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1156 88),(R (R Z5066 u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2046,(R Z5774 u36 36),Z2046,Z2046⟩,⟨(R u126 Z3009 126),Z7122,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z390,(R (R Z4272 u86 86) u96 96),Z390,Z390⟩,⟨Z1364,(R (R Z5206 u84 84) u86 86),Z1364,Z1364⟩,⟨(R u48 Z2248 48),(R (R Z6170 u18 18) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 (R u118 Z3214 118) 126),(R (R Z7245 u18 18) u82 82),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u76 Z612 76),Z4478,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5352 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6588,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7669 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),Z4698,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1867 u104 104),Z5556,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3722,Z7841,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4752 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,(R Z5566 u106 106),Z1873,Z1873⟩,⟨(R u118 Z2782 118),(R (R Z6913 u18 18) u82 82),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4028,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1165 88),(R Z5076 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2087,(R Z5786 u36 36),Z2087,Z2087⟩,⟨(R u63 Z3037 63),Z7133,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4282 u86 86),Z406,Z406⟩,⟨Z1382,(R (R Z5224 u84 84) u96 96),Z1382,Z1382⟩,⟨(R u76 Z2278 76),(R (R Z6184 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R (R Z7252 u18 18) u82 82),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4488 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6612,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,Z7675,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,(R Z5618 u106 106),Z1928,Z1928⟩,⟨(R u127 Z2847 127),(R Z6985 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z263,Z4154,Z263,Z263⟩,⟨Z1265,Z5115,Z1265,Z1265⟩,⟨Z2142,(R Z5840 u106 106),Z2142,Z2142⟩,⟨Z3086,(R (R Z7173 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z455,(R Z4328 u96 96),Z455,Z455⟩,⟨Z1412,(R (R Z5263 u84 84) u96 96),Z1412,Z1412⟩,⟨Z2330,(R (R Z6216 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,(R Z4534 u96 96),Z682,Z682⟩,⟨Z1730,(R (R Z5390 u86 86) u106 106),Z1730,Z1730⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6706,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3557,(R Z7714 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3866,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z969,(R Z4859 u36 36),Z969,Z969⟩,⟨(R u118 Z1960 118),(R (R (R Z5710 u36 36) u96 96) u106 106),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2912,Z7026,Z2912,Z2912⟩⟩,⟨⟨(R Z298 u86 86),(R Z4204 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1300,(R Z5154 u36 36),Z1300,Z1300⟩,⟨Z2158,Z6008,Z2158,Z2158⟩,⟨Z3111,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z530 15),(R Z4382 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1490,(R Z5290 u84 84),Z1490,Z1490⟩,⟨(R u48 Z2359 48),Z6312,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7429,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z711,(R Z4584 u36 36),Z711,Z711⟩,⟨(R Z1788 u36 36),(R Z5510 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R (R (R Z6757 u18 18) u82 82) u104 104),Z2647,Z2647⟩,⟨Z3632,(R Z7750 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u86 86),Z141,Z141⟩,⟨Z1075,(R Z4883 u106 106),Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R Z5758 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2981,Z7058,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),(R Z4244 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1336 u82 82),(R (R Z5193 u84 84) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4436,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1511,(R (R Z5330 u36 36) u86 86),Z1511,Z1511⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6490,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3359,(R Z7645 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),Z4644,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1847,(R Z5542 u36 36),Z1847,Z1847⟩,⟨(R Z2698 u84 84),Z6870,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3682,(R Z7818 u104 104),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4760,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1893,Z5575,Z1893,Z1893⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6939 u104 104),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4122 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5080 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2121,Z5794,Z2121,Z2121⟩,⟨(R u127 Z3051 127),(R Z7152 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4290 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1392,(R (R Z5236 u84 84) u96 96),Z1392,Z1392⟩,⟨Z2300,(R (R Z6192 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u126 Z3226 126),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R (R Z5367 u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),(R Z6636 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7686,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z4791 u86 86),Z924,Z924⟩,⟨Z1935,(R (R Z5653 u36 36) u96 96),Z1935,Z1935⟩,⟨Z2855,Z6995,Z2855,Z2855⟩⟩,⟨⟨Z272,(R Z4162 u106 106),Z272,Z272⟩,⟨Z1282,(R Z5128 u36 36),Z1282,Z1282⟩,⟨Z2146,Z5882,Z2146,Z2146⟩,⟨Z3092,(R (R Z7178 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z483 u12 12),Z4338,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1436 76),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2342,(R (R Z6224 u18 18) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z4548 u96 96),Z691,Z691⟩,⟨(R Z1736 u36 36),(R (R Z5397 u86 86) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6727,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3575,Z7719,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z990,(R Z4863 u36 36),Z990,Z990⟩,⟨(R u118 Z1970 118),(R Z5717 u96 96),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2932 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4212 u84 84) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u18 18),Z5159,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2203,Z6032,Z2203,Z2203⟩,⟨Z3116,(R (R Z7215 u18 18) u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4392,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,(R (R Z5296 u84 84) u106 106),Z1494,Z1494⟩,⟨(R u126 Z2382 126),Z6416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,Z7575,Z3317,Z3317⟩⟩,⟨⟨Z715,Z4600,Z715,Z715⟩,⟨Z1798,(R Z5522 u36 36),Z1798,Z1798⟩,⟨Z2665,(R (R Z6763 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3641,Z7758,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4000,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),Z4892,(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z2033,(R Z5763 u36 36),Z2033,Z2033⟩,⟨(R Z2990 u62 62),Z7108,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z368,(R Z4256 u86 86),Z368,Z368⟩,⟨(R Z1340 u82 82),(R (R (R Z5197 u84 84) u86 86) u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨(R u127 Z3164 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4452,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1532,(R Z5335 u86 86),Z1532,Z1532⟩,⟨(R u49 Z2512 49),Z6548,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3392,Z7649,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1854,(R Z5546 u36 36),Z1854,Z1854⟩,⟨(R u49 Z2717 49),(R Z6894 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3690,(R Z7824 u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4766,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1918,(R (R Z5598 u36 36) u96 96),Z1918,Z1918⟩,⟨(R u63 Z2814 63),Z6972,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4127 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5085 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2133 u106 106),(R Z5800 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,(R (R Z5247 u84 84) u96 96),Z1396,Z1396⟩,⟨Z2313,(R (R Z6200 u18 18) u82 82),Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4514 u36 36) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5374 u36 36) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6656,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,Z7691,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,Z4817,Z960,Z960⟩,⟨Z1946,(R Z5663 u36 36),Z1946,Z1946⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7009 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z284,Z4172,Z284,Z284⟩,⟨Z1287,(R (R Z5138 u36 36) u96 96),Z1287,Z1287⟩,⟨Z2150,Z5960,Z2150,Z2150⟩,⟨Z3100,(R (R Z7182 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨Z491,Z4348,Z491,Z491⟩,⟨Z1465,(R Z5277 u84 84),Z1465,Z1465⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R u127 Z3262 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z702,(R (R Z4562 u36 36) u106 106),Z702,Z702⟩,⟨Z1761,Z5419,Z1761,Z1761⟩,⟨(R u113 Z2623 113),Z6747,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,Z7726,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R Z4869 u106 106),Z1048,Z1048⟩,⟨Z1983,(R Z5723 u96 96),Z1983,Z1983⟩,⟨(R u113 Z2947 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4222 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1320,(R Z5165 u106 106),Z1320,Z1320⟩,⟨(R Z2212 u47 47),Z6064,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3120,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z555 79),Z4410,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5316 u86 86) u96 96),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6456,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z7635,Z3321,Z3321⟩⟩,⟨⟨Z719,Z4616,Z719,Z719⟩,⟨Z1808,Z5527,Z1808,Z1808⟩,⟨Z2678,Z6824,Z2678,Z2678⟩,⟨Z3661,Z7765,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4008 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1153 u24 24),(R (R Z5062 u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2040,(R (R Z5769 u36 36) u106 106),Z2040,Z2040⟩,⟨(R u126 Z3002 126),Z7117,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z380,(R Z4266 u86 86),Z380,Z380⟩,⟨Z1345,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1345,Z1345⟩,⟨Z2242,Z6152,Z2242,Z2242⟩,⟨(R u126 (R u118 Z3211 118) 126),(R (R Z7242 u18 18) u82 82),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4472 u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5343 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6576 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z7662,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1864,(R Z5552 u106 106),Z1864,Z1864⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6901 u18 18) u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3710,Z7833,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4776 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5608 u36 36),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6977,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,(R Z4146 u96 96),Z247,Z247⟩,⟨Z1257,(R Z5104 u96 96),Z1257,Z1257⟩,⟨Z2138,(R Z5820 u106 106),Z2138,Z2138⟩,⟨Z3073,Z7164,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1403,Z1403⟩,⟨(R Z2319 u47 47),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3250 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4522 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5380 u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6678,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3539,(R Z7705 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),Z4823,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u118 Z1956 118),(R Z5673 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7019 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4190 u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1292,(R Z5148 u36 36),Z1292,Z1292⟩,⟨Z2154,Z5968,Z2154,Z2154⟩,⟨Z3107,(R (R Z7187 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R Z510 u106 106),Z4370,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1479,(R Z5282 u84 84),Z1479,Z1479⟩,⟨(R u48 Z2352 48),Z6276,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7356,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z706,(R Z4572 u36 36),Z706,Z706⟩,⟨Z1782,(R Z5447 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2634 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,Z7743,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3946 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),Z4877,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2002 u47 47),(R Z5753 u36 36),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z7048 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4232 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1327,(R Z5172 u106 106),Z1327,Z1327⟩,⟨Z2219,Z6084,Z2219,Z2219⟩,⟨(R u63 Z3136 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4426 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1503,(R Z5325 u86 86),Z1503,Z1503⟩,⟨(R u48 Z2468 48),Z6472,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3335,Z7639,Z3335,Z3335⟩⟩,⟨⟨Z723,Z4630,Z723,Z723⟩,⟨Z1814,(R (R Z5535 u96 96) u106 106),Z1814,Z1814⟩,⟨Z2690,(R Z6856 u104 104),Z2690,Z2690⟩,⟨Z3671,(R Z7799 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4018,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R Z5071 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2050 48),(R Z5776 u36 36),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3015 u106 106),Z7123,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4274 u36 36) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,(R (R Z5212 u36 36) u84 84),Z1366,Z1366⟩,⟨(R u48 Z2254 48),(R (R Z6172 u18 18) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3216 126),(R (R Z7247 u18 18) u82 82),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u76 Z613 76),Z4480,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5353 u36 36) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6600,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7670 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),Z4700,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1868,Z5557,Z1868,Z1868⟩,⟨(R u113 Z2743 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3725,Z7845,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z4754,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1874,(R Z5567 u106 106),Z1874,Z1874⟩,⟨(R u126 (R u118 Z2787 118) 126),(R (R Z6914 u18 18) u82 82),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u1 Z213 1),Z4032,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R (R Z5077 u86 86) u96 96),Z1167,Z1167⟩,⟨Z2096,(R Z5789 u106 106),Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z7136,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5225 u36 36) u84 84),Z1388,Z1388⟩,⟨(R u76 Z2288 76),(R (R Z6186 u18 18) u82 82),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u118 Z3221 118) 126),(R (R Z7253 u18 18) u82 82),(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨(R Z1627 u24 24),(R (R Z5364 u86 86) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),Z6616,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,Z7677,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4785 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z5623,Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z6987,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z267,Z4156,Z267,Z267⟩,⟨Z1267,Z5118,Z1267,Z1267⟩,⟨Z2143,(R Z5844 u106 106),Z2143,Z2143⟩,⟨Z3087,(R (R Z7175 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z459,(R Z4332 u36 36),Z459,Z459⟩,⟨(R u76 Z1423 76),(R (R Z5266 u84 84) u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2339,(R (R Z6218 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3255 127),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,(R Z4536 u96 96),Z688,Z688⟩,⟨(R Z1733 u36 36),(R Z5391 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2575 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R Z7715 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z978,(R Z4860 u36 36),Z978,Z978⟩,⟨(R u118 Z1967 118),(R (R Z5711 u36 36) u96 96),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2920 49),Z7027,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4206 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1301,(R Z5155 u36 36),Z1301,Z1301⟩,⟨Z2159,Z6012,Z2159,Z2159⟩,⟨Z3112,(R (R Z7197 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),(R Z4384 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z5292 u84 84) u106 106),Z1491,Z1491⟩,⟨(R u48 Z2361 48),Z6328,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7437 u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z712,Z4590,Z712,Z712⟩,⟨(R Z1789 u36 36),(R Z5511 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2654,(R (R Z6759 u18 18) u82 82),Z2654,Z2654⟩,⟨Z3633,Z7754,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z3988 u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1084,(R Z4884 u106 106),Z1084,Z1084⟩,⟨(R Z2028 u104 104),(R Z5759 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2986 u62 62),Z7062,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z353,(R Z4246 u84 84),Z353,Z353⟩,⟨Z1337,(R (R Z5194 u84 84) u86 86),Z1337,Z1337⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7233 u18 18) u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4440,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1512,(R Z5331 u86 86),Z1512,Z1512⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6496,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4649 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,(R Z5543 u36 36),Z1848,Z1848⟩,⟨(R Z2699 u84 84),Z6873,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3684,(R Z7819 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z4761 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,Z5579,Z1894,Z1894⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6941,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4124 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5081 u86 86) u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2122,(R Z5796 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z7154 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4292 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,(R (R Z5237 u36 36) u84 84),Z1393,Z1393⟩,⟨Z2301,(R (R Z6194 u18 18) u82 82),Z2301,Z2301⟩,⟨(R u63 Z3232 63),(R (R Z7260 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4502,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R (R Z5368 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6638 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7688,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z4792 u86 86) u106 106),Z940,Z940⟩,⟨Z1937,(R (R Z5656 u96 96) u106 106),Z1937,Z1937⟩,⟨Z2859,Z6996,Z2859,Z2859⟩⟩,⟨⟨Z275,(R Z4164 u106 106),Z275,Z275⟩,⟨Z1283,Z5129,Z1283,Z1283⟩,⟨Z2147,(R (R Z5886 u18 18) u82 82),Z2147,Z2147⟩,⟨Z3094,(R (R Z7179 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z484,Z4340,Z484,Z484⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5272 u36 36) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2343,(R (R Z6230 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3259 127),(R (R Z7283 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,(R Z4556 u36 36),Z693,Z693⟩,⟨Z1737,(R (R Z5398 u86 86) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2610 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,Z7722,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z4865 u36 36),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R (R Z5718 u96 96) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4214 u36 36) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1315,Z5160,Z1315,Z1315⟩,⟨Z2204,(R (R Z6034 u18 18) u82 82),Z2204,Z2204⟩,⟨Z3117,(R (R Z7216 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4396 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R Z5301 u84 84),Z1495,Z1495⟩,⟨(R u126 Z2384 126),Z6420,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩,⟨⟨Z716,Z4604,Z716,Z716⟩,⟨Z1799,Z5523,Z1799,Z1799⟩,⟨(R Z2668 u36 36),Z6767,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3642,Z7759,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4002,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1129,(R (R Z5057 u84 84) u86 86),Z1129,Z1129⟩,⟨Z2034,(R Z5765 u36 36),Z2034,Z2034⟩,⟨(R Z2991 u62 62),Z7112,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4258 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1341,Z1341⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4460,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u126 Z1533 126),(R Z5338 u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2514 49),Z6552,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7651,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R Z4662 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1858,(R Z5548 u36 36),Z1858,Z1858⟩,⟨(R u49 Z2719 49),Z6895,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,(R Z7826 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4768 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1919,(R Z5599 u96 96),Z1919,Z1919⟩,⟨(R u63 Z2815 63),Z6974,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5086 u86 86),Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z5805,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z7160,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4304 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z5248 u36 36) u84 84),Z1398,Z1398⟩,⟨(R Z2316 u47 47),(R (R Z6202 u18 18) u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7267 u18 18) u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4516 u36 36) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6660,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3531,Z7692,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z4818,Z961,Z961⟩,⟨(R Z1948 u54 54),(R Z5664 u36 36),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2884 u24 24),Z7011,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z286,Z4178,Z286,Z286⟩,⟨Z1288,(R Z5139 u96 96),Z1288,Z1288⟩,⟨Z2151,(R (R Z5961 u18 18) u82 82),Z2151,Z2151⟩,⟨Z3101,(R (R Z7183 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z496 76),Z4352,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1470,(R (R Z5278 u84 84) u106 106),Z1470,Z1470⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨(R u127 Z3263 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,(R (R Z4564 u36 36) u106 106),Z703,Z703⟩,⟨(R Z1762 u106 106),(R Z5421 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,Z7729,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,Z4873,Z1063,Z1063⟩,⟨Z1984,(R Z5729 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2952 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4224 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,Z5166,Z1321,Z1321⟩,⟨(R Z2214 u47 47),Z6072,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3121,(R (R Z7221 u18 18) u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z556 79),Z4414,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5317 u36 36) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7636 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z720,(R Z4622 u106 106),Z720,Z720⟩,⟨Z1809,Z5530,Z1809,Z1809⟩,⟨Z2681,Z6826,Z2681,Z2681⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4012 u36 36),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1154 u24 24),(R (R Z5063 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2044 48),(R (R Z5771 u36 36) u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z3004 126),Z7118,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4268 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1355,(R (R Z5202 u84 84) u86 86),Z1355,Z1355⟩,⟨(R u48 Z2243 48),Z6156,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 (R u118 Z3212 118) 126),(R (R Z7243 u18 18) u82 82),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4474 u36 36),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1553,(R (R Z5345 u86 86) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6580,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3415,(R Z7667 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1865 u104 104),Z5553,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6905 u18 18) u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3718,Z7836,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4777 u84 84) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1924,(R Z5609 u36 36),Z1924,Z1924⟩,⟨(R u127 Z2840 127),Z6978,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z249,(R Z4148 u96 96),Z249,Z249⟩,⟨Z1259,(R Z5105 u36 36),Z1259,Z1259⟩,⟨Z2139,(R Z5821 u106 106),Z2139,Z2139⟩,⟨Z3079,Z7166,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z449 65),Z4320,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R (R Z5259 u84 84) u96 96),Z1405,Z1405⟩,⟨Z2326,(R (R Z6210 u18 18) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4524 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5382 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6686,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3542,Z7706,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z965 u84 84),Z4824,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1957,(R Z5688 u106 106),Z1957,Z1957⟩,⟨(R u88 Z2892 88),(R Z7021 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z295,(R Z4198 u84 84),Z295,Z295⟩,⟨Z1294,(R Z5149 u36 36),Z1294,Z1294⟩,⟨Z2155,Z5984,Z2155,Z2155⟩,⟨Z3108,(R (R Z7190 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨Z1480,(R Z5283 u84 84),Z1480,Z1480⟩,⟨Z2353,Z6280,Z2353,Z2353⟩,⟨(R u63 Z3271 63),Z7361,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z707,(R Z4578 u36 36),Z707,Z707⟩,⟨Z1783,(R Z5464 u36 36),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,Z7744,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),Z4878,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R (R Z5754 u36 36) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4234 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1330,(R Z5173 u106 106),Z1330,Z1330⟩,⟨Z2223,Z6088,Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4428 u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1505,(R Z5327 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2469 48),Z6474,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3351,Z7640,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),Z4632,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R Z5536 u96 96),Z1815,Z1815⟩,⟨(R Z2695 u84 84),Z6857,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3672,(R Z7802 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,⟨(R u88 Z1159 88),(R Z5073 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2053 u36 36),(R Z5777 u36 36),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,Z7127,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4276 u36 36) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R Z5213 u84 84),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6174 u18 18) u82 82),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R (R Z7249 u18 18) u82 82),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u76 Z614 76),Z4482,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5356 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6602 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z7672 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),Z4704,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1869 u104 104),(R Z5559 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2744 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3729,Z7847,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4758 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R Z5569 u106 106),Z1885,Z1885⟩,⟨(R u126 (R u118 Z2790 118) 126),(R (R Z6916 u18 18) u82 82),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4040,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R (R Z5078 u36 36) u86 86),Z1181,Z1181⟩,⟨Z2107,Z5790,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z7139,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4286 u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R Z5226 u84 84),Z1389,Z1389⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6188 u18 18) u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u126 Z3222 126),(R (R Z7254 u18 18) u82 82),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R (R Z5365 u86 86) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z7681,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z4789 u36 36) u86 86),Z917,Z917⟩,⟨Z1931,(R Z5632 u106 106),Z1931,Z1931⟩,⟨(R u127 Z2850 127),Z6993,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z269,Z4158,Z269,Z269⟩,⟨Z1268,(R Z5120 u106 106),Z1268,Z1268⟩,⟨Z2144,(R Z5845 u106 106),Z2144,Z2144⟩,⟨Z3088,(R (R Z7176 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨Z478,Z4334,Z478,Z478⟩,⟨Z1424,(R (R Z5268 u36 36) u84 84),Z1424,Z1424⟩,⟨Z2340,(R (R Z6220 u18 18) u82 82),Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R (R Z7278 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R Z4542 u96 96),Z689,Z689⟩,⟨(R Z1734 u36 36),(R Z5394 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2594,Z6719,Z2594,Z2594⟩,⟨Z3566,(R Z7717 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R Z4861 u36 36) u106 106),Z979,Z979⟩,⟨Z1968,(R (R Z5714 u36 36) u96 96),Z1968,Z1968⟩,⟨(R u49 Z2921 49),Z7030,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,(R Z4208 u84 84),Z300,Z300⟩,⟨Z1304,Z5157,Z1304,Z1304⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨Z3113,(R (R Z7198 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4388,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1492,(R (R Z5293 u84 84) u106 106),Z1492,Z1492⟩,⟨(R u48 Z2363 48),Z6406,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7469 u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z713,Z4592,Z713,Z713⟩,⟨Z1796,(R Z5514 u106 106),Z1796,Z1796⟩,⟨Z2660,(R (R Z6760 u18 18) u82 82),Z2660,Z2660⟩,⟨Z3637,Z7755,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3990,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u54 54),(R Z4886 u106 106),(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨Z2029,(R (R Z5761 u36 36) u106 106),Z2029,Z2029⟩,⟨(R Z2987 u62 62),Z7067,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z357,(R Z4248 u84 84),Z357,Z357⟩,⟨(R Z1338 u82 82),(R (R Z5195 u84 84) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2235,Z6128,Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4444 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1514,(R (R Z5333 u86 86) u106 106),Z1514,Z1514⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6540,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3375,Z7647,Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4652 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1852,(R (R Z5544 u36 36) u106 106),Z1852,Z1852⟩,⟨Z2700,(R (R Z6884 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3686,(R Z7822 u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4763,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1896,Z5584,Z1896,Z1896⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6966,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4125 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5082 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5797 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7157 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z5238 u84 84),Z1394,Z1394⟩,⟨Z2302,(R (R Z6196 u18 18) u82 82),Z2302,Z2302⟩,⟨(R u63 Z3234 63),(R (R Z7261 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4506,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,(R (R Z5371 u86 86) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z6640 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,Z7689,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R Z4797 u86 86),Z941,Z941⟩,⟨Z1939,(R Z5658 u96 96),Z1939,Z1939⟩,⟨(R (R Z2881 u24 24) u54 54),Z6997,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z277,Z4168,Z277,Z277⟩,⟨Z1285,(R Z5131 u106 106),Z1285,Z1285⟩,⟨Z2148,Z5922,Z2148,Z2148⟩,⟨Z3096,(R (R Z7180 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z486 76),(R Z4342 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,(R (R Z5274 u36 36) u84 84),Z1447,Z1447⟩,⟨Z2344,(R (R Z6232 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R (R Z7284 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R Z4558 u36 36),Z694,Z694⟩,⟨(R Z1759 u106 106),(R (R Z5401 u86 86) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2621 113),Z6738,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z7723,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R Z4866 u36 36),Z1025,Z1025⟩,⟨Z1977,(R Z5720 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4216 u36 36) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1317,Z5162,Z1317,Z1317⟩,⟨(R Z2210 u47 47),(R (R Z6036 u18 18) u82 82),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3118,(R (R Z7217 u18 18) u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z550 79),Z4400,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R Z5305 u84 84),Z1496,Z1496⟩,⟨(R u126 Z2394 126),(R Z6424 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z7613 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z717,Z4610,Z717,Z717⟩,⟨Z1800,Z5524,Z1800,Z1800⟩,⟨(R Z2670 u36 36),Z6819,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3644,Z7760,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4004,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1141,(R Z5059 u84 84),Z1141,Z1141⟩,⟨(R u48 Z2038 48),(R Z5766 u36 36),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z2992 126),Z7114,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4260 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,(R (R Z5199 u84 84) u86 86),Z1343,Z1343⟩,⟨Z2240,(R Z6144 u104 104),Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4462,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u126 Z1536 126),(R (R Z5341 u86 86) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7655,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1859,(R Z5549 u36 36),Z1859,Z1859⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6896,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3701,(R Z7829 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4774 u36 36) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1920,(R (R Z5601 u96 96) u106 106),Z1920,Z1920⟩,⟨(R u63 Z2826 63),(R Z6975 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z5095 u106 106),Z1236,Z1236⟩,⟨Z2135,(R Z5817 u106 106),Z2135,Z2135⟩,⟨Z3068,Z7162,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R Z4306 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,(R Z5249 u84 84),Z1399,Z1399⟩,⟨(R Z2317 u47 47),(R (R Z6204 u18 18) u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3248 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4518 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5376 u36 36) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,Z7693,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,(R Z4819 u106 106),Z962,Z962⟩,⟨(R Z1950 u54 54),(R (R Z5665 u36 36) u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2885 u24 24) u54 54),Z7012,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z288,Z4180,Z288,Z288⟩,⟨Z1289,(R (R Z5141 u96 96) u106 106),Z1289,Z1289⟩,⟨Z2152,(R (R Z5962 u18 18) u82 82),Z2152,Z2152⟩,⟨Z3105,(R (R Z7184 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z497 76),Z4360,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1471,(R Z5279 u84 84),Z1471,Z1471⟩,⟨(R u48 Z2349 48),(R Z6268 u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R (R Z7291 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4565 u36 36),Z704,Z704⟩,⟨(R Z1763 u106 106),(R Z5424 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7731,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,Z4874,Z1064,Z1064⟩,⟨(R Z1998 u47 47),(R (R Z5733 u96 96) u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2953 113),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4226 u84 84) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,Z5167,Z1324,Z1324⟩,⟨Z2217,(R Z6074 u104 104),Z2217,Z2217⟩,⟨Z3122,(R (R Z7222 u18 18) u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z557 79),Z4416,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5318 u86 86),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6464,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z7637,Z3326,Z3326⟩⟩,⟨⟨Z721,(R Z4624 u106 106),Z721,Z721⟩,⟨Z1812,(R (R Z5532 u36 36) u96 96),Z1812,Z1812⟩,⟨Z2684,Z6842,Z2684,Z2684⟩,⟨Z3665,(R Z7797 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4014,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1155,(R Z5064 u84 84),Z1155,Z1155⟩,⟨(R u48 Z2045 48),(R (R Z5772 u36 36) u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7121 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4270 u86 86) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1363,(R (R Z5203 u84 84) u86 86),Z1363,Z1363⟩,⟨Z2245,Z6168,Z2245,Z2245⟩,⟨(R u126 Z3213 126),(R (R Z7244 u18 18) u82 82),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4476 u36 36),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6584,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7668 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),Z4688,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1866 u104 104),Z5554,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2738 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,Z7839,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4778 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,(R (R Z5610 u36 36) u106 106),Z1925,Z1925⟩,⟨(R u127 Z2841 127),Z6979,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z261,(R Z4150 u36 36),Z261,Z261⟩,⟨Z1260,(R Z5108 u106 106),Z1260,Z1260⟩,⟨Z2140,Z5826,Z2140,Z2140⟩,⟨Z3082,Z7169,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R (R Z5260 u84 84) u96 96),Z1407,Z1407⟩,⟨Z2327,(R (R Z6212 u18 18) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R (R (R Z7273 u18 18) u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R (R Z4528 u96 96) u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5383 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6688,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,Z7708,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z4850 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u118 Z1958 118),(R (R Z5708 u36 36) u96 96),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7022,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4200 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1295,(R (R Z5150 u36 36) u106 106),Z1295,Z1295⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨Z3109,(R (R Z7191 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z524 15),(R Z4378 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1481,(R (R Z5285 u84 84) u106 106),Z1481,Z1481⟩,⟨Z2355,Z6300,Z2355,Z2355⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7387,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z708,(R Z4580 u36 36),Z708,Z708⟩,⟨(R Z1786 u36 36),(R Z5489 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R Z7748 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4880,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5755 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R (R Z7050 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z4236 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1333,(R Z5175 u106 106),Z1333,Z1333⟩,⟨Z2224,(R (R Z6102 u18 18) u82 82),Z2224,Z2224⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7227 u18 18) u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4430 u36 36),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1506,(R Z5328 u86 86),Z1506,Z1506⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6476,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3352,Z7642,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),Z4640,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z5537 u96 96),Z1817,Z1817⟩,⟨(R Z2696 u84 84),(R Z6863 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3675,Z7804,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4022 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),(R Z5074 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,(R Z5780 u36 36),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7131,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4278 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1371,(R Z5222 u84 84),Z1371,Z1371⟩,⟨Z2276,(R (R Z6176 u18 18) u82 82),Z2276,Z2276⟩,⟨(R u126 (R u118 Z3218 118) 126),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u76 Z615 76),Z4484,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5358 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6604 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,Z7673,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),Z4724,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1870 u104 104),Z5563,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2745 113),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31686 ok31686)
