import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 7453331375972059414570) (lf 57349)) (node (lf 319523) (lf 1080949679992307736) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 1080969471201902644) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 6567788562548890320904) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342520455) (lf 10939170832) (lf 11946033202) (lf 11342520455)) (node (lf 10994736881380318601250) (lf 1080981565829988376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 1004400582565707784) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880279) (lf 8707610877302113878028) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 100066497314868) (lf 108858631127110) (lf 12013756563)) (node (lf 11363464596172608667668) (lf 864783491727261736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120967255) (lf 1062972118612672548) (lf 8120967255) (lf 8120967255)) (node (lf 2056415) (lf 801722100888240148) (lf 2056415) (lf 2056415))) (node (node (lf 85837127537679366701088780) (lf 1080956277062172688) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 123158187999296) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1062958376529264710) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8707691955289546227748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3375457) (lf 882806686598234160) (lf 1335443)) (node (lf 1026913085091496068) (lf 12885426200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13289160840) (lf 8855401025763917086774) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 9127198728) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 100066497314840) (lf 891813886658396216) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 117658213859356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020456222141603906) (lf 1004384090159480844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615731) (lf 9395634188) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 927847087293972544) (lf 1062970465587003472) (lf 85771907383428)) (node (lf 135801968320663) (lf 8265096200508301541416) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 103360468844592) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969249) (lf 103364025614356) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572181645) (lf 819750793317302288) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 123159932829786) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 778320) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1062939679261327396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 12616958000) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 1116988373152940056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 882780300735184904) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301739535) (lf 89620667072540) (lf 8117450201319434911804) (lf 5301739535)) (node (lf 35737416572945) (lf 1134992876326256668) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820755) (lf 860277698713649172) (lf 6241820755) (lf 6241820755)) (node (lf 14020102025499227553852) (lf 7453367388276404027404) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 963870385950048390) (lf 1080983768276009050) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136281) (lf 116559910174766) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 1004410480989077554) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 120956211920916) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 131948911951888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 9150404811357684154414) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 129757338239080) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1062940778772693030) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 6979977264) (lf 13355786375)) (node (lf 31338833158153) (lf 954868679756480536) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529741) (lf 8855446079352376918102) (lf 7315529741) (lf 7315529741)) (node (lf 13651140118578511626290) (lf 81373255860236) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 82209907429028706310520840) (lf 13087801408) (lf 12617318460) (lf 82209907429028706310520840)) (node (lf 1089971177395601554) (lf 95668786282536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120960574963860) (lf 12819005460) (lf 120960574963860) (lf 120960574963860)) (node (lf 1139548160517701820) (lf 115458116829196) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12550643867) (lf 131948911722512) (lf 12550643867) (lf 12550643867)) (node (lf 105565532897448) (lf 16643981364) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103322218709) (lf 14966816828) (lf 139103322218709) (lf 139103322218709)) (node (lf 3440913) (lf 828752495148138532) (lf 3440913) (lf 3440913))) (node (node (lf 1318945) (lf 1117009263874179088) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 9298140893534214635566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 891803991053746214) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3539279) (lf 882798992432857130) (lf 548869)) (node (lf 1368227) (lf 819747494782369816) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 1080977167783411764) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8389533805) (lf 8707610875103090622472) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885787659) (lf 113260637044752) (lf 120958225186866) (lf 2885787659)) (node (lf 129205167055019) (lf 1117015860944044056) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 909832137216704520) (lf 7583965263) (lf 7583965263)) (node (lf 16577650871) (lf 765688907835981836) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 131952334995508) (lf 129755660517446) (lf 29139004465171)) (node (lf 65424633258023) (lf 7084369471799921393704) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510256153) (lf 12819152934) (lf 6510256153) (lf 6510256153)) (node (lf 2023615) (lf 909808493555744788) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736230924) (lf 12214255632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 116562057658446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 111063492853834) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408159) (lf 8707709969688055742500) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 990893079265738800) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 14630469656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6107553867) (lf 8265069192104676802624) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 6936804508817045258248) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957195) (lf 105557411520536) (lf 111063023042616) (lf 1140957195)) (node (lf 131403384938639) (lf 136349911810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092925651) (lf 860285394758287372) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255135803) (lf 7231952416195958210572) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 1116998271643877440) (lf 15838576720) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 8265123222106065813544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 111063492804656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 8707745989688981749780) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117288054694580748428) (lf 981880382318559248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 131956428636256) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 122609640210514) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 990882084955062308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 107759119401008) (lf 13221666949)) (node (lf 31338833174565) (lf 116553870114840) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432397) (lf 9150593980134220103758) (lf 5436432397) (lf 5436432397)) (node (lf 111225898279995991999184976) (lf 1062924286098538504) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222791) (lf 11275624488) (lf 8117459208518689669180) (lf 11745222791)) (node (lf 11215908654132681310224) (lf 8043645193033766928412) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 860285395295158292) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025498287898684) (lf 8707745985290935238668) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 3825410069) (lf 1117024659922944112) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 131953073193006) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 105015306682418) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 747687701318516772) (lf 3482023) (lf 3482023))) (node (node (lf 1564833) (lf 927847081589604368) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 8265006131814288850990) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 15838576735) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 97867675353126) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 1062970465587003440) (lf 13355901063)) (node (lf 57728186064937) (lf 1080969471201902616) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315628045) (lf 9150593986731289870426) (lf 7315628045) (lf 7315628045)) (node (lf 16846315699) (lf 6936714439023520940044) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 14631067738) (lf 909834883848290372) (lf 1204243)) (node (lf 31339638579237) (lf 105564391079976) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 860280998322323492) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 129751768203276) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 783712100156669968) (lf 12550627467) (lf 12550627467)) (node (lf 136352328261800) (lf 131953610063926) (lf 136352328261800) (lf 136352328261800)) (node (lf 1135030266232520916) (lf 122608700686404) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178773) (lf 990882084149395492) (lf 3178773) (lf 3178773))) (node (node (lf 6509830173) (lf 1117010363385823248) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231119008) (lf 9150666020136072118318) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028456) (lf 666607517010395144) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178821) (lf 91266445082662) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1062942977796210730) (lf 1138821)) (node (lf 10773132748219717271556) (lf 1008898681950502936) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503843527) (lf 1008923970718318644) (lf 15503843527) (lf 15503843527)) (node (lf 1135039063399416036) (lf 801715503818473480) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 92369915805720) (lf 8707709980683172020280) (lf 5033517067)) (node (lf 1053937981793255562) (lf 92369446043676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 990896930509520904) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259417144) (lf 828739301008605196) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004465157) (lf 1008906383028650038) (lf 13556645962) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 9150404808059149271080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248285167640) (lf 860288695306485802) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9445859000902036996286) (lf 9932505108) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730843) (lf 14227767312) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1062972121162809418) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 882795693897973796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 882808885621522480) (lf 2483134469)) (node (lf 96218610196615) (lf 16912449560) (lf 96218610196615) (lf 96218610196615)) (node (lf 129207314800843) (lf 8265105220901695832128) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 828737105206640648) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771370446980) (lf 117658683621400) (lf 12348686392) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 7895990175650529263644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 891817738975625228) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 8117396131735627300876) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1080977171206242382) (lf 1062970465587101788) (lf 5838675991)) (node (lf 31339772813353) (lf 9150593959243499175976) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 115461539381296) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 8707773011286746021908) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615890572) (lf 1135002771930857488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 138554572243056) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315726437) (lf 14966997074) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 11006705700) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 13288128560) (lf 2617319431)) (node (lf 26940786663433) (lf 136347495333912) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628107) (lf 9298122900026426048596) (lf 7315628107) (lf 7315628107)) (node (lf 140753663541484) (lf 9127657480) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175854093) (lf 1008898686447255592) (lf 103361072988220) (lf 26939175854093)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1004413777510744084) (lf 5704818709) (lf 5704818709)) (node (lf 141304224653533) (lf 909804097522712588) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378259) (lf 196624) (lf 1946378259) (lf 1946378259)) (node (lf 66524816023593) (lf 12482723892) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 882810542673657912) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 747687703466000420) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 1080969471201902608) (lf 1564827) (lf 1564827)) (node (lf 35738222010417) (lf 8265069182209072152622) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 6124949611188743929864) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 8117414160427787976742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 15838576688) (lf 13745036271623)) (node (lf 92919941079177) (lf 1008919572671741976) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 9298276037806919712880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147479) (lf 738667311682322444) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 15033983072) (lf 1062957271447371844) (lf 5570207763)) (node (lf 29140480991253) (lf 123156577386536) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 882810541331480612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 738671708118220820) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 1008892084880637968) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 123157785346106) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 13154115652) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 801730898994544676) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 1117024657037197328) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 954863182198259764) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 738665108900970504) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 11140923430) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 882803388063301680) (lf 1204359)) (node (lf 10773348927598900822020) (lf 11677319192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489704943750) (lf 7822284278442500816950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371817700) (lf 74772159791112) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624254603) (lf 1597464) (lf 8117450199120411656248) (lf 13624254603)) (node (lf 26941189349415) (lf 102265050841116) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 12818907144) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712122552) (lf 76971183046668) (lf 16712122552) (lf 16712122552))) (node (node (lf 83418980840616371454885892) (lf 927843788759089210) (lf 129755928952906) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 9150449844055423057960) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 14966669354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 828743700665794580) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 16107044880) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 120959097602128) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 8707773020082839044132) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 945859281344233520) (lf 9463472261)) (node (lf 100617059360903) (lf 927837185984806936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 9150593972437638709312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 846751502105542664) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 136350381572120) (lf 1062950674377801784) (lf 85771370446980)) (node (lf 62125695688745) (lf 837755296490618908) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 1062972117002059788) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846119099) (lf 7231970430594467725324) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1135023665269669972) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558553) (lf 11677368366) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869909) (lf 1564720) (lf 6241869909) (lf 6241869909)) (node (lf 17248821441) (lf 9932767252) (lf 17248821441) (lf 17248821441))) (node (node (lf 221207) (lf 116553870114832) (lf 221207) (lf 221207)) (node (lf 138551150198940) (lf 1080959575597154350) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693605) (lf 14765514844) (lf 7315693605) (lf 7315693605)) (node (lf 3326259) (lf 846767993437683750) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79187223900077411688054791) (lf 3424633) (lf 1062960569982206000) (lf 79187223900077411688054791)) (node (lf 57727112241161) (lf 1080963973643681816) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315529797) (lf 9150666041026793046100) (lf 7315529797) (lf 7315529797)) (node (lf 17181843692) (lf 6567707499954620760076) (lf 17181843692) (lf 17181843692))) (node (node (lf 44533509398541) (lf 1335348) (lf 115461338054716) (lf 44533509398541)) (node (lf 102816619585683) (lf 9298140883638609985564) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 1004423673115541524) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606910172) (lf 76972793921548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959644171) (lf 105557411430416) (lf 3959644171) (lf 3959644171)) (node (lf 106115288719529) (lf 14362001460) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 1062954527768805432) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178765) (lf 6936741473815424745508) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 1080977167783411728) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288176160) (lf 8855401021365870575662) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 882796791798988838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061023700435124228) (lf 89620666875920) (lf 107764085456946) (lf 9740061023700435124228)) (node (lf 92919873962120) (lf 1080980466318344216) (lf 92919873962120) (lf 92919873962120)) (node (lf 113813078204559) (lf 860280996443275272) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 6936723446222775697420) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 16644333688) (lf 120959433146436) (lf 12013707411)) (node (lf 33538661720085) (lf 8264925063722461151272) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 909832139095752740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 747678907372978196) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 819747494782369808) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 113262583201856) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 945864786217418822) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 7453313358275015016484) (lf 3473689) (lf 3473689))) (node (node (lf 15100813469) (lf 783712100156669976) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 864793387331960884) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 738665112659066888) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 6936777505910978658346) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 103365502009386) (lf 90117)) (node (lf 352291) (lf 11274616856) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 1116998268757737524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613))) (node (node (lf 11342520453) (lf 100066497314832) (lf 115460666966066) (lf 11342520453)) (node (lf 10994736874783047434250) (lf 1117010363385823256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 882810539452432392) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880247) (lf 91268860657676) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 105564055535668) (lf 1062958370958999622) (lf 14161240211)) (node (lf 1499191) (lf 1008898681950601256) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 12819136548) (lf 6510272537) (lf 6510272537)) (node (lf 2056383) (lf 828743699055116308) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 1116985074618007568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 131954281152576) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 13289119814) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490077) (lf 101166076067876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 891813885987192880) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 13825064984) (lf 125355399856260) (lf 125355399856260)) (node (lf 1622152) (lf 8855446061760190873654) (lf 1622152) (lf 1622152)) (node (lf 7449731119) (lf 801715505831755784) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 100060054863896) (lf 909828285167910968) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 119857237147676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102157552558725185994768402) (lf 860277698176778252) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615723) (lf 6936777489418304241676) (lf 8389615723) (lf 8389615723))) (node (node (lf 954848892909928580) (lf 1008911880586788928) (lf 14764703824) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 9150539916047970631720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 107764957872176) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969217) (lf 7453367392674450538516) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 864786790262095888) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 131956025983066) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1826896) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 11006509092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 909834881834975280) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1135002771930857496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436432453) (lf 8855401038958056620110) (lf 5436432453) (lf 5436432453)) (node (lf 70926084186161) (lf 107761266884616) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301985295) (lf 864776894858919964) (lf 882808888037507132) (lf 5301985295)) (node (lf 62126769446953) (lf 7084387479601361141788) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 1004393986301149204) (lf 5704933445) (lf 5704933445)) (node (lf 14020102025499227422780) (lf 882782498147827724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1677910025) (lf 1080987066810892384) (lf 1677910025) (lf 1677910025)) (node (lf 35737953542185) (lf 117659421818926) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 891817741525762098) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 1062930883168501780) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 138546787024912) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 7084387489496965791790) (lf 516151) (lf 516151)) (node (lf 129757741613220) (lf 1564776) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408183) (lf 11140464678) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 129749620490288) (lf 11208351879)) (node (lf 57728185999397) (lf 963875879145439256) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628101) (lf 9150593984532266614870) (lf 7315628101) (lf 7315628101)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 13825761358) (lf 129754989428796) (lf 82209907429036952849072140)) (node (lf 1089973376418857106) (lf 11274715176) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112082825364) (lf 9932890132) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153060608667254972) (lf 8707854071681992327180) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14698127515) (lf 136347495104528) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261814) (lf 16912449588) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890928797) (lf 1004413780731969604) (lf 123709890928797) (lf 123709890928797)) (node (lf 3457297) (lf 846766893926055972) (lf 3457297) (lf 3457297))) (node (node (lf 2214830105) (lf 1135023662652096528) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151800) (lf 8855446057362144362542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 6051198663690790535176) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506497) (lf 909818389563260966) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 90119) (lf 3162451) (lf 8707746001783609655338) (lf 90119)) (node (lf 1400995) (lf 864783491727163416) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 1135020364117164084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 765686708812726280) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 123156241842192) (lf 1062947375842918450) (lf 5033271307)) (node (lf 129204361715851) (lf 1117024657037197336) (lf 129204361715851) (lf 129204361715851)) (node (lf 5436465169) (lf 1004413776705437704) (lf 5436465169) (lf 5436465169)) (node (lf 9150697582724241866934) (lf 765688909446594572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 138549404860468) (lf 990902974870585418) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 7600878305864728363048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120868889) (lf 14966636582) (lf 8120868889) (lf 8120868889)) (node (lf 1958111) (lf 81369229557780) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 12482723856) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 122609103142986) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440927) (lf 103365099356196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 101162049536048) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 15033171992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181295691) (lf 8855392024062220468288) (lf 7181295691) (lf 7181295691)) (node (lf 16175194287) (lf 7231952413996934955016) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946263563) (lf 105564055535640) (lf 990893079265935416) (lf 1946263563)) (node (lf 855780147877691534) (lf 138548935098396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 1004400582834143244) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599027) (lf 7305739392490930634764) (lf 16980599027) (lf 16980599027))) (node (node (lf 116558702747780) (lf 954876381639639118) (lf 120960372670546) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 9150566937645734903848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 122609103093808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050849) (lf 107762072190996) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615939732) (lf 1008901980485435408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 136354475212896) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 1062972121699680338) (lf 1990819) (lf 1990819)) (node (lf 3260715) (lf 8707854084876131860516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 1062957271447273520) (lf 13221798021)) (node (lf 22542605918217) (lf 117653515960344) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738821) (lf 9150666037728258162766) (lf 6241738821) (lf 6241738821)) (node (lf 111225898279995991998988336) (lf 9127460872) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892706439) (lf 92369915904040) (lf 8117477222917199183932) (lf 13892706439)) (node (lf 11216124835161333678120) (lf 8265006121918684200988) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 46734814781461) (lf 1004410478975811604) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180253) (lf 107761535320076) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3825410057) (lf 1135043456478969976) (lf 3825410057) (lf 3825410057)) (node (lf 66524279119913) (lf 136351119769646) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057693) (lf 1062954527366152242) (lf 68725987057693) (lf 68725987057693)) (node (lf 3383707) (lf 6789149506826970382372) (lf 3383707) (lf 3383707))) (node (node (lf 1826977) (lf 954868679756480528) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 8855301942174068244526) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 15839518828) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 828753597881057318) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 14764703792) (lf 13356032135)) (node (lf 57727649128457) (lf 1116998268757737496) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285802479628) (lf 9298167939321234718810) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16309182643) (lf 7231862344203410636812) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 15033172003) (lf 8707773037675025088580) (lf 1543675923)) (node (lf 31339638579221) (lf 113260972589096) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151175) (lf 860285396368900132) (lf 5839151175) (lf 5839151175)) (node (lf 1007735) (lf 738671705970737172) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 85765396856848) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 1062957277017636932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195157) (lf 90166933192740) (lf 3195157) (lf 3195157))) (node (node (lf 2214797329) (lf 1080987063388209168) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 9298239972726016966702) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 8707529810309797806088) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 1062940778772955174) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 11409162282) (lf 1204357)) (node (lf 10773348927599102173218) (lf 1080956277062172696) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13893165191) (lf 1080981565829988404) (lf 13893165191) (lf 13893165191)) (node (lf 1135039063399416036) (lf 828737101985349640) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9597722763) (lf 286744) (lf 103366441533496) (lf 9597722763)) (node (lf 1053944578863022218) (lf 95667980976156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096337) (lf 105012488110088) (lf 7584096337) (lf 7584096337)) (node (lf 17181909238) (lf 846753699786522636) (lf 17181909238) (lf 17181909238))) (node (node (lf 46732801187861) (lf 1080963977066709046) (lf 8707809069770579001418) (lf 46732801187861)) (node (lf 101717107957927) (lf 7600923341861002149928) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 891817740988891178) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 8707664924895688933396) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 14362001424) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 123159530176596) (lf 35738222026805) (lf 35738222026805)) (node (lf 843811) (lf 13556768842) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 8707745998485074772004) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 891816085010481200) (lf 2483200005)) (node (lf 127005338443943) (lf 95661001654296) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439435) (lf 8855401031261475225664) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 8707691939896383438856) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 117660831105048) (lf 115461069619256) (lf 85771370446980)) (node (lf 8781505959233624260750) (lf 8264925057125391384604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 909832137485139980) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315739) (lf 828739304229896204) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 1135020366734786638) (lf 14764802140) (lf 3691175955)) (node (lf 31339772813337) (lf 9298167911833444024360) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321755) (lf 120959097602096) (lf 6510321755) (lf 6510321755)) (node (lf 17249018049) (lf 111060607123476) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 100059182432272) (lf 270363) (lf 270363)) (node (lf 138551351550138) (lf 138555109113976) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258181) (lf 120959097700444) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 129753378816036) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3539315) (lf 111056043720752) (lf 4764803079)) (node (lf 57727649128487) (lf 138546787024920) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241738765) (lf 8265123246295321624660) (lf 6241738765) (lf 6241738765)) (node (lf 16175186156) (lf 129751499767816) (lf 16175186156) (lf 16175186156))) (node (node (lf 26939175854089) (lf 1080956280485314600) (lf 1062952873400860732) (lf 26939175854089)) (node (lf 32439284441139) (lf 8855392004271011168284) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 105013293219860) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224653501) (lf 8707773006888699510796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959660571) (lf 95660598820880) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 12885426228) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369885) (lf 891817741928415288) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 747687705076613156) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 1116998268757737488) (lf 1826971) (lf 1826971)) (node (lf 96716463925156082222497824) (lf 9298086850338686091310) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 630578717843881992) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 846767996390572070) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 101167015591986) (lf 13745036271621)) (node (lf 101716168335497) (lf 1080977167783411736) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 860264503768612872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147447) (lf 8707601870102859120652) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 16107462768) (lf 13153992772) (lf 5570453523)) (node (lf 33538930286629) (lf 131952670539816) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 1004410480049553444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 8707601874500905631764) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069837) (lf 1134992876326060048) (lf 51129237069837) (lf 51129237069837)) (node (lf 67623924949035) (lf 131953878499386) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 14966882372) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 8707664933691781955620) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 1135039055815114768) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 1080963973643681844) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 6789140484234552836104) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 129753513033766) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 97861903990832) (lf 1335431)) (node (lf 125905424130181) (lf 426008) (lf 125905424130181) (lf 125905424130181)) (node (lf 13356277897) (lf 8855301946572114755638) (lf 13356277897) (lf 13356277897)) (node (lf 138554573168868) (lf 990866690986606600) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476787339) (lf 95660598911000) (lf 882806689014251576) (lf 11476787339)) (node (lf 26941189349391) (lf 105563585773596) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 9127583752) (lf 1728595) (lf 1728595)) (node (lf 140754200477880) (lf 990868890009862156) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83418980840616371656237060) (lf 1008908582051905594) (lf 115455700910160) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 8265069178910537269288) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 105015306240048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 828743702276407316) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 16643981328) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 123159664394326) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 12818645072) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 111061680865316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 990895278289027120) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 963865983540641816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 981897982089117834) (lf 9150666030031676768320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 846751503716155400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10470137988) (lf 138549404860440) (lf 12348883000) (lf 10470137988)) (node (lf 35737416622097) (lf 864776894657495068) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 12818939916) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072701) (lf 846753701128798220) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 102266258800686) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 778288) (lf 51133398294557) (lf 51133398294557)) (node (lf 9482761497348356702400) (lf 115458653700116) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 221199) (lf 117653515960336) (lf 221199) (lf 221199)) (node (lf 138551351550108) (lf 1135002771930906670) (lf 138551351550108) (lf 138551351550108)) (node (lf 6778560549) (lf 14764728412) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 882796790993518630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 13556596784) (lf 9597689991)) (node (lf 31339370061861) (lf 1116992771199516696) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436383245) (lf 9298276022413756923988) (lf 5436383245) (lf 5436383245)) (node (lf 1990771) (lf 6789068428839538032652) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 12215148598) (lf 8707854098070271393852) (lf 44533509398537)) (node (lf 133603213631667) (lf 8855446047466539712540) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 105013293416468) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153060609606910140) (lf 1062926485121794060) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6107389979) (lf 116553869885456) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184567) (lf 14630469684) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766869) (lf 12819300408) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293453) (lf 7231889378995314442276) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 1117005965339246608) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 9150548926545760272430) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720617126) (lf 8117197971152999383048) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375425) (lf 882796793409601574) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098481635332) (lf 92369915805712) (lf 108863597101106) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 1117009263874179096) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717199) (lf 1004396184519131144) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 7231871351402665394188) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 16644595832) (lf 1062957271447568452) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 8855220874082240544808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510272597) (lf 105014366961700) (lf 6510272597) (lf 6510272597)) (node (lf 2105535) (lf 91269397528596) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 927833887449874448) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 116561118134336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 828752496758816804) (lf 3490073) (lf 3490073))) (node (node (lf 15101075617) (lf 85765396856856) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 1135009369000722484) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 8707601867903835865096) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 801734197529428010) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 7453367404769078444074) (lf 155653)) (node (lf 417827) (lf 783718697226534936) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1135012667535654964) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 7231871349203642138632) (lf 7584194667) (lf 7584194667))) (node (node (lf 92368171745412) (lf 102265520603152) (lf 990889781536456754) (lf 92368171745412)) (node (lf 10994736881380117200906) (lf 1135024762163740696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1004410478170505224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 765688905688498188) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 113260637044788) (lf 13288210502) (lf 14161436819)) (node (lf 31339772796967) (lf 1080956277062271016) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885273) (lf 11006631972) (lf 8120885273) (lf 8120885273)) (node (lf 2023663) (lf 846758097833033748) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 11677319184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 136352327729216) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668572) (lf 13288333382) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522845) (lf 7231970443788607258660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3440993) (lf 909828284765110320) (lf 1089541)) (node (lf 1368103) (lf 14227767320) (lf 1368103) (lf 1368103)) (node (lf 1605768) (lf 9150666024534118629430) (lf 1605768) (lf 1605768)) (node (lf 16175194347) (lf 8707664918298619166728) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 102265520603160) (lf 8117477220718175928376) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 123155772080156) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 860280996711710732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 8707664920497642422284) (lf 8389615707) (lf 8389615707))) (node (node (lf 116558702747794) (lf 1080969474624847936) (lf 129749620686928) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 8265105207707556298792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 122608700391472) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657838145) (lf 882786896194338836) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730829) (lf 954858784151683088) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 136354072559706) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 1004423677276291154) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 8707809048879858073636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 107757508788272) (lf 13221601413)) (node (lf 1384489) (lf 100059182432280) (lf 1384489) (lf 1384489)) (node (lf 6241787979) (lf 9150548944137946316878) (lf 6241787979) (lf 6241787979)) (node (lf 62129722499121) (lf 990866690986868744) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 8707746011679214305340) (lf 11745222795)) (node (lf 62125695639569) (lf 9297996768450533867548) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933397) (lf 860280997248581652) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672121417788) (lf 8117450174931155845132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 1117015863829921888) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 119858445107246) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057749) (lf 909832140035276850) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 9932963860) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 864791188308672528) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 852063) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 6936777503711955402790) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 655408) (lf 13355835527)) (node (lf 57727112224777) (lf 981890277923356696) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241689613) (lf 9150666042126304673878) (lf 6241689613) (lf 6241689613)) (node (lf 16577880243) (lf 738667307924226060) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 14228414548) (lf 909834882237677636) (lf 82209907429036952849072136)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 14966489108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056891) (lf 1062926485121990668) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 138546786795536) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 105565330604086) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218653) (lf 1004418178778546244) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490065) (lf 882795691481890852) (lf 3490065) (lf 3490065))) (node (node (lf 2214830097) (lf 1008923970718318608) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 9150593962542034059310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196222757368004648) (lf 666607514862911496) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522881) (lf 8707773021182350671910) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 8707773023381373927466) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 927833887449874456) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1008922871206674484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 765686710423339016) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885902347) (lf 131952334995472) (lf 11946229810) (lf 2885902347)) (node (lf 837765199679471754) (lf 1135039055815114776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 945860934235734024) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 8707628891700623392780) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 864791194952532022) (lf 111057654382666) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 8264961092519480180776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967193) (lf 105014769352746) (lf 8120967193) (lf 8120967193)) (node (lf 1958079) (lf 81370840170516) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186389) (lf 12885426192) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 131955220676686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668512) (lf 1004418179181199434) (lf 140752589668512) (lf 140752589668512)) (node (lf 3473695) (lf 7453367401470543560740) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 1062950674377408560) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 16107044888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214667) (lf 9150539929242110165056) (lf 5302214667) (lf 5302214667)) (node (lf 16040943823) (lf 7453313342881852227592) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 113260637044760) (lf 101162049732664) (lf 1946296333)) (node (lf 1071961176664260774) (lf 783712100559470620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361361107) (lf 846753702135431180) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599019) (lf 7453313345080875483148) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 981897979403911246) (lf 1062964968028962898) (lf 1237015)) (node (lf 1515577) (lf 9298140890235679752232) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 12818448432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050817) (lf 108861583835156) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939724) (lf 1080959575597105168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 14094426194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 120957285662756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 13153894448) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 123151745187864) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 9298276019115222040654) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991730552880) (lf 115457848393736) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892968591) (lf 819747502097350696) (lf 8707773033276978577468) (lf 13892968591)) (node (lf 11216124826914795094032) (lf 9298023790048298139676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241820741) (lf 1004411578487455764) (lf 6241820741) (lf 6241820741)) (node (lf 139105067180221) (lf 909804095912099852) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84626873552489231146975240) (lf 85763786211344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279119897) (lf 138550143057966) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369941) (lf 12819251250) (lf 8389369941) (lf 8389369941)) (node (lf 3457287) (lf 6936723459416915230756) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 963875879145439248) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 5460866824533992112136) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 7231970444888118886438) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 129749620686896) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 1135012667535654936) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 1126035163082014898) (lf 7453223273088327909388) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1812111379) (lf 15033720928) (lf 990899676335702084) (lf 1812111379)) (node (lf 33538661834789) (lf 116559507521576) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 860288694903832612) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 7231862348601457147924) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 864776894657298448) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 105565599039546) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 1062972120760156228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3277077) (lf 1062939679261065252) (lf 3277077) (lf 3277077))) (node (node (lf 4362346521) (lf 1117015860944044048) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 9298276001523035996206) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 81372987424776) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 11140726822) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1062942977796407338) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1116985074618007576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503909063) (lf 1135024762163740724) (lf 15503909063) (lf 15503909063)) (node (lf 131957302051044) (lf 846751500763267080) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10403029131) (lf 1335320) (lf 7453367412465659838520) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 10469408796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 122604674154504) (lf 6510223377) (lf 6510223377)) (node (lf 140754200477880) (lf 882782497342357516) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83418980732527781374738436) (lf 1116992774085738550) (lf 8707854105766852788298) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 8265006128515753967656) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978075) (lf 909832139498405930) (lf 67626206978075) (lf 67626206978075)) (node (lf 8658067569) (lf 97866467393556) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 14630469648) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026781) (lf 131955623329876) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 14966931530) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 107763145932836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 909830483788398640) (lf 4630683653)) (node (lf 100616656707719) (lf 819750793317302296) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509461643) (lf 9150548936441364922432) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 101164197019656) (lf 16040714415) (lf 16040714415))) (node (node (lf 9463480452) (lf 123156241842200) (lf 8707854095871248138296) (lf 9463480452)) (node (lf 35737416622121) (lf 9150368772665060474908) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 105012756545548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 981901277938794580) (lf 15838576744) (lf 5838921751)) (node (lf 66524279136309) (lf 9150666016837537234984) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 122610311200816) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952545) (lf 990873288056635412) (lf 17248952545) (lf 17248952545))) (node (node (lf 270359) (lf 105557411659792) (lf 270359) (lf 270359)) (node (lf 1135012671898730652) (lf 864786790262145070) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 122610311299164) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 765703201487142950) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 990902974870536240) (lf 4764852231)) (node (lf 31338833174537) (lf 864791188308672536) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480589) (lf 8855446078252865290324) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541484) (lf 6051198665889813790732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 26939175837705) (lf 1116985077504344104) (lf 12617121852) (lf 26939175837705)) (node (lf 63225610018867) (lf 9298113862040845713436) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510330785989) (lf 122605479264276) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304224522429) (lf 111060070252556) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 3489857552) (lf 6107144219) (lf 6107144219)) (node (lf 66524279021593) (lf 13825065012) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890978005) (lf 105015709139000) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293449) (lf 8707610890496253411364) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 1135012667535654928) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 8855392014166615818286) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 6789032397843495747592) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 103365233573926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 8117414167024857743410) (lf 22541666230281)) (node (lf 101716168319113) (lf 1117005965339246616) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 860277697908342792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896951) (lf 90169349013516) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 16107044931) (lf 115461874925636) (lf 10134659219)) (node (lf 33538930286613) (lf 136350717116456) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951382) (lf 891817740586237988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 90169885884436) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 11274616848) (lf 18143888187405) (lf 18143888187405)) (node (lf 67623924949019) (lf 136351925076026) (lf 67623924949019) (lf 67623924949019)) (node (lf 778327) (lf 909835989198389318) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 97867541135396) (lf 3408153) (lf 3408153))) (node (node (lf 6510092321) (lf 1135043453861691408) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 1116992771199516724) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 6936714436824497684488) (lf 16846266603) (lf 16846266603)) (node (lf 3211591) (lf 846770192460939306) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 11945787440) (lf 1204363)) (node (lf 92370051022980) (lf 12214255640) (lf 92370051022980) (lf 92370051022980)) (node (lf 1622212) (lf 9150449851752004452406) (lf 1622212) (lf 1622212)) (node (lf 1957999) (lf 74773770403848) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 10939170840) (lf 8707746009480191049784) (lf 13624270987)) (node (lf 25841409253391) (lf 113260167282716) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 14966390792) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181909176) (lf 76972793659404) (lf 17181909176) (lf 17181909176))) (node (node (lf 117108525670547) (lf 1080966176089964602) (lf 1062964968028782672) (lf 117108525670547)) (node (lf 135802102669463) (lf 9150512894450206359592) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 122607492284464) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 101165002326036) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719763613) (lf 16912449552) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 131955757547606) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 14966128720) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 990882084149657636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 103361072824368) (lf 11074084997)) (node (lf 8486322024707362447522) (lf 1008901980485435416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053955576127045770) (lf 9298276011418640646208) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856913457) (lf 103363220307976) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 10940022812) (lf 129754720993336) (lf 1171471)) (node (lf 62126769446959) (lf 1008892084880834588) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 9396019212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 8117414146134136815628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 1080981569252753494) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 105564793733166) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369947) (lf 1826864) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 990873288862040084) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 119852807651344) (lf 778267) (lf 778267)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 14967079004) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 91264834207782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 115454224498736) (lf 10134560903)) (node (lf 26940786647049) (lf 864793387331960856) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628113) (lf 8265123247394833252438) (lf 7315628113) (lf 7315628113)) (node (lf 8255332435) (lf 666609716033650700) (lf 8255332435) (lf 8255332435))) (node (node (lf 82208726765350394861289480) (lf 12483584058) (lf 120958896275516) (lf 82208726765350394861289480)) (node (lf 837769598262853778) (lf 9150593952646429409308) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120960574963908) (lf 122605479460884) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153060609606779068) (lf 9395896332) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537361555) (lf 117653515730960) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297257) (lf 15033172020) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455517) (lf 14966784056) (lf 121510733455517) (lf 121510733455517)) (node (lf 3375377) (lf 765702101975515172) (lf 3375377) (lf 3375377))) (node (node (lf 1826959) (lf 963886874261880848) (lf 1826959) (lf 1826959)) (node (lf 106115557171361) (lf 9298122879135705120814) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 630578721601978376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8707745999584586399782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098951421958) (lf 1335312) (lf 111062620389426) (lf 9740061028098951421958)) (node (lf 101166412497032) (lf 1135023662652096536) (lf 101166412497032) (lf 101166412497032)) (node (lf 1071978770998051014) (lf 105012487651336) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130775) (lf 747674509326467084) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 16912769148) (lf 13154189380) (lf 12013723795)) (node (lf 11363464596172608782372) (lf 9150368779262130241576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120885333) (lf 1004418176631062564) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 6936741465019331723284) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 963862685005709328) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648939) (lf 117660629778496) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 108864469794886) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 8117396144929766834212) (lf 3375389) (lf 3375389))) (node (node (lf 123158188531868) (lf 864776894657298456) (lf 123158188531868) (lf 123158188531868)) (node (lf 11953940565910645915652) (lf 954868679756480564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 90169080578056) (lf 16846250187) (lf 16846250187)) (node (lf 3391821) (lf 97867943788586) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 882798990822244394) (lf 286725)) (node (lf 1351843) (lf 92362466721816) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 1008919572671742004) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584194661) (lf 747672311913824264) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 105564055535632) (lf 8707854092572713254962) (lf 1138699)) (node (lf 102816082649227) (lf 1080987063388209176) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 891817738707189768) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 7231889365801174908940) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 123156241842228) (lf 1062958370959196230) (lf 1220629)) (node (lf 30239992635415) (lf 1134999473396023336) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967253) (lf 14966620196) (lf 8120967253) (lf 8120967253)) (node (lf 2023647) (lf 882786895388868628) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663780156267462668) (lf 426000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 138551351017536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709958095008) (lf 14966898758) (lf 123709958095008) (lf 123709958095008)) (node (lf 3359007) (lf 846766896878944292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3473761) (lf 101160438923312) (lf 872488965)) (node (lf 30239724216359) (lf 14362001432) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 97865662087176) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 102259078152216) (lf 8707773031077955321912) (lf 1155085)) (node (lf 131403384971407) (lf 131951865233436) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953392339) (lf 105012756086796) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615675) (lf 97865930522636) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558232961156) (lf 1080969471201927232) (lf 852048) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 9150548923247225389096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 108864469516336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050873) (lf 882786897804951572) (lf 17249050873) (lf 17249050873))) (node (node (lf 6936696433977169445004) (lf 963865983540641808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11658900734477227950108) (lf 138553095848026) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990891) (lf 115461539561554) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 115459727441956) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 990899676335603760) (lf 11074183301)) (node (lf 26940786663461) (lf 105557411659800) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529803) (lf 8855446074954330406990) (lf 7315529803) (lf 7315529803)) (node (lf 62129454063665) (lf 74773770665992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 107764756545596) (lf 13892706443)) (node (lf 62126769446929) (lf 7822284264148849655836) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995625029) (lf 122605479002132) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020088513050138345532) (lf 882782499758440460) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1677893641) (lf 1135030262339436640) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023605) (lf 123156980039726) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 945860937054306354) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 129752305074196) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 1116992771199516688) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 15839256684) (lf 7449944167) (lf 7449944167)) (node (lf 3473719) (lf 801731998506172454) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 14093533232) (lf 11208417415)) (node (lf 31339370061833) (lf 1008911876090232856) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315431437) (lf 9298276023513268551766) (lf 7315431437) (lf 7315431437)) (node (lf 16846315731) (lf 6789140486433576091660) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 14362632278) (lf 8117477227315245695044) (lf 82209907429036952849055752)) (node (lf 33538930286643) (lf 102265856147496) (lf 33538930286643) (lf 33538930286643)) (node (lf 120960574849172) (lf 1004393987374891044) (lf 120960574849172) (lf 120960574849172)) (node (lf 1056887) (lf 9396092940) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 10469212176) (lf 14698111123) (lf 14698111123)) (node (lf 1116998273120780456) (lf 123157516910646) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103053717661) (lf 107764958167108) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522833) (lf 90165322580004) (lf 3522833) (lf 3522833))) (node (node (lf 4362346525) (lf 1080981565829988368) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151776) (lf 9298167915131978907694) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044840) (lf 6936642379230459625480) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3547567) (lf 945847186716491814) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 93465468338218) (lf 1106053)) (node (lf 1351717) (lf 963862685005709336) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 1080980466318344244) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091621) (lf 8707628889501600137224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033385995) (lf 136350381572112) (lf 129754318340146) (lf 5033385995)) (node (lf 1053944579064422562) (lf 1135043453861691416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412305) (lf 1004418174752014344) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121032761) (lf 93467883945996) (lf 8121032761) (lf 8121032761))) (node (node (lf 46732801155093) (lf 927841589735833654) (lf 1062960569982255178) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 8855256902879259574312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634328) (lf 1004400584847409194) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1827007) (lf 1062930883168043028) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186381) (lf 13825064976) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 136353267253326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 122609103339594) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 882795692287361060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 12348489776) (lf 1409392645)) (node (lf 100617059377319) (lf 16643981336) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 9298113881832055013440) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 828737103596027912) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 117653515821080) (lf 1062950674377605176) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 7600842270470639566876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410819158163) (lf 1004410478438940684) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980599003) (lf 828739302619283468) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 1008919577168183374) (lf 129756465823826) (lf 3691192343)) (node (lf 35737953558581) (lf 8855446054063609479208) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 14965932080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018097) (lf 909808495569223700) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414155484147122316) (lf 1116988373152940048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 136355548954736) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 14093639762) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 1062939679261524004) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3506545) (lf 108857020432432) (lf 1105927)) (node (lf 31339370061863) (lf 131948911951896) (lf 31339370061863) (lf 31339370061863)) (node (lf 5033730061) (lf 8855401042256591503444) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541484) (lf 1062924286098735112) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 927837190347636870) (lf 837761900606865448) (lf 990895278289190972) (lf 927837190347636870)) (node (lf 11216124835161333628944) (lf 8043735265026314502172) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6241820693) (lf 909832138022010900) (lf 6241820693) (lf 6241820693)) (node (lf 139105067049149) (lf 8117477196528920117260) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 92361661284368) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 12214255668) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 14966734898) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 7231871364596804927524) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 1008911876090232848) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 6051162634893771505672) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7453331373773036159014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3408255) (lf 852016) (lf 1122313)) (node (lf 101716168335525) (lf 963883575726948376) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523139655) (lf 9298240000213807661152) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 738667310071709708) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 15033172035) (lf 107759119499332) (lf 3422724115)) (node (lf 33538661834773) (lf 117659019165736) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1004406082002976804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007711) (lf 7453223277486374420500) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 954848888546885648) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 116560715481146) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232471708) (lf 13154902084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293461) (lf 11006246948) (lf 3293461) (lf 3293461))) (node (node (lf 6509830169) (lf 1135030259721961488) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 864791188308672564) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 6125057697579801018376) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 1062940778773151782) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 846774590507466800) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1134999473395925016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 1080987063388209204) (lf 14430036103) (lf 14430036103)) (node (lf 138554573168874) (lf 882780298319101960) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476770955) (lf 548888) (lf 882806687403638840) (lf 11476770955)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1062954524547579912) (lf 7583965201) (lf 7583965201)) (node (lf 140754200477880) (lf 909804095509233676) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83418980840614172431630340) (lf 864793393975787578) (lf 1062960569982451786) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 8855301938875533361192) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961290) (lf 12819185706) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067553) (lf 6936804515414115024916) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 15033171984) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 136353669906516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 122609640030288) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 909817290051633188) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 103359462211632) (lf 4630814725)) (node (lf 127005875314855) (lf 864786790262095896) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768011) (lf 8855446067257749012544) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 7231970428395444469768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10470137994) (lf 131952334995480) (lf 120958627840056) (lf 10470137994)) (node (lf 26941189333009) (lf 9297942725255005323292) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 122604942589964) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250203) (lf 101164465455116) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1080980469741125716) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 9298275998224501112872) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 129757338239024) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 81370840432660) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 113254932578320) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 1008901980485484590) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 1062972122370768988) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 828753594659766310) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 111057654333488) (lf 4765048839)) (node (lf 57728185999399) (lf 1008906378532012056) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241787973) (lf 9298167936022699835476) (lf 6241787973) (lf 6241787973)) (node (lf 17181843694) (lf 666609713886167052) (lf 17181843694) (lf 17181843694))) (node (node (lf 44531361882121) (lf 11678277678) (lf 8117513251714218213436) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 8265123215508996046876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 945860935041040404) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127525053) (lf 990868890010124300) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959644179) (lf 100059182202896) (lf 3959644179) (lf 3959644179)) (node (lf 94300641436780481642561560) (lf 14227767348) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103322218715) (lf 105015709335608) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326217) (lf 91270471270436) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 963883575726948368) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 8265105211006091182126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 6936606350433440595976) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 7453367402570055188518) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 103366038880306) (lf 9739988966106397196292)) (node (lf 101166412513444) (lf 1135020364117164056) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405532717255) (lf 1004392885984198664) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 747674507178983436) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 16107724912) (lf 8707854102468317904964) (lf 10403094675)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1004411579561197604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 6936723450620822208532) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 92362466721808) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924883483) (lf 138550948364346) (lf 67623924883483) (lf 67623924883483)) (node (lf 778319) (lf 108864469598278) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 7231952429390097743908) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 10469212184) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 1135007169977434164) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 738665111048454152) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 93463857463338) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 846777889042399280) (lf 1335435)) (node (lf 125355601207458) (lf 12482723864) (lf 125355601207458) (lf 125355601207458)) (node (lf 13289160840) (lf 9150539923744552026166) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 1062924286098276360) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 100059182293016) (lf 107764488110136) (lf 11476885643)) (node (lf 61026049810471) (lf 116558702215196) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 860268902083624972) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 1062926485121531916) (lf 2056315) (lf 2056315))) (node (node (lf 117108525670533) (lf 1116994973108994106) (lf 120953259130960) (lf 117108525670533)) (node (lf 100617327796375) (lf 7896161319033439420456) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 105015708942384) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034753) (lf 846758099175309332) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386137229) (lf 95661001654288) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 136353804124246) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 129757338239056) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 90166933454884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 1062952873400696880) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 1080959575597105176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 9298113889528636407886) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 882780299124572168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154255887) (lf 10469531676) (lf 7453367414664683094076) (lf 3154255887)) (node (lf 62125695688721) (lf 1080949679992504348) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 14966423564) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227553884) (lf 8707709956493916209164) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429905047) (lf 1117010366271782998) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 113261375242286) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869853) (lf 860288695843356722) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 8707854076080038838292) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 123151745187856) (lf 778263) (lf 778263)) (node (lf 532543) (lf 8264961095818015064110) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 129755190755432) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 91266444820518) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 120952453726256) (lf 11208302727)) (node (lf 57727649128485) (lf 927847081589604376) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241787917) (lf 9150566962934502342742) (lf 6241787917) (lf 6241787917)) (node (lf 7718199347) (lf 8707529812508821061644) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907356971112272592904) (lf 12886237248) (lf 1062952873401057340) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 9298167905236374257692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990909030104334484) (lf 1062972117538930708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872513899808129212) (lf 8707809035685718540300) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 123151744958480) (lf 10537361547) (lf 10537361547)) (node (lf 136902151184553) (lf 16107044916) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053766813) (lf 12819333180) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408145) (lf 8707628904894762926116) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627507527822) (lf 1080980466318344208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 141300197728441) (lf 8265123225404600696878) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642341) (lf 8707493781512778776584) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 107763280150566) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061028098951421956) (lf 1597456) (lf 97863514849330) (lf 9740061028098951421956)) (node (lf 1400875) (lf 1008923970718318616) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 860285394489851912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130743) (lf 747674510937079820) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 129755526299716) (lf 14161207443)) (node (lf 11363464596172608782356) (lf 819747494782468136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5839167513) (lf 105014367158308) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 93468420816916) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 1008898681950502928) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 119859653066816) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 122608834904134) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 828752498369429540) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 1008892084880637976) (lf 303139) (lf 303139)) (node (lf 15369674949) (lf 1008911876090232884) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 747672308155727880) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 828755795293700138) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p30303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16122c5c5790b1548de1fa9236a38716fc8e1521387f2484a8fec20b23f9476e0fb91daa30f15f48c341b1841a06c28c4c3cb2311493e01d92170241493601c80848eef216c3bb524b837605fa157c23b0482174c1575249a2aa1082094c0fb0251491e15580c901091e263c481c0a48b00d41fe47c590b61f12921c161034d088611d823d001e165c110524183ee0f9a2ebc5d70d2948fe2de8402a47b183430785aca47705ac095523980be01ac210523780d6176420c52358192031401143fd87d60ff22c4c5610b1148ce357855f0db912e61fc84b8a463081c01e92150b2e45aa3c2c7e70f0948be3588388a45b141c27e8b24a457142c28384fd14fd2c2631386250b5929560ae802290b3216c42c4a0994aa2c24505833b14112c261a98341161129561aa833f06a22952914c05f244f00ec04251e38b82478a912cf2b098a43d2911cf4121f2132c8954b118dea1bf436c44b98cd612e252dcb1114b548862be8685082a13da90fcce51b62132c6b94c1da09a3c4426590668973041425c438b87920e2a3d6c7d90f592c4660e834f06722c4260ecb19067a307290ec04b0805296e52d8a15066e29aa90dc0fb097548669089214a42f0064042521580be0902909c57b0afa12d2908c5d70ba61c42907c2bf17994836358838aa4171cb41f2520987f212e2903c5cb00a6179403d9205907a1d5640f8754a40702fc151438d87920e32900c3c90d620e328ffc161035947f630080a3052547ee38986c285630f3415851f9878e07dc1f051f78b6617928fac6330c5e16b2288c4eb0a213c0e10180890509163639a858c87d31ce41f44c0398063c0c762844d1dc53c0e6018f0308963b228f9c5b307f93c0e2288c039da63b3c2318ec097eb117c22d844921cd2fbe5f78e1301ae3a425f7c0d901b63752528cf03028e384a522d151148a29445f7835317e9294619c8341180529168a88a51148a0cec52351f1808e04828f7c6fd0de61a6a8f6c26b04a239fa8f5ce091c3e094c72751e98e2a1b0a8f3cfbb04b2412287bc453089e43da111c20704451fbe40f87ee8edf207c3b751e580860872111c04304451dc63ec8770a3c7012c8b551558bb245528f0c1130305477e1e3873903f60f928eec73903f60f9a150c621078a0afc05f82a090931c5435286090a7a1b14325886310ca21228edc3af0e5a0f9a8ecc71907ad475e2b887210932160a8eac7a50f25474e35687270e2147461fa857f0afa10628e5c7392395473e0488282a39b18245d651cb8af207ec2c651c9820a12f2187c3c3061d471e3a887eaa38b0fd403280cd0831470e021916aa383026421d51bf82c6057c21d47af90da1eba8dec5710b0606048ddc8230eff21943bf47f38fe61ffa356c6ad0d5616b205dcf671f7a092c70c40b7816e004405d423f841208fa8dcc099087945561049154a36f46dc87891b121c946de8db844f089a3b6a8dbd10f08ce3b328dac3c707d146ce0dd80e2a36311542268ec2890315fc0668480a35f026421f51ad8d6612b429551aba35643c42328edaa357118c2348ec2a2433b5c890846721d9469e2b881f5234e160c8d4c7e3105320ac41451a783ea0f6a8d2c6a902b60dea8d1c5790ac616220d8c66b020a0b820d7c1af038606c28d0c5b5042d467e2e780570819467603c87950ea3217c3a8519b8c5619528ccc0410241465e07c91958082067c090469d8d621c4234cc69d0dea1a628c9c7290db146461328214a31f1b5c30b518d84be0852421c8551085462e0c781dea3131a2409f8326a30f1a2409f84f4a30b04648c1c7990edb21143b651818c5219528bfc1c7038a0ac43828328a2fb18ac158412b8d5e14aa092c12b002604928bdc097016145e62bc858ca2ef0fdc8bb4659a2ea0482329c6530dee19628bbc601014610f28bac0f701ea077a8b9c20704de08728b8c5cd000e45a62f2879fa2d21e7a240c63509011b8e1e682ae890b15fc31a84848dc31b8437986e2a2df411c2289042a2db15fc24047f9903e1fe23f9c86d108d1cfe39f87f2a2d7081c1104007800e00042e6822aa2d3217441c47a590ba1e92001c007000617bc141516788a2411a406c5ef0bda40123a1c74310190026004800122cb172c205483b8bca1d063a0883a8feb1d043fa51638b82457a3d0c85f0f410aae1e682aaa2c321743cf47a990aa1ea28afc20704454576073915b904e1d8e42687628c3704e409e80228c2f186c2cc8616827704ec09b802287cf0f1c1f351598d5e058c2955157817e0aec072515580d609023a5c3a903ee0f9a1ecc3bf07b11d2631084930e4215cc05f81f30b062084413874b0e9220643b1884b0a36038c22a864aa2a703e41705151a2a2454c1a6833514a9454e8a88c1d066629aa8a8c347065e0d1452d514f8a12141c27d8a82a173191c32290b8a29b07140e681aca297057c0b1843ea293452485384672129452622a844f2139451e0e381cf035945161898362842b07fc10a51438412168c16d8242a27b44ec89e8f8b05d241da89dd13b05ce0bcc7ba5141a05e0bcc7b7513f8df61bcc0b0838aa27b424c89dcf8305da41ca86fd0df0c8a18fc81e50dfa07e191c86f513980c6019c0ef4de3857a0b1c4d74dcf808a100a6e6cdcf1b9a009c0158e549b9b373c6f180311b99373e014802f0066373a89bc1f507ad) (ReplayFast.packedGroup 6 0x49a988c03d261f16fc8af5261a4c211ca986c41309054c2e40d8822a61316648d7530787b20614982c7830fc54c0e31593018e52195a95ad2b507f94bfe37192fd838e45e297dc23905b2008a941c72b25054be60ae815f00454bde18f82e0a5eb206c40052f382c24802978c15d023a06aa977c6810e214bb621492eb8c4611ca332c6650e214ba60fb873707cd4b9e023915ea5cb1794971c7410f294b8630492df817e18848d052dd87461c641ec5261a4c2038a96dc0bf0576038a96cc54b0e2e160a96bc6ff07194b5639a858aa5a717e414752d18e324b2a967c7370cad4b3639a91cea5970f64964c6c5258f21143ee52c58e5244da961c61720c54b062ac858aa4ab1c8492a91d6a57f089413c52bd85560ac43178292a5771b5c2c252b98eee1d8295bc1bb25414ad63ce87f0a5671aa4214851aa56304ec19452af818611d2956c15103054aae09d8322a55314bc29684a70add4a9e24c82c724f549e630f9278a54b0aec05f92a0a547010405952a187b24a14071529f887a46da3c4c77f0f1121a636287858f0a21a294ec05f047d4a6e148838ea53349542c151b3a366061294bc5bf043d4a560b1852ca52705542a092918d4a146a93ec1e924f94a3e0b686b90a594a36207847ea5171c1427b52898e460f62943c6c50dda192a942c7650fc54a0e2b29266a5031c941ec527f807a45aa93ed1d72376061293dc72507b246a68d48582a4f30304239527780b6021293ac84b0c9949ce823845b1d3549c604c80b8a4df116474a526d830a46ec2c1526b8fca2142934c73d0fd1499e0fc858a893b127428c52658b06498e414884ea4c31ffc3ae525f8c561b8a92ec6350dc5496e072918d0c9949663528518a4af113c7c752558d8a48664228822a407475c8ad80e4a3e709647b551d9878e0fa28e7c1f922f146f6816902108ce3a428d8c05b00ba077a8d5c7450f19457624c915d23ad469e0e08834a343038c325918d8ece21428bfc0170109459620784f6a2af030407251378c52195a890c03d043943de31582ac94b7041433582e29413211436447498a661d22157c209055d21de104921890eb07a48de4873877e469a438d1ab224116262bc858890df115487b486d805a47ca435c3c5240521965048a5a90c70efc8ec485f8be2473a42ec1c922fd216e1f6916490ab07fc8d0484d888e46c2415c7270db9207e2da918c842307fc10843db877e0f6a140c20305010a1610182848507080c141481d83e2455a2c1c5710b0510261f68408881b0fb4206431187860c42116c201045908a610082288457080411542a3878a0a8a186c3c306190c2e1e1830a86f30f041bc421783fe085a109c1ff042508660ff821885af081416b47e7877e44da1ebc3bf07ad0f561df83d487a70efc1e944a587e21292205c3ed081512861f884a089470fc4251451b8ae6146a239c57708e5145e2b985168f0f1f9c3c347e58fce1f923eac7e70fa91f2e3f387ca8ecf1f9c3b341c1905607023c1c82b0f05201e41588068fb320ac40e476590561d923bdc82b0ef500363ec800c8f3b1f643ce47578fb21d5a3dcc7d90f711d1640f87448eb7207c3ad480f903e203a02cc84d00b1212e426884a900b213440247b1909a1ec23dfc85b0f7d211643288629037219440d47fd90ca1ff23e8c8650fa11ef643287bc906321b4418474790da1d1a40cc86d10311ffe43687fe8f9f21b43e747c190da1f0240bc845102d1f5e42287d68f9b21143e647b790aa1eda40ac85f10291ed642f87b48f2321743c8473d90ba1cf2405c85d10151bc643986f090a721dc378483790de1bc241ac8750de120ce43886f0906321ac378466190a619822cac8330b2920be41885948f2320bc2ca478f906e16523c6c8350b2907063c781c08f171e340e047878f2207023a6c78b03811d1e3c381c080b31d3402c400d8e8e00323a2c74500191cf639e800ca4a7012426d840286f70f041bd45198ae61462238c57708e111d62bb8474a47f0fcc91f523b8af648ea918c271246148be1e4922e825715ec095458d8af21632905c3c724150fa60fd83e8a42b082490a4dcf87e6373a90ec3f3243948361e4920ca4370fe490d51e5840e47928ebc1f323ad46fe1fb91bea3830fdc8e051c98cd647228d7c3f7235d468e0fc91a2a34b0f048d251b987ee46e28cfc3ed233d46b62bd91aca2fb0f348be51598abe4562928c5c121f945ce0239172855b0f3415642b3879a0aca10ec2070439087e103821e851b082c146429184160a42147c20b051d149e2bd852688070fcc201444187ee110221dc3f7087510e61fb8438a2a708348a9447f8afe11fa23ec57f08f9120e2bf8482864b0f2c192432987960ca2195c3cb065512d61fc84b4871f0f241c7438987920e221c3c3c9070d09061048240847b082411e42438412090a149c20b05250b7610682dc85c3083417044bd87f212f225bc3f9096d08ee104823a89f315f427c44f78afa13da27ac57d09e90c8e1e58322864f0f2c193474b87921d2a172c20d05c90b7e10682de85c70834171429584160a5220cc3f5083110f61fb843c887f0fdc21f44bb87f212ea278c57d09e113ce2be84f287c70f1c1f143e5878e0f921f0c3c707c114be2bd852e8a5715ec29545298af614a2296c57b0a59452e1fb914a8b0f15e42c345858af2)) (q (ReplayFast.packedGroup 6 0xf2c1e683ef047a090c122804f003204640a385b5005e324e03d8c758ea21dbe3ca8214823300bc1e483cb1afa051c08c807b0b1e1d443ca821705e20b746a443ef87960f1c2e283ef1afa046412282610e8b0d846ab4119828e014c1f6802f097e01ec3a7873f081a13ac6d393cb023235221f7c5a3005e12fc2da826507de1d143cd82148e8b014c01787550be3051c03d43ef84ca0f241e5814704220b7c6a1421181de0bc48c1411983fe0bc4077811910aa370a08cc7930f361cf43b780ab023102469ef83c90e1a076c1e583cd243a100c007801100260094024803f008a08ec12182450b42168c2e282950122120c21e409187920f2c17281d70e1202443a283ef0116328c63a82111afa344c67a8d430b6a080c2f8821509ee1e4c90487910cbe35e263ac3ef07920f2c17281d70e1231d463c8c9318fe07fc2f885b509ee08549048793193e3232651c3ef07920f2c17281d70e12336c6608cc5199216d40ff85f109ee0854904879319ae327e32f87908423014c1e483cb05ca08446748ceb040603bc39e81470e9e01ea108c05307920f2c17281ff04221cfc39e840d01e203bc27492091a8d08463c98211042a0bc42da8d488e8b333c6ba8d15191233e46a283ed0406022402982f101de1d141084091996a327c6588ca9196631cc6518ca507da081417880ef00a6024442a87458e8a1e6a9ebd3d727bf0f2c1e693dd8bb201ac12153d78df607248bc93d70e121a4c21193af04e64dcc9edcd5b0d1e370a9ecc3cb079a10e421d85a1002e090a9ebc70d03b60f2c1e684830822104c12151af8bee46ba9eac01701654f4e0a5807aa7a3172c20453cf8a3a46ba9e6c6410c154f2e1e483cb020a19ac17253c98bee18429dec3c9079a4ef25dccc0105762ee29e3c5bf04454f161ca8b5097f70e545fd53c3803a049a9e0c3cb078e0d8a9dfc5bd276d2ae655d8ab9072e2b029dec0970519460e08b918310a94eee2e58053081947de2e591f681e7197c07984a4a77303ec09353b7807e100a9dad3b5066e0cf452353b5940e0ce458053b387960f1c1b053b18df61c2434953af87960f349d6c05f04754d3e310934ea7570f043538830826b0e5c09a867705a60cbc18788630f821f6a950c72303e20b1c95053a98416082415653a78e5e1942332c6690cc91b1635386c4842300cc1084749857e1d229d2c6f722f14e8e8bc81c722d94bae06192eaa7431bd49cfc7050ca1486629a86a50e2e07a496c83a524314e760b686b90a554e6e2b193998e62499a9cbd28507b54e560a986a706f54c9e0fd9326a7271a1c19553918e2e14d42c1538f8a6610a4243910aa71b19dc09a83109c270d7c709538b873a2dca0c2c553030920de3e88836a71341b4727825d1f5d4e1e1308f6a9c6316ec1fe4e138e6646d20c2c39d030937ce6f98e131efe09748154e1384d609947b04df39c2638c412f8df2a70b186c27b51cda39a2ea29c1c341025e19cc1885381a26a1a3c85e537f8d4a4a62081cc0310de439c233911481ff040c07f81dea6fb182457b537b8c122eca56cc5470a9214cc56c5379894e13c256ac5470a92150c56a537583da4dd29bbc1f90ac6161a9bac3a10e320d141eb5373a6e627b424389daa6e712542458c48a6e31c64352853d25954c36065862926194dbe0b0838ca5ef1bcc32b5143a2864bda98cc2910c5a4c629b6d36d18da27c42478c4aa6db4db424c849118914db64f6848d13b54dae31a80cd09054da620d8278a66304d49985367883609f29b2c19522e94d8e04b93618bf20a42979c3ad25e54a060fa9280a6bb4d744f6849313e14d7e0b0920ca6bb125424b8c6ca3ff15940fc91fea6b707c415087230f5e1f6c1ed535983ca1c5405692e0a36707943b2878323654d368ad80e2a66704d433b81c10f920c3a0bfc0390161034e25384f481a3054c1e081e501a605fc06880d50e9a1ddc0a640d38f021df43bb874701a6053256ec05104590fa656e8baf07d22e12961c6352665495615581d506550fa61f486090752477438a8bab0a8e4d321f4c3e90c12125c35d92c287d318245b083e90a8e15345d59357172d0fa61e3871524aa1ce41f48b75267e1a9c1ac86c516d6218416987cf234a4b045d2525596ea2eac3539254a6af1ce48d14add95ba266a9aac183037205329a9c10b03c6060a72fc1e909264b6256ecbaf0e2a1aec5b08add016e185c5548609015a0794517810b1cbe04942a98ee303121e0c2aa8867174a4d4635286c4a69f0afc3254add95ba182438a8bab269b475c9a5ca0910452b762a3855315b94d26402882682bb057408e81a8a68f0b4c8d2533d826a4cf23dec2ff0f7a1dd29a2c0f905b94d0e09f84f6a6830afc5a5533f858a2bd290cd2190d854cf62ba83c10cee0b4c99dc30f0f96214a94cc71725314ce690c8582a66f0ac4118823906c94cd691a82b0a667033415853318cee0c3a997c48123fa4972996c8210b054cae00c8120a6531e1c40452b9a5720532993c7390b1521a61ac91b50dea1bdc992418582a61a9c4348184a64708bc15682ab0e0a4c8a992c22f05624c8e0ea8328a55b129c8c3525d819a4972084c10925594c863a087eaa5ab07e496a531f808a48fa98ec03b2362008a98dc03b2362021298cc60122d94c5e209847ea62b058c2ac81aca4f707d493d531381f2) (ReplayFast.packedGroup 6 0x1a4a670c6af0a4d336e2fc861899af17e430a4cd38bee10f2667c601087d254e2d8895319934b8c10a4cc58ad215bc0b1852e9983172c029840a997717bc7814cb586260902659c6b10db532c62e68adc9953172c2f24ca786260b82652c0a101460e32651c41900c2109264fc3ad23fd3266018802b1bb1325e01b8e3099231d1c3ed4c8d83ce4c1a644cb5116a60e5454a4c878bee18623dcc39716a50b5e16b87b90f1d320e1d18b768b270cb437d83cb0e120f1c2c94c7fa38e01ea63ed161045531e6009801d016931ce00b80b498d3004c5e2c01d01652bfe36b861895070f241e5934493db091c1248d1e93d318248d049538b9618fc2f148af8b96229a454c68f0bc9229e32385e29147172c2f1489f82961d423a2c037052b4ad410a4205806e0a52048c0911a121d14102489b930e2ce415d8b528edb168430c47458e8a09c49d74205812208143b685b50b6633c23b6cd670b7633fa102c091040a34223a6c7c50e991d6657082bb15d11d2616382bf178908869da8afe840b081411086fb0e121d2434993c08ea3014c03d47498df61c2434a93db16c11d169ef8420844335bc1108d028cbf035439e8759015d088632f82ed05e20ba411043b5801e006409342218e8a00dc9ef83c9078e360c6e18d5f19c2356c2e593b304e63264029822107fa1d241da86d7099a36e23a4c1a3033e36e42328cba8e8b09149d7824507960f1c3a2825f04ca31f232fc23d1a990a5695a8216840b081414a8dc28b8b014c0a2807a852b4f7c1e583cd1b0635bc11e8ceb1a9600dc14a823b048a085412285cb0f2a1d042f186411a350a5601b805f18fe09943a8423d87920f2c1e6821185be0b742d180190485081610282111acd086600780b4842336fc22c8d9a840b084468185c5040a320c6b593af04e609146918d510c820ba40ed8212840b4f7c01b8205192e36049d78273048a356417488550f2a1d0434791f6840b00dc2e2844d0e920a5410285ef18f24ebc1398d0d1a221904174824503b60862102c44d0e92081432d865f04791d2601b85c519124ebc1228748847b0f2c1e6876d048a08ec11e93af002e1684646843f0a3a118c648476d806e0f2c1e6889b191a08543cd87ef07fa118c23384bf19221db4639489b806e17141e583cd00be090c2d082150f2a1d042f186411a62118c2338d33279e329a102c44d006e0fac2e28205105e1e3c3fa879d1136091410a489ba7be0f2c1e6823b047a4ebc02780170b42321c644843d08da216a2e2d3df07960f342e285cb0486017c6434211842209946814211a7be08423b6c51d013212ec21f80190b42090a3a9c79d04291d4622c8467089a08542e580530f261e6c3ca873f0eaa1d0442d807b00f2178c0f580c10c8218ec930429587920f3430080a305291d2610a87951a521d041f7c6410bc508466b78d831a0600dc108422187960f1c3f887eb0eae1e743a0807b10aa17941a6868d06c6356a108c5cb00a608543c9879b0f2a1cfc3aa8741081a01ec28285e4812334249ef83c907960f3404885970b5e16642cd85c10b7a08f41218245009e005c00c805f052a0b9464c83ff1b06370c6a68d031b8e345c1f685cb040a00ac2f782150f261cfc3c8840d0cbe13a49048dac83b74b8c2f141d78bde1e4208dc013080502a63c9821681231bec1e58709078e02449d9869b10ca356a048cd0903b602a408d80911931045e2868c5c8123024408b8ce1097e370c1228029028e088465d93cb1a9a08441118d0283a31d0c3fb411b9a124f7c6c1411982b61aa43a44117a7ae02440ed93df24a6136464c8d8303921bec2c581d10e0614ac384869327be075c27b81191b66369c275811b0df61c2434983cb078e045a08cc0530df61c24349824527be075c27b83cb078e172c6d684eb081a1cfc41c8117079a0f1c2f38bdb186a0af408c43bd8a0631a2110c05300f61d3c39f85cb081a13ac6d641dba7ae4f7c37d83cb0e120f1c9d7827304e209146bb8d9b1aaa1a6c67d85cb22a21a3c0bac5b50bca20fc3ce8212815334249eb809127be1c0c38681db03a202a492984d90a560fba08dcc630a66317a08cca8318c630d462f814b0e4a14cc439411786c64f6a076c5050a1a2792075c9e912c6140c4f640a99a124f5c0488cd31a121c3437d8709079a0f1c05493af04e6195c6968d9b1aaa1a6c0a4868f01d329ac6f18a8a815302a464c40ab89d62a0a054c1d7005e1c2468493df09ee12fc1e486fb07960f1c08c8147015209143a8805300f61d3c3a9873f0eda088405580e901da03ac08b811b05ba33ac137869b22a234fa08bc6fb07961c241e38175015a045c44f83bd065a164e34d8a44877b34241de889b0616216c2c987c8913f0f2c4ab489b99fe09bc6ab45938aee030c0e04117879a254a055c73f07da00bc1de83cb079a0f1c08a811702ea05c4055873d0b26226c457889f1152102c0618575065e4cca110c02f00f61d4c3b680ef044202ac08a4751a7be1bec3848d7d19ea09bc34d8d531a4e1a3c06a8962844303bc10283c9079601ec3a787530e7a1db445188a705a6045a054d3df04120f241e583cd078e08ec11e804f0032168c17280a904420d8467582eb19d902a66c18147005e12fc1f68d4d040a03bc08b87690ed61cf43a880a900ed0fbe2418d9927b2114c6c44119a7be))) (q (q (ReplayFast.packedGroup 6 0x253249fc93f0a06251255dcabb08c611348654abba182114485f4a619576363c5fe810b14c1363e089810d148d2aee4fe8abb021e2b1a631d14f1512453c27f8c6285ff0b4c17f4d8d8c02028c2af843e9b134f1c3294d7d8c5a16b26bdc2bf017e12649a691d690e71c944394d778182124430f84748a4b149421f4d75812e0a4a6b7c6f70dfe1b626b1c7270d25356629991d69a9707dc1f24d378c3e352a69ac1f3091e4e42695c2c7132d34966ca84411a3134061379296963f2c7c2808b2099bf0b1407244b790624cb210bc033230a085a206c2f7042d0abe02f8273062632d42d182ae8237046c2688d728237046c25f859b242616f46ab84c50819046e25f811b007e48fc6ab8d951ade372a206cd8d1b2e111c6d5411b897e32dc2be857b19be373c206811b096d103664e81071b9a10342628cfc881b014c66885b504ca051c3a892070e9e1cfc27e840c8b8b00a42e24cdf897e4872025c04b22c533562be857f19a933761d686dc855f0b7c1be82ae85af16d412f88a725c6085a054c26f23c500160ff82d70f2200140544cd996b62d7429b8a9499a317342e58cb6999b025c05a4ccb84e64852663d1610e9d330e2d3859b0c3132864218d069823080c14c885e9497025c14849e593ca304452649e58a02143452548a78b6a097c45348438772210c4f293c719bd27961dc8ca113ca332a650c843192b170411149e5877215fc421857b2382113466843b98772210c0d085790af615ac1dc88430342010c4f282230172165c00b91d093cb136c20e4843815e32fa289c1f322b9075e10185b103ad0ee638086f910861b641dc42298b9a0a6418282288773279442180af0a26325465f8ca10e161c040ee81d3033e088c8f2917305620eec1dc85990b360d648f89153003a4a6a650cdcb1b7a1af46b04c958df2072c65f8dcb1b7a1af46b0819f236a0eea289c9e510861c2c37c8651022e4b9c2cc859b192a144c6db8d350c822ec2289c5790af615fc21c8ba70a2614cc8e645139b22144c6d549e5908602bc2bd857f1942337c66c91c108a23342421c0af1a464f1c65040af93ca346c0578ce4880f09148f140af815e279420384671ae5101e6ab84db08d236f2057c9e519be02bc680857b0afe10e42cc92e6815f101c0578dca8eb7007409040af815e331c4f280af0af615fc21c859908d2119c69a92531a49101e68d89e487df076c10a40af93ca346c08b8d830f2a1d0412f85b513ca02bc66183ef19bd02be38586f90ca2045c0578d830f2600c40ff857d0af615fc6af843b0872021c00b85a123a2372c3208b9d17462e3447a84691b4a101c6bd40af822e02bc26d857b0afe10ec21c80170b42474420e45eb95e22bbc2818a02815f360c3cb88430f361d6c01885b50af215ec2bf843b0ad615a421c808702de1aec2f580af01b24f346cf49e5822e337466689e50b6a00c46bb8d2b1b0634dc6b187010df21b6c6ac4d638af215ec6ba4d378f361fbc25f84db07fa358c22a8d6c9a5733746668d771a56115469b4d779afa35da6c3c0f90241360e018881e9b034b9410a4d779ace35ca679c5c1243927966668d7719e63644680804722be17044f24d7f8dae15b2679ccdd199a359c6798d7d88b6113c6c54d7988de0ef2679cd2319e535de22a8d949aeb068c2b54d6f888e368a6b5c03b242e049a6b4c5cd00a209641154d498b6a4642698c5b5042933de2fc829299cf135c6984cd599ce48dc67b4ccd99a2112466a4cc38afa15fc2e685cb198648dc6664cdd9b7a114c22f8d8a893f4ca42394407893e101c39e4cb78afa15fc68592371b0d32562be857b1a65317e024923e98bb03e417149e5889e35b2327c03d22bd0ef602b85cf0815045e08b8d6913ca363c2218d9c822f367408b8cb7089211841de41178c9e1be42be87070af615fc8e08d8f088e11146e08db5263e135462f8693022e36a464a8429083635fc2758c5d188b14346224c5f8c9e136c0a38cdc877b35246c741178c9e1be42bc857d0e0e15ec3498117077a317a08bc5790afa15ec28281168edb165c3b64d678b7a494a6afc57d0af615fc21d8439003a356e2d384bc9ab315e42bd8568888315ec2bf80a30c0211026a4cd1b1b81193e6a4864f1b39355e2bd857f087610e400885990805193e38586f90af2193c6ab848709122a1a6abc5790afe29c46a9c49314e5352668d8d8f1a921be42bc87070afe1a4c6a9842914e2140453a4d51858e35426aac57d0af634a26a9c57b145135168da915098bb15f42bd857918ba15fc6a28c40906f20dc2c149e58af615fc8e08d1b196e119c6e049d78af215f42bf8d5313ca121c4eb4d53892a15e42be857f091631026a8c7230c3e07c42488d479a8e0f6a6a5c7210932475c41bd2630c991aa63548837268d0f5639183d49a9315f45134d47a4ea1f826a2d1c10852363a6a1d2c70d8534fe01380d518eb31d403f4d3381f612f2608c505182134c62be857b1a5b03ec25b4d2987f24722693c5bf24fd348e2df92e69a3715ec2bf8d178bee10e268ac553092e02b40f2871507460b1c95b93069a271ae40b6838c9a231c6435292ca9a1b082410382769a131cbc34d469d8e521a72681d3210bc533ee34782570bc903b607680ea99f3015c1154cf58ce64cea3e8c7d106f533c61be831305b933ae3978ce9a73e) (ReplayFast.packedGroup 6 0x3cbc28693fd22f2265a9fec0d51db14fee043843c9e5f19149a181471e6d3c9e0a38f27089a46e479753f98c122d8a17dcfcd25364fb413a864505f6391a9fac1a30249190e2868b4685f721dc7e6929b27da09bc10d93f52796190c2e082fb27e14fde04b82aa85f71a3419683910e0a0d8c9fb82c703da0f5c3ef87bf028e0bec168832b027e14144c953f7931a035477393431e8a043c08593af1536069427353f58dee1c149f9c693273d4fc651082c712a14fbe1d582e2a7db479492884671dcd4fae06a8ee6a67f4cfc4cd53e9a7d20af41618ae0a7d32ba415c8b3ca7b32b8c1628986a5373f3443b83910c824a6c51685c10c821c1437b8695175e2d7c9f48641133219049ec871f03da0f5c30e82bb169218d45c680c10fc6201c84f844d08b211ca9f4cb8323b24f029f3c50517394f865d4850d14594a6e7e6929b27c14f962e685e2978b2da45168b5f0b364d0c5e28ded1c4e042c1698aa707522dca9f1c10b03114f8632085c115e608748f2826b007a37842338e429f9b3f3489a53d9869a28b29ebcb6116a60d4c50d4bc585be0b841d48bc4a79b4dfc5b0863524c54f2e4c382c716a54ebe4c882c716f53f367e693af0e0a1bdc34a9381175d4ebe7e693aea78314345d44079a40a01e29dac0d901b6377a9d7d3af133209d489480db1ca54ebe579821d04d600f4729510fa372443a9cfcb85272b0b1c4cd538b95e214345015387868e266a9bfd3411335498e1e78391133628bc5b58b8f268e04bc2bb83af07562aa49318b74a6b73b6c06a8e48a6b32d3415f899ca6932ce415f8986a68f2ecc1f4899aa687067c5e28120a66f4cdc15f82bd13194cde59e82c713094cce0d280b6a65b3ba406a8e52a6531bdc3828692a4c7042c068522b95c20afc4ba51eb84d647aa43bc8772456498a98cc13f262b08bc194530796a60d3451052fb97660d1c5b152f7821e2a7a976c2c512cd4b9655492df8a1a2a9296ec48f17194b6696c898d058625d296dc50d132d4b6616282c715d148ae87092c124554b2e163899ca583191489352b7976628c42868baca56b1a4c5d74af795ee0b144ce52b3970618245c3526390ee44d290ac3a116bd1926413884b0c9121de43b926324294a9e58b8b3506a6284a952c2bb1691498e32086f707c62e0c3828695175e48ac3208b5f068e424a5bbd26307420e4c5bb526396da0e6c5c34ca5970a2d841a28a2e90ef21dc90a8641253632928ffd1ff1f1a115473551ff88ce11347364f9b88b211847354cb59f1e119c7374ca5a3fe16642e186ff1f46111c2308f9b1cea329402291b924c632d28ffc6ff0dee1b6c8ff8f8aa5371704942c2750849498e31a847b263148763238fa0a42b438c9158fcd8c8e44a265ac38d26de05a405c48779f9a32d43208af304a609ac2cc8f8b0dfe1c2c37b86db23fe3d5c6fe8877242932d67e6921d0c8e32d290ecfcd1f41331e01680511ad2331c03c5207807202d27e6c6ff0dee170436d92070c8e498c579825304d611647e691ff243a3f7a7e6c5990b2e116423084471c6e3f3475c929b217d498e903864721c62bcc12986ff0dee1b6c94252078dfe1bdc36d85c1240e1904952926323fe094c90e8fdf08ce479474152a5a40e1904579826b043a00f471e529ba53a18d48dc52078dfe1bdc36d90d324c6094c9039285a3fe48747f952078dfe1bdc36d90d324c609ac903912123d5481e37f86f70db6498c16185e10e0a487490392758d262e12931c6f715ee2b8c1d083a515d249045484cb59f121bfc37b8af304a609ac7aa86db196948762cd85990dfe487490a838d06260404170522b8dfe1bdc36d91ff24562ec290ec5990b2e48727b9c047043932d62cc85970dee37ec02f929d196a0a9490a8f731ebe47fc903836d05862db2930caf715220e8c574524585822e0a915cb5f07420e945c1874b154d47fe5d88b7323fe0e5c9208b82a43b0a9411f80170521485637f838907160a94909c09f052121de1898876a40f49048ff82c512ce262c1ce899ca3ff2a9c9c58bb085cb166c2cb8313196a006417251f78dfe4bda064c0c9266d475e10692faa39b0afc96f422984a608a28e4c03112a534fe12e8d3ea38f14d49bf514380ce450a8d0c49726b146460f892a490ef4ebc43b4dd99bb221f2631d22b18c535ee0f98d7aa30b00c410a440d8066103234ec5b324890f261e4869ca3070b1c9ad40c381864bb20adc15b2565458e0f892daa2bb07cc95351598e6e46d26a4c02b1a9132c612c8cb0993300dc64c514f873a4e52865c1f9258143060f392dc9fc707e498a486d83d24b622c4c72b0b110fae1f5886c90bf080c42f47e78e4a1f9a1dcc10707713f862bd91589e07403c14c8fe89cbf178c2e585cd1fc63f8420d844f1fb138c624580c103e2218c94280de9bb30adc4644dc7877605841c74dc3808a49c26e0cdf304b609a46fc4dbf811217bc1414db989a20ff26dbc51d087d36d634493429b4f15746d34db38ce60c3a6d6c09701261b8a6d5c583269211d26d3c4a71b4d36a639086092696397a6d3c1630a5536960fc85869b3b1c1437f866d1611366e0e681c50351019603281de842f099c136938681df03bc10b422b8b9a08aa6cccf3905e242026cbd07b05e23cb24f6d08d05e23d12459c9ed012122c645888b30b59363e0f381f103da)) (q (ReplayFast.packedGroup 6 0x218a40dc81b0fb938969f48af29bd737ac1788e24a117422c1788f42a3d3042c0a64f1b9bda0bc47134ae78a1a2aa23decb5d143614245ab478189fe2e723bcc6ff0dee1b6a0c3c187036606223bac7150f021e0c42c886723f61b2437594308ee71bfc37b85310db11b9e019821482e700b43ba8ae704ba091c12f825b057218d4922859b0dee1c144cc8b8d0aee030437383e323b246d41c88ba9038a07dc2478a2d154e2d7c0858aef02e62ec45b483ab064e317478d46e78eea2b9c12e824704b61ef45538b5f248a266415c8635171a1b9c5d4877307ba4e92373c0c10aee1b9a3b9c0c10aee47745d486e7891e28b4085817316d20d6ca04417383ca0f0c097814d0ee61de43bb87c10e8e1d8c412831101be1b9c0b985828f7b097412d92450dee49043a58b5f145a2dcc1c889990dee07ac8f487bd175e468c2858b948f7b0d6c9cd8b69172a04bc169810f0f7a05328f4cba915ef4ca4a04477595ce0ae431a92450dee1c149aa877523b21a5ca174775858a091c4c392ed04ba096c1078f2f285a1dd44c4835b285e4cfc28289930a164c9c8c3899109aa170a3bac39103c6042c097814d0ee61dd43e0884506164e3418882d313261bac4c583ab15ee47a429885410aa226544c884a7273950b69768f2f03c60b144c3810b131e1bfc37b91dd0db6265ca178af7091a21b41ad882513121ddc097814ca6ab2b9c92282c50dee07dc8da874b04ba091c2cd8f2f26aa50b499f850b23462642a16c98713160d6c9cd898905be2644169810f1c4e3f249148f14a6ab265c994850d267d49f63238eda95db2bd42838aec95df07942a5886d2376209441180d50eee1dfc9aa4ae7857218d492286f715de0f8c8ec91b503c207dc571897515e62a440568ae695df2bcc93e8aee9b53152c6d44aefa5da2b8c92287051406042c994836515ea4e2c57a8a030a0a2bbc09f940f024a4c9c26b84f4a68f1434578527d95e649f492283af07ba0e4437b942d03464d1c9338af0a68f280c1e79346a85b491493e83af14062b8c1ee83910dee50b4a078a03021e468c576542d879e2bc49a3d3290a1a4d1a93ec2b90c6a491437f86f70c3a1c148ee83e724821b6c0f081c512ea2bac579942d15e2280c5488af701821c842a585031b562bbc20284f695cf0e4437f86f712ea50b45788a03021646ec57b83ab0db22b9c298927ca8672184360527d82a649f28ddc54b10da46ec0c454318c821a42a17c2c51e5e4b6c99f542d92ea124457552eda5da2a4215cc2b915e6266415b8b48a48b4b645799245133131966368a8b04d3140c632424f84d2093c7a9542ba85650b44aa833512ad50b61a0834d136550ae4e38b610666258a759c6411d6530966128b6117e60d045274c25984a0d3419a8a58984b30941998a8aa85329a41a68c3aa84f42e4857864121592c5e1aa8a68961f284c58b8339161d509602b822aa84715549935421813202d2a0fcf931ce6113c7cc541d84ea4482a0dc4ab00454fdea0d8a8b18b214246364df980d608fa6f7cdef04a637e27f8c0671fe135a606293f68f3f17346b4879f0bc527664ec848713d5506ea0d8a870a0e29e2a0dc50d0a163152a0ccc170a1a293a17dc1cf05f60aaaa0bc955137e50562868b60a827449c3209128a8231904878540f9e8a19047a354098a1a2eba7e6c6f70e0a1a52016cfcd005a5022a06c35f281728b4a03d407175d50269948baf145a142c5ca83ff0b85501e2869405a3962ea2a01c37d06554f5600793d4a8034d249bf834d10ed4ffe1a68ae2a7fb4cdc9e593f1045e0ccc1a28b64a7db265c1628af0a7d74a6c9a18a2b27b3140451353438a1a14145cd52bd81b612244c7529b945e2eac928c503173d48ae15f921da5b6254284dc0b7034a4c9a15cd22b05720b144c247f980824d0a3d1c7a30ff2467a7f8c31904813f360168db89e4f11542394db99e4e19146dc4f27a43a3eba6dcc6411f3d21de4a882bf14310e0651082bd14310bee1c0809f2579086e1c08292805b21dc37b8705253600b417d821b0d2a47645e2d3e1175d086e793827504360d644cc8db9145a2f149a181471e893c9e579821d007a3c9c4cc8e4700ea28b217dc02d25361bdc3828b8316be0bec34a8baf068e42ea17dc02d10ee3f3494d85c126520da413a821b05f628b2793cf2713310bee5d7832d1706266417d8f2781b6394217dc99905762d2431a83910e3e07b41eb87e30eca0bec6dccee701aa394217dc999171a03042cc80a726863c9c06f402da5363f342e088770dee1c14322802d0d2a36e48ec91b5038a07dc7f8821b24a24f6417d8951057e28648568335262a287217dc34d213602dc17d53d994364f5e2868b5ca4a32d849bf8a2f1552042c9288333262a2daa928d09b1e364d0c17d4ff1843a479499f8047007a4f6472893eb12ea25444b3834b02163c6a797c951058a280a6dcc02d1f9a191494d8db91e5e286c856834714413cbe797834d0c8a42b2797c7050dee1a5432293d7215936e638286f70d2a191451787050dee1a545b08b85068a42b263fc2c314410bee2338eb2805b3f3494d8877005a0bea1bfc70d0e160b8416f837f01fa077a016d3ed04ea39449f6821b04de0914797895101aa3b9c9a185af24a23fc47a2802d00a231fc6dc4f2f865a0f749f6835f06b24f3410d86450dee) (ReplayFast.packedGroup 6 0x377e13c822f1bbd382e3e283109bbf0d8c13e4d978a1a2882660d33718eb26649528b8294ab38949f48b83056a2d22504c5bd084923d62818c4e80f301e4451485fa2ea0502426c70d0e161c14195838303bd2106a048ba8903f151c5cc47c98a1214345cb40058b3e00123c9c02b18e91dee5c0850d17091d4e08081de8c8728243ee46379e0619147f78299202916461a28339169d127e8a48eb51d5211347564281845e0d8a0b9c16d02ca12ea016c02b1a92014c8ce400582e600b4002875313320a0424f859105762e0ca0691d90c1712545d44591969218d4292c48b1719127e516806f0dee127c31a8b49057602fc5c187c923b20f8c8da8ba903ee2a9c056839103d6037c3af87630efe209c4368bb10ee64f8c5af449f8b32165c31b849f0b32165c31b8297171a28b40f582450b5e149413982a5045e2da42c88eaf0c863ffa2c8c33316bd149603785af0c3a213429291850f261e543d287411b7e397c2f185cd22ee3ed2292c0c101be39f43ae85cd0ffe178c23a883922c233e224fc297145a16bc1228edb224a360c3cb87950f6e1d0416585e30bd20d4c2e690af04e63faa140c02d02e600143a98999041e165c13c827d050218d45a482bb17060d641af8a2d04862ebc00b80630826019c9e085990e1a1c2c0fd932708fe14940ef4281805a05cc002875313322e3424585af005a05cc0028753041e09f413c82250b32165c31b8297045e16441228999065a2e341528b690502210424f8e888b230cb412283cf06be1dea140c0c1052e187440f82150f261e5c3ca87a50f6e1d0416593b505020354727860b0bc602242c8828285030f0c2bb8e8d1dca217c2f185e908e616442e4871f1006201414087c50de20dcc18648a9827e0ca2420d18501aa1e4c70587a51b7d1d4e42088a90ea618d4a1386f70e0a23d434d937e91eb1a34a0047538c6a1d4c23682450b5e09cc47a86450c823fa476c91850f261cfc1de8455220211dc88648f588da16bc7248031042a1e4c39f88f50c8e3fbc1de845b220e106c87d48f588da3fac1de9103083611dc8db475388da0914107859b0b5e165c13e827906b24d24121800f0032104c170842107fe23d409387fb1b9a1d4a47ac3ff024e3c6c4f68cc11b2d22a612285990b5e165c31b829711ea22a43228641109a0a9476c91850f261e946df900e909b16bc76c91850f261e948b08dbf1fd2403c67c91772202443420d884c915323d42cc85970c6e0a5c42083cf048a083c2d78a5504ee0a947248031042a1e4c3cb87950f4a1edc3a082c901b24494a13901101120a0c2c888a894ab0a5c1e782450b5e09cc7248031042a1e5c3db82c901b216bc10a879322c20a5c8928feb284a440c20d8e0d018a0aac8bb91b691eb16642cb8637052e21041e78245041e16bc13c82a51da2190452a87930f2e1e943db8ddf1d1617bc47a4ed18b32165c31b8297079e16bc40f910f042a1e5c3db935b059138362cc929e9bbf0a5c15282c91b7e035470648418dee1c149f8884107fe4ebc349850b273d210699b8635052e09142d78ddf006208543c987a5108219046df845508ce43a48bb9008908316bc1228ddf006208543cd87ef266e18d41f48599091221041fe84c3236e21c488e851d0871377e99b8635052e09142cc85af1c9219046ef8ec70f261e94302844d11ea3b448bb8e8a9c9349f47724e318a160ff26efc215230a00dc7634c7d98fa1e4a52ac215230a00ac6ee48f59b7e217c14193fb1da1207e01580311bbd190e8c291d51b7d0fa65bc82c7131d00160b980050c861bdc1e78a2d133202dc92091db03ee0e445d88e1307d2426c9e047c986be501a3bdca2d13322da45d782cb03d64e0c09787b50f921e543bd8215005600cc0a6464382e600b4002859d0c86020452a8643010200e42cc8597103e23d431b4e0fa6fe382691585ec91eb1bdc386870b016e02d40fb801d012602648da81df08fe0d642078140903f1bdc01c80b7016a07dc6b482732369190e122820f0b2e09f413c83590c86392412146438e1a1c2c37b800f002e018c03380b1248207dc8c5460b9c1e0a9470445ed8c862862002c173005a182c40f8b8313320aec7188999169218d45c680c10aee07c41df8a2d11ea00e403780a7048a16bc30e80b50916025c6b480df044a09cc11787610eba2da43bb87c50ffe04bc19c831108e61d1c0a6830b215a3ffc2e486750bda0dc417880049c63266415d8b490c6a2e344cc82bb169228b401c80b5091635a4139822f215e0ce45b4481fa66e00e405a881f1ad12106878864721f5207e13993fd284d182e0b980a7005a083c13c92bd1706266415d8b490c6a0a9440f849f171a122c809449f8bde2d2431a8b8d0182083c13c822f16d22e0c0f883bf04fa0cb412285af0c3a122c516812f093e1e943c9884104260854305802b074238c224fc57710be0a0c046849e903f266440f8e0f01b6404240fc99917060aec5a48635171a122c40f52bd841e09e412293371c930a5c31a82a51c92443c40f9010a21f191c95e8e4e9c9316642d786450c82391c807802b042a1e4c3d2885f2372443240fc5991c924494015881f0f261e9442f910e94ab00e404a8a5502fd456e8ad80de99f3173c67c542f838a45e2a16c1a51add4d0e9a1929aa74b4e2c57a476f8f6a1dba9aac1e70746)))) (q (q (q (ReplayFast.packedGroup 6 0x194c2d785bf0b7a43cc7d18037042a1e6c3f78e308e9f1d3c4494897890e2722449c6f70e0a25444cb850d0d26266a3dac72503da151c8d493748ee704340c3474f8e9e023c002862b0dee1c143a882bb24e91d4637b87050d262d2a3a7c08f000a18ac215850d085912de2af9294885b286415d8a2088572e04185c2bb168d06064c78487132d023e3ac9015011e266c4a891cb25b5054624a848b17a1023e3da80050eb218a404780db01b2405424a8181061605442458a228617122c5aa4151800a194c30785bd078a18a40a886290dee187405b92e90e9607dc0d291b5264e0d64084418189162e3a0a8c34d1bc23b2c75b82731d06110c14c8ed522ee3a3a088c7c1030104261a6842a811f1ed40028759011e04248e58a2a8213405451786f703e61c7408489f725d21d2c8ed8391143e28c43538547267247ea084d015145e1c740f986291446286c44b8893017e091437f86f70c3a02b42a485831b56208441188270ffe1dfc3b192eb01be10b40888a310c1e054402981090311044602983a52376042608481110e7a1d3c3a8408f8f6a0f1400287590c521bdc30e81eb011e4ba43a591db03ee0e448da8e13065a0d6418584b716aa2d745a88b6316c22d3c2bb87130ce6194c99393ab0c0614c443086c4896f166c37b874b05be1dcc25b8baa8ee71bdc0fb91b5065a476c3a586290c3a1dcc215c42b17591dce2cd86f70e960b7c25bd2e90ca64c9c2df81a31b3110ae3898b8b16e22d9c2bb86a705a604bc67a430b878a15c41858b5116c62d845a786a70e2e151c33984b6861714345ba8bb316d61a9c16987170a8e04bc2c1882510421f140c0c7cf06160a641bc408f8eb21ed405b808f202a2aa428691cb1549023e0028181011e472c5ae408f8dee1c1404791cb20222eaa047c10b03d602fc314859b069a2b4c05691cb17162eb4307842b16ce04bc04792b901bd023e05681eb017e01cc038808e88571bdc382835907c646d472d83ab038a3174193408f8ee623ac477810b0b5e1bfc37b861d011e1df40c4815187221b6a047c673025e15dc1a683c50f821ffc3a39383061e4bac23a808f02a2173c16a842b2355462e307865295a7042c0f583a50e2602b42a981890f06219c36486030ca5060637b8705030214348088b608303042c88e850d15a640540f580bf000a18a437f8b8f015a15248c580df0eba1d7c3ff877f25d6030c0c08427174a053c3e4855b0a59462e0a1814b000a183c2b886ff0dee1b6c1c883ab01a22dd2569c6f70e0a40445d947b5879e1d6412280050c720b2c3da87950c5218ac59f848b15a6194a88ec1eb021602b488e4ad3848a16bc2df85bd1f4643cc01b82148eb300143158ad3056b1d648c5898d056a26128c5c9750eb31d6416082b71679452609f832a95a700145698652a23b0e948dd4e258a1a253a569c597000a18ac2de8e250b7e18a42cc86f715a61d2c147914906fe44748c58487131d462e15b848f167d45264ba8ae115d6122c80982991fd9389694e8df9083d2b4e31586290dee1c145698e251ffe143488ed1cb220f265c15b8b469fff254415b8a189c4b02dc4ba8aeb1522122c8834ad38d26167657a899b056e2d2a1bfd12704be3e8a002c37f145a3894569837f000a4054517871b143616fc4a882bf143218d48a48a23143a12443398fff144615dc4a886031456167451891db13ee02dc883c0ad1db9167637b861d181e27dc920874b0722167450f4c0f8a9621b41d2934a95a70dfc7974abf981e2b4c55f4c0f821604346074ad3821e2b4a7ffcfff23b9440e88192f71529440e085810d16ad0dfe00286171c4a0dfc8ee8feb00092bde5d5834116cd0dfe712837f057240548ea437f86fe2ea457b837f9c4a441c80a837f27ae2d821bfc63524561bdc712918b07ce0e448da832d000a441c80a911d0c0618745d58b6717161c6c339857706fe1d2c8ed8b71175a167635393ab28650dfe4cb81eb0c6a2e2c2bb8b67025e0e442df859f0b3a166c37f9103154a07340ea810b06fe03449a18b71071e0a9414382790106186a915d11d1c4a441c80a86f723160f9c8da832d0a1a498a8c5ce25220e405488e81e1038a07dc8c591028d530f0c35451038e0a2eac5b38b8b132e2a941e1812f0aee03049a1850b09ee13d48818405094e35dc5d0880902aa1e1a8c5c721220e462c887c499221d462e71281f7038a078480a861d0e0a14344cd8aa9171e03049a187c909ee13d42538405174a14dc6d551078dee1c143499106a23b389488e918b23ab21049bf850d201d462e0028e25223a16fc8a49107108145261ac822f04ed447637b870506b61a52883d33f220e4d1a887c48d131d441e16292daa20714345c951019b32191c4f6c9ed1f6136666cc8fa2964f140c5934f1b9e3637f284dc06108fd405637b870520230d7c34a500f932e0afc5a34fff8c2e3fae36b932699f31e8c67c4fb58a1a2cba744c1c30a55389671280050dee1c145168693175e14342858ba91d122e52768c56109cd3a2672f86169c4b1bdc3828693273e4fc40028e251d12185a745c36304ed3a2637b850b275e397e2b085849c4b1bdc3828e251a561a4c9f88e498a1a4e7a712d3f10dee1c145c0850d27e537de712826b04be37da723c12f1b6538967cf825d1c8d1f9e2a487e69c1b1c943f3d1a90fcd) (ReplayFast.packedGroup 6 0x2a9a577cca3083923ee1998b648eeb030c40387e2800b4ca400246a98e2e151c6d544b1a5ce09f21bac1e7073e0f5a084c4b10cd90016002837511f610b2002c375000a23ec27c4005821223ec5778775000a158437b8584800b001431286a88eeb1dd41ba8c74971f2d542148b5a967f2de42148b7e95df23ec1ba850b15a72dec5a082bb132123ee8e581088f0b060c3c291fa91e3156c8d6489988a64baa3a8c751278a2a523a8c39f07262a623a5c38924260e2a354c6190ca516762438b5482130dd4084811189f20444216c42d12a113e67478b848223143421541098eea0dd400286f7235204242ce8baf11f223ec4cd8a2f17562c2408891b503ee1aa45b08b6b145e0ccc27c46a99ea64942088c775175e18a45c78bab145e0dd45a586ff0dee1874196835916d62d8409784f923b649043a58bb307222dd438b86a705a64cf40888b9f1042369c69a8ba489f328bc5b5812f16c22eac3ba8baf0c522e3c2478571167e2aa40688b7509f20e441d58aef176513e637b83e70386071427c40d18732034227cca2f0dfe1c141c581b109ea4d0a084d1a906ea13e44cb8a2b1c62042437b91b5038a1dd45d4800511da23c458487050a0a1aa45cd410986ea2d1c1e28775175218a451586f70c3a0d645ae875123b61d2c084475186b22d9c515812f16ba0cb43ba8ba90c522e2c2bb800511da23c45848aa502161d441c880d116e20eac5698bac8ea328ac37b870507ce0714354934289f346a427c86f7236a07143ba80050e0a1434516889511322c242808a270d5312a427a44f9a35213e43a886f724820e443a591db065a1c742b883750dfe18742868fff1462287c1ac86a7143a4cf43398a270d5221fe6d38a2889f346a4286871d0ae21dd41ba8005145a254450c8895113227dc31481f3017e2c24511848f27b212a427c88210a92160a27cc3c50c3a1c143ff92af10fe10143a3812d09f13ffe7ff8a029dab090c13d4e4982a60e648f04e0f881e13c26bec209041a0c92695ca5b230d2d16015919d1a9121de2f986148eeb18e41ba9337057240541ba937f0eea35f2434c40f1fd11dd643483750dee4cdc8ec934923ba0e4419681fb10ee468c695858b03c6042c29885610aaa4d643ba818302aa2d1415f89949afb0dd470746318c6235f247bc2bf167521a61ba863905724cdc43b886911ee11c4284900e9a572a4c15f896691ef0dd443488770a164dfa434cb41057e26421bac62b06ea00146958a2d0c561bdc38292b50c5639245d488f311ee47d49f386f70e0a12a44344e49a65218aca044d2b8c560dd45ca93290c560dd4516862b06ea2bde2858bae91c32a9c1d18bb086eb4ca41ba4869a85e13d2319c3a5153511c60fd8e1287d34fd4993437591c24fc4470939f000a18cc31788690c6a0fa41ba850b0a0a4ebc37b8489234602dc9cf871b0c3a1c143ac93cb15ee26344c9896703da3fa4254839f080a13d41eb81c50fc6162c403855508e12bde1638b7d15363d4c05683631d5d23868e5837488e335dc2388429132921fe37f861d0376053c0aa84731452109c258852e900b08bc1ae88a886eb20141ba8d2b17012016402837527e121a643f82c711be23842d64805a652201242ec3f907ea13c2402c3751c91200610683f90cd616b23e4c1c525150dd637b8ed50e0a40441ba87c9268628aa3e4c37525360dd428693d88f0f0d6443486f1845e21721baced5202a0dd43828ed524561bdc315800524c628bc5d587c9095213d40e291b507ce0cb49e643758c6a145434683748a2b443c5c58491132d0dd60028ed524c61c149158635231614545158b8b16ce2bdc4cb8673025e0f0c2bb871b0dfe1bdc30e80c103d635dc4018801101220143e28859108a1e1c3788db3029e0dd41688b710e960e2c1d58aa507222eb40aa869117421904258852b0a621b2228ad18b000a3b549318705245618d42b8871b0c3a1c1493e84a909ea04b40e6850d144628744a883c30ce607cc0608d771b56202440285310f0e1bc48d685151451462e00292630e0a101494f8fe923162e4a94fc405000a498c3828fe924fb462c3e48a24a4c718bc319927d24c64a7647c88fb0b5949f647688f10b59498e93191f524eb143444a52638a1a2262915c359263147568c383669dab18ac76a9244a377140c5be4c6398c6441a881d1031436289408989f6a357142451651a9a20e462c51785091755462e28585071455441e51287c917253b568e586f70e0a1a4c76a4f2f8a062e7276ac62b1e5e3b5243fc87f10fa16b2797c62b1e5e14346e04fe9895213c27a9c4a9230d3cbe7978a2c9dab4fb45d44dc1a67e2eba133cdc104ce37ca747c99b05762d2a215c42b132d3a0e00782429cb7033c0ef47e783ea0e7c3f34e31a20e2bc2703c34516c133d61d686da969f026c148415b82b64bd40614b3f82162b9a4e4c25f048e381a449c71326ea0e843214759a60e0d4c1a38a1a8ea3143450d474f8e9e3e7c1238fe88e9f097c1298f50811f09ac128825d1ea500163a88005011e462c4ce408f8ea200140478951131a1d3c4c3871926ea0e843ee88450ca6180c36485310aa64b544b34751800a1d6404782450c5610b44e482bb000a18ac3a880050c5618a415d8893167d2726002862b011e1d64216824513924ca45c249c9800a18a45bc88938916)) (q (ReplayFast.packedGroup 6 0x45940ea8482a80307c403a82c1272f4e5c07253fd858e4cfa9fdc62927e71cd432b53ed8dfa358a9f4c7270db13d26207936a89ef19f427b407f8e6e44da03ec07f000201f24d2c7310b0921be83584cd20991d263a489a4849321bc124826304ae3d229f1c5d50e212f1e13a91e297732ee45e353d98e62162a9ebd3a9004648d402f82b09f97091c12d8fcaa79b082415953cb83e248ea9e2c1f107b14f069cb80e2a6874f2c5af4fb793222dec1638b9496df2dec5ab839316dd350e9a1906a90df40ac7db8f608f87261c5af82c515c51ee65a887b916c506d61d087191a864dd20d9c1b503661f0a187c7df0fb61f143e7886f061d4ed62b386e0a75f1bfc37986509a5734ac8c453ab8de61bf4349539fa1be40da9afc73122f14b86397865680f3014c32085b104d601e2239c1bb08e5450e07e9142a3430afc8d04e4d8b7639326ffc1a11bfd2f560f58bd4900b19fc4024e478682391a7f4c6811fd112de35784b691531a244544df98bb237e28dbc3ad26bd3efe24b92e084933efc1248f6a9f6f09347db4ed3a36e3b4c22c8461088e3b029acd359273e11642308ea8a73f3abc2339096a6b342bc84e845b1d690fde31a83f726b2484a9c3c46508ae3aba49fc68f20dd22c6458893f117122c645888b50a0a24ea458c50d11614e1622b844520852e465128b930a062e429bfd04d09a23c429adc4fb0a12289a875c5fb08713b4e769844908b643aa769cec908863b4a9acc01f23e94cf63a7933c964b2cc459285051421489691284d109863cea47ac8f518a94d2e0e6852a9d9b112c7664c538a7e15246294e6d9cde110c73653499d3a093473b5339a67240f29a3c45f08ca41129a1cf1109a6413299ecf6720c209347de53399ec609347dc529f86a22a2247ac8f514f249f627d8a8091eb142447a5265964e37c699e8c38964f1c84932864a811f023c6f84a0f964e28542808a0e964f143459351f3a3e64cfa324c7210c92160a935cae914060d4c57a4f6d9c3e09947b6523ba51247ce93593389fa71314267912a9bdf48ec6694cc78b7a21da4e4c299198d023e04789c91bdd3e9e91284c31f4d310e2818c429f0f22dc49e850312853d362da91349c9b16dc2d98fae9c8716d42dc85bb21f5174e2e9823e998f09646634e3b9bda390c2658e4c9bff010426b81289be338ec70e8dff1be138ee71d91f31e9138ee132824b1f7d380e70e82631be137fe132824d1bfd37d67a68e3b1bea09347014f4d9fa63e1c12c8f4c9fa7092c1328fd2906f1c8441b4acba1fe130c897466b8cd64a7a4ffc9ff24fa2b2a99fc72307b54cf6618850514cd4ce6391864a9e2f051c78b49ffa4fa07b40f389fea633041427145198d4a05542a08518a537034c2b6526d82ce4a6a321c3a10c860dd2851c44f214538d671a80d51d6d300e29a8c3290a7151c2c147c38f8636ca3eac3c10ce60cd416988530f961f544eacdb310df06e41bd47d18ab61b62377c1f30ddd040e601810310de11a423290ea8ddf02b42a4926c8c87154c321422d93aa0e944da405780ae08b2068c10b025e0d04169815301a2391c37787c38fa21f0a983c5610db92b361cc839b15994bde2ac9294a5eb1dc441f4785874a1e120c4c10b03114bb613e831904f1311e2458c46a5ab0d641f152bd8c8e191489a49cb85f23ce23a4c749139630aa5eac1ed03c625b24e5c2bb17a926964e589df057a26925e1cbcf176a0e6c5e146bf908a1afa3f3c7250fcd456e8ad8582a57314344aa52b5881e36d2952c50513994a7e08284ba986f155c36c49d3986e4e1c4e9834d12b130de5b089b506a62552619c7171b552f262b192d492e725cc1d083a312d525ce4b9839f1385221e44682bd110d2f1e5e3899e97732ee416382bf17692f1e4e082bd136927365e389cd134d27ae5e489ea978f2f1c15f82bb18652f2661b82c717912f1e5e382c717b127ae95289ea939b273415e89e6986f30dc15d8be2a41f4a7c9078c3b05762fa2907cde3241d4a7e94f89f087030e0495a4bc9857e2f2295aca6912c20aec51f52af947a2a1c15f895ea54b26ac15e89cea53f378c4e948698e0a21a43185251a3f62f942818bdaa3f714342828bd6a10b03ec26e4fa9802a007c05947538e1a1c2c07e87529e7b3cf47d482f1210934d639183d698db09d4138832898cb1c7c1eb4bbba1020bb47d1426998ca09a469a8a8684d314342828c6081d347ec0748bbb1a6a4942074d1fb18da09a407451fba3f62eec928850114c60af451d4bbb8a1a14145dd51fb98da03a428191faa1a7174420c50d1a1a6190486851c78c12471a94dd29b0a5d4a663049298a53714b4257856ea51712ac27a527d83ea07a40f789fca4c7138c2b5406d8036005c0078235027601b292ac2ef20e549465438a67057a28f242ec85d27092b161c9839f07422b12565ca6703c62b2a8fdcbdb057a30d25ddd1fb17ad06261cf8375260a0622556caad07462eea915c39f07422ada909c5fb087931b66368c39057a2f928fdcc61057a30c204ac0950126077a4bdc495090e25ea8f0c04501614676169933091631404458518b81f604828bdc6250c31443e1fc941aa02b073c1c75011825a0caa3c2c6a50a8205543c24fff8a1a2be2747c561264d38c6021917a9a6b140454048758a9221d2651c20b0412083492a4b9fa5da) (ReplayFast.packedGroup 6 0x106c7bf824500c249347314f7f9efe3d3c1298f909eff097c1238fda9ce3122c6144e638e9e116c73182531ce12c6e2458b1a9c4b38944bf4f4b9f963d2c1298f7e9a7734ec3294fcb84be3f2a8e3c6f50e0a195a8d2ccf7051e026c1584435886a45b2102c5bb0409459e95c9167239650628b3c2c50a1a281a869c62921a5453e3989438a2931c9c9f686daa14719f427a5083892e4d3a7cbc0050ca13b8e34491489d5f40741788f108c7718ec7ca4e8b8a3a19aa67dc5cd19f539262d88641288536fe0288dbe86f30de491b4dbf84aa4f4a03cc02700f1148e2fe8523087d333e667925d087536ce23090809aa7147425d4c8d991a0bc417c9076991b3c841768f1498fb08bc158474d825e1d347234c5183ca02b48e64b2f86720af48f9402d84ca00b2561c2991b7d2ae655c8ac5159a2b0a58bc57d25dd27a638a89e8950b153c7244a7d8c122c9a493c4e71b6e138a0dbc13f0d124624195822f06d1039e01d944681c303840db80e69187124c8e34863899e3c42430c861150e12245384861890e354a42fc71902aa1504646482f8d0620561b483288a37160c985851a902311348b344ed89da10823fac73707c51bbe24a86ee8fa70eac1f347cf8c564b3a3e5c39b00b11f1e1ad867f0d351eb63d68ee91d96116476e47bb8f76495c7cb47bb8892116c7c647ad8f5a116c23391288f5b43fc23090f28f231e4422d846722491e4687d846121dd1e3e2fb843e8ed7217c0ef47698b52167c30c473d8e7a3aa475784431d591cf639e90970892425239ec45b2145198621d8ed28c7741e41788f2a8c2316dc2d991348b8f0d4458b450f95160d3c61d44fd8a1e13f42858a848a1f31442828a7c88134dec5d743ef8b52167c308437b84164f321bcd18722a90c3e33f8326861b0fec438845b08ae3b8a17fd17505fb00ec09341bd83da07c44af407981aa01e20dcc4eb277506ce249943e82b33c54265908282af16f49e4413398fa085202cc33505a619cc3538713061e1f3c0d987bb10ae218443182ff05fa1a4436186c1006607fc26785b10a6204cc3e9914f234a0dec1bc81bb037206f40ab81590bde36cc3ea87c70f9618ec2e381bf04ca09341f781150ed21dac40a85470a1e0c343c8873d0cc213ac02c43ef8a1a141418683ef0fee1fd43a18409105d0c36477932706190fbe1f788110f1e1026251866087df1eb4006828300b2188c204430d91864b3449341bf80660fba099c6a70e260b4c19a87cf10c21b0430186c30a6219cc42b86910b621eec17f82fd00660c3c0d9886306061a343e2830d1c8e36cc12685cd037e04cc3ea861d0c764bd45978e8b14ce27545434e8b844a083c9938e8a965f2cbc9938a0aa5eb133c2a5811525ea178a597cb2f162a275639b865083670cd416981b28f9f1f043e789d4a8af19f427854559612195aa29c72b0aae16120b3c16b02cd1fb601c87eca8a319f4399869aa89f1cfc20444318d6616b4218852ca89705b435c838a83130d140c454078cfa45929dbc41d276e108a9e8c97f092e2cba964c6f70dea501a72fc6f708f93726024840282cf059c011475b80221d6a21bc4a71fd24de427986fd0d0a073430d85ad086e14ba6e2c4f309e2075438284829b774b241eb4daf8e56397a359c6b30d6e16b26c9c62922d93616050843e9ae31ca432a4d3b8c321ca4682c0050cad16862d0861499c718a49d34cbd8e5e506a64dc731283524ee2ac8da490270684951480b89ae486a3f6c0990045104e04b8022817302e467185730aea104c6b8803508b6115c22c8443197a36ec6e48d930bee4f3c6d780f10996128c3a187ed07fa16ec9e38d04882724ec64d80b919c6104c6d785750ae2051c262850f2896202c4094413882616642de8dc908c211742238cbd1b764f3c6c944139b8a0fcc69d8d85197a011420184d51b7611742228dc91b2617dc8d791b9013212bc25384129b0b1184224845f1b92364c6dd85f709aa36dc0088402927737141f980b919c600fc9e884031b0a36bc26a8dbb08be11742228cbd1b92364c04c85f7235e46e425784a71a76104e2ba857101663694630893b08254f466e280b919c616642de8dc908c211742238cbd1b76364c9e78daf1b0b106c6c284c527a20744a25544d812602648b653d18aee15d49e8440d84c61032a25c5730aea03c42514d3b8c8e34eaa23c0fb00453f8639a858488274c3401140b9882602e46c94413a89635c42238445289902e6a288cbd289635c402483f30aea15c404c8fe1288e36ec22e8dc918be334c2078413017204749bb944ea88f514465e944b1ae20124a235451a89635c4230845f289b37246b38dba9fc3512c6b8804907e615d42b88099289a06840c58dbb08ba37242de8c5f235e17dc669811d09b23f8429593770c221bf498684f1289f24ec011544da89635c402480b8a897116c22b8443197a36ec6c994498082511e0d09270a88b1e94046828502ae1cf2a21c68f0bd1510639683e2a87f1c842c14e0d83ea38329f7d3ef000a1992a1ec3cb0cfe1c42a1dc62b25c1333e0518ccea87319f434a5437802a007c05a5139a272090a1fcc3f9095648d2a1ac66505bd1dbe06286e285971dbc1655433823a047c91a54318c46089c435542f8cf619e42d654258c3e1244325539783e24e5aa0dc67d0d25503633e9407881e))) (q (q (ReplayFast.packedGroup 6 0x12fc14a4d53a1de191487d4c25a84e2d844cd8a2f057e0ccc5a5878716d52f6e8e58653175e194c9f0422980c22b0c8aa822917831ccc3e342298ca6472c2098bc5007603ac6dc9427281e096c17b8149140d03aea0e803d040e01846db8271000603ac5e0942704521a645224229a84e007432983f5115208a495880f90baa503c20c814925860e025e0c0eb1b6e09c4001801d283a00f4103865300c20fd45e08bdb11524ac42ea84192586308e90792a507012f6e6db86531782309407582710006308c5ed86f50e0a354c15881c722f24f846594d53978203ac6db827100060074a0e803d0ca6106c90783810a1a27ac8e780b326b1308e6598c21a7ce28b25edc13909ea12ac6598a2d0a163eda5e0d41d0d31204e527832f14d103aea0e8699283a36dc13880eb2396194c134841b283a36dc138800301d62f048e5801d0ca64fdc25584e309ba204c9ac4bc1a396194c5e08bdb182e3dfc19987330f8e308a5edc6530a1a140c5ed8f7f16c12f6e39987c70d3619f4609833318412f063298a4f0d323dfa075c699284e472c6a98b6101d61e1c517833316d503ae5e088a917b60afc0754bc196c250ac15f8a4106662f026dbc03d0825354ea13868f25824e02582c2c1160932ce5c29395175d309e79084d1218d306e96191768ef71dec5104c11a2ee3b4a5f9c3a5184d2c9686f90d0941f283c5924afb95fa0afc4c14ac3800618de00980848827018404242838e5a32ca114c021003a004c955408797e629641a28c1a801713447a340038006002c22c86370016191c11480030b661d3c03083f505063d542e685e3107220f48b087ef08b639cc0438f5f0532001c221845707fa3e647d584c30fda02647d285a91b6d0a0e31b800b000616cc3a780371fe6173466488a6801708a431b8003225216cc3a7841b0c820a0c7a885cd0bc620e43d2916100163d740438cb4850719042d98037042a1e543a085e30b9a3fb2114c22900061164141430d8baa19f420c42839fda18dc114864107ea0184103803d0046000c2d9874f0b9a178c41c87a522c2002c809841b010e3a1a114d12907ea018410380030452116c74087ed08863f92114c6370c8e0fd40308207007a008c00186530e9e106c22d82290fda025c32385b30b9a178c41e87ef107245842218457201a445414c800707fa130c26891131bfe3cc2114c5b30b9a178c41e87ef10724584769830d0146027474682ab05322bec003827507fa3ad425f84c304523b7c7458ea4800718dc20d806107ea000c7ee90f10b9a104c805820b010e3b2440682831f25203645392e31b05104e31b841b00063f742e690f10e9e0a642098f931c86229c41c883f22c21e7400382148827106c0018fdd053218dc87886470ca61d3c1fa8207007a104c76480d91dca26b2209c3f500c2081c01e80230836194c6b48afb04ea4274347869917d10a0e01e8e870045021e105806107ea00e420940038006106c141820b010e3e3c40688ff888e3e32141c74f0c6e190400188ff0b6217342f188390f4a4584005841b010e3d6a005c2990bde08ac0058282901b106c7c7806107ea1fb47cd40878c6e1d3c32085b1000623fc2e685e310721e9420d806107ea081c01e8023010e2b0c3f68097101a30442238f4f1cf530468728c11200d2b0e32085b10b9a178c41c87a51aa63b0c5618e87200d354e0438d531d0f028c7694d538c8216c42e685e310721e946a984611d0e3d3e14c82829aa717bc2308e8691ff106c03083f51fb23d3c10384471fae1fb447f40038c6e19042d8874f0836000c10a87950e82178c2e68fde80070fd4030841b0e9e18dc6a980390c8216c43298f911fb2173447985e3004620e404b87a5200e0a640014f9187ea018420d874f0c6e354c32086531f2223cc3f684471fad3e46320865308361734453883922c2001c223829911e639ee01c806107ea1fb401180972009354e2d88d531b06085473d8ec3004a1734453883922c2001c22382991d824bd47434d538c8216c43ca87410bc617347ec88ff88c239ea31bc41b0f22106c31b8e430e9e01841fa80391f22008c6a987450416194c87790fb11fe191492e888d1db3122c4984d538416194c6a982ad05561bdc0e391791db243bc87d86451e07223424a89429db316ac2cf83f71db1354e2d5820b11fe3b646a984591e06235a6a9c4bf098613348968d53226123fe105865321de3f6c87d90090c8a0a6447f4f9181323b6473190ee9db33b647c88443222d3b66892844d2219398e7c890fa8c6f0fd47318207007a3b941fa8061040e00f4011841b1f5e3b6431b865305724cdc13a91cb14322d1c286869916953ebe05180971da53b9691a800505613b661fa8061040e00f40118653083626640028791012e35a404c8093169245b415d8f03171a2e0c24794048f231e447728ec78f223b1c76c4f9188b243a27bfcc25115209a48e59429068a0d1c5174ec78f2211647634e6388363e447cf84591f5d1d3e20d8e63259a1d3c7bf845925dd4bd610580a300450bf607d82fca5df4bbc129825f1ea94bbe7d782471fdd4b361229120a1d3111c8744e63848a349c73152b98e5e495e9948656a39b15bc2b6851d09c52f6e5ed8be50a0629028d2d26d0ad939fe2fc91a49cc7106c7bf874f048a018422d8e6304be091c9268e7e9cc7) (ReplayFast.packedGroup 6 0x41626a3cd8f07a527ae3918d468c1727ac3054e5b8dfe1b72726c67f06512046834881120a9389637e86dc95772aec86690c50896436a700c35303da4ff2590c487164136de2b384e4940b0ea45024dab86920d545b04473900e1f64244842908e64a4235fc6bf1045337e16188729997427c26190b2996b0d7c13b4c7f8e460af43264c7587464d4c982937498a31ccc9204c01892e3142123c25d048e38020c1c1e702aa060a361c6a50e321b0a5fdc67f06192f6e33f8324966f1a645b04a0582c20e1a500ca051401173e39983e2842b16ec10a40578b9e015a59ac6fd0db509261278248964314cc0ad43f58346138a1f9c3f307ea107253ec3a914f92c160f5807519bd2c0638d80c10922187c16285e124b52bee0fb8e128f1304bc1e1878926a52b3e169874c958b02b42894ac3839a07140d54a818c5211f2242c0cd090929f689f924094e7124c53e4a17a2aa4b0a509d1ff283d0b0654d82c112cd28161d18ab894032ae45628bfa939b42c47d182f321a925de6468ef505de3dd24b0c6d10d961c4247fd29b0add1f4e366876c8f8f2dc43e58b668d8b0e5c362474f8a6615242a18ace86f34aa42b6430d8e621a6a127cfcb049e3d2a001c003061a1cbc682430d8572000c4e6837900c24b0c1868d628be717cc2fa87108007000c1bc874f0f8e001432b873527491f1e5098b35248a472c7da46a9812a396a001c00306f21d3c57d92d923960de43a786a91c4a0afc7ff46a9940a0afc4a74003a5b20de400186a90e5a00143bdc2b1055a071c3e98e7e8d530de496c91cb0e9e1aa459b8b330a1a285a354c37925864b648e586390e9e10143bd898326da2c74598861f018207cc354477b86f24b648e5874f27151d162dd874486f337e43bd9303248a23fc6fc877b2606018404280132452000c69385d923a245549ef841b23961cb43e3896122020de24b0c72d06264fbc1f14379a7ee0de41348689000a1c4247fcdf90ef64c0c8aa88ff23961cb43e38b6112c225da3bdd2290006106c4e68a011bf218ac32b872f0e6a4e945398df90f9e18ac32b872f0e6a180c27385310ef60b044cd895111262672539cdf90f9e2d4c4c382c115c528066fc89cd0c56195c39787352351273630b800291ff23fc4e649eb98fe39ca4e6cc01160a27024bbd1cb22ce305a4b0d167137e0b1458148ff91fe26d41628b0091ff0b0c163897690e347d42d685f90dc519862fb89268c6f2afc5008113149d182e73d8a1286f31b2c273422b8cfe08a6393869a837f358c30b40eb94222cc42858b2081bf12041bc40b3999e1202001c0df045203ac20d822b037e191c31b8245010609cc305866100061e4400e80b28c1709cc9618514837f194c1158229037e037c030803b010a09cc96185258a4a2662059c0b308eb06846d242d793324b745d441bf837e09141158653248a26648e5860a837f08a432981bf04e62bca0dfc22b01be106c0758d53000600740df884105ae3e4c2218f9885af116447f41bf803a21047698c6908ea06fc22c844708ba3f5c79190e70b9a00cc0d282d705f242fa0dfc1bf08861d142688f30837f3f740df8f2888eb11d47314841a586484c763447588b21d142688f428457037c14b82291c9a106c0758d530c6e09141398003108208ac438896121de11d479b496192c23f6479281bf8b9a06fa4b0c0370e8a08543ca87410bc613442e68ef890e33bc47a88f8f1f3e134401a85cd1a060ff2115c01d083601841fa80e71aa608ac7c78fa1196a31a40d084631f3908ae4388839107e45843ce8215000200dc7ec822b21dd21c64388fd927ca43ba438c74509863a1c9f28fe69083354c6dc82950cc21d1426684c317b518de030863700c221040428011000608a42ec8ccb06363fc4329841b248a472c1ad93eb081e3b4c8d480d308752106030924c8cc3354c6dc8295281e11d6268874481bf03ac06f8db908360a541148ec9000600743a78e4d1aa601841fa874509861344266940f01ce2f6c3238e8681bf08a476480030026018404282290ca6106c202806f18ea19845408a3f0702258420780bf23960d7c53992af1516188c24781f30e3a11d46d588090a621d9c06f80a710e11986114866106be472c32988408cc3194c63a82291d92000c4e6866113d604e42868509241e36dc3a446618452194c63a89cd15860d8c1148ec90006103c00e841b1c863a342598c690cc131d611486531eaa0d7c63a4f5589d2194c7ad8f5507013d6e2748505241e3d568e58268958708a476480030ca63d3c561835906ba308a561c2291d922b0a7a7cee31dcb04148c34ec984e637e2114c65304521a647648381241e2ee41a6942718e93b2676480eb04ee08bc34c8229148a3b9420d8c7926b13b9676480eb04ee08bc04186990452393420d806107ea008c0028dad148a4d62764c2290ca64912561c06115853b1e8bb82ac9d4b11647bd4e8d8e62473a409c67d1739021e043881306720ccc6004c618a123182743d12d08b2446a740c2f709a2081273dc961058229a2739c94f14160b1c5094e4d841200840014e438272428a6dbc67d251510d606384349aa7390c7268f9484531a641144c25982e12544e04bdba2521904763911f1bfe446a14acd530c8e5042114c0eb045209148e5841b17b636e4a138e43184a1a3c6a980372352)) (q (ReplayFast.packedGroup 6 0x1648ed820d0416016491788dd1212237a14dc67d1ac5054e0a988bc83c3008400a812082a721f40f091dd053a0ddc0a988db025e22520a9c8df02a60a7412382bb0536079405f83c5041a007c10480150162236c0568ea31cf232b41828572853b237c14d81e5041a0824771829f06f60a742ba88e686f7239c098889486ef0164106820b245e237214fc059041a082c917815311b90a7612382bb017e0f1410682090e8e1f6c9e283d30e3e0cb45ed88f885370a6c14e839511bd0a76106820b00b248bc14d8939122d0a6e8ee81e183c208341058059245e091c104829b11ba22f4476815303d20ddc3378fb906e60a7c14e874d11b60fdc46f888906f623223a6c2d311b10dde106820b00b248bc1bb43f78ae2091c1e2820d04121c9494087e30fb607041fb88308537091c0f0829b041a082c02c922f11ba22f4476815303d215c443e820d0416016491788dd048e0f1410382090576376446f8889196a236c442889483c308341058059245e091c1e2801f002a1d3439683e707c621f405881e1112a237445e88ed017e054c2b888791bb222241af88db110b236456788f890f322f410580ad1d091d36106820b00b248bc10388df12723fe47ac8021002a23641788121110915ce64883d280b30164106820b10f223f43a6857307460e1c0b088bc8e9b091c104820b0e992216123820904163c1477e82991ded21e602c88de8f130834104835d17b51d368208fd50532400a337c247041a08241058ff9202e0a647e245739e6e237a1fbc66f20210e3e9a6858286db0834104874c829f236c0a788fc861314344a1414f91b223e43e588dc80b30164184888911b5016602c814f00b20834103913c829f477c48383e30e660fda02cc8d9041a0084103820b002a01644bb836d02410166184887906be053c1238059057e410202cc20d0042082c00a838f111e01644428e87140a04820a7c8d9114a223412380bf041a082c45288b7129207ac3e5891d02da28141c38941118e053c2b98541074a1e22452c20d0042081c00a92e9024225dc743487990f20c22444c20d04120d6419283230dea07141f2487991761f544a591dd0a1a251a3eac35f0b9d0c2600d801511920214184474d86b62f6a1b6ca0506d90e3e106820b11020e6c1d28885140a21e21bdc01b040e082400a8f631f7202141258e1486ef236446e839911790db646c88fd07362372184c2070412023a123c8d706ee091c44487d5091e388c446424790fa091c46b820d0412082c9d482ab0e0a1bfc0e78ca3071e0c2446788cd06da232a184c8d706ee0c249d487051946082c10482ab038e0dec4868e131142143448a437b91ae091c1bb8309041a4ea437f820b04120aac0e7838f040e0dec48b890305a63f1c7b888ab0a1a41fc2da85cd0bca45c4664437b841a4ea437f820b04120aac0e7838f038e384c1bd83f7a82a22721bdc20d06f60db448f437b841a1434452836d85a6001480d430986ee07cc2b888d707ee0824105837b116a0b1c1b692810e9a4ea415587050c3a02f46518309121d0db646b837b116a0b1c106820b20360db47fb48b59c4623ca1bdc8d706ee0dec106820904164ea487b82ab0dfe405448e47d587ee082410590f712610dee0f983f7041a0b1c1bd927b25021d3448c816d125a14dc29a88c5236e24ca3a6c7e3100e1d9416391571aee0fbe037840508450dee1c8837b11b90dde1f788d707ee24bc12388d11c46250c30f8577041a082410593a90556222c44487050dee1bfc05e81cf038e328c1c7891112360f0c184892307ce384c1c888b5128a241c0f5871b0faa0b4c7fd83770e990c261e1820d0412082c163872303e2406c7fb8fbd06e20c1e1b983070612469a711c209041643da123c8d70412082c87b824692130e4c46c48838cde0caa123c8d707ee3d441238889111a123c4984247841a235c9d486ff0416082415581cf071e1c146518245040e005492380bb12120b14442888311020b4c1238f7092130834446891d122622dc71189089ea3235c12283ef040e082410580151286222c1628889248e02ea7a5c0c1272d388e16980751c4522261f788d707ee3d2c444888a9e970fbc46b83f7093212444974f43a2ba49ec444c48d11113cde1cb88dc927322f41ca88dc86f7083410583870712073c37f837a926b2224495c0ad118921269cd836882070e442d4801f087a16ac010859f002a100c25d81030346489449a892b1272187c4244f31a5ee156437992669cc7122424b888893d30d3ca0043f7819a18d41bd43ef8416082446b82ab2752071c05e86f70c3a43dc96185ab0b3e0fdc1f7858b1cc6158447988bd10fa001447e80ad03ca125c4f44e63802a167c20188d704124b0c10590f7275216ac1fb83ef1f523b4c2cf85a90c290fbe37b859f002a468c20192670dfe4bdc2b283ef286e238c47480050852398a794c54924f53c8e103820919693a1e1068207191b32347c5416d82da3a1a364c1f90ac606a2363c6c90dca1b1a78fc635242525f64c1897d0a0225fa58fd22d163d3be62e685b5049a1792764c5bb0b663daa763cec7270a415422190469d8f414c82f844b2089130626684c121e930161ce8c0482f33aec86781791e3d3a1e106820b0d720e3a73dc1e90a921254056915a9ce714bc29486af0add398e74b904308ce) (q (ReplayFast.packedGroup 6 0x7ac07287610ec61ddc3f083d3121a04bc0a681071b3102e610382090036005400f80bb06e6184c0428277065a1e240378247017e01641c883c50172188c0f584971226249409783d30fbe1f8c3bb876503824ca40a680dd281a05c40878f87118e4e6c49b4623892e22da309ce2106db01641068021040e0054198cf6f1d5e04840cf8ea101ae4192061c89500ea232205dc01b002a3c8c042836d00b2091c10382090c260adc198902f07ba02ec9af80c28c273c8c46445a9857e23ca2d2c62925c1167e0f980e28a6f1c84326436b8c1247ca0f0c541123505b639893a281873c0c24b84931115007e061887d003e14dc24591cb1241007e43e816d01863b640f0887d0186167c00f85a9002a10f4a1b853725062f243b484031da5078643e824705760dac0f080c3004200547d4848b126a22b4090810b1cad0dae43e836b018514de2458495125d078643e81e101850dae24588c483c3122c482416d9cc6030e02c8391048e05b431080c310fa0afc05f836b03c24f2c95084691e850dae0f980bf057e1c8440487ff0ece208442380e30b0611a49a741e190fa05b40f088e324f2030c123872106d6213c9a7845108aa35ea1b5c1f3048e02fc15f80590eca038c1b5893312420ebc495436b83e602fc15f876501c61c84414858308a649e20f0c87d018607cc0b68247057e18842f44103857e18840f985e88187040c1b5887d11c623f406188de820723b41b5824702da21f415f81e10c72007c02c859f0b521ce445e8613087a50dc8d18f3102050dae0f0805906d60ebc45e436b91c621f412380bf02da0afc31080590722237c39193cb25424f143f1880708aa49e20f0c87d03c205b412391a111f907860b681e106d6079412380bf057e02b4071875f0efe237c46c88dd11da2a140fd858911c90dae12380bf00b20e441b541e1848e05b40f0887d017e01641c888fd0756237c1b5c0ad254107860b68247234221f20b6c87d06d616940f0862311da22f40b680590722091c29b88df057649ea311c1e111da16941b588bd0c4605b646e816d11d1188e02c88dd075623f490c88d886d707841b586e910fa091c1038209057623b431188de86d721f40f088ed0b4a236402c836b07620054010801b117a19c44648121112a021408580751bc919c610382090c4732d447c45a580b21b141d788fd0d8a078443e88ed00b20ebc1d488dd11c61a9c38b8571048e0f1410682070412188c39287b3106a16944738ee311b6053c4418cb5119116962d5859f0b5216943388677253a0db446d47258e2e07cc41488528d8b1b140f0887d11be23b4471824700b20e44392919125021f8c403889924f522062a3927a8d8b091c362887d0576237a362c8f300b2081c10481f707520ebc39b86e9236a32d41ac814e83c323cc36281e1003e005405888bd10fa22040568e9891031cd402c824710fa001415d86551fd6237a0f0c6c503c22204460890b12622d8449c91cb120524e638980590722091c056919092631cd492b41e1841a081c0f08d988d8b16a400f843d126221f447188df01864a0c47e40c3848e0aec02c83910e3246449e287e30fba201c42280c325d623a422a845302da1b1446e4931a86e01642cf8015075e1da47699357080523e693a88f889bf2e449ad8a2b09fe2e6a034c4af023a137a032c06900c924b605691b287ab1c541a386c1258e0f52491c5470365247e46b81a88c03028c30082908dbf46bc21f85fd0dbd2476065802290574fb4415491b82aa496440d93548a3705540f4851a923312640f99202922f13c46da868105c124462de85f70c324b1430a44738a7a187c23948718e2a18249a842e584de0b948b547a38aaa162c0e280d28bd3151c53945e7809203ec26c812680af1e8c02b458f8bd2163c2f345f1805217c22e8c5d127c50fce1f98870921f0fcc99a40e787e6039a3f6c3f30fd910c61f984308d670fcc359443787e610da0b3c3f302cd24261f99454920f0fcc9eb490187e650ca46bc3f325f123461f9942e919f0fcc958486987e621a2036c3f300d918c61f98630919b0fcc6ce48cb87e647d245dc3f323ad22d61f9931c91630fcc91e48a587e62c22450c3f323a51ab61f986ac82770fcc09d461b87e6186a011c3f3004516b61f985ac8edf45dc66790eb0edd22764f28b60911f16ac2cf85a90b4a22c2198c33111420d244804331867a0cc444e4257812233fc12b8cec911b19f468444298e2a10a214fc1f1053d1b1638c86c49113188463f4887879e2802442c39112ed217e1d1885e8fa31abc3e84883856e50c210ac037042921e63158c7c881b16d420641bd83ea06f23a6c1f127f91c7e33c8d628dd3376412344358c5a10d2337c0b91b41190e1f98297048e48d22bac7190c8515ce0f9915a81a30e640684429857e3efa0c4c1ed03110fde1328b4486f71c5c6074377892a447214ec54f18a5054e1c98acc825b382c3ef4059825a0164962805902a616a400f843d096e0a7412382090416238c474842920023f3c14c9034825b054c02c91db02590dce123837305760afc4924373910e091a096c29d0cde0ddc12383c5041a0824105887d11e6237c05f8621057e07c439192891fea3ee469087db06e20dcc3a38307106204b444188da860b07c43ae87630f5e1f8443586e9053f0aec1ed429d82a6) (ReplayFast.packedGroup 6 0x507400683b9023619c46de85790afa15ec6408d2924c5014e025800c805f08940ee870b05620034025802f0ce236f40d28cbf00f60034029807908825074645844f190901e603d800d0772046c37c857d0e0e15ec6878c7b1a5209d427181170d26094c3d9405380f600341dc811b05322d04271849b0d8a014c2338275252e372a03bc00d0772046c2be857b1a9e34a490f40538afa15ec6408d29191d00a608d8c811b9632ac03c8d1c801b341c0458c9d0116003437c85790afa1c1c08b869304ca32dc95f8a0e801b02246d8808b001a045c0dc8c9c801b341c01786711b7a1cfc3f4800d27ea02bc25f8c96801b1fdc40b87430ff61d5c3b884eb1a0e07fc1f6808b0ce215e42be857f19ca327407884c5028e00a408a8053001a12942518a7f14de01dc288842f0cba123c38e851a815f00bc08d86711b7a041c9fa84db1a82465c0578cae81d3136c9fa408b81163394017811b0ce236f40d1803b1b0e353a045c6f90e0e1a4c385808b259e03a46d1408b8e161be4045865701d315e42bf886126ba14144eb408b8ebe022c0ee870b05621c2c37c85790afa195c0748d2e811700bc03d870f03ba0aba017c02f1a0e358417c811b1a9e33943388dbd015e09b465f40898ce236f424d8ce710f900be08d802f1aaa353a017c11b1a9e022c0e9804b108600bc0eb8117077236c468c8c9d1ae6487c1f880f104060224392926907d5075ea0e807a83a701ec2bf81d304ea478c93f8d27197e16646e591b910f5074e38081d301160e34025811719a201ec1dc8db1197e346464e8d73243e0fc402193c707d60b946e587e91a1645840eb825915ba196c18182de8117358442181d904fe01ec6928cbf0116507464e408b82ee00bc0458db101e20fc403d872504c209bc6858d3d0402197a130d1e3089e35ca0ecc04300f61c2c0ee915f23ca166413782b11495046e08d82ef05da328208dc11b00f701ec6ae411b8236041c1688767283a076212ac381021e1d220ecc117193a0764122826f1a1634f412a8223197e09840258d7284c303544e4844f1a4909562d785bf0b82372c6b986410f3e0a642268d2483b3478c8f292971ae632fc2338dca8397257c4ae850112c5046e168811b039633920e8c00f2655072e3388dbd0346072c3388dbd0af215ec6bf41cb9a7a1be43838693022e1c2c2bc857d1b96194432082688237222c4218cee8157255c197895880f702ac08b83b910861714685811b03b21c1c0258d730d3a1fc43ab807b246231b4890407b865a224403d8c9c81571e940e880ab00760cb42dd834906860d2c38386f90d2e361c3388dbd0df2072c0d183e514d502ae2dd826118ee095466a86711b7a1e946738cfd06960d2419686f90afa1c1c34b80aa84c3098464e45bb9a0e1e940e886711b7a171419686f90e0e0bcc65b8d6103461a5c44a84bf09b635cc2dd803707fa1fc43ab889f193a226601d8d86912b15e42be8c6283a307446a747a59a0e0bdc67247698f4a32ea2e2c32d0e0e1be434b832d0e0e07641128329065a1be40e58d4484db01040d08d8680f709b4014807b0b8a1da2448cd5d19ca051464e41d185d2341a079c4eb11060744079488f80760482445cd6105da353a441c4eb233d14d65ad8b5d0a6a2d8a43ec57b0afa1d9c6948db090f735cc2268d949013007425e47b38af215f458f8b228f130af491d476980a232da3b3cce50ebf353c1788d068cef169c2cd86148ce319dc68d86708cef1d7c33b85790afa1c1c30b8d6327d51d862de86148ebf1c2c37c86568e4b01440298cb68dd3003c63946c59aca35546a046778cee11742288d8a8cef36442228d9e8ce315ec2bf8d5f238219c46ab867708d232fa33bc531197202bc08384e08ce319c46b68469195d19c623184651971188e25d86ab0db9184e2a388728b4b14cc0d942579166095a2bac01122fd0dce1a3836d8c1215d2198c7190aa60c260568188856f151c70640eb95da03aa103c20714ea140453742078a06311205dc5c125cd02e641c8ca880ff136462f401f922e04e4279401b91b2007c02c820d0042006c1038015010a01fc71080b9066221ea05cc0bb040e092c7b7407f8dd2007e05c801f0b4a01fa123c469209501fe123801f0172343403f8362848f007c05c820d04123b8c89b8735111d05c624a8880829f1c5430490828187506c3798da6817321f4104820d0172053c06189151dc605c4123835923b2223a123c01b040e082400a88d5010a023a0b8c0b9018622e44a48171048e02fc49483450e460db41b940c382e202e4106820901860c2415b8ee306c50ade15b81710b52141449e45a9892e419215bc17101860c2419682b7048e02fc1038209116e22ac38d827900de0dce24b9396861340bc1a3834d11550ade061817101720da415b834d205d030e0a7817101850ade00d820704120054042808f1121030e00d801511b622541a6902f06b202140618e2082e3053c05c824706e60afc15b891311a625241ac88b723b20c220a7c2470b5205c418180b9286e3a8405688bd00b20ebc1d4814e82e30c0c05c837322a20d8c81740bb84123f0a05cc0bb06e6091c05f801b040e082400a861300de021413b832d017205c445b88ab0e464e5a0b8c0b9040e082400d801501760dcc309808504ee0cb43c4806f048e02fc02c8391041a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c74c4a0b85f23c72503c03918e60212469c8d324d528169f58fe92351231e26688c6899f133c79545118a2242c23c2c1e30f092796231905e91e70c9c6be813a864723cc4f2421b8436082419148c1888a442c76b844f21d9111622288c089a7132426990f49403280474f926f1d312806500904508ce418a500c46108b6412a479c8f3069e0d5461c49e5962a2cc41a98a1093af3dec3a29096939340942248e90919f35f446749b594ca29745338a371642297a4d9c34d185925861a3834514f5117e485896108be3aa24aec95d15be15345684979889a42924bbca0f01d6217427a8417221d25be080807892c7408422d8e9092c3242c84c495d8a9e154c62b494f8e3236ea0c3d305030d1a463898690929730145fc415382a62fca4a4d3dd04f1244630d84f486f324441bc84e692371ca467446bf8e2e1afc2c148c192362fd446047598eb23292458c60f0e5222c43568b168cab1ca432a494786a6381a4a2ccc3121124c613b931104f5239e394822501220824473482f905e01ea494cb6312622d4a3dccb770f7124964948a208c6724943198b8692871c7c47147538ea60b724a0c7cb143d24f64688d628b3b16745ae49398a8e2e1a49bd2cf077524d649a8b4a8bdb17b45a549358a1a286219bc34f066e2872218c39d16d90d46208843086870d0c1a88b6092670e54641493187462a52497c6af00f524ae2a38a30925328c41cb8a1e924b0e841cf8aaa9243003c20c481f95d2280c19c8ae481e3024407845438a86207a360c7190d824b1c9ba491ba1da2fd476247f1882a105c3f84917839a029409d4915879604ec011807902020caa486c1671b091eee3dd890d1cd5111622f844508ae3b02488c4e709c60644290856c80ef01dc6f948d39b56234c1a1834b14d5234e4888b60827304e446947fb8d0a1fea1fac56d07ea15a2489cb1d271e2caa488c35506a2291a486c7bb1cd9242e9c390ab08b63ac2482d3491cc9240e0d2927091fb105c01148f98bfe01ea479d29f14cd23b65038a0b068e2852474c54910e5239e11b88e58c1a183c35688a091c71ca430789088fa7089404882430fa618b246fc44108b6110c74b48dd806a3baa18ec31d06c5236e0a4814b1bc914462888f3891b307ac4b848b9917246d210dc1cb064d027e04f821a86fb0a241be81cb065523560fb915891a712ac27948c9947a47ec5f248c7899e3d02462cee5231123062218ece8d2b19f40df45d78bae1a5433f8242917b156c09548b98e5a185a0a0c19902811d9e4bc8333129d09b600b87668433063c04a821904d91e160858784916f48e412148b5916a1082146c28d051e00442cc915e8c6f2afc31b8a78916b34ac91b48b386b209f2456c0f103b922ae30687290c1e1b34450c1cb00f521ee1e682ad0dc6018c43d489fa2aa108a40ac1d51029225663491989123281ca0a8b029117030473d487d8006107243dc0f10481210e044811a803f06c400f44d389a60d2235ac5f50d6a16b2417cb170d0a16b240bc9b512aa0ce44d947fb882a176a3fbc1ef12b10abe1e682af2389042635981088d0f010c66644cb89963b8207fc0ff2411133e26884cf21f1072e34386830b5903b607681ca8fe31acc296c1670a59050663c80b5028202523d9c5fd00f51e965b08a490a1a30323b8c01d19ed1dae73f82ac8ecf00740a0475f81b2036c6f04757892626fa3a4c6cd0da601ea3a1c87705611c060a587008e4b424c34790e08e23186435585ac8e171c2c75d470f8142334a385c0d901aa38e2383c7291f2d1c060a48de68df33c5c71446c5844a024403c813b03b91af613891208d53012c212469d839e071c0d546978cfe358a338c0f903a519962de8618815f2344057465f808a02d232ec82f06cd196e18993dc871b47dc1c646598e5e19567e686568c5b03c412145f3812a02d22f8c0f90045174635e90408b8b3abc7b745bb80b6426a2bfc57f0b762554089894c8b770434087896a8aff256c4dc810b12dd15f635686d88af70bdc7b7457982ce14aa28dc6b30a4d144617b8fa289d700141588cc10e6a1952263c61b09e5074e0e982e0894b0be4788416582d2059401144a3a12e052479244419d2a41142249042885f371c1c443ed850e05a496b86e287d716f41f9408b841e022c12e825f1ca10f961be8a5a8793190c159406780ce018c03c43b9839e46fc8a5862d09050e0626b8d2c86933d0479d84c71e550bfe35883ab0db90bbe04f807885cb079c1a291e881173dbc83782651c41019603c88d7011500360068064855f00342e8427f801a50d2136c00d0d51098600685f2842f00344b041ff801a1daa0efc00d05fd0256006809483bb003489c41d9801a50f20ebc00d0791074e0068664837300349b240ff801a03fa08dc00d1169045e006931a822b00348d840f1801a4842057c00d1141022e0068658811300348ba407b801a1c4203cc00d03bd01de196821704ce380a029c0991222334a017c5f9051e180494740298f2a1d04451400d801a1be42bc857d0e0e27943498b60801b00a40eb800c805301ec006802f0df21c1c08b86931a1632dc1378d0123ca0d941898028805f34f4006802f009600341dc825100a2339408d86f90af215f43838077022e1a4c63185f109c61d5c24d87f107d61b12017c05300ee014c006807b005e) (ReplayFast.packedGroup 6 0x242e9ce81b12895117e22f890b212d1d5e24b8756918f18c423e44cf918e133a4adc9dd12b614144f0489792de125444b496f9ce2273a460ca1501d9111622288c112de26da14ec29d15a1285e1769078910b22146464a0d97322dec1d18a9e940f313c53c850518b125be2328ecc92c7298c2808a6a925f06740c88078849f139c12784e2920f18fc78749058332063c03c40df81be37e247aca2d173a140c5d4487d84b6207e49f8b6081fb03f44b747eb89de1072269c2051ec1000e5038002811302240934349a446134c1a447e986d20d8439887b38cfe1a4a3b3cb5d0a12286a330cb5d282a286a162d3a5058a37022fdca7f11e915ee7978a2c8a4716d46c0452184be1d12246c5fb0871104e1d0901e867b138c27389270a3a356a131d1dd06d1096e2bd902e849f148425e424994b61372123d18d284908862e2889c840f081c74a8247208d081e103846308ca3a7a103d06908ce3a6a0dfcf630e8a40c2042c5cb289e1fa2001c08504b6000c52e8575007e0cf2001c00320c9045e57a93ff1405021643e8a010006349c7b38117204e4114830841d04c60184740808500763c2a08bca010006349c7b382070bee15d40df843d022e411478584d1192e1fac3a085f7087a472c830841d081e0884346835b1df245547de42218cc2318a0dfc87d037e0766469832d0d3106fe001902714020da41b0867f04b606fa001c20704b6076400191e3007e08842ba808500be093c42088ed23b22952110c003007e106c8f181d9040e096c2ba808500be092447691d90442241c0ab94530f1d0ae62fb87608443000c8f181d9083600fc042805f0492016c02e825b11a62a147e68e4d0906283411084910ecd000e12d8413091a000c9b582b8891b076412d896314022b34693848d04c623b48ec869911a51236732845b1ec911de24a8c5488771cb44974413840e096c2ba8cd314021e44323852483b3104c0ec91cb087600fc20d825b010a29cc16b443b882607641ad91cb04b6448447682d7142e4eb420e8003120a116c24641d988260d8433f83cb040e15d43d9935f0e6216140e3881f0a46076423b843a8f670d84209825b05ae2bac3d98a7494e7016c5394aeb80064dac52a4a75940219fc0df47b3883600fc9948a7488270da48e5836504b60b5c08b87b308264ad463147b3883636d4572441384b6081c8e585750cc2280457280031b69045e01d8413022d17ee2fd87b294eb49dc241411794ba0f1c01d888f010a07dc02d811709061bdc9204a73a652120a4e0d111089e3b724dbcec308a64392489c913092e12244db49139382122c60448eda7a2125424989808af715ec78848df800a085a2ddcef90a1f16d466444878e56185a21bc0f92631081e21b9121040e00fc12d8a5d0aea0cf221bd12110fa081e12d8441007e021402f820723962bac53991cb06d2237c12489d311da143c24b81491e15081e28a825b0882106c01f808500be16ec02e801b0b7a081c3468a75090e100c8308e99209e3d9c8298fbd08a63be482f883909aa1cfc441905c840f16f400d8207080636d4279843706ca1354124893f12262cc2575ca5d1ad64ddc4474a73a6521cc434c93ab03b20d824ecca73132121862b384dc88771cc42c29329090610f421d85990aaa4eda28ac86113b2145474f49d988c2111c74b48619d32414c22a90628a2b112482c448790c214544ec8487188d2b96076849704d1121e2438c4285af145416b4207941e09a4103933c95bb3a64829845320bd081e56e8207091217846244add9d3a112482b4acf8dda4b42450c3cb114105de8678ed702ee3cd2566d0491d3a116c8304a17942e4daa543c71b1801207e909852300f50cde19b881e950b017402f8e4d04922c3a287d2a70b8e143a483d02d1d22409c815902323923d8219ec005120e0ae219bc33716ca0cf45104a7f94fe49f45434a7f89fe318253dca2d173a13fc5ca4a758cfa15d442e4a73972612645ca4a7189061bfe38286ff0cda18c2532c03312a504e69f5813923510b165e282c5243912b6256851a941b283458583391625218e431906a891b29948244207891a081a49fc93f205d29be318848294cb3eec1268f648b43165c2d04a5d8026485a4e4c5b504be0b2a08bc9c9031a045a247cb931322123c5c44a4b952a2d8c1ce8b50949340a4748846520410fae00d83ea87e7006c1f9479f83da1e7a438c53d10e101a62ae8068860b0aec182490fa752243a1f6c0c507d90bfe39682fe948f020c040801b004525de307860d003616b2078c22501e11e7e3108b2e8407080ca22465d858e4f2a15ac2590f3d096e2ba9207238e194c69385750036096c15a841b007e16f4042885d00ba4c3402f92b9148e1cd48e5865d12110ad62ba82b5259e18a4909888b800a110215ad2b906d2096e8e386531a4e15d400d825b007e1964042805d00b64c3402f832919a645f412482b523b225da15ac865056a237a12dc6531a4e15d4037888b0e6e47648da92cf03ee18a4909865904b5222e2ba888b0c5218ac90982b50881222e329857527e6195c397841d00c2021401d8a4919a619842078c6284b71cf422087bb04b62bd44ba8af115d62a4438e888a9493234c39e4a47941e03b499e8a15891612549b98a710a0a31024e4c88f01ee045a46fc9c9204d110646f844120a6)) (q (ReplayFast.packedGroup 6 0xda408b48918c2e4a0c0518891278e2214330489198f24f1c33b861705c20b8c9799363199a020c5e445658aca124c24a89988acb265c24b8ba88147185c6128d2323b6028c9228003046b0da453f807715c5028e30b80a30aca309411a92830cc108d630b91b716f645348a391db1a46006c89e8363065608bc11a8cc125a63a844488c5f17e92246750811f023a008c05285f70c2a16f45fa40a38aca451c30b91db184a348c33b8c5d25e6327c051924500060da453f80771121028e33b915301f2317430b8b891a46028c008803b1859028e0518c390cc1028e30080a31176210261cd16d05ae41944e68cc1194e243a2b2c5650c2d30b65e493608f4b08bc4544337866e1e92612c617035e15962b2856723510c7e18f827696ef190c465c8cb0dc52b165bb8b609417282c179c2f31f160bd477a4a0ba126274e5058f8292f325e424a89d28c6310742128061244d176e20890b08b5b152456244118d1e449a11bc1cb0b5a18c411b84110bb5307e8c4889c98330b5c2884c17982e40ba179c2f705e63c82134cae504d12c5e58b909288933ccc2248e60982f3c4417a904096ef28dc1a98a3281fb03f416e47538aa61d4a159c41509e1057e8e29237056502960af80a493ff0f2c18b826084d327fc134870b0c422ddc9324c0f85ae272a2e9c4811bf2174a606c91d0c6245b20f0c49b03c1276e4ed84970916312a4edc9f10912276a262c4c521b112a62e284a9113905ee39586ad260d05e60bd817881af386c06b8e9a93e740cc7dc903901e6405a0dfd339037d04560ca818d022927be4f78493092a27ca604c91d090530160b3852e80cb0f2c09f806491bb325c46e83fc97ff243c7a78bf881db1c2c07682bf04d11fb67d1874521e504ae095829c88ff24743f6847e962711045dd85570f1d256e4ad8497140d28ee1398002922b137415484bc91931d14765406d80da2452006c19300191d4e29f8c6a8e1723249288a3b148105f63858b1282f705ec0be8e5c855342142734211842209fc15487528557190c155494986b225225dbc08f141d2af652d84e4950f417c76b80d51c8928ee280850d147526fe5b08bb7157a305c54389be97f347141584bf5a09a11948354bf39c76035426547c989ce137407d91f0854b1f248bc40af841608cc15280ae97e3120416b4bef84f20d749ee474f9ed214e63a2904c853b1d3c29c829c8ba711fc23e80cb0ba52be651e807515f12f360239312979308bc13c4bbb977649cc82f4bbba68e3a5422b8e98847f090c1ae823e97370fcc5c9c1cf038e069a55cc27906d1252e6fb8f6720c2099470c4887a652190c371409d813a334a09dcb45024e04ec07c832a82a7252c55c888702a5252e443894b157127be4f7849718dd2476063891c9723120c063878e942f1d1450b90c697131bdc72d4a178e8a285a5bdc6f51c492dde6c791f2964337bc68b44c19bea1304590444fa0fa113c7534b65977643525a5c2f91e552d1600893c2965f029430d46678cce4372595c6ad0db919a69a291530cd24dba260c2ed1c4e0994846438989820e2214ec74f0539199e26690c68a9f1bd459544c3a30e318a0b9cd130cd605ca1c4d0f9098644aa0b9c389070e199c0b945398a72153c56b416382c614a2595c6fd0e0a20ba591c66b1a26296a58ecb1d21b92c866fe8fb104b23d5a070c0ad01c12c7e27181b111092c767d682ed2111272e4e590d483a74ca40e988848eaf1d5c61249cb93963e8a2fec5fd237128de5da8bcd069a28da497c92f0add25b60c985f28d6725b4199834d16d514be359852e8677068c5884335866a0cec1a3832f183d132e2658e60866b0cec60c83351859132e2658eca9637265c0568aa496331a3c773433b96c22ff419d8bf0962f3c841759076962b38dc06a8eb88e171c2c06c80db1bad2c4e749903701ae3852432c8651a3d0bbe04d82ee815702ac40b4b0fa1a64fca0a0c0b5002e05024b9c9f706722a5a4b6ca1d145e0cd450d422d92e608b44b64b0ba5b6266a47cd3bd11f235d2584c5470d7d2936314944c922f075448b4979949a2c244bc8a6696130d341a28c3896071ac41d84afd953602b44c64a4d96c22ffc1a98a4c92f30d1c544445195fa11442318978801b04740c5800d00452bf684e90b50896429a4afc1e512bd25360f981e91299280e13d811688a34264228909492ff2c6415d8afc92f7136427848db8c56243a43dc4a909c5141e4bd8b1b12fd0cde5b085070a16293208bcb030c06045c46d873115d6006c21291e30b7a2fec7e691ef0d3623442fc8a0323b201dc43d924515d22bcc4ba8ae10c420cdc0f88bef23e5280e08b88db1f9a4fca46dc42523c601dc57a8a03022e2c0c46d811723b2491449f48dba7e63f840028d6711b52c0e34c81170ca64764922842523c601dc580c93f15e92bb69be8af294a338bc0a38f1891b7236c5284aeb9d1a02da568c44b20b12b3639592ba950b1cd48cd4a7fa28241024f0c9e1132d29e6531909e94eb18fc2c74a7383960ca2535c5cd03b5298e2688f1c94af37e42114a1580ea07ac58047f18fe2486a493c33f14ad1fcea1287f31aed087e0f6933e822f1a6408b91a9274a01dc8f1821d23ca087c7b980110b3216fc493849e93c3266c4eec50d12a1045e08b8dab145e0d2c50d49b78e6e352a4b7c0fd05c5) (ReplayFast.packedGroup 6 0x21840a892da83a70c2c4cb401f9b6a007a0e4d241111e2c7a042c84d084a09d413982af0b120d741af8991083a25bc26f8aeb0e624d7c74688e50386072409280850c2e074c00e8b12810b23940428616932321342c4842501021cbc20e45898b1225341578c6292df001466085a117f11626212841d055e21340408588855f21342128273003625bc6d7899106be1c7c3938d6327da10741f58705055e27ee66089bf8aca41924c8c96f1b5e4faa4b7c84d084a02044b7841d0c2e1cbe397885492df2134212808127d61074587861692db3f0c9f2906e833702dc0cd85f292b702dc222494d80ca2396566861691c7001463e8cc091bf08bc96148919122266a077c5c501dd234e947921a91a3001466083cd00f5225e69184e691234d045d747c78f8e2eaa404c533174d1fde0f987f6887f202421f46df98f21b7a0adcb5516722d6c0ad8b508a87150c2a68bac840b02dc020896c81df08147b28f0701de4062102c2051edd0d2660e88df069121de33b8c5c90eb063409042af855e0ac2430ca2b092a254242ad0d30cad213600184248f871b5c03247bb9ba6096473b47719b1e27f20e5c1cb06c51d4e3a994168d8b1b1445b475f8e0a1b8a3a9c48b092a301a3a7ce4b1dba035483247438b8a1d7c6cc46df8082049a362ce8308051b0607882428d6b230482f46858a062f7223dc47b15b22b7c29e8ad68c0339ec0dd88748bf3230483245f1982e2d822d7c5db139a2d82079d07521ae43240798fd0857722744608b64849f434c967415182a20aec44b40d7950e093c06b4589a1a64fcc631456b910a0cda276c4b3148d13a65a293b91221134e468869a883f107c6fc8a0289970a7427941db90aa16d40ed40a5972602921bec3cb06f911ee2a4875287831cac98340cb81964c5a159c68505650a0e1d58282841b08342f8430787820c1a1bec72911c9082e105837c88770824362443781321b7a1eac3a107a90fae471865287070e84360434194160cda17fcb8725962ec2179ca0b1b0e44f216fc6b526dd0a9e5a6899d057e2ec214ec1cd03aa2cba134cb63152a152c5ae4263823e0474011417995260afc553417782f205da127c0db01b2376a11ac91d22d9085e5988b0d068228420dfc53f154906c6056899082f700143b58cc0820300141568cc08147265c5d482c7170101b60a4814b1bd1019600d86170b4201b4080872d02f6028c032924f08490406051806d1a460194922924f0469028e0368065024a185c6d7866100da019430b81251b5e01b40328125097e091469180b70b4219dc30b801b01461cb4080915302f606c4447801d0552156c3c78a170f7506c600d86170b4201b4212817b8b7a494c59541019a460d643c3920b227a070c62e8d87240200449b040a380da01940518363020209cc44c8ee327d50406032806d01460d8c092842509b203ae8c393ea8147348c89e889904f902165ab9225184e06c49068c8880db01b404280a323ba1f0c5b08369127d028e03692971416098c042c08500da4a5c19b888514160d941898003011e03aa042c617010a3a3c30b80850e5a01b403285a10cee180c05183e70006071c08083eb0849028e0369297110a282c1b28317062a0c4c607916500062eda042c4bf00da4a5c922836911a6028c0019021141601dc269406d80da47740428660825707bc4a6410196c226fc38e94170a1a27ec5278c0114650216095806d02f60f1c03280b70b4219dc30b888514160d6417082df0362004c00e810105fe480491f8cd70bf20a442d791dd0ad639cc78f9177108210ec23682730d163734274840f010a441c7d38e3b09962fcc5858d3e810b41348378c1d20a202141fe417b8c2e1cb41e385a10cee05ec2df804b2622185413081bf0d1613b427141bf8e5a4b520bdc6170cee2214505835905c20b7c0d881012402335c2de84e280db01b4095d3110d5101b603680a302562d845ab850b143504ae2de80a30806004c30a8cd700ca19dc30b8603110a282c1798b2305c20b8c8a289ff1a264804395829d039e1d0c8c38cc104d1028e2de85a10c2e006c0bd86610b42006c2de861702f6100430a85f710ee19dc4428a0b06c60c5c1e5821709c204146068c0e80db01b4051934326fe2d5a051c6171da21984036c065110a282c8a2836300da028c5058363110a185c395914502561b7435786b10cd60d247db8b6f037d04ae44285570cd6272c912918712b5028e0368a0b110a0c5412286770c2e07f4051812b049e1dc4171424f87960e0c16c80790136291c13c412b910a19dc30b8b230692093c1718b6f020204ac86e424f9f6e344c14e874e81470c5c18a83cb0ad61b4410b89ff01462c8c68982e312de00740808e7308f610f2036c6171da2282c4428317062a0f2c33b861703fa01b42fc80a3042e139a0b4cc1b0c01028e1e580a3109a25ba051c2a7169d01b644280b70cee185c036843705c501b65058885062e006c90082d9039e05a4523804d004601b420b824e80cb185c05188910326010463c81270b1219dc66692f318ba50849e3801b00ca16f460682d716ca1982032c0a31122185c0328193008231e409385890cc101960518891008219dc30b8ccd28424f1c8ed92f318ba44f40c9804118f2049c05a8093096e1ba400d836300ca12f443048918c2e22448ed88bb8006))) (q (q (ReplayFast.packedGroup 6 0x4202252d041094a3dba332c005259d05463328150874f1eac3eb83a68e272c5c92a8f1c868f2b1451b8347068a2902363ca250d8e25844d946c796c20d4c5fe464b923a4a322cfc7791ae1038e071859f0615187642e85ef85c223f212ac255177115de37a8b348a3f3de42268f8089e32d2c863405180a2092c43d40198036004c00c8c79123d027e6ba809e81df350c077409f813e06a224ec27700050ebe1d792e8892347bc36c447399121c921b5cf830d1e3ec21a7c3cb27620d8a160c5530a922eb215bc59d0e490a9634c887c848f0a94428420382aa12720e0c005274e330205cc9f704062aa415b80b9154a091c553896709320704281850917822a8454f8a9b255a0b1c2ce8ad924f50ade05c8aa5048e2a9c4b3849905822a6c4b98a9b03822aac05c8aa50b3a0ada161c7e31052248a160c247154e02e455281c10d8e2aaa14fc67f2649091e1018aa9048e32f455042478172140c552420381724b7a0e0c0b9154a14342818aa905362a820bcc2c3069e0f6a05cc0b91542257c4b3817901722a8410192b90381080e5488075154e472c101417992ce18749f9824715262a9c0bc8aa90e621ecc34c93ab152e0d7c54d84970f3e180c3048aab0ac24fa2123c0b91542141405c8aa1048e13fc6d78a9e848f02e45508aa9048e0b0454a829f06ba2a5c8e5943b0e262a6c553821f0fbe1f148ce8a9926620b443ee8845155616741dd944b10e22a8a186c53113490b0634c8aa8853f472c54d832d06a625cc5fd8aa8848f259c548807523962a6c16081ed01722a8427f8a9f04062a9c7f08a851b5e15543018aab154616749b842038582259c24b80031c3107062828aa882f302e42828aa0817318743258aa90e6219f43ba8aa710a2259c54e80c1092202e41e6807b27da2aac38a817903f6384c5488b9f0c12091c58241798eea2a9c3258aa90c3a1cc433e80b9079a01ec9f68aab0e2a259c4288a9d092203040f58a9b0e2627a4548880512e60daa05cc775154e192c55489670c3a214454e84910c3e03042bb81eb0cfa22fc5498179078a11cc54d872313d22a44186832d06ba0a7c8c18f4b1aa247cc54b87e300e201cc2d885ef025e201c0e08d77040602e2239c61d10a22a744b3867d0e620f1c993807b27da2aac3048715029e1fcc427840508e613c428f8aa28eeb192c65e8aa88c97472c54d864b154e18749f9464b8c3a214454e87750c95214620792c925fa120a325c61f0c96259a1b5c61f09120daa3bac61d27e6472c389caa715360b1c4b3461d93ee238430e850b153d192e06081eb09121dd230ec713154e23844fb88e511ba2a74002861d12ce122c0f580c10c962aac7478a9b0eeb0d4c700871ba3e61f8c3b288071e4e038a325c9f711ca237454e8967091623843898aa70e36001430e86090c96213c42884730fca2a8c70089288e2723844fb88e511ba2a743158967152625b454f8daf1fc2472c55585551536122c3898aa306a61dd414f496d93ee142c470495f89fe2a7a494d4231535237615288dc91cb4b7c47048dd95422374470d3291551237628289f6854b103c37b82a490c3000c08b46c78a8e1c5c46e896703e6160c41188450c1221841c886c690c3259c2a388dd03e6182431c88610d7f17a437686be90c316045cf89f710c21ccc573486187c60d7c43048dd892a259a46dc0150042049a142c5ef05091e8e35986608ebf0ea448546fda30e13d43af93dc8b17155425387a30b161bf4744431780f60c5c13f487b8056324a067c05b019d218697289f685830b045484633a3d618ca426c1a30ff74eac9f4471d8e3a1fea41ec26318c518b6750846720990c6e03d831b0c591fee3908bae8fef46a414d84de857b2d345c382bd17611d464708b82837f15240df439b8736287c5b8850d16e90e663a8839919111d4e5b787528ba31744838443188622e1a3f7cb25273d1b6e39586da8fdb3b8c9c9841889d313a43208f3c8ea740ec818844b20691ade8478fb305e23d1a34ac20900d6008a050c0a10879184630890fd0b6243fa319d06d1c9e09447f7459d8c6624a21cccb6d07322a6a2c4c56d1229150e2da85b11f6506fe0df8ba08a4f4e748fe82930d6e149a274cfab1e7e0bc484341bd837a1fda185c1bd061607ac4e743eb83c6257a0adc59d02b5066e4e3819b135d0c2e0de87f714cd089e22b904a8337089c4c1408582a2021434a819a855f0b5c832419b82a201940cd88e5235107269dc838883372134212815100ca021413a8245097e1074472840f05ae1fb20a8c085109a109413a808304e6091400d91c702a2066c27481c90c724dfc826896d107a1fbc46e41c99d923d942da904883372134212808502a2107420781c901064ae41b183cb027e4ab468b8ec7033611020e4c01b109a10940418085238e0b84122827304ea18e40a884bf055e1074207835906be1cdc8e5830b03921d4a185c3eb23b6223c43d41c99986413422d81c885c30074255891083930b840e485c50ff23a82157d0611f7a41147b385cd1d92340c64b415182a2213421280050cae1ca437d8273010a4fcc96792e101060d8c8c3813f1dc6296c16c88db15a613e42a182af0a162182157d12321e6066c74589c082a3213421280050cae09cc04287fb27e64b3c97082750106091425f841d25920d8c5ff84f90fda) (ReplayFast.packedGroup 6 0x20e439f8f4505323cac20d8f2d0b963ce40b48ef5101a013c730800908de086215dc2b3107e1e7441c873f1e8a0a64795841b1e5a3ce40b48ef51e22097c698897509160022159cf4505323cac20d8f2d0b963ce40b48ef5114e3c4214cc1691dea3d141fd82991e8e021478e8f11000a148425f86990d1e46a49f991d919650a66233844d1cc2086610c8f3282d34484138803d053205a466684491e710a661388f11000a3bfc15693111e2209c477d82991e8a3d1c3208653169108de1228002843300e4a1041db80563ce477d82590b9a013c78841d385d2000207ec0851e3a3d140a5868f0d3228ba07bc5cd03b501f637d870d0cad014e029808500fa1b5c3fa85670d961094306801b0c1e1ca426980fd09c6348c447889901ee44f41c5847316c103f603e85610d961b5c02984250c1a006c3078729010a134c26b860f0c9e1fd4307860d0e5209dc07888010eb2074a03ec053010a03f2029c07d1ace3f84306860f00fe014c69d93010c522c840a0c18115b903f66d7860d0c1e006c49e8d3b00a61ca489b8909127e0fdc68b937315b901f607e807d0802183c8af860d0e52006c484930302823d4c9ee40fd80fa1004307915f0c1a03f40a0cd3b084609cc15240fd8e5201ac42a407d8c1e10048af82790c1a006c307893d0e52106c69d8daf226e24247f485f880a7014c386930080a702dc94185670c1e183439480530c4e18ac314800500fa067c0cc83ad04324f1c0ea814101fa0c5418f4141a572006c45284a91199014e306801b0c1e24f405b83af0ace1ba43948053028209940cf804104c601f466680930b464bcc92f8c5d010a44f45b0889b127d050605b856709cd014e05b804500a617cc0a085670c1e183400d88b10a9e0acc3a484d91585050602280530be6197c04b80b725e6183400d860f127a4a0c2b38729028209b403e8ac30b46099411b8c5d0575014e05b8053096e1834307856718f21ca40e28193033201f42d19221097a13820a0c0b7003622ac0a0440b8022026460241098d0204220bbc177017106fe0df80b880fb006c03e43f78b4646b438784ac879748dc192439b8ba241aa173c46315a1099634380b7008202d404c8091040a4f1c0d092e70b36012c36f84dd04ca4c9c9cd91a30de64bdc699813f06c6291422842658342012c36f84dd008202d404c8091040a4f1c0cf92e70b36479413293ab0d324a5413a8d3309de1082132c04b0dc24fac09f82650cc22aec1cd92b684af0684370419ba05e0b9c000409181220f341e38cc11a71024638686fb078e19440cd834f01220894691827683371c3437d865123864ecc12b86fb01220f2c38483cd078e1a4c9ed819b12fe21921e8d31f01090ee612c916919610e1e00f84b8856b0114a1041818302122c24a8b8a850f14cc29e8b3284cb05843348386842b03dc43a421394162d820e9c7130cc1056604a8097062a19a2067cb911a2d01f602886dd0c3101462fa8710806f00740088287079100b62dc8050800f0f3c4a482971391000615a8f75005a3f24840908d049a17340008e27005601f2000c02d056a000484787750939000615a8f7502b200c475380331e2a00dc83c8001003600b47e4908d0b9a09342da90811a9a18fc2f188390e7e45840038297083641ec6bc840b20fa11b404c8dc3019e0ee40c9884282b300b47e4908d0b9a0ad47ba824d210201f680e804f8a1e229a016d08d203a16dc01682b51eea4074846804f211e01f483c908101b23a9c29084570886422483e94490bee4f3c0ac407d809e423c016908d203a420406c80db1d4e389c98f877520e61a64002865f016e1a3ca26937726e5013e01682b51eea4074846825f0b6a013c03e907b0052389c84080d912a622bc7538033088e20fc78a907d0f3a28ec6e18213033e44f203ec04f005a407484080db0836389a027d07908b24202016c2b51eea4074846825f009e41e410a87970f6e01f41e88e27005a099483d407d809e41e403e8e270106420422d84431d4e508483e407d809e01bc212404f856a3dd480e908d04be074c1e88e271a9200b41fb879b0f2e1e5483d804f0eaa1edc3a085d900fa42040a386471e2a0b342c78505052e279c12185e7230d0f461e881d3211a4074139908120e61a64323868f13e10f460e982b51eea4074846825f0b6e2602132cdf921020a5c32382cc83a70ad47ba901d211a097c4ba908d03a6389c139869920e61a3c4cd41d38c720ad47ba901d211a097c6a4879b0f2e1e543aa87b70e8201f416682cf0b1e0a5c286800527e6074a014c5b504ca00a46a442b5856a012c83c83d11d4e010c9e3908f08c61134844890320f90f46053804b20f20ad42338465089e423c84485bf0bee2bfa15ac2b520e641dc1e883e10b9e0f8c8fc94410386071437a86f307160c9c3598a4a87a341dc15a90730e96407400283d116a60bd478a8d231ee64234847864117064e849d3932522a11d2e80e9077056a41cc1e88b5305ea3c5469192e7211a423c2cc864117064ebc383874b0f7116de3239080856b012c15a877508490ad684682b5009641e215ad08f0b6e1eaca0e8e2723ca09bc7e4901d0c820ad434382991ff91eae8478db31d4d1dd6042803f08364234840907b0b964074001827304ea3f247ba880d0eea3a9c41c94210e7e35e483e4775914e)) (q (ReplayFast.packedGroup 6 0xaa419e83b7000a0d7439380eb26860fd421cccd70b7a02121fad2f304fe36621dbc0050e4e195c2b2433d861603ac941833d0ace1b5c084433d8616358c154867b0e3e25dc94180eb0e4e4ca41ae8b7b075a09fc2e2833b8eae4192195c6b119e90c2e9418d631622159c3fb428f80ce09e2075c33d25060fd4154833d065610e413991db2506068c1b18d6f1ae20a3c2f380ea851f068c6b7803b067604ec08e890f0036045413183ad01fe476c18583b707ca47f41478ee3096e169c69944399ac60cee19d857686570cf41959149067a2134195441f855a4b0c608432b867a0cac94183f5a76a1fda1dbc2ad076d0cae19e81a31ade2c441d680ff0552476c6b883f500964b9c8b9859b18ba0d8c19581d511c6081a1fac33d034635bc6b882a923b64a0c6ef89fa876f3304103433d810a0cf42de80490552006c8ed928318be014c08e86770572335c60684ad055d0cf6154801b23b64a0c0ea80850092359c0488c5f00a6047448082b9123a330416b8adc855321848ed83610d2e0da212bd28316ba14c424a927a821312943de40ff833e095a04ec6f701420422034c0e5010a134c1fa86991fc21074034809d081e15d452e8631067a318a04ec4d30bee01a42ba843c80d3134c07283f51fc2021434c8109259e01a48bb809d24be06042ed84f920c901a6072841d010a1a646618479081e107c3c78a4700d20aa41db81fd01fe4e7220fc433122a318a034c78f148e01a463143f581ca0fd420f819d0b1a0214217c6992351107e1fa810927e615ba1faccc301ca107420f85f70ac615741fa8d17081e10fa20fc937021317dc314862b0872042428e80e50c3202142df854f085e107a2a7c0850c5618a424ec41d075e1272084c5f70c5246e40728005177502862fb801b0c1e1b5c32b86290c4e229421c921301422c84400810911e2005c42a93b68a77162c37a86f308610ff62d983fc85ab0b54350933a8a6f4fe45af45339c6638bc2308dd48a333ddc2338f80898b1314003451782c20ea40d5450f83e24f0226bc6f5239d126e24d851889a7039421244d1884613266fc821c8973012c13e41858e2a0612239c473000d12b600286e3198112a63708b030db112367e9800688ff3e0c00382f1000111ce83584c920cd0226085800680fb01f4044415980fa056208ac07d02290bbe03e82ee862f01f418b431b80fa0c6a1a4c07d069111be03e88aa801b01f4006446d80fa24ba07fc07d01fd119603e890488af01f4246445180fa22c2227c07d0e91112603e882e888701f4456406780fa019a13fc07d04fd098603e826083ff01f40ff41df80fa077a04ac07d0129077603e81dc837301f40dc411b80fa046a03dc07d00f501e603e80788863034c253934a885f16fc2de808504f90fde0f882c70c3e030438d874c87e324cc21843eb8eb60a4a1e6c72900a6466a026c40100990f1e33e80d285b3004c16c88f281e303c413d43c5955a2ed21dcc65305ad09660cd8b6084a701f42f9425189a2001a10ec2450006023c10e825904a2091494b84670c65094610e808f048a094c135825123c63f6a129c21d011e09141dc825323c638121dcc08f048a478c720425984b2087404782450772094c8f28dd087730964047824523ca377212cc21d011e09148f291ec843b023c1228259043a479474e421d84b20874122808f23c6479c94b846720d9096610e8245011e09641dc91e51ced0ee610e8245011e478c8f3825908ce4a5c7e0421d848a023c70e91e31c2e087402187bb0772119c70f43b9811e091494b421d848a087404743afa7ba461c91b438b883602121c1c0491b0d061e0b783450216061c6a341b1836202e21becc2f0c1230aa1b8c9e30c12277a1a7c5cd0771066e0cd90408497231434a402b8056092c2dd431f89fe319a03ec07d063d076e0ed8bd50ee10c7e2c9831f1a3d01f603e87030df61c241e388d0863f0f1c1a7430b911e2d140d184dc860f00144ea42a38c420a8a174cee708c2449a170c5670abe19aa159c4db02490816541867082f307b40bc42038a76080a048c09104090a8600982e0821316ac08442418e560aca0dec30b0b0206f2100c1e907d504666ac88210f5e0a842998d7b104e212c3909083023232ec3d486050c42124c15f864d0b6221ac10085cd0f4e1e8405f891919620f142b88829106a19d422a88190a2e0fc42ca423b8482168c1048597119608ea167c371060d0b364a4827c857700e423f400d80820032057c3cd015d04ee46d813a847b006c5bb4211847a0842084c5a302110ace3578c3685334ebc8c941518c4a054210cc0b9015a25d20edc1e303ca079c4ac416986c62f241b440fd800a0a92072c5bd190d02c6072918d0a6d00be01280b11b9900269bb893b2612100a003c007001237b2014ccfb240a36fa003cf111e8a001c0148f390c8e2662014c0db1e71001e3298f11000e00246f6826b1e89001e7a28f11001237b431c8005000e3bd42da8d490f2a1d0479c865701b61cd42c792db0f25001e00393c71cc1001e0048ded000e3bd402580fc800f00246f68f4503b6083c0138603003618e4788800501aa360c01489750f2e3cb413e87b70bb201ac00382cd059e0a5c5f784f90486196c4a8837d11362674442838311260ecc34f86a50a6210bc017899480133c4415d82450566) (q (ReplayFast.packedGroup 6 0x1ca432a859f0c1e18343658c5f089222841c08a451995031e077809d0ace031c5ab40ef813a00f40d1856701d629fc5e6819a818f031c9418b5d09f62d62063c0c7013a00f429880eb23b64a0c07780f123122d744c38b53092a21cc2c88a1a81e3461c8a940ef818e027401e8567013e169c35586810cda03bc9798b45052103be8c39344818f027401e81970ace157c298809f01d60aa400d9283101603ec170859b236e4b9c13e815b007624740ef403d813a027c07591db250600f466080c70dae305c19d40c781d61a64077809f018e476c01e8cc101d6096c04e856719e6069407591db26fe1b1c8de40ef813a031c0ce8191013e476c01e8cc10ace157c07582a916ae1b5440f8229045650e433d867903ba12d413b8cf31839031e01e80eb013e476c6608c170aee08a440f403d81d60aa432a8729013a159c2af809f0036476c0778cf301e20edc195865127421c1c146862921d6031c07e8a03065200f448b40fd84e222d2078c09d0ace0aa40778cf301d61ca42af809f00361b2c2df860d278e4c3c988800f002209ec360878f11162282077c0eb013e476c0778a0b11360a92077c0eb0e52027436b8f970549027604f80eb0552006c04e80ef01e203fc394827704fa017c08487d301fa11ba084c1d7035d03fe077809d01d6027c8ed8cc1054903c6077809d013e03ac8ed92830dc235bc12b83ad1ae2330412d80f101fe296c60f40ff81d603bc04e809f23b635bc6b88cc104b611cc2708b5681e303ac04f91db1ade35c46608257039503be04e809f01d6476c07780f11ade095c0258d711982350c81784e7066903c604f80ef01d60aa407f86d30d9a4c3c988800f01e23b5207fc09d0b7e088c0d740ef813a027c07582a90036476c07785bf0096042407f8cc1000a239c306846f158629ca084d2f3075a4d8c0d740ff813a350c07785bf013e03ac00d91db278e4c3c0d78d9b001e004c36981091b6e045417185a714e6175c36380fe822b350c18786c71491042652d9189064e086c34185f7021103fe075902e81df027404f80eb23b61b845888d6f04ae012c1d68d711982350c07782230086166c07f902120525084225902481ff010c07f9189064e23cc363813701321394084c4b7097903fe52d8db70d8d03be6a18d9b237a1b1c55e8326818f29148de409d81de042437080ff01d635bc588809f23b60274660817b007604541108141018e081c20d8482844304240758257013e476c04e8cc103972914817417b821203fc15480eb013e476c04e8cc104fa012c1034141841a23ca084c09f013a03ac15480ef02121b4c0c6819f032a1b346918277088608ac110806700364a0c344832100f2031c41e4109813a03ac08440ef813e476c04e8cc125060aba04ed301250600146b78b89013a18a40cf8140813f03bc07582a902f61c1437b8d6f0c5618bc5c4828103964c8c378822f013e21dc19241cb82f603ac00286350c56476c9418fcd148a0b5c813417b81de072c0bd829901de03ac0e5817b0e520a04154865500364a0c029876b0466114463142818d6233720e5c0ef01d60aa4992822f16222dec1d6876a82f703bc07581cb02f6095e393849082f7476c522817b075a03ac941932f04ad072e0bd83ad0552476c227876b0466072c52286770d1603ac9418f4904af0b5c85841cb81d61a620bdc0eb01de1b84084cb7b04520192077d3030212120407785670abe03ac8ed928305ae05ec67981cb1da6168433b8d230b7e2e6a0e5c04318f24f1c34386430ef21b8a0bdc9cd26862e3c82941098abe363492e876e81df1b5436b81a5075a159c2af919b265e1dbc0778cf31da503be94181a3072203ac8ed8c192686095a075d1db250603ac19e8109075a072c18e932f01de1b5436782d720ca4d0c00283171b3103be18e810902f603bc19e830b01d60aa48ed8d6f066e071c14082b0866f06a419b82fa84af261c12b8b52863b072c8ed8cc1250626fa0bdc109075a0cf418580eb23b64a0c36986cd063a1c1418b817b0b8a0d8c344889c82f704240e583ad067a0c2c15491db02f6330419bc2731bbd0c760e5810901de088622786cd23b61b4c46886d7198e2eea0e5c10901de0c2c8ed928304421b5c307860d0396113c0028629013a05020e5c01b039508869d0872901de35c40028d6f0c52157c22b851482130cdc185806501de03ac0d786d10ace0cf49418d05021103be07591db06920fd41d681a50442024c0778a5b063a10f42468fb6887b197c272431d87ea0eb40778a5b044206941a480eb25060c746db8a5b08e62764832431d8126197a077c2210126197c19e80eb087a0fd40d2831d055209140b780ee887b08841a4833d01d6476c9418cc12686033416b8d9884430fd41a4833d061603ac15491db250611941b1813f062a238c11040ef9aa603ba1fac31d066f1b849da833d061603ac8ed928306c60cdc44282e109850c761a4830b07ea0c7421bc6d300c90fd618583490f850c761a4831d16f609843b08084863b0c2c8ed86cd03320fd403d80850cbe0c7404a43f58692331c042434985520edc02983d083af0edc1548053263e31e439491db16f61a745c49233086e188c0eb88f90692497c5698752876f1ca42cf942d0ca10cf6025928505510c2e185833d0096021219ec30b0036250c94191db0616) (ReplayFast.packedGroup 6 0x333c19588c9142500be12b835f06b2026c00280650cc200f44f0826f147608cc396828304fe0f3c00d80df0dc603148f0802f0566075c092402f852e095c122802f01e5037e12b826f147608cc002827f007a0a5c12280df1aea0fac6e680f393da3c6c35b854301db035432082cb1ce9037e01e801b0b320a2c2be91e105661d0a04dc257000a01941af82ad0562026c14191fd007a095c06f8ed31c6205ec13c40df84ae012c9b482790272291a032c72d000a1dec04285bd0e5a095c1ac835f003600141198a3b0d5a01ec03286d701be25dc130868a81bf02142de825706be169c331861504ae077462f848d220d019600d825704660d7c002806508a20ca206bc6a904f9007e00f80f30ca61fbc29290d4803f012c01f8059003e106c07680d701e6338c1ff81770fde23d206bc0f301da338c08e80d701bd03b608e800700b200fc00f841b07fe05dc9b580f301da472c1148c230006419481e903f1ec640cc1228a6481db03cc3298059007e007c20d83ff02ee4dac0768ae520c905de6e288690956302208ec01f07fe106c01f805909b6047448e8c0914de1bdc99485851409047602c841b003e0ffc26c80f309b61b8408e80f914e2071c05c858702720b0467590db163a14da06bd1cb01e6000c13987ef2586330406b413b84ae419207bc1af02ed03ce02c803f003e106c07980cf02da060486a40cf8c52033a079c16d08360a1c16b90d4819f4c345408c0901ca17dc067890d095e22f200fc0f318be007c34c87250fde194c5d740f399e6037c00fc01f024a007c01f8007247e1fbc3298636803f28ec5e3801f1d1a106c01f923f0fde194c001835f01e60bf4a2b85fa81e7001c32987ef1d1a035c99482550562075427b85fa803f2f1c20d803f01e603dc00f8c6281ef00fc20d8bc701e6016407b82fd076a2d1409284c7107903de01f841b178e15ac079c16d23960d8c3f78653147636d407b813b01e6221209dc12509ae04ea07bc31716c103ce9898387098a281a06fc7250d32084a06bc245000e12947b1903d1f7200cc07b4091848a000c4a5406d80da2942047ccfb26420ff203fc6ff046901760488085017616f4072801b1986185c03f876d114a3f8428d80f3051a0e2c06f92cf2572023c8ea805d01ae25f2146c28d01e7006c04285bd01ca1db403f851b0c2e3f8466d8091009203cc23d82a908462a042658a3b257243dc15786b48553006c04285bd01ca1db403f851b0c2e3f84079847b198622949678cdb012202ec024838b26d23f8495c80d7022203e41dd8b1d282d0446606823d075d03ce00d80850b7a185c66188a5259e01fc62f8cdb012202ec02480e5023a3034079838b02220ebc95c8dde82234da404240f3810a3f8403f80490036108c2658a3b05564ae408888c115b9024604280490b7a006c3fc83d1199a197c05b84bf09b2330c30b876d0c321ba4048809308164ddc16f8c5d257210d4974925f06c61ee418c9187083227cc07982a908550cae05680b8806f317401b820c8653095c0298c628533440c14c432783a63eb217ac2f5000d0c960c08a4d0ac906562bf8a61058e18da0c6c18d032a01e2190c1610f710c762aa853a86372afc14c4317949e1414609430f8e4e1f42185c4611dcd0a1e15c8cc708f90176143805d16590be64f783710c1211da171c19904a50b5617c800684531cd48c04227847e10dc18d416d845205b4243858482db089c0428229057216f400d82d5231e108c30b82cf0b42331c02883c1193605b449084028453089c04285bd1fc216346b381f90452001c2b09102844f0b8c9f98fe10b1a4fec3828627038a0c2c11380e51a2e2bbc28e84f4844f0c2c171858d03f202dc9f98005044e08a2185c2e31fc216340fc93f3000a24fc34c86d70ac204942f842e38d322532170c03d0c2d0ade50582b716c10b569df8daf0c2d0b16993836284c316f430a82610cfa0b3c30b803d016e168466b82b9058a0b540df80d713c10b5633e8ce1094e46a2167c7c30c2d0b166d792ff0d890abe0028617259e4b8408842a98a8e2022018c20f2252449c329837f0c821eb4018874f133100c676e8031224e34c43ca8741225216e420d88a3220902c60f980b0854b09f412b4293870a0a4a12ec1f70a2d036e12e80db0f250a66092800684af0a6415282570e660aa4a0d85ea854b0a9431c82c50553472c14c42a5854a0a643328af2854b0a943328298854b0a6412b940a8533491400292e111750a464a1891a851b000c21142818a062d6212bc25706b6099e1228003113e087212bc257048a000c1334257848a478c001821d1782492211dd1cb05ad08ae8c484190baa0f2a114c73500362514329422184420cb446a8758844f16f42204221865a196210dc32f1439077e8d6842508460ffc1a841dd80a60a620ebc3ff0af9072e8b7904a833b03e4678419b8476087202ec5471651016e9ea805d00b5065e07787da8323147c7bb405b80b611920bfc2f7000d05ee04b817e82b7451455c4141807a02da09bc01b114904566f889630a06143461a41098cde0b5207fc66f059d03f6337883281e319bc3c540ef8cde1d1a075c66f1061031e04f9063044e41a204fc09f208a1174823409f88b2279204ecf071e121134787403d813e03ac00d91db013a157c2b3803d0346031c660800515a6))))) (q (q (q (ReplayFast.packedGroup 6 0x62e01e8547176102be2bd80af0b02159443940af96be16041e78cc1015e383410983a1007a2ec2050c0a11f45058e56a895c82b32e543048b98821307940568108823707c424b83d50dda47ca04bc35303d5017e52e8575007e017c011409590364a4a03fc97515e2125409d4079848a066a02ecf6d04d6097c6fd4059a7d618748d44041a64e2122006c00d0276099436f819f00b2062c0c9805d0082017403f826503264bb404a405d801a01e40cf819303421b7c9788059031628ec08d9065007a35a402e8653198101fe0068079033e064c0d086df25e201640c5836300fe025c08d407f80f20d8c006807f012f4ae40498097046901fe36f8265033e01640c5819300830a3c131400d833e064c0d086df25e211d402c818b001a0c9408d400d8082064c0d0819f08ea1b7c03c92f100b2108c212800d09b20ffc04981590132025c03f82d724be4ae41d783631dc6230203cc07906b2067c974819303421b7c978847500b20104125800d02b2026404a826d04ca13bc0b1805905c2192c11d93b522462d9429a424b80f20d640cf819303421b7c97880590316108c08d83e7012a09b437a897b083901e60cf86df00b2000c03c8093001a108a03cc1930316000c23a819f00f2092c1b2813f06320c54132889d0982283a125c19f18a108d6256906484670874580423191da4192114c0230462243a109c39f017106ae24a81aa83d712241fb411d85ea274a008c0110239077600e82d882f31c8c0bc402180420a820ebc6990b5d0026022800882b3064c0ac41b78dfa13ca0d5c0ad0c01013e12f804e8353016416f4185800e0004175847e82f70cac4cd41778c1215340afcacf247505760aa86ee8287151c94c413d8e2e214a09cce5f239d04ce2e9821c825b00f41108616823b007404b83c8822b0ecc01e83b0821318240c240fd94c61d12047c5b3011d03ce6b3805c81db07c40f58a6881bf25c456d814f156502f61f284dc80cb0ac418c8078802b02f401d804704ae09f400a8169004b13e42168cc1000a14349f9842a802b00ec12b804704fa037c08f84bf017a01240208025002a1a341ae80ed052233046d7806481db095c13c822504fa0cb405c82450b3a0eec079874501da2c544a840f384ae09f47c28e6908ce02147c440ed84ae09143a28b151c6e430c4c68989133a050c29193550b9204b2075c0651981037e07580bd04ae011c01d80df1bbe13e206fc0df01d602f412b80470076377c56940df8076011c07580df017a05a4285842c81d7037c09280bd01d650ec746806481d700149708cc0817b02f406fc03b008e0a9205ec049017a021418340bd8092010400880bd0026477406f918f27ea15546678ed281bf02f49938012817b472c12b835f014722447048bc48017002c87f40a183a642c2039c4a9077501c619390b6809b17dc30c86150da60282016c8a904962172009c25700ca0d641af832d005a028c2b292b7178a01c44cd8bab145e2d8400983770171004e12b835f133607cc5b0835916d60014064801b03ee01cc05e8b7505a6037c075804d0cbe021400988d703560f7c13f80008027004c02182dd0a8e13a2026c01b0352057448f81af148e013413782fa81d7006c0088dad123d037e9a28000817b006c1d483ed04c60972039c55d174a10243528b0880e301c450e850d16cd01c695b8bc50e2a12fc14b83c30ce602f447588ef16ba265c3e38a2b025e01c440180730f82215c34885df0bba190431e93eb0a0a03f4084869f0d461a943c68ba1101e129c6d384a10c2e2c6c05b8ede80e728ac4cb829704ae09149c1822525862e2c2828cf91aed01c609781eb0ce6095c12287770f7e1f1442c8e4727061a4416885cd0bbe29f405c810b074a47a4180807300e204ca05ec9dd03e61984280867307861c543e5850d143e289c05e88251042216434886410c7a0dec07580b90d3e1a9443f40bd8b064e44436853114521d7c05c40a384ae01941af91a880cb159401793430146037c05e80ed00ca32cc01781bd01462e0c01682ff0a123edc2818b7d0cfa03cc9bc88c316fd03ce202840f16f2030430f8939186502f60768065196600bc9a181bd01460e4405e8b83005a0bfc2ce87b90a120fb47db91bb04ae001407984f7280e0f1c2028b7916fe030430f8c0281e70d7400d81d5027a186c1588263080209bc58f40bda6860e8405e40ed931a4d0c01780a301bf00b43da82fe80cb019405ec02d05fd019634686bb0e76026c03240af9e920b5a04dc257000a0d8c471822f036e1a2406282ad00f617fc14940658d1a028c08a850113260b1c5ce402fa7e228b2016c005005e0194156802d26063edc01e80b901464d0c0898439024a503c8d5402d84ae0f340028065055a00bc19684390282028c96182d72686001415881d5017a00f400d8257083e012c9b48401005a0fe4279402d81721f9c5c1898d16fa2bf43908e7b0a0639f4737802d1db50196017803d01720cb412b8065016e1fdc02993430aca3b7458d87e715f901960178257000a09bc139822f046600f41b18d630aee19f41d88065051202bc2e183ff09bd019692e815f084500be01e8257000a0f3c1af83590e5a0194141827f013628ec13789e10cc200bc05b8611052e095c12280df1b9a27b478d80ed0d6d037e01e8257048a1d6c09284bf0fa2) (ReplayFast.packedGroup 6 0x108c09593dc829f0eec07b41118802469426a81110845003e099876d010a16f4065813b27e60394201856f02c6003c12184810302448a09dc0850266032c2de917a8267032c39491370cae0014832813182da0602065c04d02da032c83280eb01ff0d7c0c440cb810a012c15c85bd003605b402682d70c2e16846638051050e032c240838b044e09e2067c2d7081e0a1a026c16d027603fc067804d010a141c31491c7007a4b8496780e51b26174c40a836681ff03fc00184d0819f0b84026c0850b7a033c026813105ae04cc4764131819e053c8e392cf089e0eea067c0850b7a006c2b2814f02620e2c01f93b7019e06020a7c629030104c605b85650262095c9678657043a1ca410c92611d2504c652b80ff81fe021498180e5025712040c040ff810a0ae45f840f187321ac42ce40ef840204ac46c408d8e460b1c07f833901de1f849e2813103e20efc05f80f106de0232077c0bf0e460b1c24b87630f62212c40e82a321062224303834e811b03fc0778765109e0232077c49702962072046c3bf03e202fc09880ff068a053c077808d058e1ebc15184970e4627a484188890c0e0a142e6883b0f4d053e39182c7092e1d743ed884722c64f14841814f015a0e9c65d40ff892e02fc39189e90c4207c4163874d23e6460c287939713d61f7c3ed86070f8a1ebc15185cd069e1794998883901fe1da20c5c46f0775062600980a2830f095c1194095812a2042057c0c10c3e02c204ac2e70395023e12b8e2080bf0254860404f8a620e4493d4017801e005c11c88ce806b16642d385f7118d00c67d1803120c900ce320807a801700cc7d9800b009643fa005d12900663ecc005826508b63ba2005c0331f661af47f98007009e43fc0058035000609d485e808f2269013e019804b1f6500ce01990bd225202bc8384033803606240198ff304e6017a019c41b221244d40949129049a00cc0039071115e20e439f85e7030d00ce89a841b2212172c8948033009d062689a90ff0316002c0c4418ba1fe44d40c484bf05fa2b2a0c4c52120e1013e0279070830f220c897413f8d322bd2057c32d0d324af432980ae825316e47a641238e021be2089c18d03a103d63108788815f02bc57b8a2c813728b4057809b0f0102be5ca80af1b5e026c5ce8a2d022603d4094812302de266419580b700f6000c6e940f581ea2bcc094c1231762154c0b78a2d00f61a644cc835f06562d7c2ce8187170503d607a8a2c8247048c04d8a7a824702e40918baf273602ba091c09b184104362a9892c813728b404d80af80f626fa04dd1cb01364ddc5c1809b25062ec45ca921501364a0c5d8871903da01ec1ec87dd108a02bc2858baf0e62432c3618ba281eb01d44cc40af81364a0c2a68bb0813701ec05c81e301362ec407a8b830ea243043f18783021a2da419c80af172a26642a880b906561dca057c0af1752048c0c440af8a9602ba091c07b21821f8c3ec885f0a82344422a9292821b026c5d880b900f603d45c190c10fc61f6409f810d175e0c6c1e38122821b026c5d880b901ea2e0c28683530a162ea45ca831d230e07845d140f581362ec405c810d16be04a407a835b175e1e145d19423053103d6094818b01ea2eba0c5cb5f021a026c5d880b90a161e145ca8189863a2e8a07ac35f01e904a68ec810c8247461c24d8ba2821b2ea42868baf0cfa1ccc086869a8137026c5af410d86be0d6c07ac26715e5026e04d829b1789026e6d781250172042c03d8999016e0cac72b407b84ae062c5d4807b01ea04341ac8123173a04a4395809b198104a65af807b025202e40918b9d145a03d45d78bb10f0a0c6c9568ba28253048c5ce825700f604341ac8b83145a2d7c07a8baf007a2ec49ba83a10fba21142858b95255a2e8c29e86c2824728b407a81138a0a2eba086c18b1752476466080f5175e01ec12b87a5184103d60c58ba904ae01ec068c35d17f501ee0c58ba9021a4a0c03d80d1145a0c6c2b0882a81a3062c5d4807b23ba0d8c07a407b83162ea4086928301722da412b807b170611c41d58a2d175e2d7c5b980d1133101ee1c8818b1752043494180b90e5603d41968005079e079c5af83b10d6201ec09185310ac2155c5ca8ba30226060c3be877f10321f741eb8c650dca2ebc10188128247062c5d483cf01ea26941b1410d96be048c5c1810d176203d40c58ba906c628b44cc9399066202e2091c10d03164c9c5d4410d97622da40c58ba904ae04340918b8308e247745d783a916be1f2c5b941239762062c5d4810d0ab22e8c3528a2d0a6206d45af410d945a2ec405c8123021a2662091c18b1752095c2388baf16be142c3c28b950aaa2e8a086c0b916d203d4516812f0a622ec41968b830e324d543ef877716be062406a82e481eb28b45b4812f03162ea48ec8b830672064c05c83c3133203d40868b9d0a0a1a645d7410d83ce36bc18e824717622e8c5c6935502aa03040cb40f5832602e45ca810d000e0054094812301ea2e542858a7b21462eba0c9c18b1752066c5d7939b0325066e0c58ba9145a142c9bb8b948327453c53d418b945a2d7c0c98b83068a062a0c9c1930172095c57d9408832728b42c08257178a140c5ce867d0aca358c5d887170a9621b40c9882d0d361f943998b5f17060d141ba4193865a0d7c0578b82831702bc0c585490171)) (q (ReplayFast.packedGroup 6 0x1db400e8023a46e008c20c401d805a330c3b6802102da007400d800f261a1fd439791f7008e106c01285bf019e0adc01d800303fa04942c480511b2649b448e40518036059c23c843303fe21e421d4025804200b4023841b238e4c34397801d001e1fd405b86190bee364c0ea802504ae1102012c16d001e1cf40128c6d12f2075a023c00f01ae045a016d3010042003c31490d3246e008e0308a02804305b420780210c1e183469d818120c90086207800f111a05b400e8021004602dc2b78163005a011c3fa82b6808f330c0078c5f0fea01445068153008e0e248bb817280a3199c0d88ebc808f28340a988d3071100b60b681630ade02dc661801d003616fc67986190bee00b42678389008e01aa016c00f03623af43fa8a0c8047008420a816d003a006c01185bf1b1233cc66d80510c3217dc01681af014a1094662856909da349a016cd2300470074007888d004205b41a0801d001e26dc4468021081e105c0b68c5f168a006c0eb8425091e25e40738cca8043103c007816d003a008469180528043103c0118d1702da008420d802d0ada256a016c40f001e05b400e802d0b7e014e0c081d6805b00840018cdb0042106c25f816d001e0914041802d1b12481c096832513ad00b600d801d081e008c68b80a5238e17ba010c023198628240a2802d084a014c01084010479014e00e800f02da103c3fa8415141206a40348123111a10b40294069924a06040364053827e1c949b9402d803a103c011816d0ada02dc07b4023882a003c00d84a7004628240a286190bee14bc0e681cf036e280a011c41b09c50076079812102da106c00e87290dae014c682913720ca21bc247401d8242020c00d800f00d20074011888d020a0544016829c82a3003c6c48276820b0484041810505c602da082ccc3003a0544007802311522234522810482a3006c0078737121216fc13b4105801e01a4090841b0e7900b666d85bf019d00868e3802080471db403481210106106c030841921a612046c992cf038e07541298022804b291439e4023801e19640128440803b1db403481210106106c030801b001e471c00e824f083212046c988b7123a07741d9401d824209c48e391f700d2020c122801b003a17bc207841b02da12fc011875b06f1008e007812d00450076207800f024209c48e391f70eda330c0348083083605b403082450036007424e88b7118a08ac01684bb262605ac954812d14f2008e0c089d6803b471c8fb801b0c5605443f5801d0046039c25981050ad206142678b56803b007406284bb08da14b20a8c911198a36b4222413f80da176c54489b511022a3a090c42501f7003c25c40f38006003c08b40cf84ee061a05dc16d001e033c34c8ae4816748ac1e240a9801a2252050c3210b39017602e938880d703ec3f892088063021404880bb0062176c00780a902a100c60188423009200c4050813f0152179c0ab80f300d6194c83280b3239603fa059c169241d01ae02481210eb61764035821501d2179c1048e43047e48dc0ef80b281e7176403580490062028409f85e702ae08240cf937702ca08fc480818d1fe2194c1af80f282cb41947258edd01aa266a0abc125076a049c0ab81b9084646a42ec8e43238a08fa09fc031027e1a6457a8dc90b8209f20abc1a31b4904fe09f803107fe12c2050c031001e348c34c827d15e900c60188d671476012c85880a122460e0c0cf803d04423b740ab8453222100c651d804b006202840cf8898820f1e543a08ca90836428205dc091010a041c05d81518ff200c2083c0bb001e1a642ed827715e90246042840701210216832825702ca041c1388e3f02a243c42df817d20ca095c0b2810704e20544878800f212e02144a8417d81aa088c76140859a460212083c1970316041c832825702a243c4007827d00de05f405c909721de0594002816d0d1e2eac0cd92cf148a08bc27c419b93361c740d5419782a243c40c9c00f0d31062e832815121e2003c0b280050326062c97084a3005d062e878800f212e095c522822f0315064e0c9815121e2003c8ac88b8832743bc0a890f1001e425c7c78f25081a1e643e682f720ca095c1228193079e065c0a890f1001e43bc3479096832f128c1ab419382fa0544878816d03f9062e251842c82fb0544878800f212e088401e81510c2e43c20b2d06504ae0544878800f12610546301906521de194c019414f817e0afc48c4145801e336c02981168277043c003413781f2083417782aa81431a642ed80a116c104ce128863a81ff03fc12b412b801a4662089ca4523b21e8a088c5191ccd02c631080bf093202c207bc18101ed03ce07590648197295483240859c7e051479240818c8a01ea031c063022501360f9838e806b0d7ca28400f810a16f4007803d1986032c00d813727e64b3c9708619009a00948328181006a103c9f5404d810a02042de80cb0c56003c01e804d02220d8c43c822f038e0754062876b21ee03cc32f820b248504463e780ca810350ec065400f819604cc0078151259d003e04281330096032c2de804d001e09e4040808319b60eec05c801b003e0fc40b2838c801f021409980f3019602dc00d804d04e604ec007818b0b3a05f405c898701122542007c0cb009a04ec9f98273010a04cc07991f701ca02dc2de801b19b6330c0078111029e) (ReplayFast.packedGroup 6 0x5408e401b804600f402d8257000a01c48fc913b023a33043dc80f9002a0fb400d4071804601c402d83a1007a020c8ee81f91fc6330405087b9034e06b41f680150ac6027c667807d2232033459f40838046020c12b4071804600f402d82a705fe477400991f880b712947b7806500ae03e409380491401015e03891cb0046028c04d807100c201ac01782ff0c12039402b8cb32736011c05b83bb01723afc02d8afc80af008c660802f04ae0914002868d01920d8c05583030126237c11781470a0a071c0ea8ff3000e015c00a81370fda4422072c6990eb242f206ec5910435028e030802300d641c404d86090b52267204fc02325650246011835b06be099c576407180461594038808920c9020e075801315f6028a038c02300e21594041804b1399020e34c80230aca01c44e6808300e20184035809107c60f848fc86f5038a1f2447f93ea8123008c03d8cb305fe18249c040838046020a038c02300e2020e030806b20e21a6449f840880e3008c2b280710106012c288408380e2020c99984e6810701c403086990106095c1c883bb0172027c3c386b30122117a04fc02300f6403c6d482a6812301ac8e6849e810701c4030806b09ce15749ac802300f6095c08987590f0e0ea40418891201e0a9c1a686a71452286408c895080e301ac3fc87ad004615941fd803080c300f40308daf013e024400a8089037e361c06e804b09b601c204fc09f009636bc06ec01d007a02dc3d6409f804636bc04885650a22022601180888123008c6d789be811303fc07540618ab61abc03083c1003a1b82030c06b04820c3c03084a727d50186357855b273a14ac08a81c30e5a46d400787d080870224030904d0122305c00790711402010ca10844d20b50246048806b20e10246030862d016e069404f408984b61294030904d001e41c4233800d1d410186837804b04b6003c838906500460182032d04100030bb400040478722011a02aca630051011e067859c805300a40358023008e0212014c04b00da00a4044805501220ad40324091888e42a2032c46100c90156036800300da00a4223805508c23ab40118699083602dc4ed813926b9015601482b501220914036841b004603948e5869913e2276c61d848b01da4dac5f4920f061629d423088391d561cfc1de885b060a015406e40e58d324d72048c63f0c8a40aa044c091215a3dec0448031083642842e585db139a05d2044c5db1ef6001c85685b10dce041c856402980d642bc8168023005101b6717806d1c5600b471984470a660ad4716406d80da01ac719406d88b238ba029c3bb00a60eca02fc06b0ff501362a480ad009a1bba02dc16f053205bc1e7806b00be0d140f3873100da016c34c406d821605bc10985310aaa01b40aa818318ea1dfc4ce87dd0e9a0f4c682809a80db2e9c198899480b705bc00780e500be0224398810b0426076c19693d9038e016c1e987e30f0601b4073853f030501b60b78731001e039402f808927b2071c02d875b2546074400782070bce01249d5806c81cf05bc1dd800f07362e9a02dc16f0eb60eec0078257000a34140e0805b095a024c158820501360bfc293826f163a0b1c2a0899480bf1cc402f40e582de049404440d78046026a067c06b2291032e57c89aa818f0d7414f40598a7e0162058c2bf016102ee01180ca8157002c72940a58926050a004c0091b85024e4718256810723dc4c540798d3224fc12c406780ce0072035c16d0039019e00791d880cb2c6475b401d804200f4032801d03260b3c2b280b7001e117c76e841102f501960328021007a064c079801d001e180c01680b726ce3b7483282cf050e05ec195807b131e265c05c861f03d21524324868f215501960258021032600743e1889700c901360dd804c80cb003c217405d902e02ac1a2833313890106a0780411e19016e00a918a808b03e40954041920e419200ccb5d1af62ce2006c023001a095c00c800d1982006402280b700821bdc37a800d031e06641b18065045e04540ea9403020101160208019001a1cc407540418032003405b81a524ce03aa00cc00d016e0694007825706be0c1c9938188801b003405b81a5001e031a006cc950082008c05b8199034a161c832800d0836016c16b801900d5010605b8199031e010413c8067034a00340228863007a003c32f8ccd04a6024c976805d1b9e165c838824324be056202ec041016e0664022825325da069402e939b0589017602080b70332011412992ed199a09e4007842327ba419492e83b88083008c02e8041046202dc0c78199043a019c10e80450cbe33341298093063201e2020c0b7034a010202ec0b7034a369401180b7034a0034431803d001e419447682f900b9020695e94128037006c114406d803615e2035c01b057501a627e8a8f063e316a030c63f0135017e2b084a880b3079c42f805f07461154688405382c21b22028d0bd006642ea023d09d01024082014d0b900f5009e0138028805b007405d4025828e001a011c01d0ca5008630b801d803a04c4010401d803a18a454086570e52039420e4021801e1a642ed8021003a006c83291c704ae34143328083083a05b439484f919861db42de83f3018a0162010c00f022e03ec210801d803a00f4010816d00464c3439793ea80471db4007802100450076010800f005a))) (q (q (ReplayFast.packedGroup 6 0x13624c8721019e0e4402640b18142033c01e8391014e035c05c872102b9011e38a84970c12154c02340a7813e2e02050c0a1013e2ba45c285e1016202d405b89510242297c0538d36816f2ba404f80a1170a02c428680b5939e299c50a8c2881632e1404f8ae90162273c1918a6700ea141402e8c31256a0d9a058cd971709029e2a4854713fa00f453640a181e603dc5748127019201d41b4805c813f002401082570123027c838408d91f62882036c0a9112a1fe48fc40138026035a023c10d109e219c9434013808e004c3048a2b001228c2023c013145600240108951008e0cac05b8ee8808f004c5158009004228c43049071001228c44a882bf005e095c8ee8afb14321e1c1d48a2f002e250450e401392a21604023808d012201b406a802f0026095c57d87870f460172036c581003a01b40288a308123254402381f31432188415f85e9007a28c2046c04712a207cc2c0849700da28c44958609027a10a4412882314321f143fe846b084e0234242840f144e1afc017801304ae4b0c46f8afb044a2874089938c811b254424b81f300da28c409e88210ffe24ac3908a23018235dc1f7857280db00f4023c951092e0cac05b8edc806f0e8444040278742005e00b80b500d6005c1e78009026e02c200dc27700f209ea00bc0170cc100661af8698802f005c5a9873314362d74a0d8280802f1d9c5ab801d0cc2005c00c8269061e336200cc0170a620f3c3308a1b0ece2d5c5ae850300be2d6429a8da700b21ae41d94017879e035c4c382c70036198450d80270ece2d5c5ae915d10e60064023832d007a164459c87b90cfe005c1178bdb05b601b408f8fcd006d01b65ae8a1b079e035c4c382c7003619840138019167221cc2c8867f065a4c540e2915d008e00f40508391034e029c0a58512804f2d7406b801b079e07645718cdf0a621d9c5ab801d1436198443085030ff60d845ac92ad0a6900665ae80d700362d4c0fa943f10421ebc310829711362c9c41b85b110e6261c00c814f004e21aa02cc67d01a6129c2188059229a383c2fe405d80aa01b202cc4a7078e0734294401b892e006c5b080bf137204b40048091134a3a344e18b530a6215544b581db045a26f40958609011a1a9402c894f133e095c02e8635018d02fe09689550256091c27f89ba8037125c00d89bb0a0a255200dc01b025902d68e58b52811b0a5c048889b001201ac046849700a2270a046c091001202d40468e8d0459023614b8091113601ac02880bf01222d4c39180090d1a294c4f48b0701a22fdc19c879f230607ac0468247181502d60488b530012188405a80bf0cba4a8430480ad1d1a2b0205ac955138607b430480f4811b18240468c14816304fc838409183f61ce48da835f04ae003c004809120e1020e1588122801300240168daf250604948e5814100d6503c03d401b848e04aa004c425250602dc3959179038e472c9418daf024a01ac00487e904e613ac04140098036002403c80b106d61a6402a806b1b7203fc0a48ef11dda1164779400980f202c41b5869900aa01ac6dc80e701fe05247788ef3088e036408a8eef00123952058c06b00aa02c49c084110c8a035a058c05502fe2cda055c06b00de39240554055816201540378029046e03f2058c06f005201ac03c8ea51f010156001806f00520154122874500de00a4058807900d60fec088819108c651247be40b180aa01bc014807900d63e0400182450e890156037802907f601ac02a84cd217a332c85b806f005237fc2338eb6814703c44ab80b114690266346821706aa249a03cc06b283a01e49c0893f01ae19142ed407980f2507434c805716c101e6a0e86990096026405191d902324dfc4378bcd27ea01e2051d41d085d0266a0e8699172d021e02d80d6810b021414a904900b7191c02d405d810e125c02e40398072240a04ac0b702a1020e0168a0080e301a400e9071007a0472034c145005a3a3401e8071048e4ddc0344071807a00840a280710ac6025410380990106047c05a40838ac6139a038c03d0042020c7468153007a01c40518a6d12ca055453b4071828a41c40a9803d02ae142c038415782a60d341a98b5281073a340a9803d13ea020c61e8c4d02ab4bec0f54153a6ae05148ec800f20e2477401e813f07d2010a0a8c02d040d051601e814523b21ce4518825706be2ecc8d1850b1731051601e814480a31824838402380460142075c02301d500ce011803280f7008c03d402f804600ba009c0230025037e01180de828b008c17f4143804627ba0a0c023032904060118100827f008c29b413980462bb2049c023012504de01193428263008c15e412d80461d5a095c0231225021e0118086824f008c2e3412380463302090c0230c15047601184088233008c659411780463eda08ac02326b9041e0118bca820b008c51f40ff80462a2a07dc02317b103de01189d081e7008c61d40f180462962076c02317d1039e01189f081cb008c4d640cd80462f8a064c02314d1028e0118a8c8137008c5f54083804631c203ec00f140101c6011809b187e0df40f589e2805b419406b802d20dd006e038893f0d3201ac00d907080e34194035907108c23a82016c02d00b718fc838401b804605042044015803602e41d28015094a015c09240158046005404491dd05fe03c436d401585e6) (ReplayFast.packedGroup 6 0x20406b40418086005a01cc04101ad00a611b8039007600a43a284bf27ea0722014c06b007200a4023820f1aa628ec005800d046e3f7c76590fd230a19045354047a0e202a431640298052005c03781d300b900e60148017046e011a014c029007200ec98980591476361c02781a3017a040202cc03901f2465401d9313005201bc02e806b041e354c11b84bf0e8a3b2c8c287950e8202ac87e4039846e00e41288744807300a403d806b010900a611b802900764c4c25f8538805300a4006807d005301ac8388017046e01bc02e802905ee1d142338d431cae00e404e4029802e01bc01482f71e0d011e1078046809f00ec44c931303460ea4124404782661d1431d4037800a020a008c011240d00d610e802a804b009471e402b80d6095c048800900fd008601091cb0055009e0a3805c8043009c59e8a190bda00845708b47006a140c5a1402b967a009e02383cf004e00dc49a842b001204c400b80d71bc64dd428287dd108a0b1c050850b10e200ac5a04047804e00dc06b8047009e01644b48ab50a0a2ac41238097155d016602c804f0012009c01b81ed01ae017c4d78bed092e05dc033405f80be013a033d3771681017e01b93770a162d0202cc04f0012009c01b8947002e035c1e780b3074202840f58bd326ee091c5a084ff17b9013e01385ec808f009c01b894701ae087c3f187650f0624d40f68017079e0e7c08580471356125c056924b01c5011e01380d70012013c02389ae809f002401b8027128e035c282804f13622f741238094809f005c1b980d6808f34545f64037802e009c06b83cf068e25442168a41126a28f40048a430c12046a015c9a7063a26a2013c3cf00ce033c0348027005600dc5f3939b016601d201bc0370056009c00b80d700d20b1c0f88067019e0e8494487dd108a011c9cd8074808f21c45ef4037805600845708027002e01a40f88067019e01ac06b80372736157451e8be700b20d141d0860917ae42441ae8bbf121604d459d40378056035c03482c703e2019c06783cf01664a243f0884b00ea2f9c02380de8057035c03482c703e2019c067804f093200ac3a688730fc614c441480371216035c30985a517c100de0158067019e0084570801701ae01a4163835d08262d32015c06901ae126403380cf002e0b1c1a280371485009e06b8069168200ac02f8545004e457202fc067019e00ac5a08509148500ae0348067019e035c0158a3d1d1a017a015cb4700d2035c00b83450e9a1f7c3e287bf0eee2d0427f810f03e2019c067802115c21a340688c9b17ba2ef41d08071025e438418086eb029a00ac188409583d62f4a038c017036a001c2989399024901a603489ab03ea019c06789b101ae254400b82c326e901a60108ae101a2268400b832f00ce033c4d880691d1a25a2034c36d01ad019e0348071079e019a034c06916820e4403580d7012a457429885450a121fec521409580d22d04284895080d30e441e7806900cd01d606b81f1058e125c03a8ab70c120c340af407581ae1c8c16393c50fc6125c186892c80d301ac06b8723079e00243fd86990a62159c1968017037a34d43f18829036628f44d583091565019e5a680d700d6182404f404f80ce2cec0278bcf00d20e4c00b4069809e2cec0338131179e01a455b809b136224d494087e31052290c3428509168235640618be080d3026c4d88499072a3ca2027cb3b0d4e019c03480e51346013c1cb80a480d3019c0f98069020e125409e882d0fca04149ba801680d307cc59d86a700ce01a45e180a480d30e5c163817080cf28640338b4d00d201c60048b4680d324d4010801915c1019e8e58067168e07dc0108ae11c2624d2033cb3b2396035c353802115c203bc0338ab3126a1f541c880a480cf2cec8e580d700ce04244d54067873a1a9c052404d803a0142010c245009a019c122802100d2472c5f24069848a019c04a806901da290403a825700e102562c0801d00ce03b412280b080e316b40388ab480d3019c4d782450099019e04c8095048a008412b80a712a2019c838860900d2002428680ca814f0264051c075002502663468245014602d42f080a70e164ad404c836500b9028e05a85e1014e091412b80a30a1a124c4a880af1471028e51e89ab142a2f4204cc24501320d5419f80a2816b029c082850d0199029e3468245002e0d2c05381050a0a03ec02e8365099236d2053c24500d6029c058c25700a1029e0048a430012026c4d88505142a2f741238bd2812b039403a810480d326c403a8a42809f07cc0f78950809b0084570803d84ce0d6c4304021809a00f4004804f01ae2614010805f948634544fc402184ae00f4004802120e2013c06b804d130a2b840bc80750fc61d9424b860901c22ada027c0d7007a002412b80690042014201ec0d704ae00748388609007a050c05d403d84ae01344c281f1092e0254067839125121f8c02780cf072200f412b8985156624b4298805e812b261424b803d009a007457082570686029c55988730a620252053c04d130a07c4391825715c20d0c1ed87e30eca125c47480cb01c1013e2c0801d019e013c3fd4073a64e003c398939900e502864d883a11345027e0919070812304e4838404d84ae013404f801d012101364c680a1007a029c12b809f0162035c00e804d15920c3c563850913f9)) (q (ReplayFast.packedGroup 5 0x5c5d680612351001e00c8000800b035c00e800501120142002c00101ae005c00e8699000a0094359805d000e0354004806d005900263598032800f013406b400581ae1a640818001002e28ac5d5834d00aa001c0368e35205d000600b8001000a3dcc12b8042800b000412b800a8003003403d806b00360034014800f00220d8c049801500120014035802700420002008c00d001e01ac03d80110037012c00f4011802209cc212401181d600dc0e3935e800309e40088000801f0034014801700360024017806b00450036006804b0041003606b8031001e003402d9064806300c48174033800e004a018c6990eb100be06e808c805b3acc75a402180f21092008c011004100a614b812280030004509402790820082012c7870041007e0008db8802b0314010400d80023daa005c0011edd00261178020800f009c00340018012000401540098016022a000c00b041e09f400b8015001200048704009801a003c00480150f210026006800f002a44d400480e9002a44cc2348ee68013003400b800f002a0ba4004908a802b005400f91dd002e00240448064803f0054007801f001a0f3c2da82450016083c64c8a011a6210843cb82cd0f6e0a5c16582c90c824cb200fc015008203a49938028802b0054007801700120194000803321c500560058425001a0054007800b041e007c09180891bbe03a4039401f87f641c47508461006100560068017002a0bc40078038802b035c00780090016007c00a86411c21007e0078025003e051c017402580123c040a38012803f00247898db31cb10056004800b1bd5000600080098012002c107801f002a0026004803b041e002c13e802523ba00a6044802c804b0024107800b04fa005c459827907be0f7410883a900ae0a62004c009005200d41b04015806a013a004c009041e002c13e800f002e0054022803b025200b4005820f05aa38f401280db1395005601d820f001609f4007800901ae005c00a90e1007e0124023403f894a19048714009841e002c13e803f001a002201fc03b041e002c13e82790626012407c819d007e221c0ad4009841e002c13e801700860224017800900a604ec08b404f84ce00aa01fd1530b464d14121914300c500d618980348077002c21240298016083c00fc0770055002e00f800b007600a400b820f015244f2005c03b0052005c107913d00ca003c00a90e10066002a01dc01f0076013a00fc029002e08dc16a801f09e2309c3a240298052010401f801700de074c02e800d005201041fd803100b20c2c035800a80b3010401483fb006201ac043403f807e013e00b804780ae4c4a020c06b0082) (q (ReplayFast.packedGroup 1 0x4001895106be1ccc4cb94390a06264a001c005000600ac051808e800f000401e802a800b004c0048007000a005c28691a900c22eca004c007000a) (ReplayFast.packedGroup 0 0x191cb0001000e00189e1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30303 : (runProg 6 (evenMask 217) (s30303,get4 s30303 0) p30303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h58 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,Z7436,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1753 100),(R Z5539 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2745 113),Z6766,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z3994 u72 72) u90 90),(R (R (R Z7617 u58 58) u104 104) u122 122),(R u100 Z177 100)⟩,⟨(R Z1045 u22 22),(R Z5044 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),Z5980,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3056 127),Z6930,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4370 u90 90),(R (R Z7779 u104 104) u116 116),(R u65 Z449 65)⟩,⟨(R Z1314 u58 58),(R Z5224 u90 90),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u44 Z2248 44),Z6228,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3255 127),(R Z7082 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z693,(R Z4781 u72 72),Z693,Z693⟩,⟨Z1481,(R (R Z5369 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2454,Z6594,Z2454,Z2454⟩,⟨Z3454,Z7236,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7502 u88 88),(R u65 Z31 65)⟩,⟨(R Z914 u90 90),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5640,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),(R (R (R Z6805 u58 58) u88 88) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4070 u76 76),(R Z7653 u104 104),(R u65 Z238 65)⟩,⟨Z1153,(R (R Z5082 u22 22) u86 86),Z1153,Z1153⟩,⟨Z2104,Z6032,Z2104,Z2104⟩,⟨(R u63 Z3125 63),(R (R (R Z6958 u58 58) u88 88) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4522,(R Z7828 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1387,Z5294,Z1387,Z1387⟩,⟨Z2328,(R Z6359 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3272 63),(R (R Z7127 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z715,(R Z4800 u72 72),Z715,Z715⟩,⟨Z1513,(R (R Z5408 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R (R (R Z6651 u58 58) u104 104) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z7276 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R (R (R Z7521 u58 58) u88 88) u122 122),(R u65 Z66 65)⟩,⟨Z967,(R Z4964 u76 76),Z967,Z967⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨Z2872,(R Z6845 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z309 15),(R Z4134 u90 90),Z7693,(R u15 Z309 15)⟩,⟨Z1199,(R Z5114 u90 90),Z1199,Z1199⟩,⟨(R u44 Z2137 44),Z6102,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3199 u58 58),Z6993,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),Z4698,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1404,(R (R Z5320 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2358,Z6412,Z2358,Z2358⟩,⟨Z3320,(R (R Z7169 u58 58) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4823 u72 72) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5441,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6704 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,(R Z7318 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u65 Z118 65)⟩,⟨Z984,(R Z5005 u76 76),Z984,Z984⟩,⟨(R u38 Z1940 38),Z5857,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2935 u58 58),(R (R Z6900 u58 58) u122 122),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨Z376,(R (R Z4272 u22 22) u86 86),(R (R (R Z7731 u58 58) u116 116) u122 122),Z376⟩,⟨(R Z1285 u90 90),(R (R Z5193 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6166 u58 58) u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3228 u122 122),(R (R Z7026 u58 58) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4748 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5338 u22 22) u86 86) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2386,(R (R Z6532 u58 58) u122 122),Z2386,Z2386⟩,⟨Z3394,(R Z7203 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z758,(R Z4887 u72 72),Z758,Z758⟩,⟨(R Z1653 u88 88),Z5502,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2665,(R (R Z6730 u58 58) u122 122),Z2665,Z2665⟩,⟨Z3617,(R Z7363 u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R Z7450 u116 116),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4924 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R Z5563 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u38 Z2767 38),Z6777,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4018 u72 72),(R (R Z7629 u58 58) u122 122),(R u1 Z200 1)⟩,⟨Z1064,(R Z5052 u76 76),Z1064,Z1064⟩,⟨(R u38 Z2033 38),Z5998,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3063 127),(R Z6939 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z465,(R Z4410 u90 90),(R (R Z7796 u58 58) u122 122),Z465⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨(R u44 Z2255 44),(R (R Z6290 u58 58) u122 122),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3259 127),(R Z7087 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z697,(R (R (R Z4786 u22 22) u72 72) u86 86),Z697,Z697⟩,⟨Z1495,(R (R Z5390 u22 22) u86 86),Z1495,Z1495⟩,⟨(R Z2503 u108 108),(R Z6602 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3462,Z7246,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7508 u88 88),(R u1 Z37 1)⟩,⟨Z939,(R (R (R Z4947 u22 22) u76 76) u86 86),Z939,Z939⟩,⟨(R u38 Z1873 38),Z5728,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),Z6818,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4077 u76 76),(R (R Z7666 u58 58) u122 122),(R u38 Z251 38)⟩,⟨Z1174,(R (R Z5086 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2112,Z6050,Z2112,Z2112⟩,⟨(R u63 Z3140 63),Z6972,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4546,(R (R (R Z7832 u58 58) u104 104) u122 122),(R Z510 u90 90)⟩,⟨Z1392,Z5303,Z1392,Z1392⟩,⟨Z2343,(R Z6370 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3292 127),Z7135,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z719,(R Z4808 u72 72),Z719,Z719⟩,⟨Z1529,(R (R Z5412 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2536 113),(R Z6664 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,(R Z7287 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R (R Z7528 u88 88) u116 116),(R u65 Z70 65)⟩,⟨Z972,(R (R Z4972 u76 76) u90 90),Z972,Z972⟩,⟨(R u38 Z1928 38),Z5833,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2880,(R Z6867 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4190 u22 22) u86 86),Z7701,(R u79 Z343 79)⟩,⟨(R Z1203 u22 22),Z5143,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,Z6118,Z2143,Z2143⟩,⟨(R Z3203 u58 58),Z6999,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u44 Z581 44),Z4722,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1408,(R (R Z5324 u22 22) u86 86),Z1408,Z1408⟩,⟨(R u38 Z2363 38),(R Z6438 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3335,(R Z7174 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z745 79),(R Z4851 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5460,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z6711 u58 58) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,(R (R Z7331 u58 58) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7562 u88 88),(R u65 Z129 65)⟩,⟨Z988,(R Z5009 u76 76),Z988,Z988⟩,⟨(R u38 Z1944 38),Z5864,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2956 113),Z6906,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R (R Z4294 u22 22) u86 86),(R Z7745 u116 116),Z406⟩,⟨Z1290,(R (R Z5197 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R (R Z7036 u58 58) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4753 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5349 u22 22) u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2395 u102 102),(R Z6560 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3412,(R Z7211 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z762 15),(R Z4892 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),Z5506,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2673 u36 36),(R Z6741 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3632,(R (R Z7380 u104 104) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7472 u104 104),(R u65 Z20 65)⟩,⟨(R Z885 u22 22),(R Z4933 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u100 Z1797 100),(R Z5573 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2800 u102 102),(R Z6793 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4054 u76 76),Z7641,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R Z5057 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,Z6014,Z2040,Z2040⟩,⟨(R Z3093 u58 58),(R Z6947 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z476,Z4454,(R (R (R Z7802 u58 58) u104 104) u122 122),Z476⟩,⟨Z1366,Z5245,Z1366,Z1366⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6302,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3263 127),(R (R (R Z7094 u58 58) u88 88) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z707,(R (R (R Z4792 u22 22) u72 72) u86 86),Z707,Z707⟩,⟨Z1500,(R (R Z5397 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6624,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R Z7254 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z7512 u88 88),(R u1 Z41 1)⟩,⟨Z949,(R (R (R Z4951 u22 22) u76 76) u86 86),Z949,Z949⟩,⟨Z1911,Z5739,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6826 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4098 u76 76),(R (R (R Z7672 u58 58) u104 104) u122 122),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1180 u88 88),Z5096,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z6066,Z2121,Z2121⟩,⟨(R u127 Z3154 127),Z6978,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4638,(R Z7849 u116 116),(R u15 Z519 15)⟩,⟨Z1396,Z5308,Z1396,Z1396⟩,⟨Z2348,(R Z6378 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3296 127),Z7150,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z723,(R Z4812 u72 72),Z723,Z723⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5416 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6672 u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R (R (R Z7291 u58 58) u116 116) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R (R (R Z7538 u58 58) u88 88) u122 122),(R u1 Z91 1)⟩,⟨Z976,(R (R Z4977 u76 76) u90 90),Z976,Z976⟩,⟨(R u38 Z1932 38),Z5842,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z6882 u58 58) u116 116) u122 122),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z356,Z4238,(R (R Z7715 u104 104) u116 116),Z356⟩,⟨Z1235,Z5174,Z1235,Z1235⟩,⟨(R u44 Z2151 44),Z6140,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3217,(R Z7013 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1412,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1412,Z1412⟩,⟨Z2367,Z6454,Z2367,Z2367⟩,⟨Z3352,(R Z7181 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R Z4856 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1617,Z5484,Z1617,Z1617⟩,⟨(R u113 Z2632 113),Z6715,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z7349,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3883,(R (R (R Z7566 u58 58) u88 88) u122 122),Z146⟩,⟨Z999,(R Z5032 u76 76),Z999,Z999⟩,⟨Z1998,Z5872,Z1998,Z1998⟩,⟨(R u63 Z3024 63),(R Z6914 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4300 u22 22) u86 86),(R Z7752 u104 104),(R u1 Z415 1)⟩,⟨Z1296,(R (R Z5204 u22 22) u86 86),Z1296,Z1296⟩,⟨(R Z2236 u108 108),Z6194,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),(R Z7046 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R Z4764 u72 72),Z676,Z676⟩,⟨Z1464,(R (R Z5359 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6567 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7220 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),(R Z4901 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6750 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R (R (R Z7396 u58 58) u116 116) u122 122),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7491 u88 88),(R u65 Z25 65)⟩,⟨(R Z889 u22 22),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1817,Z5601,Z1817,Z1817⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6799 u88 88) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7648,(R u65 Z227 65)⟩,⟨Z1130,(R (R Z5076 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2050,(R (R Z6026 u58 58) u122 122),Z2050,Z2050⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z6952 u88 88) u104 104),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z484,Z4482,(R (R Z7817 u58 58) u122 122),Z484⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2318,(R (R Z6348 u58 58) u122 122),Z2318,Z2318⟩,⟨(R u63 Z3268 63),(R Z7111 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,(R (R (R Z4796 u22 22) u72 72) u86 86),Z711,Z711⟩,⟨Z1506,(R (R Z5402 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R Z6638 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z7270,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R Z7516 u88 88),(R u65 Z62 65)⟩,⟨Z960,(R Z4958 u76 76),Z960,Z960⟩,⟨(R Z1918 u102 102),Z5748,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z6832 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4114 u76 76),(R Z7685 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1189,(R Z5103 u90 90),Z1189,Z1189⟩,⟨Z2133,Z6096,Z2133,Z2133⟩,⟨(R u127 Z3166 127),Z6982,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4670,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1400,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1400,Z1400⟩,⟨(R u38 Z2353 38),(R (R (R Z6398 u58 58) u88 88) u122 122),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3300 127),(R (R (R Z7157 u58 58) u104 104) u122 122),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4819 u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5428 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),(R (R Z6698 u58 58) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3561,(R Z7309 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z113,Z3860,(R Z7544 u88 88),Z113⟩,⟨Z980,(R Z4988 u76 76),Z980,Z980⟩,⟨(R u38 Z1936 38),Z5850,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6888,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z369,(R (R (R Z4258 u22 22) u86 86) u90 90),(R (R Z7722 u58 58) u122 122),Z369⟩,⟨Z1273,Z5186,Z1273,Z1273⟩,⟨Z2171,Z6156,Z2171,Z2171⟩,⟨(R Z3224 u122 122),(R (R Z7019 u104 104) u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4740 u72 72) u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1425,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1425,Z1425⟩,⟨Z2378,Z6486,Z2378,Z2378⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),(R Z4880 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1630,Z5496,Z1630,Z1630⟩,⟨(R u113 Z2636 113),Z6721,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7355 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3978 u72 72),(R (R Z7596 u58 58) u122 122),(R Z164 u36 36)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5039 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨(R u127 Z3045 127),Z6921,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4306 u22 22) u86 86),(R (R Z7765 u58 58) u122 122),(R u65 Z440 65)⟩,⟨Z1305,Z5218,Z1305,Z1305⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R Z7061 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4771 u72 72),Z689,Z689⟩,⟨Z1469,(R (R Z5365 u22 22) u86 86),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6578,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3436,Z7230,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z788 79),(R Z4906 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6761 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,Z7412,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R (R Z7443 u58 58) u122 122),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5540 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,Z6768,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z183 100),(R Z3998 u72 72),(R (R Z7622 u58 58) u122 122),(R u100 Z183 100)⟩,⟨(R Z1046 u22 22),(R Z5045 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),Z5990,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z6931 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4378 u90 90),(R Z7780 u104 104),(R u65 Z450 65)⟩,⟨Z1341,(R Z5231 u90 90),Z1341,Z1341⟩,⟨(R u44 Z2249 44),(R (R Z6230 u58 58) u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3256 127),(R Z7083 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z4782 u72 72),Z694,Z694⟩,⟨Z1490,(R (R Z5370 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2478,(R (R Z6598 u58 58) u122 122),Z2478,Z2478⟩,⟨Z3456,(R (R Z7237 u58 58) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7503 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5647,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6811 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4071 u76 76),(R Z7660 u104 104),(R u65 Z239 65)⟩,⟨Z1154,(R (R Z5083 u22 22) u86 86),Z1154,Z1154⟩,⟨Z2105,Z6034,Z2105,Z2105⟩,⟨(R u63 Z3126 63),Z6960,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4538,(R (R (R Z7829 u58 58) u104 104) u122 122),(R Z507 u76 76)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨Z2329,(R Z6362 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3273 63),Z7129,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,(R Z4802 u72 72),Z716,Z716⟩,⟨Z1516,(R (R Z5409 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R (R (R Z6652 u58 58) u104 104) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R (R (R Z7277 u58 58) u104 104) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7523 u88 88),(R u65 Z67 65)⟩,⟨Z969,(R Z4965 u76 76),Z969,Z969⟩,⟨(R u38 Z1925 38),Z5825,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2874,(R (R Z6847 u58 58) u122 122),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z320 15),Z4147,(R Z7694 u116 116),(R u15 Z320 15)⟩,⟨Z1200,Z5127,Z1200,Z1200⟩,⟨(R u44 Z2138 44),Z6108,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3200 u58 58),(R Z6994 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u44 Z574 44),Z4710,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1405,(R (R Z5321 u22 22) u86 86),Z1405,Z1405⟩,⟨(R u38 Z2359 38),Z6414,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3324,(R Z7170 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4825 u72 72) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5443,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u116 116) u122 122),(R (R (R Z6706 u58 58) u116 116) u122 122),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3574,(R (R (R Z7319 u58 58) u88 88) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R (R Z7550 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z985,(R Z5006 u76 76),Z985,Z985⟩,⟨(R u38 Z1941 38),Z5858,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2952 113),Z6901,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z377,(R (R Z4282 u22 22) u86 86),(R (R Z7732 u58 58) u122 122),Z377⟩,⟨(R Z1286 u90 90),(R (R (R Z5194 u22 22) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6167 u58 58) u122 122),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3229 u122 122),Z7032,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4749 u72 72) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5339 u22 22) u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2387,Z6540,Z2387,Z2387⟩,⟨Z3395,(R Z7204 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z759 15),(R Z4888 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1654 u88 88),Z5503,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2670 u36 36),Z6731,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3618,(R Z7370 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,Z7451,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5565 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2775 u22 22),(R Z6786 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4034 u72 72),(R Z7630 u116 116),(R u1 Z201 1)⟩,⟨Z1065,(R Z5054 u76 76),Z1065,Z1065⟩,⟨(R u38 Z2034 38),Z6000,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3068,(R Z6943 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z471,(R Z4418 u90 90),(R Z7799 u104 104),Z471⟩,⟨Z1362,Z5239,Z1362,Z1362⟩,⟨(R u44 Z2258 44),(R (R Z6292 u58 58) u122 122),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3260 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R (R (R Z4787 u22 22) u72 72) u86 86),Z702,Z702⟩,⟨Z1496,(R (R Z5393 u22 22) u86 86),Z1496,Z1496⟩,⟨(R Z2504 u104 104),(R Z6604 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3463,(R (R Z7247 u58 58) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7509 u88 88) u116 116),(R u1 Z38 1)⟩,⟨Z940,(R (R (R Z4948 u22 22) u76 76) u86 86),Z940,Z940⟩,⟨(R u38 Z1874 38),Z5735,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2841 127),Z6819,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4078 u76 76),(R Z7669 u104 104),(R u38 Z256 38)⟩,⟨(R Z1176 u88 88),(R (R Z5087 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,Z6052,Z2113,Z2113⟩,⟨(R u127 Z3151 127),Z6973,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4622,(R (R Z7839 u58 58) u122 122),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨Z2344,(R Z6372 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3293 127),(R (R Z7136 u58 58) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z720,(R Z4809 u72 72),Z720,Z720⟩,⟨Z1530,(R (R Z5413 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6668,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3522,Z7288,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R Z7529 u88 88),(R u65 Z71 65)⟩,⟨Z973,(R (R Z4973 u76 76) u90 90),Z973,Z973⟩,⟨(R u38 Z1929 38),Z5835,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2883,(R (R (R Z6868 u58 58) u104 104) u122 122),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z344 79),(R Z4198 u90 90),Z7708,(R u79 Z344 79)⟩,⟨(R Z1204 u22 22),Z5144,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2145,Z6132,Z2145,Z2145⟩,⟨Z3211,(R (R Z7000 u58 58) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u44 Z585 44),Z4730,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1409,(R (R Z5325 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2364,Z6442,Z2364,Z2364⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z746 79),(R Z4852 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5461,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z6712 u58 58) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R Z7340 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R (R (R Z7563 u58 58) u88 88) u122 122),(R u65 Z130 65)⟩,⟨Z989,(R Z5010 u76 76),Z989,Z989⟩,⟨(R u38 Z1948 38),Z5865,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2958 113),Z6907,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4297 u22 22) u86 86),Z7746,(R u1 Z408 1)⟩,⟨Z1291,(R (R Z5200 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u44 Z2191 44),Z6182,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3237 63),(R Z7039 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4754 u72 72) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R Z5350 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2396 u102 102),Z6562,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3413,(R (R Z7212 u88 88) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z763 15),(R Z4898 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5507,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6746,Z2700,Z2700⟩,⟨Z3633,(R Z7381 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R (R (R Z7473 u58 58) u104 104) u122 122),(R u65 Z21 65)⟩,⟨(R Z886 u22 22),(R Z4934 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u100 Z1798 100),(R Z5574 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2801 u86 86),(R Z6794 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R Z7642 u58 58) u122 122),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R Z5073 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2044 38),(R Z6018 u116 116),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6948 u88 88),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z478,Z4458,Z7806,Z478⟩,⟨Z1369,Z5260,Z1369,Z1369⟩,⟨Z2300,Z6314,Z2300,Z2300⟩,⟨(R u63 Z3265 63),Z7105,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R (R (R Z4793 u22 22) u72 72) u86 86),Z708,Z708⟩,⟨Z1501,(R (R Z5399 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2517 49),(R (R Z6627 u58 58) u122 122),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3488,Z7255,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R Z7513 u88 88),(R u1 Z43 1)⟩,⟨Z950,(R (R Z4952 u76 76) u90 90),Z950,Z950⟩,⟨Z1912,Z5740,Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z6827,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4100 u76 76),(R (R Z7677 u58 58) u122 122),(R (R Z295 u72 72) u102 102)⟩,⟨Z1181,Z5098,Z1181,Z1181⟩,⟨Z2122,Z6070,Z2122,Z2122⟩,⟨(R u127 Z3162 127),(R Z6979 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4646,(R (R (R Z7850 u58 58) u116 116) u122 122),(R u15 Z524 15)⟩,⟨Z1397,Z5309,Z1397,Z1397⟩,⟨(R u38 Z2350 38),(R Z6386 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3297 127),(R (R Z7151 u58 58) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4813 u72 72) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5417 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),(R Z6690 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,(R (R Z7292 u58 58) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3841,(R (R Z7539 u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z977,(R (R Z4978 u76 76) u90 90),Z977,Z977⟩,⟨(R u38 Z1933 38),Z5843,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z6883 u58 58) u122 122),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z359,Z4242,(R Z7716 u104 104),Z359⟩,⟨Z1236,Z5175,Z1236,Z1236⟩,⟨Z2154,(R Z6142 u104 104),Z2154,Z2154⟩,⟨Z3218,Z7014,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4736 u72 72) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1413,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1413,Z1413⟩,⟨(R u38 Z2368 38),Z6458,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3355,(R Z7185 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z750 79),(R Z4857 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1627,Z5487,Z1627,Z1627⟩,⟨(R u113 Z2633 113),(R Z6717 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,(R Z7350 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z152,Z3884,(R (R Z7577 u58 58) u122 122),Z152⟩,⟨Z1004,(R Z5033 u76 76),Z1004,Z1004⟩,⟨Z2001,Z5954,Z2001,Z2001⟩,⟨(R u63 Z3025 63),Z6915,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4302 u22 22) u86 86),(R (R (R Z7753 u58 58) u104 104) u122 122),(R u1 Z426 1)⟩,⟨Z1299,(R (R Z5205 u22 22) u86 86),Z1299,Z1299⟩,⟨(R Z2237 u108 108),Z6196,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),Z7051,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z680,(R Z4767 u72 72),Z680,Z680⟩,⟨Z1465,(R (R Z5360 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6568 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,Z7225,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),(R Z4902 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5518 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),Z6752,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3642,(R (R Z7397 u58 58) u122 122),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R (R Z7494 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z906,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z906,Z906⟩,⟨(R u100 Z1848 100),Z5605,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6802 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4061 u76 76),(R Z7649 u116 116),(R u65 Z232 65)⟩,⟨Z1132,(R (R Z5077 u22 22) u86 86),Z1132,Z1132⟩,⟨Z2083,(R (R Z6027 u58 58) u122 122),Z2083,Z2083⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6955 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z485,Z4498,(R (R Z7820 u104 104) u116 116),Z485⟩,⟨Z1376,Z5288,Z1376,Z1376⟩,⟨Z2319,(R Z6350 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R Z7115 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,(R (R (R Z4797 u22 22) u72 72) u86 86),Z712,Z712⟩,⟨Z1507,(R (R Z5404 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2527 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R (R Z7271 u58 58) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R Z7518 u88 88),(R u65 Z63 65)⟩,⟨Z964,(R Z4960 u76 76),Z964,Z964⟩,⟨(R Z1919 u102 102),Z5750,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R Z6836 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4118 u76 76),(R (R (R Z7686 u58 58) u116 116) u122 122),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1190,(R Z5104 u90 90),Z1190,Z1190⟩,⟨Z2134,(R (R Z6098 u58 58) u122 122),Z2134,Z2134⟩,⟨Z3177,(R Z6985 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1401,(R (R Z5315 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2355,(R (R (R Z6399 u58 58) u88 88) u122 122),Z2355,Z2355⟩,⟨Z3316,(R (R Z7162 u58 58) u122 122),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4820 u72 72) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5430 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),(R (R Z6699 u58 58) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3563,(R Z7310 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R (R Z7545 u58 58) u88 88) u122 122),(R u65 Z115 65)⟩,⟨Z981,(R Z4989 u76 76),Z981,Z981⟩,⟨(R u38 Z1937 38),Z5852,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2912,Z6889,Z2912,Z2912⟩⟩,⟨⟨Z372,(R (R Z4262 u22 22) u86 86),Z7728,Z372⟩,⟨Z1274,Z5187,Z1274,Z1274⟩,⟨Z2180,(R Z6158 u116 116),Z2180,Z2180⟩,⟨(R Z3225 u122 122),(R Z7020 u104 104),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4744 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1427,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1427,Z1427⟩,⟨Z2380,(R (R Z6490 u58 58) u122 122),Z2380,Z2380⟩,⟨Z3378,Z7192,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),(R Z4881 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1631,Z5497,Z1631,Z1631⟩,⟨(R Z2645 u116 116),Z6727,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3614,(R Z7359 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z3982 u72 72),(R (R Z7604 u58 58) u122 122),(R Z165 u36 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5040 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2019,Z5972,Z2019,Z2019⟩,⟨(R u127 Z3049 127),Z6922,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4308 u22 22) u86 86),(R Z7766 u116 116),(R u65 Z441 65)⟩,⟨Z1309,Z5219,Z1309,Z1309⟩,⟨(R u44 Z2243 44),(R Z6206 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3252 127),(R (R Z7067 u58 58) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R Z4776 u72 72),Z690,Z690⟩,⟨Z1470,(R (R Z5366 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R Z7231 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4907 u76 76) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1712,(R Z5531 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6762,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R Z7416 u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7445,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5541 u90 90),Z1765,Z1765⟩,⟨(R u38 Z2756 38),Z6769,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4002 u72 72),(R Z7627 u116 116),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1048 u22 22),(R Z5046 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,Z5992,Z2029,Z2029⟩,⟨(R u127 Z3061 127),(R Z6932 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4390 u90 90),(R (R (R Z7781 u58 58) u104 104) u122 122),(R u65 Z452 65)⟩,⟨Z1343,(R Z5232 u90 90),Z1343,Z1343⟩,⟨(R u44 Z2252 44),(R (R Z6231 u58 58) u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3257 127),(R Z7084 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R (R (R Z4784 u22 22) u72 72) u86 86),Z695,Z695⟩,⟨Z1491,(R (R Z5371 u22 22) u86 86),Z1491,Z1491⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6599 u58 58) u122 122),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3458,Z7238,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7504 u88 88),Z35⟩,⟨Z917,(R (R (R Z4945 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5650,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),Z6816,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,(R Z4074 u76 76),Z7663,Z244⟩,⟨Z1168,(R (R Z5084 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2107,Z6042,Z2107,Z2107⟩,⟨(R u63 Z3127 63),Z6969,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4542,(R (R Z7830 u104 104) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,Z5299,Z1389,Z1389⟩,⟨Z2330,(R Z6364 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3274 63),(R Z7130 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z717,(R Z4806 u72 72),Z717,Z717⟩,⟨Z1519,(R (R Z5410 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6660,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,Z7281,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R (R Z7524 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z970,(R (R Z4966 u76 76) u90 90),Z970,Z970⟩,⟨(R u38 Z1926 38),Z5826,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2875,(R Z6865 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z340 79),Z4158,Z7695,(R u79 Z340 79)⟩,⟨Z1201,Z5137,Z1201,Z1201⟩,⟨(R u44 Z2140 44),Z6110,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3201,Z6997,Z3201,Z3201⟩⟩,⟨⟨Z579,Z4714,Z579,Z579⟩,⟨Z1406,(R (R Z5322 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2360,Z6418,Z2360,Z2360⟩,⟨Z3325,(R (R (R Z7171 u58 58) u116 116) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z4827 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5457,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R (R (R Z6707 u58 58) u116 116) u122 122),Z2594,Z2594⟩,⟨Z3575,Z7321,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R (R (R Z7551 u58 58) u88 88) u104 104) u122 122),(R u65 Z127 65)⟩,⟨Z986,(R Z5007 u76 76),Z986,Z986⟩,⟨(R u38 Z1942 38),Z5860,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2953 113),(R Z6903 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z378,(R (R Z4286 u22 22) u86 86),(R Z7741 u104 104),Z378⟩,⟨Z1287,(R (R Z5195 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2187 u122 122),(R (R Z6168 u58 58) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3232 63),(R Z7034 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4750 u72 72) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5341 u22 22) u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2390,Z6548,Z2390,Z2390⟩,⟨Z3397,(R Z7205 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z760 15),(R Z4890 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,Z5504,Z1655,Z1655⟩,⟨(R Z2671 u36 36),(R Z6734 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3619,Z7375,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7466,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5568 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,(R Z6790 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z211 1),(R Z4038 u72 72),(R (R (R Z7631 u58 58) u116 116) u122 122),(R u1 Z211 1)⟩,⟨(R Z1070 u86 86),(R Z5055 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨Z3071,Z6944,Z3071,Z3071⟩⟩,⟨⟨Z472,Z4426,(R (R Z7800 u104 104) u116 116),Z472⟩,⟨Z1363,Z5243,Z1363,Z1363⟩,⟨(R u44 Z2261 44),(R Z6294 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3261 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z703,(R (R (R Z4788 u22 22) u72 72) u86 86),Z703,Z703⟩,⟨Z1497,(R (R Z5394 u22 22) u86 86),Z1497,Z1497⟩,⟨(R (R Z2505 u104 104) u108 108),Z6608,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3464,Z7249,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7510 u88 88),(R u1 Z39 1)⟩,⟨Z941,(R (R (R Z4949 u22 22) u76 76) u86 86),Z941,Z941⟩,⟨(R u38 Z1875 38),Z5736,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2846 127),Z6821,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4090 u76 76),(R (R Z7670 u104 104) u116 116),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),(R Z5088 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2115,Z6059,Z2115,Z2115⟩,⟨(R u127 Z3152 127),Z6974,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4630,(R Z7840 u116 116),Z512⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2345,(R (R Z6374 u88 88) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3294 127),(R (R Z7144 u58 58) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z721,(R Z4810 u72 72),Z721,Z721⟩,⟨Z1536,(R (R Z5414 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R (R Z6670 u58 58) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3525,(R (R Z7289 u58 58) u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R (R (R Z7530 u58 58) u88 88) u122 122),Z87⟩,⟨Z974,(R (R Z4975 u76 76) u90 90),Z974,Z974⟩,⟨(R u38 Z1930 38),Z5837,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2884,(R (R Z6873 u58 58) u122 122),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z346 79),Z4202,Z7710,(R u79 Z346 79)⟩,⟨(R Z1205 u22 22),Z5147,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2147 44),Z6136,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3212,(R Z7009 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z586,(R (R Z4733 u72 72) u76 76),Z586,Z586⟩,⟨Z1410,(R (R Z5326 u22 22) u86 86),Z1410,Z1410⟩,⟨(R u38 Z2365 38),(R (R Z6446 u58 58) u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3345,Z7177,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),(R Z4853 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6713,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3585,Z7343,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R (R Z7564 u88 88) u116 116),Z139⟩,⟨Z990,(R Z5011 u76 76),Z990,Z990⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨(R Z2961 u122 122),Z6909,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4298 u22 22) u86 86),(R Z7750 u104 104),(R u1 Z411 1)⟩,⟨Z1293,(R (R Z5201 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2229,Z6186,Z2229,Z2229⟩,⟨(R u63 Z3238 63),Z7043,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4757 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R (R Z5352 u22 22) u86 86),Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z6564,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3417,(R Z7213 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z764 15),(R Z4899 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6747 u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R (R (R Z7382 u58 58) u104 104) u122 122),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R Z7486 u116 116),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z4935 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u100 Z1799 100),(R Z5576 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6795 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7644,(R u65 Z225 65)⟩,⟨Z1075,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1075,Z1075⟩,⟨(R u38 Z2045 38),(R Z6020 u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6949 u88 88),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z481,Z4462,Z7813,Z481⟩,⟨Z1370,Z5264,Z1370,Z1370⟩,⟨Z2305,Z6318,Z2305,Z2305⟩,⟨(R u63 Z3266 63),(R (R Z7106 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,(R (R (R Z4794 u22 22) u72 72) u86 86),Z709,Z709⟩,⟨Z1503,(R (R Z5400 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R (R Z6628 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R (R Z7256 u58 58) u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7514 u88 88),(R u1 Z44 1)⟩,⟨Z951,(R Z4953 u76 76),Z951,Z951⟩,⟨Z1913,Z5741,Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R (R Z6828 u58 58) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4106 u76 76),Z7683,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1187,Z5100,Z1187,Z1187⟩,⟨Z2130,(R Z6090 u116 116),Z2130,Z2130⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4654,(R (R (R Z7852 u58 58) u116 116) u122 122),(R u15 Z531 15)⟩,⟨Z1398,Z5310,Z1398,Z1398⟩,⟨Z2351,(R Z6388 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3298 127),(R Z7154 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4815 u72 72) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5420 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2545 49),(R Z6692 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3546,(R Z7300 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7542 u88 88),(R u1 Z101 1)⟩,⟨Z978,(R Z4980 u76 76),Z978,Z978⟩,⟨(R u38 Z1934 38),Z5847,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6884,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z365,Z4246,(R (R (R Z7717 u58 58) u104 104) u122 122),Z365⟩,⟨Z1239,Z5177,Z1239,Z1239⟩,⟨Z2167,(R Z6144 u104 104),Z2167,Z2167⟩,⟨Z3219,(R (R Z7015 u58 58) u122 122),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1414,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1414,Z1414⟩,⟨Z2375,(R Z6466 u104 104),Z2375,Z2375⟩,⟨Z3357,Z7186,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4858 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1628,Z5491,Z1628,Z1628⟩,⟨(R u113 Z2634 113),Z6719,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,(R (R Z7352 u58 58) u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z158,Z3885,Z7584,Z158⟩,⟨Z1010,(R Z5034 u76 76),Z1010,Z1010⟩,⟨Z2002,Z5962,Z2002,Z2002⟩,⟨(R u63 Z3031 63),(R (R Z6916 u58 58) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4303 u22 22) u86 86),(R (R Z7758 u58 58) u122 122),(R u65 Z434 65)⟩,⟨Z1300,(R (R Z5206 u22 22) u86 86),Z1300,Z1300⟩,⟨(R Z2238 u108 108),Z6198,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7052 u58 58) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,(R (R (R Z4768 u22 22) u72 72) u86 86),Z682,Z682⟩,⟨Z1466,(R (R Z5361 u22 22) u86 86),Z1466,Z1466⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6570,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R (R Z7226 u58 58) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z768 15),(R Z4903 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5519 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6753,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3644,(R Z7400 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R (R (R Z7500 u58 58) u88 88) u122 122),(R u65 Z28 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5606,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2806,(R (R Z6803 u88 88) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4066 u76 76) u90 90),Z7650,(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5080 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2084,(R (R Z6028 u58 58) u122 122),Z2084,Z2084⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z6956 u88 88) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z492,Z4502,(R Z7821 u104 104),Z492⟩,⟨Z1377,Z5290,Z1377,Z1377⟩,⟨Z2326,(R Z6352 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3270 63),(R (R Z7117 u58 58) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z713,(R (R (R Z4798 u22 22) u72 72) u86 86),Z713,Z713⟩,⟨Z1510,(R (R Z5405 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7274 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R (R Z7519 u88 88) u116 116),(R u65 Z64 65)⟩,⟨Z965,(R Z4962 u76 76),Z965,Z965⟩,⟨(R Z1920 u102 102),Z5752,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2866,(R (R Z6838 u58 58) u122 122),Z2866,Z2866⟩⟩,⟨⟨Z300,(R (R Z4126 u22 22) u86 86),(R (R Z7687 u58 58) u122 122),Z300⟩,⟨Z1191,(R Z5111 u90 90),Z1191,Z1191⟩,⟨Z2135,(R (R Z6099 u58 58) u122 122),Z2135,Z2135⟩,⟨Z3197,Z6988,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4682,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,(R (R Z5316 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u38 Z2356 38),(R (R (R Z6400 u58 58) u88 88) u122 122),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3317,(R Z7167 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4821 u72 72) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R u113 Z2573 113),(R (R Z6700 u58 58) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3564,(R (R Z7313 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R (R Z7546 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z982,(R Z4991 u76 76),Z982,Z982⟩,⟨(R u38 Z1938 38),Z5853,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2929 49),(R Z6894 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z374,(R (R Z4266 u22 22) u86 86),(R (R Z7729 u58 58) u122 122),Z374⟩,⟨(R Z1282 u90 90),Z5188,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6160 u116 116),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3226 u122 122),(R (R (R Z7021 u58 58) u104 104) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4745 u72 72) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1429,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1429,Z1429⟩,⟨Z2381,(R (R Z6492 u58 58) u122 122),Z2381,Z2381⟩,⟨Z3392,(R Z7195 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z755 79),(R Z4883 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1644,Z5498,Z1644,Z1644⟩,⟨Z2652,(R Z6728 u116 116),Z2652,Z2652⟩,⟨Z3615,Z7360,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z3986 u22 22) u72 72) u86 86),(R (R Z7611 u58 58) u122 122),(R Z166 u36 36)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5041 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z2024 u104 104),(R Z5974 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3050 127),(R Z6925 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4310 u22 22) u86 86),(R (R (R Z7767 u58 58) u116 116) u122 122),(R u65 Z446 65)⟩,⟨(R Z1310 u58 58),Z5220,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u44 Z2245 44),Z6212,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3253 127),Z7071,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,(R Z4778 u72 72),Z691,Z691⟩,⟨Z1478,(R (R Z5367 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,Z7234,Z3451,Z3451⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4910 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1736 u36 36),(R Z5535 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z6763 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3672,(R (R Z7422 u58 58) u122 122),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R Z7446 u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4923 u76 76) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1783,(R Z5562 u90 90),Z1783,Z1783⟩,⟨(R u38 Z2765 38),(R Z6776 u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z194,(R Z4006 u72 72),Z7628,Z194⟩,⟨Z1063,(R Z5051 u76 76),Z1063,Z1063⟩,⟨(R u38 Z2032 38),Z5994,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3062 127),Z6936,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4406 u90 90),(R Z7794 u116 116),Z459⟩,⟨Z1355,(R Z5234 u90 90),Z1355,Z1355⟩,⟨(R u44 Z2254 44),(R (R Z6232 u58 58) u122 122),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3258 127),(R Z7085 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z696,(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90),Z696,Z696⟩,⟨Z1494,(R (R Z5372 u22 22) u86 86),Z1494,Z1494⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6600 u58 58) u122 122),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3460,(R Z7245 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R (R Z7505 u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z922,(R (R (R Z4946 u22 22) u76 76) u86 86),Z922,Z922⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z6817 u58 58) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,(R Z4075 u76 76),Z7665,Z247⟩,⟨Z1171,(R (R Z5085 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2110,(R Z6046 u88 88),Z2110,Z2110⟩,⟨(R u63 Z3128 63),(R (R Z6970 u58 58) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4543,(R (R (R (R Z7831 u58 58) u104 104) u116 116) u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2342,(R Z6366 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3291 127),(R Z7134 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z718,(R Z4807 u72 72),Z718,Z718⟩,⟨(R Z1525 u22 22),(R (R Z5411 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2534 113),(R Z6662 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,(R (R Z7282 u58 58) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R Z7527 u88 88),(R u65 Z69 65)⟩,⟨Z971,(R (R Z4968 u76 76) u90 90),Z971,Z971⟩,⟨(R u38 Z1927 38),Z5832,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2878,(R (R Z6866 u104 104) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R (R Z7696 u58 58) u122 122),(R u79 Z341 79)⟩,⟨Z1202,Z5141,Z1202,Z1202⟩,⟨Z2141,(R Z6116 u88 88),Z2141,Z2141⟩,⟨(R Z3202 u58 58),(R Z6998 u116 116),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u44 Z580 44),Z4718,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1407,(R (R Z5323 u22 22) u86 86),Z1407,Z1407⟩,⟨(R u38 Z2362 38),Z6426,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3327,(R (R Z7172 u58 58) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R Z4836 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z6710 u58 58) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3577,(R Z7325 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R (R (R Z7556 u58 58) u88 88) u122 122),(R u65 Z128 65)⟩,⟨Z987,(R Z5008 u76 76),Z987,Z987⟩,⟨(R u38 Z1943 38),Z5862,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2955 113),Z6905,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z379,(R (R Z4290 u22 22) u86 86),Z7744,Z379⟩,⟨Z1289,(R (R Z5196 u22 22) u86 86),Z1289,Z1289⟩,⟨(R (R Z2188 u108 108) u122 122),Z6172,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3233 63),(R (R (R Z7035 u58 58) u116 116) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1445 u76 76),(R (R Z5348 u22 22) u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2393,(R Z6558 u116 116),Z2393,Z2393⟩,⟨Z3399,(R (R Z7208 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z761 15),(R Z4891 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),Z5505,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2672 u36 36),Z6737,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3620,(R Z7377 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R (R Z7471 u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z864,(R Z4931 u76 76),Z864,Z864⟩,⟨(R u100 Z1796 100),(R Z5569 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2790,Z6791,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z212 1),(R Z4042 u72 72),(R (R Z7632 u58 58) u122 122),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),(R Z5056 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2039,Z6008,Z2039,Z2039⟩,⟨(R u44 Z3091 44),(R (R Z6945 u58 58) u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z475,Z4438,(R Z7801 u104 104),Z475⟩,⟨Z1364,Z5244,Z1364,Z1364⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6300,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3262 127),(R Z7093 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z705,(R (R (R Z4791 u22 22) u72 72) u86 86),Z705,Z705⟩,⟨Z1499,(R (R Z5395 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z6620 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,(R Z7250 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R (R (R Z7511 u58 58) u88 88) u122 122),(R u1 Z40 1)⟩,⟨Z948,(R (R (R Z4950 u22 22) u76 76) u86 86),Z948,Z948⟩,⟨Z1886,Z5737,Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6822 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4097 u76 76),(R Z7671 u104 104),(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),Z5094,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2116,Z6064,Z2116,Z2116⟩,⟨(R u127 Z3153 127),(R Z6975 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4634,(R (R Z7842 u58 58) u122 122),(R u15 Z518 15)⟩,⟨Z1395,Z5307,Z1395,Z1395⟩,⟨Z2347,(R (R Z6376 u88 88) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3295 127),(R Z7149 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z722,(R Z4811 u72 72),Z722,Z722⟩,⟨Z1542,(R (R Z5415 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2541,(R (R Z6671 u58 58) u122 122),Z2541,Z2541⟩,⟨Z3536,(R Z7290 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R (R Z7532 u88 88) u104 104),Z88⟩,⟨Z975,(R (R Z4976 u76 76) u90 90),Z975,Z975⟩,⟨(R u38 Z1931 38),Z5840,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6881 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z349 u72 72),Z4206,(R Z7714 u104 104),(R Z349 u72 72)⟩,⟨(R Z1208 u22 22),Z5173,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2149 44),Z6138,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3213,Z7012,Z3213,Z3213⟩⟩,⟨⟨Z618,(R (R Z4734 u72 72) u76 76),Z618,Z618⟩,⟨Z1411,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1411,Z1411⟩,⟨(R u38 Z2366 38),(R (R Z6448 u58 58) u122 122),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3351,Z7178,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),(R Z4855 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6714,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z7345,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R (R (R (R Z7565 u58 58) u88 88) u116 116) u122 122),Z141⟩,⟨Z998,(R Z5030 u76 76),Z998,Z998⟩,⟨Z1978,Z5870,Z1978,Z1978⟩,⟨Z3018,(R Z6910 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4299 u22 22) u86 86),(R (R Z7751 u104 104) u116 116),(R u1 Z414 1)⟩,⟨Z1294,(R (R Z5202 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2230,Z6192,Z2230,Z2230⟩,⟨(R u63 Z3239 63),Z7045,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,(R Z4761 u72 72),Z671,Z671⟩,⟨Z1455,(R (R Z5356 u22 22) u86 86),Z1455,Z1455⟩,⟨(R Z2400 u102 102),(R (R Z6566 u58 58) u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3418,(R (R (R Z7214 u58 58) u88 88) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z765 15),(R Z4900 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6748,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R Z7395 u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R Z7490 u88 88),(R u65 Z24 65)⟩,⟨Z888,(R Z4936 u76 76),Z888,Z888⟩,⟨(R u100 Z1800 100),(R Z5581 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6796 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7645 u104 104),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z5075 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u38 Z2046 38),Z6022,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6951 u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z483,Z4470,(R Z7815 u116 116),Z483⟩,⟨Z1371,Z5265,Z1371,Z1371⟩,⟨Z2316,(R (R Z6346 u58 58) u122 122),Z2316,Z2316⟩,⟨(R u63 Z3267 63),Z7107,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R (R (R Z4795 u22 22) u72 72) u86 86),Z710,Z710⟩,⟨Z1504,(R (R Z5401 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6632 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,(R Z7265 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R Z7515 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z952,(R Z4955 u76 76),Z952,Z952⟩,⟨Z1917,Z5747,Z1917,Z1917⟩,⟨Z2855,Z6829,Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4110 u76 76),(R (R Z7684 u58 58) u122 122),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1188,Z5101,Z1188,Z1188⟩,⟨Z2131,(R Z6092 u116 116),Z2131,Z2131⟩,⟨(R u127 Z3164 127),(R (R Z6981 u58 58) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4662,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,Z5312,Z1399,Z1399⟩,⟨Z2352,(R Z6396 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3299 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4818 u72 72) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),(R Z5427 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2547 49),Z6696,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3547,(R Z7308 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R (R Z7543 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z979,(R Z4987 u76 76),Z979,Z979⟩,⟨(R u38 Z1935 38),Z5849,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6887 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z366,(R (R Z4254 u22 22) u86 86),Z7719,Z366⟩,⟨Z1260,Z5183,Z1260,Z1260⟩,⟨Z2169,Z6146,Z2169,Z2169⟩,⟨Z3223,(R Z7018 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4738 u72 72) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1420,(R (R (R Z5333 u22 22) u86 86) u90 90),Z1420,Z1420⟩,⟨Z2377,(R Z6482 u116 116),Z2377,Z2377⟩,⟨Z3359,(R (R Z7187 u58 58) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4877 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,Z5495,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6720,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,Z7354,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3886,(R (R Z7587 u58 58) u122 122),(R Z163 u36 36)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5035 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2015,Z5964,Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z6918 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4304 u22 22) u86 86),Z7764,(R u65 Z437 65)⟩,⟨Z1302,(R (R Z5207 u22 22) u86 86),Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6200,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),Z7057,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R (R Z4770 u72 72) u90 90),Z688,Z688⟩,⟨Z1467,(R (R Z5362 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6574 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,Z7228,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5520 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6757 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,(R (R Z7404 u88 88) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7501 u88 88),(R u65 Z29 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5636,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6804 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4069 u76 76),(R (R Z7651 u58 58) u122 122),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z5081 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2096,Z6030,Z2096,Z2096⟩,⟨Z3124,(R Z6957 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z503,Z4506,(R (R Z7827 u104 104) u116 116),Z503⟩,⟨Z1381,Z5292,Z1381,Z1381⟩,⟨Z2327,(R Z6354 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3271 63),(R Z7121 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z714,(R (R Z4799 u72 72) u90 90),Z714,Z714⟩,⟨Z1512,(R (R Z5406 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R Z6648 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R (R Z7275 u104 104) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R Z7520 u88 88),(R u65 Z65 65)⟩,⟨Z966,(R Z4963 u76 76),Z966,Z966⟩,⟨(R Z1922 u102 102),Z5822,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,(R Z6841 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4127 u22 22) u86 86),Z7689,(R u15 Z308 15)⟩,⟨Z1192,(R Z5112 u90 90),Z1192,Z1192⟩,⟨Z2136,(R (R Z6100 u58 58) u122 122),Z2136,Z2136⟩,⟨(R Z3198 u58 58),Z6990,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z557 79),Z4686,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R (R Z5319 u22 22) u86 86),Z1403,Z1403⟩,⟨(R u38 Z2357 38),Z6402,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3318,Z7168,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4822 u72 72) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5439,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6702 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3566,(R (R Z7317 u88 88) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R (R Z7548 u88 88) u104 104),(R u65 Z117 65)⟩,⟨Z983,(R Z5004 u76 76),Z983,Z983⟩,⟨(R u38 Z1939 38),Z5855,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2932 49),Z6899,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z375,(R (R Z4270 u22 22) u86 86),(R Z7730 u116 116),Z375⟩,⟨(R Z1283 u90 90),Z5189,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u108 108),Z6164,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3227,Z7025,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u72 72) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1438,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1438,Z1438⟩,⟨Z2384,(R (R Z6530 u58 58) u122 122),Z2384,Z2384⟩,⟨Z3393,Z7200,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z757 79),(R Z4886 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1645,Z5499,Z1645,Z1645⟩,⟨Z2658,Z6729,Z2658,Z2658⟩,⟨Z3616,(R (R Z7361 u58 58) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z3988 u22 22) u72 72) u86 86),(R (R Z7615 u104 104) u116 116),(R Z167 u36 36)⟩,⟨Z1023,(R Z5043 u76 76),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z5978,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6929 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4358,(R (R Z7768 u58 58) u122 122),(R u65 Z447 65)⟩,⟨(R Z1311 u58 58),(R Z5222 u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u44 Z2246 44),(R Z6222 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),(R (R Z7081 u58 58) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4780 u72 72),Z692,Z692⟩,⟨Z1479,(R (R Z5368 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6592 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7235 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4917 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1752 100),(R Z5538 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2744 113),(R Z6765 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,(R Z7427 u104 104),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30303 ok30303)
