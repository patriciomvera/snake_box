import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s30516 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195205) (lf 134153975529546) (lf 90119)) (node (lf 96218610196615) (lf 774711499716657192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237857281687560) (lf 1004406083345154104) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 909808495837659156) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368171745412) (lf 3473785) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538393350181) (lf 136351119769646) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132995510293) (lf 6567707497755597504520) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 909835981346619428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 16107044899) (lf 14161207443) (lf 14161207443)) (node (lf 4094107685) (lf 105012487356424) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605853) (lf 891787500258377736) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 945863679390810160) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 954848888546885656) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 122607492284452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 111057922768908) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 954855485617012776) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628107) (lf 1004423676336767044) (lf 7315628107) (lf 7315628107)) (node (lf 7449731119) (lf 828753594659684388) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946263563) (lf 756694357259911184) (lf 1946263563) (lf 1946263563)) (node (lf 26941189349415) (lf 12482838586) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832803989) (lf 846751500763168776) (lf 14832803989) (lf 14832803989)) (node (lf 7986896951) (lf 828753594659766310) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558702747794) (lf 85771570872336) (lf 116558702747794) (lf 116558702747794)) (node (lf 93696104730989123407757334) (lf 1098983321566609416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 882786895388639244) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 1098999263142838320) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651873428) (lf 1135001672419213336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905906333) (lf 12818677796) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 990873288056274964) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 990893080339775544) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 116559775957036) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 1098987173548294214) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 7248150564) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 116559171977240) (lf 11745239183) (lf 11745239183)) (node (lf 26941189333009) (lf 123159127523406) (lf 26941189333009) (lf 26941189333009)) (node (lf 15101255893) (lf 846751500763267080) (lf 15101255893) (lf 15101255893)) (node (lf 13872496543863466164280) (lf 93465736511530) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 963870385950048390) (lf 7895981161854204739600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639543) (lf 111063492804620) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 93461709930508) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 107764085456946) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 16912449560) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 1099000915765919782) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 6789203541226405904404) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 12617351228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 13745036271623) (lf 13745036271623)) (node (lf 102815948431499) (lf 8265123224305089069100) (lf 102815948431499) (lf 102815948431499)) (node (lf 133604958691475) (lf 1098993770618060882) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 990893079265738788) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 13087653934) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 136354072559706) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 6936804508817045258248) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 1044932977064558640) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 891817739512496148) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942183) (lf 909828284765110284) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 8560280139982768406578) (lf 8658067553) (lf 8658067553))) (node (node (lf 123156108116112) (lf 102265050841116) (lf 123156108116112) (lf 123156108116112)) (node (lf 56630687883271) (lf 122609640030256) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803303) (lf 7453331363877431509012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 8117513256112264724548) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 127557442535506) (lf 1106053)) (node (lf 100617059360903) (lf 100066832859176) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181393995) (lf 1004411580903374904) (lf 7181393995) (lf 7181393995)) (node (lf 15772246187) (lf 127553281785876) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 59927477755949) (lf 9150539919346505515054) (lf 59927477755949) (lf 59927477755949)) (node (lf 12544308438262509764628) (lf 7305577260705321746440) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641205973) (lf 108858899480612) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204069) (lf 122604673597448) (lf 7852204069) (lf 7852204069)) (node (lf 8389402717) (lf 127552476479496) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 13288128560) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 774711497837576216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 107764957872164) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 15570108428) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 9002893914660080746552) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 9150539916047970631720) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241689613) (lf 1099000917779185732) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 1044926379994693668) (lf 16175194287) (lf 16175194287))) (node (node (lf 3020038157) (lf 9664225296) (lf 3020038157) (lf 3020038157)) (node (lf 96218744414351) (lf 131953878499386) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 9127100424) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 8560118003799113007142) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 9150287701274697891856) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 14965571596) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053717661) (lf 1044916484389896204) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345000124) (lf 7231952437086679138354) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 1135002771930857496) (lf 270351) (lf 270351)) (node (lf 138551150084252) (lf 1004396186532397094) (lf 138551150084252) (lf 138551150084252)) (node (lf 7986815079) (lf 747678905225494548) (lf 7986815079) (lf 7986815079)) (node (lf 3522841) (lf 7453367414664683094076) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513416) (lf 131952938975276) (lf 101166412513416) (lf 101166412513416)) (node (lf 50033618231379) (lf 1004423676739420234) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188991536) (lf 882803388063301668) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 62125695672361) (lf 117661971955796) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354475983060) (lf 990866690986606600) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130805) (lf 107763548586026) (lf 16712130805) (lf 16712130805))) (node (node (lf 18143619751945) (lf 9150359758868735950864) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825541145) (lf 14966161420) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 103358119936012) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 8117459203021131530290) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 1008922871206674456) (lf 1564815) (lf 1564815)) (node (lf 5704851525) (lf 860288695306485802) (lf 5704851525) (lf 5704851525)) (node (lf 62129454243913) (lf 97866467393556) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326245) (lf 1098981670956924988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 9150666019036560490540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043744303020015894674) (lf 1099005865245966440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 882808885621522468) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 589859) (lf 87970662170760) (lf 87970662170760)) (node (lf 1089973376418857106) (lf 138553498501216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 8560117987306438590472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 12348489776) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 9150539902853831098384) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124557991190806554) (lf 12819005460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106994141370981130044981282) (lf 882808885621522444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 7231970454783723536440) (lf 17249050873) (lf 17249050873))) (node (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 1004403883919212594) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789388457) (lf 9002857866071852417044) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 1044942872938086468) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 134155183489116) (lf 1138823)) (node (lf 8486285992611741450374) (lf 113260972589096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 122607895412792) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389533805) (lf 9002956945263654748180) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 117659958689846) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916693) (lf 8559955857719852957704) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461982863572) (lf 14764703780) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190542357) (lf 116553870278691) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852236821) (lf 882810539452432392) (lf 7852236821) (lf 7852236821)) (node (lf 6241820701) (lf 9003001974662858768392) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 14093533232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 954855485616750616) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 111063492804644) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 134148204101644) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 111063023042616) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 9298239969427482083368) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495254456089477132) (lf 14966898758) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16040911023) (lf 11408850980) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 95668450738200) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 14227767368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 1098953083654012936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 9002920926362240368678) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 756683907067609104) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 14965669900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 93461307228172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 8560118010396182773810) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 589848) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 1004410480183771174) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 846758097833033748) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 882808888305942588) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 1116987273641525292) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 14967079004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541480) (lf 1044932977064558628) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 26939175854093) (lf 11275624488) (lf 26939175854093) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 138552693194836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16644833494) (lf 7231925392399170682888) (lf 16644833494) (lf 16644833494)) (node (lf 16712130745) (lf 127554758180906) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345598996) (lf 102264245534736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297257) (lf 122605478903828) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922144) (lf 120952453464076) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 909824988512075826) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 92369446043676) (lf 2214830097) (lf 2214830097)) (node (lf 116561454579844) (lf 1098983323848310826) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642313) (lf 7231952420594004721684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 111063828348996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 102266258800686) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 74769206706184) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 103361341259812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 3825623061) (lf 1080980466318344264) (lf 3825623061) (lf 3825623061)) (node (lf 53332555817045) (lf 103363220307976) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615675) (lf 1098979471933243440) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 9298167898639304491024) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 122605479493652) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 1098981670956531724) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 7748479288848530505784) (lf 17249018081) (lf 17249018081))) (node (node (lf 3020234789) (lf 136349911810076) (lf 3020234789) (lf 3020234789)) (node (lf 8486466157489704943750) (lf 1004411580500721714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 7748515297854340235284) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 9003002015344788996178) (lf 1204363)) (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1004413780731969604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 1044916484659019796) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 12617883818) (lf 136351656640566) (lf 12617883818) (lf 12617883818)) (node (lf 134704470319301) (lf 765686706262540296) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 1098993765584617508) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 774698303697911824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 945860934235734024) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 81366276538380) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245757) (lf 16375513136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730837) (lf 927836086473162776) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 122609640030244) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 846758097832935444) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 127555697705016) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 100067101294636) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339913230) (lf 1004423676470984774) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 111055640854564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 1597464) (lf 5301723143) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 16107044936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 93467615510536) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 134151559610406) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 6715389541134645952528) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 122607894986764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 103358119837708) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 8560136024794692288562) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 14630469656) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 14966636582) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 990873288056373268) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 9002902924058358759484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 9150539918246993887276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 884831) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 882806686598234148) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244958226898321416) (lf 1080958476085649452) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3959873587) (lf 136353804124246) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 7748434226463977652232) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114409) (lf 882803388063301680) (lf 16712114409) (lf 16712114409))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 136351858475176) (lf 1004400583371014164) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564941984) (lf 11945787404) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 127555295051826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 7822194192156302082076) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 122608700391472) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820840) (lf 8560117993903508357140) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195179) (lf 120959433146436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 117659421818926) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 666607514057605128) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389599349) (lf 945863679390810148) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (node (lf 7852236851) (lf 9150666041026793046100) (lf 7852236851) (lf 7852236851)) (node (lf 6241869909) (lf 107761266884616) (lf 6241869909) (lf 6241869909)) (node (lf 16980599003) (lf 1044938474622779440) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 837755296490422296) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 105014769303588) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 107759387836428) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 9002857885863061717048) (lf 3187075) (lf 3187075))) (node (node (lf 56627600613383) (lf 9150539909450900865052) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729259970569) (lf 105015306715186) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 1044943972449714246) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 990902975944425546) (lf 155655)) (node (lf 127005338443943) (lf 8264916056523206393896) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477237857281671176) (lf 882810542673657912) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040943787) (lf 9002920916466635718676) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532038) (lf 3506553) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045589) (lf 6789068426640514777096) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 13288128548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 16107462768) (lf 12013756563) (lf 12013756563)) (node (lf 4094107669) (lf 122604673400840) (lf 4094107669) (lf 4094107669)) (node (lf 6510321749) (lf 9002902895471056437256) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 990899676335603760) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 981870486713761816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 105015708942372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 1098989367538040844) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8117450199120411656248) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1134999473396187176) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241738765) (lf 1044942878508122180) (lf 6241738765) (lf 6241738765)) (node (lf 16175194347) (lf 846767993437601828) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740152582149) (lf 774708755769425936) (lf 24740152582149) (lf 24740152582149)) (node (lf 91277957943850287122169870) (lf 116560715481146) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416773) (lf 882780298319003656) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 11140464678) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 702640711539064848) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 1099000913752653832) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218709) (lf 909808493555515404) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 1099005860212703280) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282853224596) (lf 819750793317302296) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 103916332482716) (lf 14966161444) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443547845) (lf 1044916484390027284) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 9003002001051137835064) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 117659287601196) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998050958) (lf 1099000917913403462) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577312605488510992432) (lf 134148203610148) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892722831) (lf 117660831105048) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688745) (lf 131955220676686) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868629) (lf 882780298319101960) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259417144) (lf 1098971775351783466) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 8043555114444149587984) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 778252) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 93465736462348) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 8560172053591711318066) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 116553870278680) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 105014769352746) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 134153036005436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852209159) (lf 3309929) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816082649227) (lf 8855419034664868462636) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 1099000918718709842) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 1044936275599491108) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 12215148598) (lf 87970662170760) (lf 87970662170760)) (node (lf 837769598262853778) (lf 138553095848026) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 7231952413996934955016) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018041) (lf 1098976173398310960) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 138548129792016) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 1004411578487455764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843843) (lf 12348489740) (lf 843843) (lf 843843)) (node (lf 8658034801) (lf 1044932977333436466) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 10469572636) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 122610311200816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 103364025614356) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506479) (lf 9002956971651933814852) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 14093746258) (lf 1138821)) (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107521035) (lf 1004413779926663224) (lf 6107521035) (lf 6107521035)) (node (lf 1126030764498567338) (lf 9932996628) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416781) (lf 12214403126) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804051) (lf 7453151213295266594824) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461525) (lf 13556596772) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (node (lf 7852204053) (lf 1004393985495842824) (lf 7852204053) (lf 7852204053)) (node (lf 6510321693) (lf 9127690248) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 13556596784) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 783718697226534936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124061) (lf 122608700391460) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 884748) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 108863999754296) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 9298113868637915480104) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315431437) (lf 909835989198389318) (lf 7315431437) (lf 7315431437)) (node (lf 16040943823) (lf 91266713174052) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946263557) (lf 13087408144) (lf 1946263557) (lf 1946263557)) (node (lf 131403384971431) (lf 136351925076026) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 990866690986508296) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 107763280150566) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 9297861653864642740240) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669479) (lf 122606686879756) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520916) (lf 81371108376588) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606779068) (lf 7305739413381651562546) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 221207) (lf 12214255640) (lf 221207) (lf 221207)) (node (lf 516155) (lf 122606686961702) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 6789149498030877360148) (lf 7047274567) (lf 7047274567)) (node (lf 3244315) (lf 107764756545596) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 127555698237606) (lf 136350985551916) (lf 127555698237606) (lf 127555698237606)) (node (lf 50033618214931) (lf 111063493083210) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541480) (lf 909824986230177828) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 10940022812) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672337) (lf 123159530176596) (lf 62125695672337) (lf 62125695672337)) (node (lf 15034138836) (lf 1044909887320358920) (lf 15034138836) (lf 15034138836)) (node (lf 136905775554745) (lf 108863060230186) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759285257) (lf 95667175669776) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 134153237331980) (lf 8120639529) (lf 8120639529)) (node (lf 1585320401457348640) (lf 107756703318028) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 8560181060790966075442) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 1117015860944044056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115941660810297348) (lf 891817740988891178) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 8560090972305744085012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 9298276000423524368428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929188018558074372242) (lf 134153237332076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 12616957988) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738606216) (lf 1335368) (lf 10738606216) (lf 10738606216)) (node (lf 8929061901273685835922) (lf 136355548954736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 9002839845076273135624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 990893079265738800) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 9298113855443775946768) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 14966489108) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 909830483788398604) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 7305757431078695960632) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368227) (lf 119857237147676) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 1004406082942500914) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835899561) (lf 7305793440084505690132) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424565) (lf 9003056050843736145988) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 15570141288) (lf 1204359)) (node (lf 8486322021408760414342) (lf 116559507521576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1099000916973879352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930605) (lf 8560280123490093989908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 12617883818) (lf 119858981978166) (lf 12617883818) (lf 12617883818)) (node (lf 121510330785989) (lf 666607518889443336) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117027414004498644) (lf 15570108452) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677893637) (lf 1117024662070427760) (lf 1677893637) (lf 1677893637)) (node (lf 7852040213) (lf 891817738707189768) (lf 7852040213) (lf 7852040213)) (node (lf 68725718556701) (lf 1044909887589253128) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852565098911132447113276) (lf 14764703792) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730843) (lf 1008898681950502936) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094009373) (lf 122609103093796) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 81367081975828) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 909828287046959160) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 9298275998224501112872) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 945864786217418822) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 97859890708516) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 286744) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 14362001480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 6789149491433807593480) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 120957419880486) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 7822176171160722800656) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 105015306240012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232471708) (lf 3221520396) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056887) (lf 828760195219259442) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 13825064984) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 1004411579695415334) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 882786895388868628) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 9002893916859104002108) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 127555698237576) (lf 1135001672419442732) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438002440724053245970) (lf 15570821224) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843688) (lf 97863783039012) (lf 17181843688) (lf 17181843688))) (node (node (lf 26939175854089) (lf 11544059948) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124826914795094032) (lf 119861129461846) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644833492) (lf 7305712368694143107080) (lf 16644833492) (lf 16644833492)) (node (lf 141303956283625) (lf 11409391658) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428896601853558792) (lf 9664266256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416630952) (lf 1004393986301149204) (lf 12416630952) (lf 12416630952)) (node (lf 17248821469) (lf 7248150540) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 9002920932959310135346) (lf 2023615) (lf 2023615))) (node (node (lf 6509830173) (lf 7822176177757792567324) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 105015306240048) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642281) (lf 7453313349478921994260) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 8117477227315245695044) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 11677532206) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 882780298318807048) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 1098981670956531748) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 14228676692) (lf 5570207763) (lf 5570207763)) (node (lf 7852204083) (lf 1117009263874179144) (lf 7852204083) (lf 7852204083)) (node (lf 6510321755) (lf 8560136001704948105224) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 882808885621522480) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 756690501989793816) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 1098983322371915796) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 909834881834975244) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 8117414170323392626744) (lf 17248952545) (lf 17248952545))) (node (node (lf 88255274378863047984037892) (lf 138548935098396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 909832140035276850) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425576) (lf 8117450179329202356244) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506487) (lf 13288439878) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1098999263142969436) (lf 1335435)) (node (lf 31338833174565) (lf 131952670539816) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738821) (lf 13154902084) (lf 6241738821) (lf 6241738821)) (node (lf 1957999) (lf 9003056024455457079316) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 12617883818) (lf 138550679928886) (lf 12617883818) (lf 12617883818)) (node (lf 117112149942421) (lf 74770012209160) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 127550597431332) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 9663873040) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 990896930509520904) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977949) (lf 81367081844748) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 990907372917112880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 846764701413228692) (lf 954857684640038936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399599773) (lf 120959097602084) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 882786895388770324) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 12348915768) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 102266124582956) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717255) (lf 108858899480639) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 393252) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 10939334680) (lf 5301985295) (lf 5301985295)) (node (lf 26941189365801) (lf 16643981384) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 9002776794681489833992) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 801734195516145706) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159239) (lf 94567664025616) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 122608163454988) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 294924) (lf 778327) (lf 778327)) (node (lf 974959) (lf 846774593728774194) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 15033171992) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1004418176765280294) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1044916484390125588) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 909830486070214716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 13355901063) (lf 13355901063)) (node (lf 102816082665643) (lf 9298113870836938735660) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 1826924) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896947) (lf 891813885987192868) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035244966473436872716) (lf 1135001675037114412) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 102816619585683) (lf 138552827412566) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 8117369107938839773192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 909824986230177840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378259) (lf 119856431841296) (lf 1946378259) (lf 1946378259)) (node (lf 16644513960) (lf 1004403881905946644) (lf 16644513960) (lf 16644513960)) (node (lf 843877) (lf 1044932977064558604) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 11946262578) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 8264916049926136627228) (lf 10805813393) (lf 10805813393)) (node (lf 56630151028807) (lf 122608834625584) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807456308923179341512744) (lf 828743702544842772) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244331) (lf 127556503011396) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756683911430455428) (lf 3408249) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964965) (lf 119858445107246) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 6124985639985762959368) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 1044942872669356068) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 3422855189) (lf 9150666044325327929434) (lf 3422855189) (lf 3422855189)) (node (lf 51133398294557) (lf 882780301003620360) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 1098981670956531760) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 10469212184) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260044443) (lf 122606955348004) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 13288128524) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 7305793459875714990136) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 9298140883638609985564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237857281687620) (lf 122607492759602) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7315742795) (lf 108861583835156) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 9003056051943247773766) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 1098989367538319434) (lf 155659)) (node (lf 100616656707719) (lf 95668786282536) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 1004410481391730744) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 115458653700116) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368641532036) (lf 3539321) (lf 92368641532036) (lf 92368641532036)) (node (lf 59926672416805) (lf 8265069182209072152622) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135043605) (lf 6936642379230459625480) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 990900775847247908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (node (lf 7852236857) (lf 1004384089891045384) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057749) (lf 9002920909869565952008) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 107759387836464) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 1008892084880637976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 122607894986788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 14093533196) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3539279) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 8265069178910537269288) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315480589) (lf 122608700719172) (lf 7315480589) (lf 7315480589)) (node (lf 16175194343) (lf 909818389160312868) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 878301992559493136) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 119859250413626) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295802005) (lf 891787497707962376) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 7305739406784581795878) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 7822122127965194256400) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 105013292728332) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890928797) (lf 9932275724) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975708) (lf 134148204101680) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 11677319192) (lf 270363) (lf 270363)) (node (lf 138551150198956) (lf 134153237332004) (lf 138551150198956) (lf 138551150198956)) (node (lf 134155989721284) (lf 81371108507668) (lf 134155989721284) (lf 134155989721284)) (node (lf 3473689) (lf 1098979471933669432) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 119858310889516) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998018190) (lf 13556768842) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242032) (lf 828760191729549348) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745222795) (lf 119859854393368) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 136353267253326) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711950551) (lf 9127198728) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710125199416) (lf 101166478721066) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759301653) (lf 8264916043329066860560) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136297) (lf 122609640030220) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 97859890708492) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 9002893911361545863218) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 954876376337989656) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 122606955397162) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 7231925398996240449556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 9002956967253887303740) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 13745036271621) (lf 13745036271621)) (node (lf 6862972516324592599178) (lf 9298140892434703007788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 1044956072647655516) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 101162317971492) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731948680) (lf 1080971125167358006) (lf 9731948680) (lf 9731948680)) (node (lf 1089973376620322978) (lf 131956428636256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 7305739390291907379208) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016057) (lf 846777889042399280) (lf 16712016057) (lf 16712016057))) (node (node (lf 85232590957988797898440714) (lf 954842291477479440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 909832138022010900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843811) (lf 101162317971468) (lf 843811) (lf 843811)) (node (lf 8658034785) (lf 9003056040948131495986) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 113260167282716) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 12818677808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 8560136008302017871892) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178801) (lf 990899677409542212) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 134154512400466) (lf 1204357)) (node (lf 6715398561535624495238) (lf 8264979106917989695528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 12819300408) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194667) (lf 134150351650836) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916741) (lf 81372987424776) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040563618513108) (lf 111057922768932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946329107) (lf 16912769148) (lf 1946329107) (lf 1946329107)) (node (lf 4093943829) (lf 860280996443275272) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057693) (lf 134149546344456) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 990902974870536240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 11274616856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 108864469516324) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 16375513100) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8560181064089500958776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 8265123222106065813544) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315628045) (lf 1004413780866187334) (lf 7315628045) (lf 7315628045)) (node (lf 16040943791) (lf 93461709930532) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020136461) (lf 1116999919636250640) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971407) (lf 138550948364346) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 1044909887320260616) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 9002902911963730853926) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 6346436645261274316816) (lf 1677910023) (lf 1677910023)) (node (lf 100617327796375) (lf 105014769303564) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197329564) (lf 1098959680723648524) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1139548161054572732) (lf 101167015591986) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221199) (lf 1080963973643681816) (lf 221199) (lf 221199)) (node (lf 516151) (lf 1004400584578973734) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 801722100888240148) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 7748515319844572790844) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580040) (lf 138550008840236) (lf 127554691580040) (lf 127554691580040)) (node (lf 63227757748243) (lf 14093639762) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175186152) (lf 11945787428) (lf 16175186152) (lf 16175186152))) (node (node (lf 13892968591) (lf 13087506460) (lf 13892968591) (lf 13892968591)) (node (lf 62125695639569) (lf 131955623329876) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354475983060) (lf 1098953083654111240) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130793) (lf 9002902914162754109482) (lf 16712130793) (lf 16712130793))) (node (node (lf 84626873552489231146975240) (lf 100065222246416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 134155384815628) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 111055640854540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 9002902918560800620594) (lf 2056383) (lf 2056383))) (node (node (lf 1318945) (lf 1117024657037197336) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1004411579963850794) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 801722104780570644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 891820485607211076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 100067235512366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 134155384815724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 990895278289027108) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 589891) (lf 1204243) (lf 1204243)) (node (lf 4094107699) (lf 138554572243056) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956382669815962) (lf 7231970428395444469768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 1044936275599491120) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 8265123208911926280208) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 1004418175557320724) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 12616957964) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 7453331383668640809016) (lf 17249050849) (lf 17249050849))) (node (node (lf 1400995) (lf 123155772080156) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 882810542271004722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803241) (lf 7453367392674450538516) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 111063962566726) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 134155988795496) (lf 1335431)) (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1099000917242314812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194605) (lf 990873289130475540) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 12617883818) (lf 123157516910646) (lf 12617883818) (lf 12617883818)) (node (lf 134705007206611) (lf 9002677715489687502856) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 884772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704458261) (lf 702640708586242064) (lf 5704458261) (lf 5704458261)) (node (lf 11363716797751540088852) (lf 1004411577682149384) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8389369885) (lf 9003056017858387312648) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 15570108464) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914654638229) (lf 11543085080) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107757) (lf 1564708) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 801722100888141844) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 9002920936257845018680) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 95669054717996) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339946054) (lf 1004418178912763974) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 101158828245028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 1335320) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260750) (lf 14630469704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 91268592222216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 127554489745446) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 8855193839290336739344) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 122607492284428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 97859890610188) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 9002839868166017318962) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 14227767320) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 1004413778718703654) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 9932505108) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 108864268189756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 8855364991469339918380) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 15571083368) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 1098976173398310948) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 13087637548) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124826914660876304) (lf 123159664394326) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 7453286321284087955464) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 828760191729549360) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598984) (lf 113259361976336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 122605479002132) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101304993) (lf 134148203610124) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 115460666966066) (lf 1958111) (lf 1958111))) (node (node (lf 2214797329) (lf 94568469331996) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 122607492284464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 101165002326036) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506473) (lf 909834884116725828) (lf 3506473) (lf 3506473)))) (node (node (node (lf 79791760605869320014209028) (lf 3539313) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 113261375242286) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045651) (lf 9126903816) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159701) (lf 891820483057057828) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422773267) (lf 14362632278) (lf 3422773267) (lf 3422773267)) (node (lf 4094058533) (lf 1117024657037197384) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057755) (lf 9002857859474782650376) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 12616958000) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 774704900767711256) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 1099000914557960212) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 13153894412) (lf 1925351) (lf 1925351)) (node (lf 1157563659344281824) (lf 8560136028093227171896) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1368103) (lf 954848888547246108) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 945860937054306354) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465768) (lf 8560172037099036901396) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522871) (lf 134153707094086) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1099005860212736104) (lf 1597579)) (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480645) (lf 13154115652) (lf 7315480645) (lf 7315480645)) (node (lf 7584211023) (lf 1098959680724369428) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740152582155) (lf 3539327) (lf 24740152582155) (lf 24740152582155)) (node (lf 1540269) (lf 1080963973643829302) (lf 1540269) (lf 1540269)) (node (lf 14832804037) (lf 801715503818375176) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 1099005860212703268) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 954842291477086224) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 105012488142856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766869) (lf 801722100888010764) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 1098993765584617520) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084564) (lf 963864884028997656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139100906021037) (lf 122610311200804) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 9932406804) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 134152767569976) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 11543314476) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813078204559) (lf 108864469827654) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186161) (lf 120952453464100) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731956875) (lf 13086818328) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 16912449608) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 801715503818473480) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 846770192460939306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 774698305577123856) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 122608700391436) (lf 3825655849) (lf 3825655849)) (node (lf 778319) (lf 7248052236) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 9002857882564526833714) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 16107044888) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 1004423674323501094) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 81371108605972) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 120958896275516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 96218878664843) (lf 8855401020266358947884) (lf 96218878664843) (lf 96218878664843)) (node (lf 118211795902611) (lf 1004423677276291154) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 909828284765110308) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035244966473436872712) (lf 1135014320024813612) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 133603213631667) (lf 123159932829786) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 8560090965708674318344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 11945787440) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378251) (lf 123154966773776) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 1004406080929234964) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 882806686598234124) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 134152364916786) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813469) (lf 95667980976156) (lf 15100813469) (lf 15100813469)) (node (lf 43435608825863) (lf 111063492804656) (lf 43435608825863) (lf 43435608825863)) (node (lf 108807751456828358694338600) (lf 9002839851673342902292) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 13154222148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723179) (lf 123156980039726) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 6272559592575707807752) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 107759387836452) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (node (lf 7852154917) (lf 122606687084582) (lf 7852154917) (lf 7852154917)) (node (lf 8389369947) (lf 9002893888271801679880) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 909834881834975280) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 85766739034136) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 12818186276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 13556596748) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 7453367412465659838520) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 9150666010240467468316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477220814650114056) (lf 1098983324385181746) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315742763) (lf 8560181044298291658772) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 115462277578826) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 120960372670546) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 8264925063722461151272) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 891817741928415288) (lf 6107553867) (lf 6107553867)) (node (lf 16846250155) (lf 120956211920916) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 9150512897748741242926) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509879316) (lf 7231790284410349322248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028053) (lf 1044943972181000228) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 16107724912) (lf 14161436819) (lf 14161436819)) (node (lf 3825508373) (lf 105012487553032) (lf 3825508373) (lf 3825508373)) (node (lf 53332555767837) (lf 115457848393736) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298289549712696230074) (lf 1098986069003108400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 1080949679992307736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 122608163455012) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 14764703756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 882806689282687032) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3162451) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 8855392010868080934952) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628101) (lf 1098986074036666436) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 11140382756) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946296333) (lf 10939924496) (lf 1946296333) (lf 1946296333)) (node (lf 91277957943849737030778894) (lf 123157785346106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416725) (lf 909801896485879816) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 101166210285606) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 8264843985735028801552) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669491) (lf 12818087948) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 990873288056143884) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975676) (lf 6936804531906789441586) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270359) (lf 1116988373152940056) (lf 270359) (lf 270359)) (node (lf 138551150198940) (lf 134155384815652) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 1098959680723779604) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 7305793462074738245692) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 123156845821996) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 14966931530) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323209264) (lf 846774590507466788) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892706443) (lf 131954482479128) (lf 13892706443) (lf 13892706443)) (node (lf 26941055115281) (lf 138552290541646) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711950549) (lf 945830694041813000) (lf 16711950549) (lf 16711950549)) (node (lf 136905775554793) (lf 103365502009386) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301641) (lf 8855211853688846254096) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136281) (lf 12818677772) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 101158828245004) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 7453376416366379712562) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 981901273039798296) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 860285396771553322) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7305712375291212873748) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 990895279363031100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695816810658) (lf 9298167914032467279916) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056162730178) (lf 122610311331932) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 1098979471933243428) (lf 16577880275) (lf 16577880275))) (node (node (lf 10738606222) (lf 12483584058) (lf 10738606222) (lf 10738606222)) (node (lf 1089971177395601554) (lf 136354475212896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 101164197019656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 882806686598234160) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 1116971880478736400) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 1004413777510744084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 1098979471933243404) (lf 942115) (lf 942115)) (node (lf 8657969249) (lf 1098976173398786098) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 116558702215196) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 134155384815664) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 846758101054357524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244337) (lf 9003002007648207601732) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 14764834908) (lf 1335429)) (node (lf 8486322024707362447522) (lf 11274879016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129206509461643) (lf 105015709368376) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742765) (lf 8117513229723985657876) (lf 7315742765) (lf 7315742765))) (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416787) (lf 8117233999950018412552) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982863588) (lf 14093533220) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946361877) (lf 16913031292) (lf 1946361877) (lf 1946361877)) (node (lf 7852236837) (lf 860285394489851912) (lf 7852236837) (lf 7852236837)) (node (lf 8389369941) (lf 8560280116893024223240) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 1098989367538040880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 927833887449874456) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 122608834625572) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 120953527566348) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 9002902921859335503928) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 9298140890235679752232) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495254456089526284) (lf 13289119814) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16040911055) (lf 828755793682972708) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 107213926793240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 13825065032) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 74774038741000) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 111061815083046) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 12818186252) (lf 135801968418983) (lf 135801968418983)) (node (lf 9298167940976811344028) (lf 91262015537164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609204125884) (lf 8117396152626348228658) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 188431) (lf 12482723864) (lf 188431) (lf 188431)) (node (lf 516143) (lf 1004403883113906214) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 828743699055116308) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 8560172059089269456956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1080958476085690412) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222141603906) (lf 14764728412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17181843694) (lf 990889780730806308) (lf 17181843694) (lf 17181843694))) (node (node (lf 1187857) (lf 774711505823563816) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 136353669906516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644751572) (lf 6789203534629336137736) (lf 16644751572) (lf 16644751572)) (node (lf 136905775456441) (lf 909820590465564714) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330320810210796666888) (lf 9150404794865009737744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279021593) (lf 105013292859412) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695200) (lf 393228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 8560199075189475590194) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 1135039055815114776) (lf 2214830105) (lf 2214830105)) (node (lf 125358554259650) (lf 122606955888682) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500738633) (lf 9002812830075578630164) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227943) (lf 9002902928456405270596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 9150404811357684154414) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 666607512983797768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 1044938474622779428) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 1597512) (lf 1812111379) (lf 1812111379)) (node (lf 3825623077) (lf 138555109113976) (lf 3825623077) (lf 3825623077)) (node (lf 1810525) (lf 7305757404690416893960) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 101162317971504) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 9298140877041540218896) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 1004423673115541524) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 103361341259788) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 103366441533496) (lf 17249018097) (lf 17249018097))) (node (node (lf 1466531) (lf 131951865233436) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 891817741525762098) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 107762072190996) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408183) (lf 115462009143366) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 16375513196) (lf 1597575)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 1004411581708681284) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389500973) (lf 9003001981259928535060) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 1417386) (lf 131953610063926) (lf 1417386) (lf 1417386)) (node (lf 121510330785941) (lf 747672307484622856) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 16375513124) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5704491029) (lf 756683904919994384) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950965997588) (lf 909832137216704520) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709890978005) (lf 1098953083654602760) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245789) (lf 884784) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719763613) (lf 94562832187416) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389107741) (lf 1826852) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 828743699055018004) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 120958627840056) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 9297942734051098345516) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920488879339945998) (lf 990900782491205702) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 103358119936036) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 548888) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664227982) (lf 15033172040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 9002758780282980319240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 11140956198) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 9150341744470226436112) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 105015708942348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 101158828146700) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 103366038880306) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 14362001432) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 12819152934) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 945837291111579668) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 8560181066288524214332) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 9298086849239174463532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 1564780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 846777889042399268) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 1080958479508570156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1466419) (lf 131955757547606) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 97865662087176) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 846774590507466800) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345582600) (lf 116557896908816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16644513974) (lf 860285395295158292) (lf 16644513974) (lf 16644513974)) (node (lf 17248821409) (lf 828760191729549324) (lf 17248821409) (lf 17248821409)) (node (lf 1958079) (lf 120958225186866) (lf 1958079) (lf 1958079))) (node (node (lf 6509830169) (lf 774704902646890524) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 122607894986800) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 7748461254658811691028) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162411) (lf 115461874925636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898341) (lf 116559910174766) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995624981) (lf 74774038544392) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 13153894436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 4094058517) (lf 9150666037728258162766) (lf 4094058517) (lf 4094058517)) (node (lf 53332555816989) (lf 7305793433487435923464) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 990895278289027120) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 783712100156669976) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 122606686879780) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 990899676335603724) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 846777892263657528) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 8855392004271011168284) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1044940128856637490) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449384) (lf 882786898073387028) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 9003002008747719229510) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 138549740404776) (lf 57727112241189) (lf 57727112241189)) (node (lf 5033730061) (lf 14966882372) (lf 5033730061) (lf 5033730061)) (node (lf 7584210991) (lf 765703198936973348) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957195) (lf 107212047581200) (lf 1140957195) (lf 1140957195)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 828737101985251336) (lf 16443482325) (lf 16443482325)) (node (lf 8121147447) (lf 134148204101668) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 1116971880478343184) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 122604674187272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733455517) (lf 846758097832804364) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 120953527566384) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282853224602) (lf 1080958476085461016) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100906021021) (lf 127556167467044) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 945837291111481364) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 9002956965054864048184) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826474012186542088) (lf 113261241024556) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1071978770998051014) (lf 122608834936902) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084153393) (lf 127550328537124) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731956871) (lf 113262784528408) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688749) (lf 116562057658446) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 828737101985349640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 11408900138) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429905047) (lf 7822194185559232315408) (lf 14429905047) (lf 14429905047)) (node (lf 3825655833) (lf 122608834625548) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 11140382732) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 7305793456577180106802) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 16643981336) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 122606687453222) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1098959680723877908) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 127555966140476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 9298122878036193493036) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361361107) (lf 122609640243282) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 12348489764) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436856328) (lf 11678277678) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 133602945163411) (lf 131956025983066) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 9002812823478508863496) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 990889780730806320) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 131951059927056) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 1004410478975811604) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 891813885987192844) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 8117513246216660074546) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 100066027552796) (lf 15100813457) (lf 15100813457)) (node (lf 47834057990151) (lf 1564720) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205353373736) (lf 7231970434992514236436) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326251) (lf 134153572876356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 131953073193006) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 666607514862911496) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 1098986069003108388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 7852154901) (lf 122608834625599) (lf 7852154901) (lf 7852154901)) (node (lf 6241869853) (lf 108860778528776) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 13153894448) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 927827290380009496) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 105015306240036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 990902974870536204) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 107764488110136) (lf 3227907) (lf 3227907))) (node (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532526851584983048) (lf 1099000916571226162) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7181262891) (lf 111060607123476) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 13556875338) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p30516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a2273c54109cd13ae2a084ea8ab314fc2ac43f187820fc2868c3c521a142f60f690bca0df07bc837505f8766417a821c1eb208520a601f8828a20f03a402a8210a20b0544881c84d0f4721fc3d15101806e0f2a87fc5770d1d1f4e43f87d28fe321fc3f850fd80aa072a87dc6290c9543e625080848b8317042dc86e687e301742e183f0a1ef0324062802287970edc1e54ef79b723bdc0bd8d50a1eb0b1c164895ea1e70ed406081269fc311f47f050f1817a072a877c7650a0e4064876c1d310aa061c3dbc7fd0f6d11260b186f30892136a875c6fb06fd154629b855087ab00f41ea50e98b7217ca873c6250c46161a872c5370eca153435d90e3909a21f643f887ca03314dc0e985070a990d161a2898d068e28221a2c34f068a26aa03dc051007601ea6c1c41d0856360a7f3ce171fce11ec80c50e18e821d2439250d9a1b226fa86fc76b0e4d43765ba8c6308f630a27e2cde91f8a11ec7d94f1d9e0e36fc23d8f1ca1b70f0c304858687030ec41c047df8ff61f7a86cca1d06862a6286bc5430a7e133286ac7430e55434e0288212a1a315042a18466a19f17042de8758a19b096c1bf50cb858a2a02864c6fb070141c63b5907088d70f1423548638b5601242ee807310c61e2e423878aa18f00ec04050c5878216dc1f6465b83d616e410745af81660a9218dc5af0cb60c6c861c56903fa1e1442e438387620e0a860c3b10df60e0a85fc16b033d42f6304809b04d542ee3ae86790e1d42e60ed80e6856f0ed415b50b5811217f405790b504b135fe2c785dc9af30acc6bbc6310c5a161a12cc1e7011209626b9cd731af235dc20e8d8e9af335cc6bf841b1af142de1fc858f079535fe2108d739b0235fc2138d72a16b1f5c3c750b38846107c7f2409183ce024412c4803908e200a858c6dd06b540c63918c77893e1a423cec7fb0f391f86213842918ed1f6e2ba85770e0d1e662e190308d43045c0c3413383b21d9c29b861f075e02cc1ae8849109e226443887b90fc2225c3cc886f21620a9406d80dd0c8a191c12a85ad008e022401385fd0b1609643ee87db108e21dc3c1885b0f9e001c2b481fd02661a840d8873d02b21ba41c150b18c3e0ebc16280b3054521ae446888f10d542be06080e6a15b14dc3b3854ea1571f5c3e046e1a1261da43ac46cf878215142a183f081d71b3c370875881cb03ac0db80e4a1530b0c4a545938b263f742cc90168b27164c2ca8fdea14f041c237431f875a0c7a852c7891001428e1919030a143008c09b82df0669427e0b681690825427644c87e0a13706e40e480e29b53364c10e8da8a13314dc2a78185212f212c84ac88f0f5d424e37b86f50b0d424606080e8a11f38ec751821d198942363008634842307ac108503183d640c2845cf17083a3c2a83fd0871fba41fc7e85087a10e422620f841d1b15421e7ff842b1af9421630284150822006c37e8586a1071be4290872aa103058426e507f884a10746ba507d8c3e0b0c32344438a8a0334221507b8dfa117c274507999f2342c2158c74a0ef41dc7ee84291b1541de213842d1ae9403e75b842b1a7d3f666c3900f08563f6283ac0c101c921464298850a0e71bcc0b18364a0e3188c3ac43d3807e0f4a837c66f020e0b9a0d1c65f0b0e1a9c34941a1834206cc0d1506d843a41ae0f9906980e222263e1878991121e22833c6290c9d41963b58724a0c720e444c879ea0c308d40f945718ae215ac1f6486790ee219a82fc6b5027e0cd282ec01d00160f4a82dc66d0e0a0ba282cc1d3036215343dc88991091415e36386d30eb14156098869d02aa414e36190518f4e214c441504f894e0212826c6270c9d412e0db81b5056e1d3c19b41278c520ada090c3ad025e1a7c19086c30fda226443c4085824e00340904083810a002404150498d9a1b7c3ac5029878640a2821c5b904860ca402c82128ca71cbc08f464d8c9a1d0c32950298c12026c20a472f81f203dc0e544438c66110a15ac3b505691cb6396873f0e5d201e0f790288fa3151422147858f0a1f423bcc779100d20663d98871103120a61df90428faf221c3eb47818f0220a2430c5ab07c51df63be886090131df44045047877e12941e847cd91121f32821c5a3208541161df85a107a5410e25783d485630ed415847d98f9a22243ec5041894a40fe1df83d48f97221c3e5503d877e0f4a81dc8770fb540e607e8491024940de427903590e21e6209ec139027a008a09bc13b026e008a819c6f902da13a2818c05d042540be07d82e6a05b01dc03c80228d2f1d1c3a1825d05691a4634b856f0d2140ae815834d068226aa815ca99067e26fa6a0cd431a820a447604d43850a0a0c1388d42954b40ac5528389148a13c45234aa5954e13c4552502b94820e24551502981f619941734f93836a06ec0cf4f7da0523e4c2158f7ca053109420f8f869f5310ac7d45027836e06f40cf502586460d5a0f9c1e303e540860f5857705ba08527bccf351ef2408473982ef1e793cd679a830505da0c0472a501fa03e0c141808e42a0471d1c39f816b0701408617983091c8d3de67bc8f359e6a0be41878e449e6b399c17a8f34a03f38d41878ef09ef3395c79382fd1ef138b63a387451a33015402c81ca98e331c4716802700563462716cc7118f200c46374c71805200bc01a8c7084fb09f4144828f1c59) (ReplayFast.packedGroup 6 0xec48c451b78076013401151b5a166442a8d9c03d07a146c630487d0a32b074c0889195203146be0b6851b033d46b607d8122a117422c77f51ab8ada15f434951a990762132889d113086d469e6848ca9043e32d2897c76d225d46963b99066a3471dac83351a18e96451a0b4c16702d240b28cfc16702d2008a8cec12f02a9466e0fa83369087210c40e519982d643028cbc551232b440c0ab5193894e048a8c8c76d2321353607e84910245106e6a88d4b083635328c8c6fb0e55463e3568758a31b101c8c5c621086d462637f83810cd319a43ac42a38c420a8a8c3c77d0f853c36029807c9dfb3c3421484231df93c36781841f1e194616303826ca3071be428c872aa303096c8a381bd2181444e88980daa2ff21348bec811080141f63b0910a8b5f096c39f8743070606f48a340dd909e216c81a8849213a0b34059861f20fa16bc11480dc82670b14099517b8e960e0a8bcc7730ab145de2d1903ea2eb204c4275173907612da8b8c06901b945be44988510a9145b60ec806922d715448818154a2d30ac415b862d04d5459e3d18796a2cb057c8b1c18922c34254425854aa2bf1f244024fd18792101c7e8515d8de6456e20384dca2b301e40725157826e0cda8aac0bb0871454e0ad81868e6b074c16580a522121cd442781ad206a036a8a8c4ed09d61164299514f87b21a8c09a84b6a24b1874892514d8ade0b9a8a4c6ff2291452e05f80e8a29305bc1708384a28f096c15a48158c221d7c28a81610dde101c388881509b945163d887a302a1450e42087aca2831c443dbc7b7112944fe06180e8a27b058c3798366a27709b414b513984aa0a5a89bc0c1217144d60288210a2671d842848617216b42d488551318b720842897c1dd0a4e1562896d11b029d44ae0b684eaa24f11f47eb51198b860fba071c1bd01c5205640a88928e6b074c8934649a2321912321c6490e6a190a894c0c10569449e88490970311449605a8436a247167c2f951218312447e84b910aa23b18741ec8438a23742543d05119a22a154288bc40707b23fb288ac85110e5444e40d8792a223030412d86290569443e31982b4a1b316e486950cd8b6e17ca85bc5a1079d42d638890b390b2212a854d109214340dc06e50998fbe1ee2773ceef1dce10ac6a3404d809a013c0e5508581b61914840c79b10e941c63138444a0db02d406e50598ec2412e286910a9fb311e46d94d798c520aca44ec1070cde0ba2099c3b10265226e1d990a0913314dc82c431b83ca0c6a44bc3b51af1218e1fb8862911f074c84c488d805641b2443c27f216915363b2854c82430d1c090487fa0ee3f62224c539089121de21290b290e300b485b486f8dee41c22d7c3af0b5d21861da90cc868b0d1486c485d859a42a2429c5392101211e0dc904a908b0ee443047fd87864212151c3af0545095e0f3825687cb0ee41f24321875a0c820fec1e503f907ee0f281fa854b0ebc152431d875a0c721b1c3ab06c50a9e1d782a688a70ef422943e387720f8a227c3bd089d115e1de845688a30ef422844dd8a72137221bc53d086d1ebe3fe87ae8feb1ff43fa47a98ffa1ea23cdc7fd0f3506c642981b0906f214c41b47b590a61ed2411c8531045205642988448ff7214c40a47a790a61e9a3e4c7fb0f911e363fd878c800f211c0034791908e1e42415c8471055216e438886e904321c4410481390e2204a419c87f10651fae43f87ea907721fc41d481190fe204242cc88f1119210e44788429063223c4184817911e205a3fcc88f0ff11fa644787e88f7f22643df478391321e0a420c899108120e644c88389037226440d47f791321fda3f6c8990fd9059643b81648fcf21dc3f347bb910e1eea3bbc8870eed209e44388268e7b227439e485791361cf23dfc8970e7915a642d85688f7b21642b447bb90ae15a23dcc85d0ad106c63de81b08f5f1efc0d847ab8f7606c23c1c7b9036105963d58164800f1e0c003477f8efe001a3bdc77b000d1dde3bb80068a9f074c29b854f1096223c3d7815f030e2234378870f109222643fb82ff06c9443601f84ab207d0da61d5836886c30eac1b0436587560d921b3c3ab06cd136e29c84da896b14ec25a44b78a7612da21ac53d086910e629e843888ab0ef422a510b8a6e15322a4c5370a91152e29b854aa1d70ec487543d5877e0f5286ac74b21a9434e0f590d2a1b707b486d50c987624322851c5c3214544260ec90ac812317fc048509f8786427a853c66f214d416e0f7905aa0e70eac83943d3877e0f4a83dc54120f5049e1da8126a083168482050338a4240ca823c03f208d0ace1da82b285730ed415c426583da0992134c1ed04d1099e0f6826687a30efc1e843cf877e0f3a20cc3c30831104e1e1841288230f0c208502f83de40ba220c545088110fe2a2843e888b1514222433387660cca19bc3b3066d0ce61d9833888cf0f14233438587620e121bfc3b106fd0df61d8837c842707ac109420f83d6083a10ac1eb042909ae0f6826a85c707bc17142e783de0b9a237c3c508dd11a61e28468841b07ac10643ef87820fba25fc543097d0cc61d98330866b0ecc19a4697818a1a5a175c1ef05d50b960f782e485d307bc174426d83da09b21f6c3c107d90fa61e083e887d70f041f544158786105220bc3c3082d11b61e2846c89db150427644e98a82)) (q (ReplayFast.packedGroup 6 0x4a2c58b8c2b0c16497c1f98217172118661d983b50c32085c106820f24be00442ba8b19082e137c2138b1a8c3318642158b008c3300e45e1928b07660ed402882150ad615d45d081f30f8a1f0c433877d0c3218ec3dec42b165d18662ed85d90c320fcc35c8709188230cc247868c83d3107401c83b7178607a41d887bd0f7220243e48b13042e07cc177826f04f6182c85e8bc904822c32589d28b07660ed4106820f24be0104008857516262c5c20a83f3086621125e1d28b07660ed42d385ab042a0144589460b8e9a0ec43ab83b3076a09bc5d085750c160854008826497430ec41da826f050a09ec1338bc2965b2cb411a8b9b97122e6c5d04b2d965a4a2c6174b2d965a2e525cdc42b164d18e6016842b083a18e2596cc1b00560fdc5cd8c570856107431c81f304f62cb231cc5ab07ee01243e087c70f861de43c5877d108a01cc03885db03aa02d431d863922252e6e2d58b9b17ba312c20f8b4697bb0ec41da8bd18c12026c1364b9b885610745cd809b16812e6e1d883b504da0994304826f172307cc3e18bdd0efa2d5e31d85da81e32edc94580f10b1216842d183b5076615ac1078217042a01441d8856d002215bc00982eb172200241e88b9b16ae30f424e928d186e105c2108c2a97372e7c6348b7985fa2fda5abc3b1076a09b45ab8b7917a20bf45e34b5796ae2e945bf84a505fe2d3a5abc1e70b560ee40158b5717fa31ac24685fd04f631840f9865d24612d5e17e84a506262d5a5c8cb21160e0bf4587480b801a40fa078cbb7079e03c481e47818f02202a5b2c0d5050641aa444c88903e52d861328bc687cb099c5e340f1a5160ec41d983b50012002c0068025007e00f41068215042e15d42bb85a70b720bac94880f116c22e3417d8bee81e32da41d883b305d603c458382fb161d03c61d883b305d64a3420b8b650846022c5cd80f107ee127463240f183c601241dc83b107660bac5c887790eee0f9407980f1096611bc5fa4b9b893a2e6a5c8c7870f8201c405481f305f616445fb4b6596ca2e4417d8bf2a5232c9459982fb164d4a3e24e8558a51b1d340df848d093a13a2945c3b3076a4a262e1805d04294a1e01f84ab07a14a1625c83eea50712e4940c05307dd49fe2d183cea4fb18ec30c47f38fe61e9c0a8527b89520f3a93cc5a124c1410601f9040a4ef0d1c54b527592c20af454052738cca0b92938c019024549be2cf8692a4db0ecc36e8356a4d70fdc2d5804907c949a61f985ab1afd499e25c92658b6e0fba931c5a309460f52930c03d2079497e1d983b500a20832322c61f0c8949761d586f10f7d496e1c68aa0a2bf457c0f952598aee0fb492a525783da07ac159525588ca12fa929c76f0bda192a334c66d0cd149463788710a49f37547ce83131cbd471601190f72389493605381d10311492e3b9924983be1562923c6830d1635da922c69d0d75490e87186c4a31702ec8c551d58e821d3c325505989ea1bbc3b081d320b20e5c8ea524183b202d48f08550a47f05dc38284e8a3af1d848eb523d83ae01a48cb40bf817a02fc011415d814205740c4523b873a4302716c7431c5a0ada91cc1d90aa148de3518135064148d62868188a46714548a052318f921ee2917c2311c7d42ce8598714a2830e448a04eeda45e48c4731822d1dd948c611d82351c6948be65f8ce9045e327a42ac84d109e21f442d86c30e7619023fac55124521fd442a522d891e12fa915c1d302c213dc8905219868e4862914c347025e1a7c1905227a44e351c1428d36a44f0a441458e34a44b35941418e64a447175c0904a338ba228ca910c13f097d487e37790b4a43b075c0aa521b8d3a1afa90cc12f242504166b988771fa610ac8014101820a04040e549fb8a12142c27989faa42f00f4040499f934218444cf49cf8c2e18544e752158016004404052138eca45ae0eb916aa42317a4326520f8a361562906c16b0705482e39f864ea33b01a48ce51b184d218ac8d852098c6603342224ebd9c6e352413c8ebca39f04d48e75207832a1cba902c2690126039a8ccc39f233143260b590c8a407199434950bf8a4e077485f520182c213ec35045f58bea15ac2fb40dba06e036a8ffc25b0705034e0af83ab03a2034c0c180d101aa1eac3d1814c81a71ec43d687a30f06034c0a651e5a3ca05c417151fd808e07f28fdc74b09d1474631991d0a3f30ac48fbc1c3067147d60348154a3cb41bc8f282e4a3e7181c13551f1821e073c0c351ef83a641628f6c6ef0e2119161628644a3d71e9c3f951e98ff21e828a2d1450319479e17e8ccca3cb19b427451e3807601f28f0c43723bf2084427416782ce046c0ce51dd85b241ca8edc50503ae475a39ec1350e79476607d82e2a3af442c8ead0b30e1d1cf629d83ab0d460b6418f87f50e792a1e05a80b3150d42d63b090b4a3a743dc15b51d1819a0ada8e7c6a3063d110e22190bd221d4736009811ea237446c0c15173a2e6207a8e5c7af1049226e44d8586a39313ac0de87d0a283057c37891410311471e0ab916701ad153e286854e9eb318ec7ac51c584ba0ad28e1c3ab0fee1e0c1b2812905ae0cd28dfc1ff05660ac43a791bea38307fc15b91bf83860cda750c1f7067a3a828a9c25b221f0334887410d821a454a8dec33f22d946ee02f81f50b8e09428bcc1dd22f146e63978122a313) (ReplayFast.packedGroup 6 0x2fd61f78c8897df0dac1354bdd80020f3a5e9c59103e60bec1838217043e337c6758cb706462fbc3efc57704250f362ba8210800b182420b4001807a00fc012800b0012168c1e685a10006001423e8d0d0012002c012800500021f7a5b4c3a105391f7e23e8d8c800300240058025000a11f40008e968f2308ec72140018012002c012800508fa405c004800b004a001423e9015046a162414881f30f8e1e2c3c8847d0fbe045408b806f000202ba3efc0d51e311e061cd829c800b0014704445789a624443b78758800b323469287811c1638342b685890ad636746ff8417082a08d414881f30f821de421983e309aa209c32b800508ae12cc1f78dfa800b08d414881f30f821de421983e308ea00143ef8dfa9223134c35484ca8fbf08d414881f30f8e1e442a083ef087a10ec5b48e0709c6138425e84bb03961d642aa87df01aa36d23efc0af02f214cc3b484d28f0310947054003804a00340058009178e1e043ef80031a4921162d6804703f5000e0018e0a889f0dac17440038ada16242b58d9d1c1a000c2128dfe8007195c11a829103e61f044138779082e105426a843308aa113c00184b307de2f4c6fd482d85fa37223efc3bd192631e464a8c6f0cae078c2b7858905fa0c3c1848c81190a320c17382e906460d741b58c7b18fa16b42fe909917ed1e06006800b00122f743c0831319511e062b7858917ea1e0418982ff1c990f8e2d583f700920f8a3c0c56b06261f7c10b823d04521e047328bfd1c551e0632b80f30ade15b42b58311229a0ba4114823d0f0220b43ee882b08a6115425984d507de105c5fc482d98060c8c776478187ee0124212882d082e105426a843308aa1e04422482d9cba0c8c71247df8ad61624189865701e615bc2b683bd06220c2c17382e90fbe2034416886508a6115425984d507de105c5fc85ab07ee01241f185db1222101c3dc860d1d192fe674484251d011f7e1ae83190fbe1e145fc8c030646399472b8bf706d638ba601c35d1c562fdc711836b1c3d2fde2fe827f04b12fd632b83bd17ee2fd25fec32304252fe62d691fc97ef0c4c188830b05ce0ba469e8d391a6e0c64191836b1a5e34c40f285ad0452011c2fe90c297eb0bfc1898d3497bb2f746c64bf38b560fdc2ee4bdd97ba405a3e6c7cd0ef52f765ee8d0c97df0c1c173832319d52f762b7856d0b1215ac74b80f3004a0034005800903c60a4411a81f3060e1f043e388270f160bec1868bdd008e01245f983ef0966114426a8417084a2fba5f9cf8f1e9a2fb47564bef9f2a3d4c7588bed86460b9a5eec8270f961de4012800d001600241de87770112022c5ee82e705d20c645f683f717de0fbc259845308a2158426a81fd082e3ac41918f9497df3b341b58fb897db027c0384bdd801600247a98417082a1354219845109660fbc7a68bd387ee21125e3ce09202a0c4c7494bc38d6a48825dbc39f217d2e96018802b18e52e860fd82d10fce1f3a5cdcb3305de2e6a5cfc21903e52e6e9368b36972321e43614b8d8dba40c25a3c41d168d2e2616281fa96fb1b743484b25964a2c9a5a7c7cb03f52c965be8b4f06262c925bfc1c90372039a5becb4b07620ecc9394b6580320b8a5a7c3b107664762597c61121092c762be82e4961f0a440f94b07857a29fa30cc5ab0bb517fe02891e283d30b144d240f18cc611aa020cbb707660ed407881e90cb609142ff8b1d169e010401c802d160d01061d983b50cb609149458041171a2c1c1fa8b07039206e40708b2f12a501061d983b50b720854020865b042e0914945859d05de2c4c30c8b0f17a60fd45b28b3296f32a2c1a38aba969f2d3c58e83b3076a16e410a80130012464c6134b738afa09b25a7cb1d169e17fa5b0c6d90bdd2d3e1d98b61060e2d3c5b94b6187662e945a7c6d920552c762ff83b3076a196c10b824525162c745b0859906122e345838b4f07ea00b40a584850c7242941e54b1d8bfe2c745b0c30917112cbe5be80d5164d2c761d983b50b72085400980410012196c10b824525162c745974b2d805a2cb2597c59906122e345be8b07164e00b41fa80d5165b0f2c8528070963b11c409145ff87660ed432d8243181902462ff909901212c6e1a38a3883d303c40f48b1b0b22163c5c44b1b984616745cf41e981e207a45db4b19904220f258bc13124362c06828815090130b1453b4639809201ca106c0090026048a0f4c1e9162620241068b79173d08365ca8b1325160ecc1da82fd00722fbc5fc83f30c72083410b8b1903e60a145e9480997120bf45f6460b8f861df493443e58c1a1eea0f4c1e90c16202494583b107660ed430c8b0116262dfc5fc8039162e15d431c820d042e2c640f9826f04f60f9258cc2170b561f0c3be85db0c762f4a31ccb170aea00e41d883b5002201441368b0f178e08d431c827b03e52c5e01c83b107660ed41078215042e00440288b0f0c7207cc137827b16c12c4e1d883b3076a2c4617282e30aee2c3600982148c330ec41d9861896030ec41d98b0090130ec41d988091603309c9398bec90134a2c1d883b307e618665f792731881182e1d883b318d249cc5fb41e998a62cb45cd81e91622497c12082ef180507a60f48b1d24be09041778c0e83d310743058bdd03d217f4586925f04820bbc5e441e9883a182c0f486550cba1862305c0391786))) (q (q (ReplayFast.packedGroup 6 0x46403985df02c213dc022876711312d9e2d585ad16ce23645d483070f1d2ea62d585ad0b8e219e03d886696e30c243c74b6796ce169c53185ab0b5a2dbc5e084a30dba168c349866517e20bec3c74b6f86261e3a5b3cc2d16d52bfe36e8c2a95fb150c2a28aff07e22bf25aac24100a22ff2595c68707512c565f883f117592c2e2a1854517760fc461a4a638a8615141f44a5d8a86151458a83f11615295625384ca91b3150c2a28c0907e22eba433c5430a8a2caa3c3c7cb0f0d1e3e2a185451975132636e84c88d9f1b3c177830117d51b3e60082f517d119763c6880c899314fc2a184a7099117e619182e48a5714fc2a08495894214b2237c199010902be2478c0c80f72d9c03d80af092a14ac24e846e8a5730f4237449580f602bc2168b6e88df10ac5af43df892a3032057c07b16ce34c40574259979a0fc45d440af815e1b3a03dc07b174502be2528c3c80f72d9c62a886707be2dc4057807b08de317a057c5430a8a16b42d58c0280f701ec630852b0b22078c2a0854504b217e4208407b8112318429580310b2215042a2878f0f8207cc6888217043e2c7c5df803b00f6033c05781790826006408f4259877a1f5c3dd82590cba195c1ae8bfb196e31b21efc3df11b22d52446c047111923665b383df0a821514208856d085a10ac5f1910d17b1219e5b38c6107be2f12295c29104f22f3a1efcb6716d61d543a2864b18aa14ac1ef8c3d0d9e319c2148c248d9f10ac2168c2087bf318414b8c190f820a0c01881e30a8615042a2846f0826104404380110bf215d436788670c7629745318a5511b210b462e83df1871219e3e4859103c6319c62f8c3f08520ef42d58c250f7212bc32b8c6c8a5731542508c190f8a219c14185910a7e15042a2852b08221c242fc927d18b534d607d811e983300c42c88283045e07ca5b3cc1916ce34c62508c989a5f06642964d178b5a011c11481fa9a2316448304d058b2207ca601cc3f07e22efa297c1990a7e1504256852e892f125c6014cbb8b5a16ac5bbcb7707e22e3a624c3bd08f221c25b3cb67084a2dc260ccc1919752d4e2a185450b5a16ac5a983f116c5303e2a18545181d306660c8c2d894a326260ccc49085230625dac5430a8a16b42d58bb507e230b2225d1cb086d0f7e22583df0eed30662118c18982f150c2a285ad0b562ec65d883f1182d33d602880809783150c2a28bc107e2310a624cc491932129420f8c20977b150c2a285ad0b562ef41f88c3899772dbc2118b66996f1994655c0fb05d1329e24e84ca993b11c464cc53f0a86132a64bd0e30d851eae41d87aa991f128486b4c858262075c3b08c81a20a442a63ec0530d9d202e2b7880a98f71b7486b4c6f8a8615145fb4c65893e3192635c00d08d131a624e83ce87ab12341ea446f8a8615042a28413082200642be846e98cb14fc2a0852a98c315042a2809b0c121062297c7230a5d315e33282e898831c8c2984c3d8a8215142098411001602e62b6903e816f02dc05c8776986f150c2a08bf898670ce41ab4c2f807e12940914c2b8a7e150c26842a381760a8a613d10b184744543234c0f87d60fa4004856b2079300e2a185411805303633190d0980703f42344bf9878a429a5c4c5db171201c259fc53f0a861ae42684b2b967e0fc45954bf780a60faa5fac7610e292fbe38281770705106e77e841a97a7142435f90e322152d5e0f5824a9057017488c45f78a6e141433b854d07c3438c35f41f984762d5a071c1b301c5001e01e8bdd000e2fda045c32320420b9a003c5f70626001a012c04b03f5001e2fb803d007e2c842fb803d007e001c1848c82800f002c01f803d000e0f8441585f70b36195c5ee8471004a0034004808b03e61f04413845509aa105c64584d703f1022e10b8bd317fa022a5e9c57705ce0c8c045c08b18f520ae01f803d01e62f74649803d007e12742168c8e8fbb48fc274816d074d0f86137828d04f232145f78c7c800f17dc5ee803d007e20ac00380f31916108c0fcc49d191d022e10c8c7e800f2f742fb882b0afa17e432b8471007a00fc012800d00120ef45e98c791916078c2cd808b07c21f04590830f06120ba41738c8519060d741b5832318fa31ec13c825903e602443ee81f9000d0f862ba85f9077a209c3dd877708a612cc1f08bf497a717dc5ee8313007a20ac653842317a520ae2388009001a009401f803d000220aa5fbccaf085a2f4e24e8caa905720ac590cb2105fa0bfc63c4b2199020c4c64e482b8c1215f42ba8657077a0ba4173835d07622c8463c8caf193203cc18581e701122fdc64f87dd064620ac0038c9708a6012c25983ef19492c8630486050c0215d42fc81e30626166c1848b05192631f4641829117ee0c8c3eb903b18f61f042b481f30b5a085c6068c908bef000401e803f004a00340058009192a32c45918b211806341468b82910b2e0c3467a8bf90f8207cc5e982fb060e085c68a8cdf19d617dc60785750c0218146064c0f842e2c845918415082e189c82d80eb21d232dc10c8ccc97f300f401f8c9501e632c45ee84711a2e0c3467a8c031a0a003400587d7104e0bec66f8c0f082e135422a865517f1303e2be860905d232ec1ae8bf6980700f45ee84231805303607585f29807127468845f78be217dc2bb85b305d20dbc0754bf985d20d741b58bf71975) (ReplayFast.packedGroup 6 0xfe47e64ead8a461c92740cd8b01aa342a52dca5b0cf2296272ec1cf228938be51a82c5127538b627e8cff880e400a606cc0d19fe3a52715cc970aa138965258e23869a26524ecc11513b133fe67f859f1d25387e24f84d29bff1b742694cff8e961d0c3938cff1cd535ae34f86c299ff0a24524828919fd35a60bb84ec9a7b014c8624d39858e286a698c93b059a27fa68bd0e30aa134465248cff8c22293267bca4b13fe32ee1a78994993b1d8c34f8c998c821b0c63ec87d10d931b606082b098cf213c62fc85b0c81317637285f498832bac1a689bc987f2bb433c8aea987b0e545414c39857e2a0261ac2ab0c6930ae51d838d1499303674a8c0d185530c66b5841d1ad130b60608946985718ec5244c17982e3ec2610c01100f9307e07f82e6982f35bc20f8fba981b0a247354787808e345c3c38070981304c48b54c0380a60fb25fecbfd05120a1c69e4bfd9a720a2c7384b89943e0e644e8494783b60382402c0d50c76251a3c6c0470ffe201440087cb0f1a1df45c44bfb812e09a21ddcfc104ea3b1a048c3bb01212fc692b91c497c7075c8cb4be18e96482a5cdcb25173517de3ae85f683f3162c0fc4bdb89ea487a5ecc1d3246927163b091da919f07548ce454f871a153a450c8cf114123664e288d890cf040c43345df83a6177a06dc1d901b52c3e0188b0e815f163c0574bd7819238b25eac0bb23192f3e0b1915c8a9b14dc2a64bb184fe2ec2102c13b04091e3e35a878e979b00ac6884ba580722e925e2c6ad24a92f060ee920e90e307748d743b7876e21c25dfc0c320e12ef62a09032977706cc0de80e6919f0b0415e88ce9143228415d88a2976b0e941d4816b07092ece776822b047232b25d8c0890bfa095a5d7c4df082d2eb63978124975700ec0914ba98b6616d43ac4b718a3e2dc218fc69f063d2e761cd825b17dd2dde88591df08712dc622c8b6f82da13a25b3c03d00f92d56183830b19612d4e3a7874b0ce2439a5a2c0130272496259ac24701052cc62dd83ec963f015c0e54205840a0cda58ac237047a48ba585c2cb14792c0e5818b0b138a0fdc7ed4b0b91b233e2581cb0311b233da581c9c51f952bf61f98e8294bb3fd41f9901494ab16b40fd49cb9c9a3a5c17f8d9c905b20b44e4c2fb06263d72416c82d1c19271e4e38f650626372a4e3c2fd05f6386a4e2c3f907ea3fc246ccd0907e633fa433c1c1037e219633482e88f57151406181ca8f3b07ac1e085c321251e3e24792208bbf13dc88545dd8bba045c08789b48bbb25ec08a89e68b9b182404d8521082d16a67038e91062640422d3c62b0b0d036e16280b301b644222b2c0b50c3a10e2271c09909c6105a2b1c7430e961c9229ac15f07161d940e984f722162134424884b10fa1fdc84a86c520e60bfc0c344d983be039a1aac1d3030d04660e9818881e71d9490d40b786260bfc5c040af87e6440204ec6650d1d00be0178355183d00be017809d09b20c1c046c303170d00be26c802f013a02bc04683f30b1e010c64e803701e60f2c40288010f3a1df418385dd016e046226cc53f0a8629545b54119869a0462017c09d046602bc04683f30b1e171c594807b005e327407983cb100a1e7405b8349023102de29f854102f23104594817d1739027605b86dd013a085c1ad40b7970a02741178bd6813b02341f9858f0a6a00e404e8b39193a0f2c40287c918322f5a04ec535007202341f9858f17721b742648b6b193a0f2c40287c905f6027405b8b0f1832136458f40b7966a02dc581409d8a6a00e42c7808d07e613245b58c9d079620143e4804310021df42ed81f30ffe02bc07981e3077201245968777059602745984535965202341f980430b1e171c03d802f193a0f2c400877d167e1772057c08d07e6163c05785c7168a01ec0178c9d079620143e485351731158690d883910f114d660c8be089b302dc5ea44d78eca48aa05bc241016d114e12d923a811b023412c43558946326212cc5430a8a2dda046cc9906aa2f040468a5d08a60fe412c84a508ab0c4c5b5445388a6023452e804308aa00ac2c881f9050a21943e48d1088ab150c2a28c0286ab171c1aa886688a7150c2a28bdb07e22eaa1aac30715fe236212cc5430a8a2ec20a4c0fb0249050e1f58009207d02de1918354811b31bc6184045864640ba021c5a70b5a16ac0218a5d18fa2ea42d685ab008629742d38bb30f1e0bec183804516aa236203ac4af0245010e2d585ad0b8e219c2d585ad00862dbc5e040458a86151458a4043816e16ac2d68b67182e0fe40168afd0b52156c2b085630aca150c29a854509922d4c03a8471093e123c1e58bbd16161ffc079882708a6115426b84d9176a31840228149028612dc41f87af00861ddc0468258808b16b42d58075091e2c2c24f8bbd0ac211c405b84c916a603cc5b38c1707f200b42ad83cb0ffe209c22a84d908a620143c6879d0dba2bf42d4853f0a6a046427b80450b9a272a03acc7b016d011603a807303a2011402187ab096d02de5d485ab0b5a23645b88bc116ce305c1fc802d0ab615840a580b708e2127c24783cb177a2c2c3ff880501e6209c3ce845509fe046205bc14b0b5616b45b88bc1047a2d9c60b83f9005a2bf42ad85630aca14fc2a08545181a435c58586b908f603cc1e589c9138a271c3ff8805100202dc3ce878d0efa)) (q (ReplayFast.packedGroup 6 0x17ac3a787430dce1a1434486730c7a021c52a8995148e2904526876703ae15441838505109a20cc6b0c3c909112ec65d88e25245535767be8d651aba10746b04eb78c22297a5d8c63d21122c3c5d88d3f810e29560ef8a549763091402f874f132a291c52581d70ece48642a88a39109a0cdc3d18129029e0c1c9094ba583e61f143f382d4961f03940434873883a3e42306c3130d89172646791eb2451021e31e926d010d0f6e09f8336810f18f48448087149107ee250846e82431d8c0904087a4da38bc3198a3f053e021c10b85890ad642fc60185c910e6168412385eb048a292c0fd8b0f0f821f2c1ed860d201e3aaa1edc42b1f9507ee7178633217e28fc14f8d7b07ba0f6c69f81fb0f961f040f98e2300723572439c5c90c7615ac0438e2f0c66300c85f8a3f053e085c2c48873174a2c3c3e087cb1d6a18347f84ba58c763622439c63b1c5e0a7c10b82ab1761172604390bf00be085c2c4861b0b92171c12385eb048a292c3b1864110da204420088730f961f040f98e2300623592439ce2f0c6642fc51f829f0c1a3ada2e4c56b010e38bc3198c03217e28fc14f805f042e2e941e385a310e609046c590131d6e3fcc60c85c907ba2d3e5a787c09973004c03e4873a17e1d0c30d874f0dce292c3b185d10c82100c3fd8872974b15ac0438e2f0c66300c21a90be8c1b0f741ed81fa886b3f7480983f31fe5021e9368e2f0c660a7c10b856d0b1242fc76885a1174a07cc3e087d7086a183483f9029082a021c062825719720ac2855c6770d8910d676885eb14961d8c2d085c71c5e18cc85f8a3f0c36190443988231b16342c7ee841f07ea10d2768ce2f217e0a7c10b8589049a0aac94a863b176336247688b0f21562ec294ac633049a08045988d0b20260fdc7f95291947e4a4452152938eca4a2a948c3d90ac932e631982ab04022cc465c528d873e1caa945c1d90aa240de81b80d6804b16c4012527d80d224ea939c1ff06ad3b2e7bf8ce707ea3e2a65ccec91d960fd465c436d82060db2844c63d211249b614182851b15422652489ff0c7a08b4117822b1a6226547a68633018228f451f861b2112039a92cc35b1f0942260e681db03be2754523850b0ece45ac88581af109a2124408881b0806422421b4f6387b217447fc4cdf9ec60bec70c4c0d8dca3032590cb21192a0bec66f418b831606940c641a78cf21d7c3d887b510fa224c85d87150e6e49620abc6c511061e9c0a9c157034e054a921d2430aa149a60d58186a4bf0a141418d6ea12f14348f790970319496631d86bc9a6324d46988a48a4ab0fb406482b0a477414c02e8633166118f68e5863c94ab15b42b590af14a948d626984d1091612fa918c2cb12ad48be16589609c5305bc8164a9f931a273619f8a08844308e41108e28923f247c4a7c34d1235247e4a7833f123d26b64e6834d068226b24e6ca9f067e2732583cb0705960afc4a54c3998820afc61c834d134948ae7cd863b1f31488650d921f869e26f2763ca1d05922baa52acec701cd1f3e52a87cf0fce0b4a907c49d07a1482e55c82cb12a5476e02784be8f1f1e3c2684935926a43d4165892ea3973a541458d3aa38b2ae48d7c2bf14e534e669c82bf059228128cecab90592283a8cbc1770709414e02e8210a0431a7c82988ce9d5b2c8465842759d2a09d47184d038e961d0c7564cfd8cf20f842a847bf8cf2486a3bfcae515862bac0ec80b50eca10e48ef855082cb06f481082b0822720e47a940ef9a0634541f98cfc80c319e43ae80b50a7a075435f888310f21e9c41181b124ba1efc0a88155086e03bc04786ef021e044c03081650efd464e02d84bd07dd0db61b682e88f0f075c3c34b07960e257a8c6c12f23791e1e34f812f0eca1e1a69cca1b057629fa49acd3921ea24d28bec615015a101c6c047878aa221343d187f110fa45f2014c0290f0d45f618f815105fe1afa8bac63b1fb94576705863b1c11453608a867b062d45162eb8e62a2331d7433c86bea22b1d94889c1d70aa118f631e8a48927f13bc392463d927e18f488950719d2e0bcc726463d995e44544ca8f4d0c66017c2d0859f20e244247328e671cb234f431e8e5b20c2130c2628a47148212145f15113927e32bc88991158bd6389472f4fb99f72292a889c93f147a26548848c9f221b01b44ff5109869227fa84cce592132327a880c9ff06922652868c8231105430e097916a8fb31f640fd4c0d8dba169249fccaf181a24fc62e90a7848e0392744c05d07d924fe49f8d31048e32be8538e94927f34c4657859f0b4217ac1218a4b1d12265485f8a4b1c5e18cc2b58ca91d063a5c03483e90cf6130449f4e89a17e38bc31987570e961d543a18e831d2e431433d86790022032402d8a41149a45a415887250a520dc40f081ca995f38bc698824d040218cc59890bf214e3a6c7448caea17f2c2c49e50a78c763a4a610c00b1841207e8be881e9d0732a473b83f51d0542961ec8a3ea1330fd472d507194963eec732863b0bea398a830ca3f147a0f64521505ba2ea154281dc34313fd40ce0148ca2a0430dc404b9168a02327fc0368a3c9d130fdc74450038eca38aa7e6c10f13a93eee1a789fe9f730d0451c4f95821e3d9688285509ea70f6425b4f4d93fe0b0c51a4efd883a10da62fcc5f11013b360e180e09d8f030c31a4eb187ee) (q (ReplayFast.packedGroup 6 0x16842f3872509a61474535c41120fd29963148a3489b7136c04386292422299252fc3c91d560a847644a5394a6297c2694a65949a2a0c15d8a1e90872f3c4218bd494bf1d2c30d874f14d6299c52b876503ae154442688491076206c9578bd522aa462c52f8a6507ae101422c84ed037612fa4e9c11513a544ce1e49132a53342541aa40a3817604d405151339cee0a0c6ba44db810e4af4899924b09b6189c314856d0ad64b642cf85e70bd24b7c97192fb057628449768a1309820fa450a861725314bee97192ed25ee29da976c67725d94be61ec8fcaa55314f405d92a8a5ef130428b83e908224bd653a8a7314f2445c53d52f383be0ea49798525099d4bce3a5874f074a0ea40b580e501ce01e460181c3017a02fc25f8269020e0e12544c6790cfa2a22899c4db010e18a48999213a4224b9a899c087242644ca978c12f141144ce26d80870c5244cc90892ef94fa0aec50c513389b6021c90891329ad335a456c513383ae1d8404386270c524b8c89982bb1422142488588491036462c202864d0b4241fa1b1c6f106c544ce0eb87610c52185c284910b109a21f4502834f0c9a171c3618e950e6e0a0489952eda02e0a1474b48378a1e0f2408a867d25d6122441b8892a5d7143c33e8714a5d32dc456e4d69872a1c54928867d15562b3c22c8d6886370c6c153516f8a121d844d3916f25894a76056929ca5cf263415d89a481470f6435180a2a5cb122c27652e3943a0aec54052e18cf24b6a96fca0f057629ca964c4d12592134a954c131080e05840e7844a89b7136c0438a4b2427179c32650ab84d2024c0704eb98ec245aa5d2cf991f160fcc7bf44db810e484426d4589891a12fa1f0c3e10a91136e95e80cf010e189c31486370b1215ac30d864d0b3e168426d81df220e28f44ca8a3f20223eec4108ba50982290a5d2ca410cee2e926a1cd432551136e04386270eba27fc4ca8a47147e0d3c0eb9011147a418c2eb8a430aa248649098e2b109a212451c81ab0e6e204443e8841080242ac1eb8a411786111c22c8a4509ea136a5d2cfdf1d2e3ae401c821917494b762eb8402a5b71d7428481d717a7475c39b8bd2a59311645e152a99d26086475a51358eba4aa2883d135220d4aa628481d72551350e11782251c4d2ec63ae867717611e5e056839902224b2213acd4304e91e56539806901ae1e5c3ca883b102e4abc53c92db0a1e0f2421852db898229da96cc64d010d4b5e3458d028f4b01a41a680b503aa045433d83c902a61e7c3d087a5103620c481a918b0912108c06b52d5822a143c1e48153091220c43d052bd810e484495e52d3822a121a968c52122554b3e51e8a43259b01a483152cb96021afa8e3c0ad021e4b228e1c6f12385446e8e38393021e06b40d7911aa593185c28a92c783161edc38a52b5821e4ad2962c765072a185c33c85090e2943b61a6876521d9471e0ea80a5021e471a961c7650aa1275e05389d6a58314248da90baa12f043c0ea8397212e4afe06a92b6911f043c1a68765111e3d9295ec0870c524aee95d92bd12760aec4a552bd925e4aee95d82c7058228d295dc9ff057a281295cc13f06714ade087839723de1434426884b0f4642540a781ab06a945862858393021e02b48b0818ca56b0e5c84b4d719ae20a0c73952a9a36a2fd2859c7650cf214348f78397216527de087811513ed45ce09880d293b3043c4ec402980523d92876c3931fa7075c2a8884b212a043c7b28be3035603540c14825904a05843d74eada1da442a4e5c1ff04951f3611d822d0f99271e4e387cda5521f3474e465d905a272a038c04924d619740384b2196423ab264ec5d1193931f663a8d8907f235d241ec64118fa1b123e6c2ff062639422e4c7a7110635aa1eec12f1a7d03d681a80d6814745cc21c408f89f2101c7e9402592be02d429e81d5120a240454b85c9075a04bc467879f0f4a1fb440d8783206a0c7c21b843901ea023c06b83dd004a028c3e6482187b24abc831883d0352208421c4afd95fa3a4a959c10f17c5418e09892af20c605526b2c1d71ac94ac609783470c1a35aa717cb071c5d4a561ab824a907f04bc1ec86a3096e20f441f88210f5244740d48154a113422494a4a5d94ba3f7a57ecafd1ced4abe09892ae911f06ac4474789a56208ec1178ca88ef701c43c4877aa5633a4c1168d088b93257c54b85c913794abe1ec869d096d4ab642c887a8feb075c3fa52ab8ece1542954c9c71b45446e0e7911b02a132663b18c98a54f2a2c54c8a8f0ba219ec1e48feaa54b0f2428881111be54a8e0e789e2a54309340ff835704a54a7e523899503ae26545238a3914961d9c3fa41218ba204827a6cb071c5e292269ccd391e9a292273ac3f907ee39d2844c2bf1da2422453e529d821e062a94dc5d11ac94a661ec8ff2a52f26f494ac2bf134918f606184d8810f021c936863ca4570dd40e5508983ae186c6b24f7d8d3e0d1c3614ed1857e47142e88a809acb1d9c63385509763143c38a4087810e2922587c1030395021e0438a3c8c1b41440aa4087961e4224043833b00be18341a88995147204bc5d88d3f8ece45aa306cb0f010e017c31e8995149618345d8cd3f148d18362e887630676075c2a88be3109a21f43064087947a42245d885eb010e48aa52ac9951482293452381150ebe2f8a043cbb12112) (ReplayFast.packedGroup 6 0x28d4424881b109a20cc70d80870e960bb41828487088e4a7c44c8a3f0c5e18ac2c3867f05ba373a44cc3af0ece02ec8c58899080a05640b09060a53f0da431b8d390e9e081404387570e961d543a1812902620cd419b8a4305ba433c5e1929f0b0d4c3e0eb874b06aa06ac0ac814f0706017c855c60321554c360af838b0d414c2e52389d51482044470d8a4d0ece406442588590a0e0e5c33e83a9010a2fd46f4863b0db23792984c767175a465496cc05f01c932060eb81150a0a3202966c1bb0709386e5d6863706d2386c2bb857d0c6a030c26c8a4b148e075c9668e1b0c36134c9838a4d0c224b62983c74b0e8614a4982c6830e494b369668a4aa603058452245c98b92054297fc4911c29490e28692689c372eb43a18e1b25fe076c92192f98a4a1562921ca4703ae292c97f8e1b1c46490c29481d725f2158a921ca4b149a19e492152ff810e386c97f89d5039e292c3b18e23021e4c0468186732607130458b8a42a603275452583a90d1e293433c83970c223f2297fca4b259a291a97ec1eb03de0cca966c9d5039e388c96692f98ce6490e3b18a3d0ba2490a96fd0e30d814b6694d8a3ca59b1d8c4ea81cf1c464a44526810f257a0e1c962c50b24d14af63a587430e4d4a461cb9290a53f18ac5985269839e442c426884b0f4642549348150a523143433c8bd2a4fb05642765213817e072a70dca411496021c349867b1c36292c31b8087208e28f42e883c9217e3faa70dca4b0cf6045431b8087147a174470d90bf8b6617ba4d0c7670cee14144d086c10e6e18ec38550af825a1744834c02b20d22f325d6c63706d238ba2d3c62f0b4d29460ea92cc93431d7433b86be86d30da43148a489333141c088854b108b440c0a7445b827e116c5e1436986d221142638369133226760ef90ae93371d5c3aa8bac93330da44228a410c6628fc3188087217e0f3c1e484c507d24be452148af872e2752422c6290c62021c1b488450bde44cc3198a511496266c4cb85d1115e266452b89a1098218441f48bcf13393ade22f8b6e933718a431885ef03be28f471186330c3613044cd874314b3148c2ac499b8ba21d8c4cd8eb7202529469098a5114b2021c31886290bde0f3c1e491751931484e04383cf0c5218c42f78a3d0ba2290464cc3c91fb5295e9238d0293371a745c88c990c22295a4a0c117014e34b2422c99514961d8c85f85d10c6628fc1b48e23108a29045c884c1133625025c8cb91255d266e0ea92ce908b388c3b185d124fa266a410c1150cf64b2a22dc66f06710da65238995010e28f422d884510420da4909913713a9484e3b38f95825e075c19f8f9486d3075c95591330c661d3c46a8d771092206c3fb884d107628fc51c81ff06a2159463683370666290c12a812905ae0b7488e8f53147606b439b83689637473c2684845932a021c22d8a4b0c6628fc3148631147a17bc067829f1042085c316874f03ae4b0c426883b10fa4abc52191cf163621128e7c1ff237604fc60183391fe22f0a22dc6330ece28f4410874f127648e4424881b2522116c4ca8565231a28e22b2c1ff06a20f6a22dc633147e28f449d87672472212440d856507ae4a444ca8a4b010e18c431690110b0a28f403484d32432116c51c51bb83fe0932830c4ed1489404646988d50b0d2c6e58d8a4a805304bc90c87f5005235aa422c767059e28e494f87e5243235ac3e588449fe307bc1e2866f0b0d3eee3fa9219237635aa77ec69d0ece38ac36181a91106208c88e47cd8f9a2c82410c629104229221fec3c907f9208631480870c6228f42f886331dfa27fc2ea8821098a0fa48308ff0904328f431989ff147e021c314899500da175477e86310be2186c5258fbb1042290c2608a4106b60f3c1e48f849dfb265451e86330c3627fc2ea806d148e28fc0eb87672556359442688491022206c201834922d606bc77e41358d4604d43a5874f10761fc4808510583ae044488290189d0f3a1c1fa8e7a97231a7441c8b9088b72f0c1e2845b1aed46d622d84d2933704544cd513383da07ac636499b8cf6055a4bac9d91336045c4ba5011896a473c22382d70ce11b1633186928d831b1439986c09fa31c8c3484bb3976608dc7764a8995122a0a6b4c95d057a29f25e7c3d91ff115263b085090a92185c3a5861b1092212c40d8859231645545ea840507b235a457045498ec215221f0c7650cf6140c1f04a658eca07645418509236a4b122a4c5090a91296e33d8a5a85131d9433c8549109a212c43e88590d7e1cdc85d4087810e29941448629242529964ca8289810e484414444db873e1c9a218c09304d10a2604384db0c5229945e792df05760a2496b864d2266284a144c0870c4e29945e782bb142218a496f84db25de075c15d874b0e860a24509868b0e4a13bc28e854b2022285a144c1d70576140c1e4854b1092212c40d9095102e2f548c58a17080a4b444e88111015a10c4144818a979f021c26d92bd0c4e15b451e8bcf24964b5c28c864d0822168451f8a411fa229125e7ca65010e4b642f384db0e961d0c2cf872509de292c7dd8627179e147452592fb948e28fc52292ed83ae4b0c808d1df17a92f3e5238a412022075c2a5884d0f4604540a94a65810e136c3148a6525be2f3c96b864d14ee44ce2d09132979f021c26d86270ada1d2c3a192d90b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x21f43b38028918f44140d588c691cb147c75b48c7822243ba456c34717592296961869d192d227e31480a3010e32046598d77115a244c44f82cb11ca0d1c463489f914a0d1c44f4913814618a46d548ad92260b2c4564dab9b5623943c388c69b570b2c4528787113d32ce48182cb114d3206314874f026a35dc399c907059622aa1bfc4ef096104d60f681eb03de47e2051c37f026a028c1b4c5ed0c99044e3a7820520be04fc5988ff1097d028e4ca80a31c3604d4312862706fe0da43a78113147a291c0ef84c5220e290c1f4873313fe32cc51a8a3f14720f640fb8ea48e670cdc0e184d8822704d470d837f06d2028c52386e50c4a077c8838d4313fd028e0518995026a1894313837f022628f42618a4307d244248528f8a82270dfc09a8627067628f42618a43026227fc036916b243a1ccc3cf8113147d028e4ca8547026a18943118369010e1d3c7c18c81014632ce81d8a3881470da409a8625041e28f404386232022189c520861b0e9e28d44ff806d1472028c0fb8115168a36ac5d58cb2990335847f884cb19020f6a7c1ca41147a0cec0eb89ff00da045428181532206152a70dc3692575380e8f592369ba732d41168e26889705842254a3787b228dc2a84a5b8a0e04440ea80690a96266442581ab2531028e0518a3c946f477c8aa40a3946a28fc52180a3147123760f5824886ff26545258a3706fe237426085251c4604d4313924b127607549678a3e91bb388c51b837f026a237492585270c9a171c1b4851b0c4e296c3608883104628d451f8de1231527662bb857d0c69235639b885921750dfe51b837f1c4604d44ea808713b2234c46a90e714ab1a0c68149d9949a1d740e7810f0cf24c0a1bfc9d513b20214711837f146e04d4313862314aa0d5c46e924b0a3210446e98de1947e101c5224a55810a0dfc51b813506d2021c46e89d92496146452086230c4e10443a588d311aa28fc52290e70cf6101c52a8e031fa2378246ec1351482189c1b48a35147e24ec3d28a3c86ff04d4312862306d2021c3a58e23075202144ec869114b637a46ee8c2b06ae0dfc45788dc826b04d452447b7830e1edc85d4bfb825e1a7c9654a37932a292c51b8a4694a7147483d4a3794a628dc711813506d2021c51a8a4911a6235431390e7147e386c5208bfb177a4bea70dc76503ae19ec08a8b171486359452284f12216213442487a310fa21040a886bf03561cdc8ad4d6588c62ef25fdc62708be4bea529ce2314a6388c3b2813506d2021c3a58a4911a623544ea862321ce043c9628a55870e0e2c1bf8a3a946f291c7118a3714a71e1c51c4a37826a0da4524862714aa294c51b4a55826a2fec5248369010e295461592e094ab29541c392e09ac30cd4199813b04212fee52681d71ac10dfe16e837f17f60e026b0c76525222752642c761021e490a640d0531785317e0878b0097eb070c0734bef8e961d3c16e92cd0671237646d88dd0b0d2eb60eb92c321c62eb252ac6230e9605ac906838103da09a416e8a54975b1d947dd4a55803a439a2bfc75d0afd04d609a899493371d8c33c861118be1af22bfc1d3252104d670d8135098e04d42bf912f147a290404383cf13aa021444cc111079237ba2bfca41147a021c52683cf0c2214de1e48fdc828f077c8ac899a826b226470d874b0e86051c09a85290d0e1c9209ace1b028e04d419d8a4d148e075c3b385511092206c04387430c361d3c46988d50a6e18bc31585870d02184437385c71ac914de1b48a350a6e28f209ac0870c6e0da45268147148e075c69c87670aa2213470d87430c361d3c46988d50afe18bc31585870d0218446b285c70dce0d442618a39026a290a2bfc369147a28d40a38a4703ae1d9c2a88849103614de70d8a3f017644742618a4287fb15fc31a414786d2290452381d70c6e34e444c87670aa2212442688330f462eb40ed8537022a29545f7833b067e28d451c8503028e053c02f82530b6628f41fe839f147644fc51a83af0e9628fc84680bb25a21e0c0b18a4487fb1d2c3a187270ce635820a3c33b0e9e291c0eb88990ece1544424909d109a204430d81af025204c40a38335066e290c0fa82a7147a09548cc889d17860f5c1fe4bef94aa0da45208115148e075c31b8d3911321d9c2a8884d10661e8c70d80870e961d0c0a8812f14720d4451e83cf0a060f242448dd11f0619cc0cc872694ab0da45208115148e075c44c87670aa2212c42c884d10661e8c4248bad03b61d2c52685050cfa121c46988d5088e295419d833f14722fbc0a7805f17ea0e1c61590ab24192fd6282861117e92fbe52681d70a6e1d3c0d781ab253e28ec61591c294ab0da45208115148e293428281d70c6e34e444c87670aa22134419867d090e111c5d681db1c361d3c6408a55190a04bc02f8a4314722f0c1a88205227e2cc244cca47113227540eb87671c36043c5f78687257a0e1c2a8884b212a158c277851d26020d525f7c36913aa043c0eb8767175a186c3a78a4d075214341cb910b24d22134424884b06760cfc3d1909d212a28d451c8355035a05840af8a4514762fbc9878255036a466c153489993aa291c0eb8767175a290408885072032213442587a3212a4c2c042889906aa06ac96c814e91330da40eb85070ece4064425909502224c2419d930d14760cfc51c88d511a6) (ReplayFast.packedGroup 6 0x184c0438637217e3b44809408f8c6e021c53b91af217e0f3c76883c91fd1018e3018266805318dc71740258c5200944de8025005218a431886330146021c45c88b5137e26ec85f89b10ba2023c52b8062811f26cc4d885d11382184c03184c1179e26da031c9b1136a0f3c64c40258c52018c29b802522660624047890714ad023e0438629004a14dc0c4913300c618b431980a3079e0b4c4858ec715f22bd46bb83c9028e149c2b18663177a2bdc57d8411011d051e3148af515f203044fe814711310b4e3148063010e42fc01285370312028c1e791330182033c314862d0c660a7c4828901120e2b3455c8d770caa32642eb85cb0b9e286c16987e50f76183c2b48147113227ba012c0630c522bac31480a324161d3c698808719661ccc6bb834d21ea18c4319829f0c362b0c4af806914a2009456b81ff027e116c19c83ed05ba004406491688ad32b0c29385630cc62ef456f841111e514de04380a300c606244369133019e18a43188633053e186c5758905158624044838aed0a7a35dc3ae8655217e2ae429b84c115ae0fa430b869d255e0f6441d8ff91876215c2eb85cb0b9e1bb416987e70ad114de3148ab9159a0f3c30b853690db028c314806315d60d340c486331586257c436920b0982294456b486d8c52018c576808701462b3430b920b10430f3c29b481982621a740f8c34d1041062603180290c522b92031c63300c621b4899818903e2295c48588f111de1d8c2e884c1069a2e4447b41f1810e18a4051862d0c6218cc3a790bf079e07c47638acf15760f2430a84cf239e40ac1ab8f8683e3021c314806310da062485f912f014618a404383cf18be03040a38819193a07c44f148199562174430a85dd1c310626436913300c6028c0148633010e23fc5608d7709a6491c98392bd0ac627b41c384ef0a3a073c56e8161080e18540568189103210ba436c06301460b2c01486290e6632cc4ae8a5701460b2c9178629010e32cc3998d7700522574319895500c618b44ab886d1242149c2b18663177a256c208861511e713e467f486d81460b2c4ab80870c5232cc3998d770ec618cc4aa8d310c5a1d3c0e7811110da158c28c895b082245f2436c34d0ce619945fd8b17129a25640ff92b8902b1a740988b010d85018e0518029010e1d0c031881503b624d497c80870c5221b45778ad1217e0f3c0f88abc90db021c0518613079e21b45678537157521b60438063102a028c01489350c6618a430983cf217e317c4368aaf03e22afa436c629226642fc1e7886d1aee23bc0f888f290db18a485f83cf0ebe18b431886330e96186c3a78c810ba21904267886d239e21f434892a7205635aa640cab10cee143c640851b16de198c80d4c818822302455a4c5f8592284c0f8919c9813101c7ff4935a26618b4319874b11fe2b045748d770c26134c4728add080e10447ff4815810e18a405182cb005218c4319922f12aa25744b18613102a130485f920b12b20fa47b1481581460b2c4b1839501460b2c4b18613245e255c5d888910fd619dc348834d022a302418b4063814600a43148633010e32048998c5f192e42fc031890b158a2bbc4f88d770c261d7c0e78399015a145440a914115c224d45554063814618c43198063158e2af42e8861509822b6c5e7c3e9179d018e05186310c66184c26083e900c627a44f18f6313c9018e1cc876300c5325e4f68ae90732184c4f68ae915ce0ea408786791bce413c7e44c5f810e028c01482c91902317c0608629192e287c4f98ad1022242fc0a3915c993b04448ae4c978146184c1d485dd010a0e546f34c5f95ce27b45748c5f1595320605182cb005248bc4ae896312421d8c62f92311242073c4b1834d021e19e458b84c112b1317e3b187978cee1e5a604c0a3050a0a0c6c84b1b80d2029488d4a9d8eba073c088867717f524d628b845f247d244e0e78c5e8f9f1744087867902ad07c62e88c9881d313bc0c340638cf2471a014c029137e00a431489bd0052021c31490bf01460b244c688b9116a35dc03189ab20561a7c4d885d10eca151c30d8c9d1c56184c0e984d313824c1c4bd40639362174431989b30c5a18c43a789cb239e0cec77e89b6805318a40148aeb0c5218cc01481d7010e42fc2a3863101461d3c3b380631212242c9178abb158a35dc0608551109a20ec0f88a99229e2b643e7833b01d2300c3fa81b501cd03a6319874f018209441008b310fea06d407447f5a36a12fa3e7c1d70ece07c454c812f018245ac7b2805f128e1dfe08789f083e318a431990bf0c5a18c43a789cb2376473c19d805f18122b62031c0a30c523b1a014c77f122607c410b87cf0c5249dc14f80cf00c62a741a380288f9f07c40438629217e151c31686310c661d3c58d41f1922607c2031ca9703ae4b0c426887d0eca48643fa8d6b00c61f3a014c029153907c631480a3233a488404390bf06b6286c0f8914492270d3404380a30efe24d416480cf0c5242fc31686310c660a7c3a78c81122617441ab8f989903151c58d491392262a2a49ac1d70592186c50786152535227e34184d28eff075c0438629217e18cc051861b0e9e482c44f8c81126a151c1a68787152e257c56181ff14a21dfc56b83d708b53206051861b25360a14657402983ae4b0c426887d0eca00a25d6d2272449244e0eb92c3109a)) (q (ReplayFast.packedGroup 6 0x28c012808f252e023c01280a300e24b9a0bcc2e9067104661e489b480e3028c04780250b9e26ec4df807102f204640ed86230895046605186270eca021c45c88b5134a26cc4bd90e70726074c056850b22162124425881b212a2f5408c818b1372056452985dc82f3028c012862300e2172c01280a30c4e023c04380710c4613c44dd89bf0c4a186c0a3833b2056044c0bc916f135105e63b289b312f626c44db81d3146d051e4e0857f12f5023e0bc80251a720a2c012874b0e86023c0a385290e56028c1cf806304e9051e04784d3225e0a2a047c1790146023c012814715d630e44f7850115c9051e0a3828b00e21d0c0ef8a58828f023c0bc89f70146051c012861b15d630e44f78acd072619ec0568511253a39743d887ad035e1e8c3f5887d213a054c8a686c100be09c42e3824d03ea0a9a145c1790146023c03880250e862bb45758c39187e0e5414582bb05a64b6c57242d383b64be215dcaed072a2bac3ae8acd0c2e20dc8e2428b95da0e54575875d187e471c4f74179814600940bc92e3051605e404382d312162424873930705160b4c15d807085a705e4038828b0c4e028c0a38ac515de2aec16982870a922b9a169c17901462bbc1ca890912161a44567867d09a6188c312862700e20094051924b25e635c2145c1790a26028c03882d3051627c457381cf22c114de91684d085a705e405189f107520e4c92f8e6a82f319540bc42bb85a6134a0bcc07102f2144c14580a3028e0aec01286ef13a214dc97746ef80e205e4289828b09a2021c01286ef0c46189431380710146021c0728247175a044c81546ef81ca188c31286270e9e01dc601860f0496044c10a460f86ae09045e1813f1fe20ce209ec1df0c4a189c3a784d9177603940e180bd180604f22e7c071004a188c0ef860e827b12fc1e2813c82f3189c0a38071010e1d2c0bc85130b9e243c4868ac713e6439c14388e515d24bb4571413d8c4e1d5c3aa874f21ce04f45a292128cab195403846ed84ea028a2e7c0710a26028c0bc85cf0cab009432a46bf893e122c5a946558c46076c307c44b0145173e31186270b9e27b41ca834d25c1173e4f2924b0a2e27ac20886171811172e0ed844a8a27188c0518071004a134c278c1df0897481413a4179828e01c4278924b0a26145c26081cf0c4e028c1d7861b072605e45638adb15c614f405d84070262112a0bcc1790146185c1d48fc08ad3043c18b451382f2028c1c9851315a2044456883a90d22021433d8de88a27028c1c9817907521a442ee80850cf237a2278c1cf02f2188c31380a3010e1d2c26984f115d223ec47f875d0a2a439c056861722822a9c289845f02ee13b481483a90705144e560853115ba104467f44f18a6e028a217c34d19090af697e88e2828f051c047802514fd0a1e292924a828f0094540814700e2009414389dd057a29f4169c52724950af604388e111be439c15e930714ed0af60eb92c3109a21f441987a30a060d3408a867b02a61b0424483f914e50a2e291924a850f073c31380a314ea02b429b8a7d249613bc291851914ee29ec0888161080e06143d6884110a61cc439b834d072619ec1694147804a051c5404273836a2fd20a3c0251506188c0a3862700e200940518743050e29d453e89dd03be185c5e09205082229ec2038ecf04e63602143c147004a028c14581d70c4e028c043874b11be238453a89dd21ce142430b88e5258629ec425840717b6205c143842e85172a2430b8c3d2269051e31186250c4e01c401280a3028e29f4541924b25ee29dc3ae8796828f00945418765039e028c043874b07321434885884b102e21641458a7b11be23848738617015a10bc2898147080a117c93e4071804a028c038891b057a2692038c02500e2028c0438b0724ea13c415e856912ba229c45590e712c6189c311874b0c2e254c2e589210b9e20844ab45cf92aa2394292895b082238b22e5c617015a362a2b4c08701460af44538b071156439c313874b03ae258c4aa861725862124425881b10b22f548c5895b080a15a449088e5072a2ec44ab45698c2e14243ae8399015a051c5d881591b1e4b944ab44f19296028c583862724ea13c42b48a7c8a272a0c5448a770222144c963456994ea02d454181d50c2e02a43ca44f18146299493a4071804a028c583927500e213c42b48d690eca186c3138a75248210143a590ed13ba4b442038a7a8ad315a489789dc8ad30d3458d8a7289e301c4012894a80e3028c0129275160e021c15e807112ba229c45590e709e244bc49044f194aa043c1c98179010a255c33d80ad0a22347c69390311a5901c604380a3057a229c58388ab21ce189c4aa80bb2576085c31389550c3614dc4908071260e255a038c34d03ae1d9433d8115103225646b2895b09e2153442688490f4620cc43e881b02a61224360802d07f201c421c4537869a14063b28393021e4b1226bc92912d222644b3445b821e073c3ae867917f50c5e377850102c21eda169c10f039e1afc965888310f606ac3da87e903060a0c18b42bf8cf21d945e9428b8a1a1d9426b828b23d906262859120828f143488f8bd8811f009405186371872028c01281470312023c15f861515021d8c31b861b1a063b44339883c811f028c15f80250c2a023a0c4c025014618dc30a9088828f028c15f80251506) (ReplayFast.packedGroup 6 0x21e488c4bd3821e37525e7c1d925852f061a689c097632b1c5ea8ae2974319e41c692da972317444a94b1b871a2aa2587c8590e1523de3ab875511ee43f410a4b0783ae1d842848a81158a442c42688491066206c5ea8ae102da13b427584470a3e2b3c580c1150cfa121a57dd037221522963b288a495ef2aec1a689b095eb041c2364a9d8a321c924a7c94f12c122f61a688bc951b3a0c1848a799fbe3fd41fa8d0c9227244c54b4a6d93de297e16289dc94af2bb41628a82822716cc2f486230c4e044a4b5c8bd05bd244e1628a6c918b19e433d896a918714948bc48c1929a258c4ab8a9d124122fe3b1895e828f14ec0a348bd8eca01a48b681af25150b7e16f8ab891771ed40c548b192b21a74098895f0ec6248448986c2911321cc4ac437186e22572439ca79058a2b5a1b8c37115c91f3e4b090cb15d501ce444807283d326f40f4891a86e30b1453e42df858a29ca15ec74b0e864c1209ec7570eaa0a5c129824d06ae0ca41b881ca81d3009415e80e901ca01e42e782df027a173c03b86271662484413983c48eff067c250819a85bf1344143c287099d0af6072807701d2189c59886230c4a1dfc9259211057a21cc3e784cf0a2e127c250841111620b7c0f7865c85bf48449258a5705bd22c645f88bd1186445c4624873857a03a43bf80e500ee023c57b924b00f2483c260887303da22c445d8a5f118121ce03c813da42204f23dbc3a705390af6074877f24220394311862500f21d3c15e887306764bf426c80bd0f6d295e05e84d890e7189c311924b0c4a01dc59892110f9e295a16fc6bf21ce0b7c81642bd81d21dfc90880e500f21d3c57d8a8d10e60cec1a382bd02792a4e7ce8dd506223dba546c0e90c4e188c3bf924b01ca133c28b841115f601dc598861b15ea0d1c97a8a8d15222a4c4ef83af2551295e2678517082201e49078a5695f72bdc074877f2422039403c8909027921ce3bf80e500ee023c072802501d2492c03c920f00ee189c5988637019e085c137864d048e3e6c7c58f7f1d4e012c2d88ba105423b14814887295ef40ac57ac0e90efe492c07284cf0a2e01e490786270c46104452bc64d048e35723bfc0e501d21dfc03b86271662188c3128a5686e30dc44aa4a57a42213443e7c74f0c1e044a3cbc75d15d11dfe07280e9004a01dc04792950b9e01dc3138b310bd209cc3cb46bb87162aaa31ac38b154115261538255052514d63ab875501fe2c3a0a3c69d0cf2497443c924481d314d4072802501d2076c13981468a6b03a41fec0c32171051e03c8297053a051c31a40e9804a0ff4074863d13b2152429a839d03be09cc14b86358eae1d54436895521e115e60b98e288a6b1d2c3a187270e56148c34943fd81ca03a431e8079004a0a741d3814787fa173c3a782970c0609841b581470af10d8606180e6828f09041ab8137067103a6072805f0c6a03a462089bd121e2b9495989ee81d318d4012876301d2051c4dd89b112f623c42e88551109a212443e87f708960a741c3839d135e057c89c836706c21cdc17986ba889723c44bd89c10fd219e428686bb0e6e475a0a3c0e9069a18d2074c6350ec6009407489bb136223c42e88551109a21f436086730cf6051c3bf8563073a25ec4d789b50a6a14744dc40e981ca18d43b1805f004a112c3bf8387073a09cc14b825510da02f407381cd0f9e2adc2e889ed154e043c0af815302ae1e84339909501d2158a3e7c7630e9e017c5f1855122d61f3c42481ab0fee295c1b082d715870cd4120833894af043c4f04955812e21b23bfc74b0e861c9c70f872a8897039431a80250b9e017c4aa8bbb0efe09cc14b829d074e09841b5844b20591dfe3b1877e88971d8c5f1916b02161774098810908ba112a3e7ca57021e1e1c4f6477f956e2ba43e789ec8c6b2b9c3bf88f115d603944df8ae700be009430d874f0ece18d419d902b1502154442688490f4642740a781af02520cdc0fa9139054d18d63b38be28af315e431a85bd0495100682d840092ab0f044aa439193da2a9c1c88ae895133d7417a8e9694f739ac79b82fd1f850c76097831c94eb3f0431d8fbe94cb107c6fb4a57821e277a3bfc77f137d29563088bda946f184485a49fd9b4a0bfc72948198a1620624d4cd090c76342a4b3c66505cd25561e183fd126b030c220490f8eca2b92483c2fd1b9907e62d581f891ff0124015906a91ef016404748f3869a15fa478c1d303ae25ea470c2431865226e576839713dd21b6301826c90af167c85f483d8b4242fa410c00b227520663b39268902f16ec1f445498ad615223fac10f13611fa64bd839713811f9613083a68ad32ba44f689bb0ad22b723dbd02b0f6e081444d47b792160d3445c4797878a13423cac1b51d990f163a784bf0fea0f1487347339eda3ddc20e8f68828f051c4df46ef852e0a741cd826c8cab26ec0e789ec8c2f27748aa89e48a6f134c268874f0fea14dc25f848d0b4a439a2e7c1ed052d172e3a587430a3a1caa2c1c5b30b7a09322bcc7570e961d543a18ba9217e15262b686348a27278c55e857f156d1406345856288c31d2c3a785830ce2118401143fd8af20ff2047c7570e961d543a1808e89e3180420a444b95b615fc4f4405780ae0fb2169c5d714350aee30182688517025c0e542718822360a047d0cf042901c627a8a7a804b))) (q (q (ReplayFast.packedGroup 6 0xd5c81589a5136219e47ce81470d2213044db414787b204ac90d40f580fa093204cc09901d201c449089f1069a01943138c3e813303d41a6806501ea02640a3875d062e0e1c33c810f06360d7e2e3864c8637055c360806901aa220c61d88ba862f0a7401241639ac60354673414780ca01c407a80990c4a188c3139211021e2f045418ac70c361d3c55e806914a2054c56d879f0982206c042869115a2455433d83d71bba183c64a409981ea073c03880650c4a188c074894f028e058c3ae82a7114e22ac2c38679021e0c5c58b895b12b2118c26088c10d2202645a982dd074d0a9e908806482c703a44b14099918a02620a3c39712c503d60a380650c4e2bbc0878397150e073c0538515031a2aec3d9806901e9051e0748960825743448aa4061869a1a740988060813302143488de8812322745e14071812226ec07480650c4e1d2c038809115ce1e5c574867903aa0d344f6810f162e2b540f087570eaa116c54a813f187a029c2b484f1013202540e540918e96009407480650c4e01c413782170c3623c40958765028e27044d9897b134a22dc45987e9016a143433c90b30a9e47bc5bb9059135e2134424884b137221f484e881b10b205dc21b870f080a1bac0b18341089617ec2d5858b0f7202443c282a7034f012c0fe416381e645444db41478c3603a4032862700e204ac3b2814702c6232c46689dd13ca02cc91c834d0cf21e1c426884913be21f440d921b0d8210e44f485c707ae061e09f853682c703a4038812b069a03a4038812b11e2051c3b29290828f1d945e089f3021e48f4289412b91e226fc4f88aef257e4ad2038c95d129e24844b1857f12c101960748025030e1f3c0f4816300e20e840d383a103aa085c3b292c3109a2124419887d10820d340a3831b120a2404566867b022a0f8428186c1247a3d945f187370d36122424381ab025604b4032858f088e176c5de885f15be1ddc20584dc86370d343b28809022a0d7a0a3c74b0e8614a439484a7034101c60b180e9030e07a43e780710636051c52b86790eba0d342178acd05be01a496a452780d2054a217c1d509820b7c4448069081304c4306921a828f1f3c1628a5714e2051c404811514ae19e43b1834d05be01a42e88156828f1d8c30d84c105be22242e8814686371e04012407181d2061c0f481630f9e0dc40388a57188219e418d8b1b25b50d7e91e82de863700943c08186862b128426940718eca07543a582c514ae4b0c426884b10fa21641a686792232268490d86c10e6e2024439863b0e162dc40384163804a061c07488f70742058c0d3c37103ba2edc293819f12aa0a4a0b1c0e912be03a43a18025030e1f3c4a788f7062a25440f488bf0f0e244c0eb83a104de085c3a5861b0e9e4b0c424894b115242740b181a10e523e4c0858cb706723d940fa81af0a91058e0eb92c31092210484e884d10fa20cc27785290a42069c4ab895b0cf6045424483e102c61bcc3608f6510ae163c26e81af025a0d7c204831a862b1d0c0f488bf074209bc10b874b02d60e0416b872b034f075c961884d10fa20cc3f584ef0a52255c33d811509121b045f18f65062a0fe40969068830f03a40f48187034e0214536810f1061069e0c380e9034e07a4536842f0f9e172c07481e9021e1f3c1a6802517ea13041c3839d11121a8455445cb94da043c1a68371121e177c56f8fd3070e172a2efc1d509ee05842ef884d10961e8c84a815301aa0612217c0e903d2061c0d382c514da043c2178819010a20c60538d24903303a40f4810f0f9e0d340128bf5070e0e742608a7111121a8629d9172885f043c3e78763069a0dc45f180d512d5069e07481e9030e07543e7834d034e295c44d875d0cf229b4087842f162e0dc443984c1010a1a444a08acc834f07a43e7834d03aa1d8c52b8a6d0cf20e5c0878b17085e21cc1b884c1010a1a444a08808830f03a44af80e9004a061c4a781e917b21f3c13782171242043c41881a712a2057c40c895710ae1ec428886a090af19ec3d187eb10fa05440a988572299206607481e9030e253c490810f106220643e784c1172222c240cc81906e1215e85786c0834f24840f4810f129e1f3c012839d034e2fd404289570cf637a442b915c834f00941ce89210f9e22fc1b888c7034e255a418c92103d2043c4a787cf070e23545fa808512ae19ec418887b17221b02418c9570a2220c424483c7113123564908387021e1f3c45f8371034e255c8ca8507203219ec426883310fa122436083f912a5069e4908bd9117e172c619895b09ee177c424884b108242540c2895b09ee22fc30d89532536174471584250e6e214a0c3c0e903d21f3c4b1894f12be19e45ec88bf1242043c1cb8c39034e061c0d58151259623543d0494d8c224942489c913129932061c5838d13e52ec65d88a8298bf0e345554a85816a02cc5424c3f93ca27740ea89e300d21e9483189e7098227a261ec51515d115a6574875d0cf20e5c0878569031a2c5c3da8ad51126454485d81770de22a9a61dc515157922664ab89531132248215ec52325ae0af48734c398a2a2482619c95b02c2248247bc0e9129e257c3e78963117e186c5c888f698130c3470648f78cf21b04440885b0c2219022c1c24d0b0623da5fdc10f22b92fd63a587430a461caa5edc80915992f660e7892090f3) (ReplayFast.packedGroup 6 0x179c2f0909285470a8c8c587e390461f8a422c5e30bd2424a017c02f18a920762db85f09033090c62e48098ece074c61347eb82fa06046d847e99bde0fcc6fd46eb87821baa3dcc7670ec22bb2243c487143109fe301827e8a9f16742a747b38eda29623cbc7650f2d1e960ea8bd88f0f1d8c48745658d5615923c2c62122a91ab63568b448f031bf447243db8d6a0f6a3aac5c320a504e609c8bc48e530e7c864470f80a6476a1e2c3c525551c2e2de923a8de709cc19b46eb8b76161a33bcf9b1ac610ac7bf43c38c660f0c33b84f08d83075c42246a1801a004c040460d807a483a13dc27b0c1a362c13c8e948cef006c6bb421f9a86087a32ac00f002a0202324c0531661191e5078ab9058629ca293c5bb0876300a108c0510421141628285271b4d141623c84851b3d0a6628282991e39185e30b8dbf08fe36ca30bc48309023c1a10fce3b1e2a087c751460fa0123fbc1fb8d068c1b09ec769420f8b7a083a2efc1311521176e3b38c67221509fe2de8c3484f709ec69d827f1c6109ee13d8d408b970fe41fa8ffa8b2b175c2ea8af88b1307b414a457f9ba2377423c8dd68ad3164480e454f8b2a163c74d45498b22165c2ce8fe8842316f410845378a6e121423d8f9e8a6f3e2423e8f808a4f11ec74c4513999608cc64d45059e3a11f42428f008a0739e46cd847d1cfd10be77f842f1989135e0e99162890f2b941618a7c844f331478a83f91dfd086e2318227043632a2113c2270462389a231cea71cbe087467342298452469a10dc21b196908a62318229046a389a231ce93043a3ad222fc2ab0575117621d908c88b719bc57a444b806a321a217c3f51e11102e93691ca87c338ec1488d4e84ef09dc75e427d9dfe3c241f98f1484ef09f476082771c810f163b38c22877f074c8b2436789a61624268435f91e2195218fd2ab0ba2308a18dc5d10c8d0c5e70784791be50af64fb89bc854f058427b835485333f646db42718ece19220c6c4d308ba13420c4c25b02d60e6c1c1418784b60e7414a414788be14ca09ecceb01aa359a095c69f068204663b28cfc81e71d9468b80f282271d5c3aa860304da255404981ca81d30c7c0d5836480e31474392401d83b20072032c6770a0a475a00bc01700430f0c1df907e802f01943138017004a00842e781dd0c4a188c0388821027a40f42c380e914d504166b9810510ee10b42148fd481d31d2c28d88e516de118c2674021804a005c5b48020813340ac6ae402181d201c4010891b138226fc4d7838d0de21d744dd81d92581008600b80990042044c57486790f2e019403886270e96186c5538a7d11f223f456083ab071a1bc40308ad50232207442c870f0a1e13f49748aca8233189c560874b17aa2b745b88acb0f4a2ada089c09900420d3400b80990042075496188491036213443e883300ca189c0898679030d044e3b2874b0c362ec4563816d2482101427684eb088e13bc28f8ad10cf64b4a010c1d5002e0194313874b0c362b9c5778ac5150e00843b08509080a4784885409980e203a44a7896112c625745d0895080e300943c0801680432b9c5838aee803b029c0c44017804a01c403285cf0c4604ac00e801712f622e415e8085054e051c410903f1362177408c80a71a41005e00e812b004a01c403285cf0c4e026400b88cd057a27744f289e30f4a279a00bc06500e20094095801d0c46051c41080990b9e03a40878017010a043c0108ab1154219ec05385110716250469387231a3d0086032810f069a07543a587430a4e1e843d390951106044c1c3818d00421c920c6c4ef014e0632089c74b21be00863398186802f0af41e183bf002e0084477807d023e01a46458c93083a321a04cc02500ca01c431181471042007409585cf0c4e242c4f882bd021e0214153903f014e34ac6908427083a349c691851908210076095802500e201942e786250c4603a40f0801d137e25ec45c8147135e04f40af858707161d2c3a189bb0eca48e444f884b0e4a4254277924c803b044c1a68147004a019407481e1027a044c09581d50b9e189c30d801d13da27944f192c30eca2944424916d13d2206c09482710c2d007603280250b9e04ac08980e903c2051c09e801d070e189c30d810f01322a9c5428ac1156e14f4528852701a62b543cf8129103610e4138c3d7078902663b28fd2803b009403280710b9e1894311874b21be0a64436801d013104f6012813d0539061e1af86c0822704ac01280650b9e189c3a7890b15ce27c40a38271067640ac1028b3109a2044c0c34271821e2aec5558069247a0e2c0af81530e621e7c3fb913906cd04ae074891b0256051c074802500e2019418b82a71242188c41085cf0c4e043c14e895311560af4042903f12ae19ec95287230a3237e41388e1c862f04ac012806500e2188c0a388210b9e03a448582bd010a0f4426b412b81d2246c074892101d201940128071129e051c4b081e10b9e1894311874b0e86043c18b8387027a25740958765127e49a209ec06501d200942f4829710da024c610813c828f0094038839d053904ae4558099913e161a038c0250f6e0a9c04c89bf13821d7445c80650c4e26cc03886250c46009430d85cf0b0e19342e3814705ba26944d88679063626dc1ec812b24890c6e3a78113027e23820a3c9bf13821d7431389b30c36)) (q (ReplayFast.packedGroup 6 0xf5c66c864709ca0ff42e386cd0dca1b642db881d0de64a0494185a1098a130c243835f131226642a7853718cd139666c80c300a6431c6378081242a00f407381b90d461b7437186d10dd6130c1f785750b761f443ac841709c2139425846eb8d463364029863d09961b4437180c301ce06e469c80810caa1a843aa8c6f06a630e4527862b007a34e437582dd10411bae60686ea949f1d643348b168d4733641fe863d06be121c3aa8d430d46130c66d46a3931a1d5402983d707de28542df81310de628243518a4f1435336e3aa8d4319b20ff431e835f090e132c1ed899980be263450489d1025e26645094cd98eaa0f5c69e8bf7098a121c10f898d03ae286c5028a112556477c3c24b1786a630e4174837706de0a4a324c6270c91256e4ad8b1699ab04bc1a3921c999702ec3108b76879716741e54cb5931a0b3448d4cb3858e2872656c32d2455329639f8670952f47442788a96993b104c83f4a97a0520aca2a7ca97067e26f2207c0c7081d15262a4854f1cfa162c73d4c998cfe1a142c343cb80720f2a64bd1751fb50f2e8af83ca94df0cfc5374c95943a2bac1668960992747448144c8b859a284a642c397155931a63a582b28703181c1c0455b8ab607a2633ca7705862b3253fcda305ee39423bbc57d0eed217642e8a7f0582257a61fc0c3017a105261dc7e31c42089473146518ed619423f1c22f0fc52f763148016881f103c3e84b1981820ada528cbdd07a1265e0618a50931345fc955493d94521a1437044b58d3a04c430e80b5086e2c6425a42d38ba20b4a496c93d131224b40368918931301ac0348988927b280449e8067132d30e635a92b898673b8c17d8dbe962f2c5c73f477784be225a226c049077a1de43bb844d24d5275e4eb893c879b105c53683cc800300042158f4089c31814270841694db001488784128f9315dc2b785ee800700ec67a4001800210b47ab92871b910006000842d093a3d5a000c001001a0f42000ca6d0002017c0858425085a30e46198c350f920f3c93f83d100063d52619cc3914da00040858425085a017c61987c90b8e0f3c93f83d100063d7a61cca6d0002109421687c9079e168c7ae847d1ea91f2623584b90f9230cc6138f4f186b16846344c33a16e3d823e4c7c907ee3d246138f468f93162c23584b30f92309c6198e4e8f93162c72587c91e8d30ce7a487c9846a1f249354001884a10b40004c2789be11b2000c3cf23660f442b68cdb19aa002c0008baf19b1308e17e830f0626370a5facbf505f60c3479e4bf59bd20bd46e74bdb83fe0ada048c09120bd2f6650f82cd12c52f1664089e097830b647934bbd8a86463a5dbc5770ade17ca5d8c50921692e8633482ea965f1d7c59741a9827e1ad482f833903fe0d6a06fc4a922ed036606c81a901bd2e7e17f8e42929b1d7c4a6420f841e196c328428b8ad615dc34a40e9871a03a2132c26501260a2a2bfc2c50c3e1d9c61189008a6f14dc2bf41f783ee488a5c8cb911b192e6e1ad833697233f7c5b8c42b202d2d3e3a78211066d2d162f285eb0b0d2c6e5cd8b26962f256c7a282fb1bf12c2e2158e94960f15d42b685ee95f30ed43b986290eb12bd635583348fd7168486647d9a33e066a3ebc0190016047a2afc76f0c9d157636c912283cf1fac68d817f1a9102260f380890eed156e19f891282eb150c2a2817484af02242af855d0ab61f6412b455f83e621e43e0855f0fae095a572c591046a2f348c38bf290f32d3c0f940e986820b6434f86f110f21fb43fb80e895b71d5406689b689f701a40a7444989f648048a1844895ab1a24340858695a70ed43188758958f076c0cf43e9a1ce19420bac5b707d105c60ba817095831b642694a91897248fa543c59f0bdd14ee3b8876d0d2114e629c853b15a52a161d38533247d2a0e0bb8705070129f62db92808d1b167c3464a6d8ade0f3a0b8c171004529661a390208e031bf4380858694a3189c3e8485f81861112233c4b90916137c5d7857d08cd10f601e8f0c80af10f402b480d8b3a2e7a3e4c80d0ef21f2442f8bcd0c2a1862527d2ab235212da152c0bb054928a633f86850b4d289e1d986ab0eb10c8634c874f064207d415b4005813600124dbc05d136d27de35486e693d3346410a495b92b60c4c17e8dc493af02a44eb49a1934239d474349b78b860fb24d0ccad19460fcc652496b86e647ca4adcd9b05fe39224aac955056525662ba856d0be519ae33482e48ccf19ac333875892ab0314135465f8cc2197c3ac494b8482020a4a0c6fb070924fe3b7906686370c6c39d86c2921f1a9c35285869217070c222490583aa47d2480c767247123f63b5864e91cb239450d48f997b6255a454c8a9144123de2df875891e32ea42f748c7918e17d2477d25b15790b7e16f895291cb2814162892e902f20ac15b8633102d238692b802321ee014415b47e3843208ac754407f801e005403f431b8ec60c6a152c62123161f8c15248d5a55a1c323f4c7e91c11233677f8f13090236d2463c2490b7217ba462c5b70bdd2306905893d1616293a45dca4124622b3245cca4b245e2baa458c57700ad185e30b8f031e4212146dc48ab89023c02454ca290ba2289a44fcf031e3611ec6dc489b807e0f4244cc605082121ee294872c90ef1d2c39f864a90e71d2c39f88450c950c7e3b1831e90af) (q (ReplayFast.packedGroup 6 0x203601c880c87ff00e41ff4b2f894649fa57cc53f15f122864508134881f18ac207494180420a7c09a90f6921b074c75644618b0a1182481c1d3256d223e0eb888e91b708d483443bb839e4ad21c7c8db071e0eea473c135114e0b14481458981861f421c7c38f0b120e24469438f83de07b41c790eb11cd232e0548615210903d600a81eb001e03d2127c07d049d100609a82c312050e663b69182871f0e3c1dd88da871f243446d826f03de07b41cc838f0802232a46fc8fb03ae22d246dc58911a50f0e6d282f11ca504d646f81352266229a09ac8df24ae1d3c09a88e311be0f0c0f681eb1af2240c3b388b5025e46f447543c3878623ea46bc1eb03da35e2464c9410745228e0af801c907310842168d7c8e6330e4267438f91a624341c788e6878707b40f588df0562495c0db80b10e86186c6bc91330b0a15cc1e187310ab220e429185cf04f6235c46488a30146236c05381d1165d20e60078573207e237c92b8585078641fa398c7430ae6003c2ac8525207e41fa1ddc1ed077607b475e471583ba14940ce47138e2a1cc4389443987b2206c41c84390e763d4a598c00f002a01f2596cc9318d92c3e2dc824521a52c2e36486d50eb12bee35385c4952306dc0de819c83cf079c77b4a599ada3ef40be8de291cb074c28580a715f5217642e88e4949f04fc35a923494072b346458956940332d44de49f793ee33b41fb8fae93ef0fd41f98cf2927b0fdc7bd49378ede43ea40ecce507e633a23fdc3f507f23e323eac9f709951f4e35583368f571bec1ce90de8b7f1d8c2df42a7821e0a9a3adc1d71ec9192629484b08b8703045ed40d78f26035a2dfc5d114b116663b9864e8a9b2c3c42541c183821d6222bc6ab066510060b5837c8267037409942578062095a1ffc59d03e50f062cc8b2c834f16c40d3437f8dce0b263a48726858f13cc421429383ae42b2142cc2317e90a0e76f8f2105fa38f2140c25b052508fe2b585770bc20fa20fbc89b033903ae63781f7076a03ac3248283047e1dbc5f08758847f08fc1e089ff03ee03ac32480830592170c8798799136e0d840ed823f0c9e1dac1e0844305020d6c82f836b171239aa141c5bf149e300c3cc91d0850308fc0fb80eb0782014c02f828123a22c5c8798d3d01620a144ff828306fe0b1c50c437f996624da163d293125d0a163b990fa85030b1c1e0823f13fe07dc164879901d619241da8c6f149e0f045f087590ed6170c1408283050a0dfc1d28d6e86ff0cec82f836b1add0b1e0fb879905920b1c85181a8858f0f0411f8bad13fd08fe0fb80eb0c920ed463784010f32293c5f087590ede08fc11582c70cee07dc20080eb0c920ed46378799149e2f843ac876f06b50b1e3f5864c847f03ac32481f7076a31bc2008799149e2f843ac876f0f561fac075864908022b6c4db87ab03ee0ed46378799149e0f045f087590fa21dbc874859f088625642e3876b0eb62be416485c3242a04fc0fa805f07ae0b1c1b081db039a000c3e98bfd06d60cd419d823f0faa21443fd83ff06fe2bbc82589f086ff153425c837f08ad0ffe55b837b07fd1f4e5238a4b103a442c42687d31c4608fa40ec4ef1522105a163c05f103a0b1c51e8a4b148e076413a481d92762ff41b58b3506691eae32680ea8b8735e456d82b489cb0d3c4e043c181d6192432781f701d6100456d8649228e020c14e8adb21721dac1d3437b961634ea169cf9d1d2e0c047e142c9905647445fb40eb83ee0b4c2fa85b71a7a20743f1928123a20334319856f21b204fc07591470d420ba440c833481d734c416985f50b6e4a040fb8d3d23a243643f180cd221e18cc40e92150ada09ac09f85c7076a31bc02f83d7098a03ac0e6837b07820b24523898914790f061eb81f705a6171c40e85f50b6e4a0469e91d121b21f8c066910f0c6648542b6826b18de13141da813f01d60dec4de834914921b945d6437b89ca0f0450d40eb8f5632b41bd80eb06690f0602f81cd0816262450142d383ee014c169808310561e640fb83c12146170c0d448219bce39c41898fc88b870f0436e90a300a6020401d865c89cb467450043cd879a0c3c5fa43cd879a369c17c8d94879b0bdc1888e5487831c2c56d89b710561e6409f81f7076a2eec3d587d103b6417c02983c118de443c527863d010200f435092150b860f3427287b7088513961da82dd06ee436c3ac88210ee90f3682f81eb127a134c1e682dd09ca436a1e6c2e914a60f3258bd1d116620ada49ec769127a27da410c6d50b49139634585a4880307dc02982d3a3a22cc415b80c1010507de0fb80828443199c23641f79042139411081f700be0f5c3268647131a28743b281d705a61002527c5bf0d6a4a02410c0530caa07dc272805f07ae0f044108221162e0fb42b58577143230ec50e86471422293c50d4c3b8ee60fa258bc63d0c9a121a527c5d1103d2086502822183ee13943aa835b0441207e40f878484eb175c20041f789ca1d5402985f50fd634f44ac86490c9e1d6c3a080c30102485441091b104ea07dc1ad86f283ef27fc51e8a4b132a28d40fb8a38904309cc14e829710420dac1ad8339068a19da20fc42b083e312a4ccc4c517ed1f8e2df86a925011bae303837304d908863f1822118751a8e90a84148a6f014c90b44e589ca1dbc324864e89cb014c863875500be) (ReplayFast.packedGroup 6 0x113a092c051048a44c205bc5770ade17c2057c7c30efa1862046c5770d2501ee1a884d0805f01ec2108c5103f600bc5cb4043893a2942017c4550842314429f8543194e00bc32b80b718aa010c1178be6808702dc0928c5502862dd404690dd015e20043be83f300862cfc6bf4143811a02dc2a18545028610641f8817518de2ee462a8b6b07be0874021858d062600d4607812521ba0edc1fc878d17cd050e05b8659077a108462885430a8a2e9c2fe8b8f04b22d440ba8c6f08fa3154584858d03ca1ffc1db8b8b14c612742b5814283cb010c0f287bb0bf62e8a20cc0b716c60c4c62143df816e2c8c1898b04824b02dc614831316bd02de453807b80f61084628849f00f631ec017407b816e2e9c60a830d16ea00bc2108c51191e2d34372807a816f00bc2108c510a7e150c0928b8706262d7405b8b87062601ec59d4125861e0c44264830f06222d44017842118a214fc2a180b78dca1284266408d8842314422383df092e1962017c52f005e304c0468c01061e2e12046c52f005e304c05b8be9084231445c2831316b603ec0cc808d180a12ac01f8124811b14bc0468c10838f0064135408d88562ce2017c52f016e2fa42108c51038e1d442a085450cca1d1401781f5066e201c1738019011a1c8c47a856d0b4610646028c11083a302a47ac6650842314424f8694816f02dc17b82f50a5e0be45d38b850842314426486db093e435a264c07b165102de29784c905fe02dc6008aff182902de26480b70a5e0bfc60988a7884231443918c64816f132408582d7084202dc628452b83d2045447c44c985ae14bc2108c51099214ac5ad80b7971a02da450c0092399132626488a1170d13265ae852f099230023a2c4210e8a3142367c4a1175514be2108c510a7e150429786cf114e2e9c1828b8703321252453c52f0d9e0c241808c150a57108462881990a5514be297842118a200bc3a2c49f114d14be297833b011a108462886cf0e46127c5b5830705e22ca45c086650d2a168c5d1842b17151b3e3678ba706162d42367c30706122dd2297c33b0ea2071c0fa8337084231443a2853f0a8214bc25086cf0dce410447a8309060234bc60a48f597162ca42158ba28d9f10846478c508a5f0cec2108c51100e14bc3678b8105da2e1a046c08d11ea2d6c1808b5c91eb0c1c1868c00811b2e140468b5091cf0cfc54a48df941e0d244d848dd8076047a450c8a1182a0bd45ff48b58b7217c2450c2fd061e2faa32cc5410a8602dc5fc88a116d9195e29f85430dca13422fec6570cb222d45cc45fb8bf617f45c98c6116f522d661b8b80914f1b6486b48a58dca0d6a3adc1310eb522866318313173102de05b8b7516a20bf45ac40b7816e2ffc17d8ba6884310842a08545114210422c6c58d0b222e9a210cc5b0842311a450c56d0a821514209905d114230942168b3c9143109c2148b488ae30f441e780090ae1035e0ea80d68b03484461d864e8ae71d848b6424f93fa0c4c483409d8496020a03fc48d216d006e2cf86db0139005600a807f003607b413d85cf125a228412740158ae607ac00a85ed0b0101f62168f04802b01f41ab8015001e237203ec1eb03de30e44738015001e01f412685c711d615cc00d88a7114a01a445a48a5871e07bc00f800f1642047c0cc9179121223d446f88a511f5239e00a800f06762372471c3131b8119163af86110c8915ce2b988a691a33b7478c82fd1c7516166998d4505fa35522b9c8e700360054007807d049e161445a838f03de007c2b981ed001e23447218e3305fe364c08f81991a6638f42168e4091a301a44688ec31866048c2388d5504f20f2c2528f0691a301a417e83131d7636b409184711a8a09e41e5903d1db1161603388b4849f07bc65e40f59de238d417e8ed4803703d447388a701ea006c1278b308037006c313858481eb006c07a862711a2093c2c248d183de07ac4688bf517121b6c22b8cff11c503d607a88d101ea15cc2bd85f117e9237603e88dc81eb093c2b9857b0bde03d2127c01503d6003c36e86d9049d33fe09a81eb1d4116162c2857311fa1a3a65ecc9b23ce32f267ecdbf1b5a0bf46c94b31826a0b0446845819662093200dc581003610542b9800f207a41fa58fc59f0d29016e02d8b1e99eb14248564c4b98960672676c09b0c1209a2674ce7305fe391a672c0cb004501960ec806499b707648544cd98df21c9a048c091136e0f6a65ac74f0e861b9a24dc58710de17ba06bc0b5026201a421c80d681fb00fc07e849b024532662dc81eb0b3e1b4c82b865f0c0e161a47bc5bb11ed00860108c98847f008411f4cb38042474a3bbc0210eed2d160108b4495ab008456a470180421c021f4c02107d105c601081708fb300843ec48e180422382439c02110e532b6010919e908b008442248578042215a487c021121d322e0109156945300845144579804215e20b4c02102d1169e01085a68d7f008435f4b5380422d4a5f8c02117e102fe01080be98db00846bb4c4b804246da61dc02121cd225e01088968dc3008437041a38042068a611c021212504de010813697fb008481640238042008a2c3c0210b0d2fde01090570c0e2b52376c2ab052e1bb25cfcb9f1c652fd60f58229042e19520e0c1bf03812e262b9857b0be5100620088d0966b0e748c043cd870e0f32038c6f900e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394630c12507b629f23a8c64d18c223dc3598c8900be1d42644cc5b004a23dc12489fe98c3049407247518ea22652359c64d0bda1aca047c08f00a2094a358c6b103c9316e62d90a70c9929be3268a6f18b52496085892498b7229432648f5849a0d4a457c8af149914d629a82e28ea328e45259219148d1ace01288f713fd0d664d086b3061a27da1a1c36f05c90096072864d042e009493c88f718c20d6c33b42118a122932107c36f0a8100960728217004a19343b7864f20ce1aac10886e50de500961078359004a166410788f706850d6610b820f068a0d647744343842e265451c8a3d1496291c62d85d70ea1083e10b864d041e23dc4ca8a3906861b9447a420f8ede24fc1074c7b8eca19ec96f901898df144c9374c6590ae1b6486f4c639f8235b42158faa847b318c11e8e6f046233ca11ec233047a3282631cf751cae08d46704485890a11f47d648c991920ea2630ccbb14950fc602083f098b744344ca495992b226c262ac3b3026e008c0e5810306712a6e50f8343153505d60ba8eec86970d241a589be98970ec40e548f791ee19325f6c38f00421c9a527ca4f09a12e26251869092b30d3c55d4415882a41fa47bcbed04de039413d89590bce24fc90a88f692b309bc146827b17da256483380c10ed6039c0ed83a892b303944ac8b88851f3b9471a828f1ddd30c66258c3098a3168c81e4c4b884a3ea2623ce371df208d466046b78b6a1ada621cdb106263bea5f6cbed051930f61c9839513e509de2058276851b102c1464c3385b60e925f6cbed04f530b6513833497db30cc879826f187a419c6168bec987b09143264c37987a27b2619c64d04de33b420580e524f2422a59ccb3913fb27f41848e0c8fe704bc3f9922898533f7c8938dee984b070c82182b694df17b41ab49a7804a16621a0c341069a29ba1a0c341134d13362668248982b025c1354147828e14c2609c7630d8513362dc84cc98231ff4846858c8e070aac12446ff8dfe1c0c5a24c0f8ac60f7a605c4d107b640aa602c8a123c5268e61082ba86830d044d14bf98c0e2fe2600c705232d2ffe82f882a97f30dcc1334bf7957a2fd633c8aba97db1dac1d4402f805e0fba5f5c1db03392fa63708104961b2c341734ba18e362e82357c6af03c9238600888e085ff399c72282ff1b2d2f9e8e883ec972739945c98dda97831da42644bbd85520ce25dcc629053e04d41da876f121e07925d8c1d717612ece1f88212975b120418b4ba9862e12147f348e791ce26ea470c00911c11ac65de86b10b0d23960d688e48fab15f413545f78faa134a032c1d900ca1cdc2fb4b6d952a2db45734ba783ae246a5d1c021196914be002810488d714bc080846a97431c840f24a6594ca38025cfcd211a5610746914555832e15540f046b38d6637d464883f51bf91ace35983f907e63222359cc8707ee37aa357c6b30d5e161a5ccc60503c91b063609112972f1dc42ac4b9385f63cca5c7c18d02111b5e36586d703c92e2e36886e303c92e2690a8268970f19b43834b8595160cfc4d84b81a0be13425bdd2531e992de631d8ab896eb21143954b6d868e26ea5b5c3db09a12d8e3a387570c9515e67d58fbf07e63ed21c1c38f0af20e0a5afceb119f60fcc6804b5d952e41fa598cb791361248e05680a9124527de4fb8b311f4d2d6e2e28c2296b340a483f4b4d969a35b25a8ccb524a52d3606a8cf0810f1dac3258087004a30ec33f8cb496931da43934b3f842632b409b81ca91c3004c4704b3d898620aa59dc7490e7e1b9a59cc9fd1b392c5e02989b7162d2cc67db83f919dd2c861da82ab0b722c82478c8f11f852ca6117822d19e52c8e7da8cf107ea3eaa590c5ef162b243c1ef4b0b86464a22584c30b1ce527a607d8022924b27a45cf4915924a045408b8914924b24740878924960b1da457fcc230e492b4e183830b1c85298e1838e3a87c3102c1f08f1682e305c4274428d9c76353c1468ef4837f06fc0dc819c944f1d043a7864e93fb0c1c1858e9693d30c4c619490981460adc2cc8f4c920f2eb4483453f898612fc3a087490e9e1d4c327853e920f489c77748fba47e2f4247bc26912b209a415d85750abe17c247ace5f1dd2086475348f18626378a453c45505cd21be186830f1b7d21b618082ef1dad05be0b9816f00452196092893f21d1201e2db919284eb1d940ec806b04e90a161428ce91b31200619f8bc08fff11f4686426384c605cc8bd82b48e5f1cbc116822f1a291eee1b5889c8573250415c478d80b201540e54759820e19bc5f64317862e1d64708847f1be11d6623984751bf10c5e18b8e168ea31d947be905119a91d1604b81ca8e5f390c791823519991b8620a84130c0a13a2335c2ab10d919a60e58cad076d016e25490b6805f00bc02d4667805e326232fc02f11ed19660178c4a893700bc24d4657805e2fda329c02f161517f6017866a844300bc11045fb805e46e22c6c02f2091099601782648a8b00bc5d04543805e2b4a2a0c02f10c914fe01788f08a5f00bc3334513805e197a266c02f13d113260178a26892f00bc5d44455805e19a2227c02f240d04060178100884300bc8c4404d805e013220cc02f10dd0fc601790ce87bf00bc37043bd805e415a1dbc02f0ca50966017872e83cb00bc3ac41cb805e072a0bac33b162a2ecc28941438cca) (ReplayFast.packedGroup 6 0x3fc62582e4890f2b4c11f44278ffa105a1aec30d06b901f62138d4b00fa3c0a213c487084e10a46a944879e3e10ac6a84401a052422a1bdc27b06d60a321aec2fb1dad0cf61a4833d1355073671b83cb1de502064578081039a020c1bd809b052e34620e6c1cd007a02046a78e3b1e2e00c404180cf06f6006405e809b01ce3afc14b81db11ba36d41868ef507460d74443817d1e260c4c06f8f1886f707340418bbb007a14dc04091b30caa1a84930920f091a02fc2b68cad0dc10b0e1bd8e76839b32140758081115e100419d82c30b8e41dc6478c9904e6345c14b829d187e2d6464584d901ce217c2438bd1169e073430d839d0a9e209430885da8587100464280eb010222bc02f8239191e326414b829d16b2322c5e8863d07fa121c161898d073a240c50f49dd8ed21b9a200c8af190a100407580810cee0d6c1a986d10dc61b7460683b30ffa020c43f8c99187e0a5c5ac809b191611145d784e111ee2772690c6650d29270e4e1810f13e9345e3008609052e345a68fce351b5e0bec76a4cad995a105a5ccc9d90a251ff63008b9889e313c43fe4d198146345e8948d389a2b043c0a9446989be11a2680c6eb053933fe171865c95a72b4c6c983091b7d33f61888e42847308e41158e928103175c457907f007a498c04086a1207a33f4617856f1996197267ec0a311c234e217cc2f9061e3932531ca631b6933ce6608e3a99df0c4c6da434b869626341a68a1c976713245d94ce984b60e9a621cc431c6d338671c8edb05fa3c3a66ac68507bd2f965f28e5e8227110421f9209036e070c0894ccb986e0ba2660cdb506263c6265dc6070c061b5a659cc3718ad24964928cfc995b2eec8fd84448baf353c78584251e2d17562eb85d515d5329e2ea8a1a8d5f0ecc3574ca19f7a361c0bd8e069933028c69c8c8b2251323e42e8d31052e322e9048b5895072a0c00247fd8ffa0792161c2c313dd32262788c8189c207925b9cd631f3610947c842eb86ea2dcc1754c679436487c57545f18aea15b42f84c3da41240a25c0cc6714252d463a7874b13bb19c42d349598b4e111246bcc6d056d232e4ac8a0e8bab17542e88a1c8587274416189dc915f00940414897912e0c3417a8dca912f3ce417d8de490e736ec71f82fb1dc109e62f68b5084af09e412b47d9871e1f62432c2471149215661e88ae901b495c65947778ada1dda404c8d710e51e5e3518896859f102c16742d588160b52168c40b05a10d0e336834284c7031413146bf88162032351d1330029159e26f84930ada105c00c856f08d90fc60fa83f085970b2c465444d8ec62152224c56708990d862858808868b0e2c224423f9b5e38d41898ef08147102c0514125869e2582048c30d061e3772047c953058229ca012c64d01ca023c01285ed03be0d842cc92790c461a8a012c0e5011e077c3b9904d0f2e469493c81250122023c513859924961dcc01284d90b9e09cc05e8339068a48442c08bfd0d7e04e42674091811e166431191a5004a136405e88f6811f19341398b81011e1aac048823f0bce0ce443280e496532ca4650823b1cdd316e2138f12977f0cd497e81369703024411f808f06b62e02573cae714312eb64d8810f13c523de14b8c3704d9024601281ef011e02443b7864f0c9a179c61d82dd0c4624fc11f88f696732ce492748f781ca23dc14b4a6f88ee2eb47f14091847e023c0128091177e19345138a6f18b61d548888c80990b353c77f842b1e2d3206012809107fa189c47e87b698b716dc19b83db02760fba5cdcce7045a397a048c08f004a2e6c0488c37852e0dac14e4ae793760d3c5734be5845e3e625cdc23f06b529be1918325173508fe11f864c831b13440c68bc2847f429c11f409181221342143d2fd191508fe0478287004a173c0728be50bda1dbc929823f16a2188c56a8a6f09952f96072808f050e1344537c3db024a19324fdc34d159d265e00990c481333e6c7bf84271f2d023e07289fb0c9a023c5378025052e265c93c90290131265e26884d3004a0a5c14e85cf048a43cc2f485e3132e2efc86d8bd1013612f425d84b917c22eec1b58bfd0ce2129c5c7408f93f61dbc2f690fb14de27ec2f6925317ca023c1284be593f629bc2f68b570ede08fc03b821504952ea61ce826c9537040c0e549fb953603921a2c34513f52a6e54d8ba906891a8e351907e8f7b1ef45f24ba98ede41343269279004a2c3e5ac82969537193493c89fb94de19da4f9c9fb186d23de90a826c904b2a6c4e046ad85c61ab417246bd8eba19e435e47518e0219c2359cc81190908867f38ba91fc20c5a080c10104411886284850b13e5009647b86b31c4a009229cc84503c90a1e0ff90f2804b00943b58c5b11ee193c0518ee8817717b45ab876b16c6475411f8b5108320082012c0bb21e6009447b8287017619348798b0f01c90a1e0ff89fe817719343598c5b11ee1d4492581df0ee641346448797191e0a1c2678517132a28d451f8de1148627545228539075e02ec31084370262073c4124c8f87661dcc0ef83db0d6a417c2608bc303d616e4883845b0cde17a43808c3b03c932263a886b318b623dc7dc8ee9014616623cbd0c51a7a452a3a8c8f70d66291c6448751132a075c5258a4d146a28fc3cb91150a122124665881b07ae462c9648de09913316c3a8864d177e)) (q (ReplayFast.packedGroup 6 0x28c7a683b503c913ce28484f292df34ec6c6896d862634924acc1d9174d0d766d8835d1c6d229e66988a69257102c52048e59f120bf4794458599c2108c2c242399a8a08ae1158b9a846708cc11c8be484673c5471d82331dd10076472801c924f249c284892a87e30fc410a48dd9c763bd41868db48ea313f456e44f389e62b8a298c8dd12da13f44b841478a62051c3a848dd8a1213cc4b74095812a256246bccab1ef10bae04b82ea8c6318c446e46a38d46235a107c73f041d0e561ca8c2a9b2f12b47e847778d461dda584c603161127a60f789e882671d9c0994b3f83d62cfa590c1eb164131961c78c64841f1d2c1074bed8ed22fb206cc0a501b132861888d351ef12ab6188902f1ef10e261c9838913c10e561c483951559296608e811b0045247e52c8ca08fb307743ec4341868226b4162891e93b713fc4ed4c9381460acc7a6410385ce0b9408190c0963f324c6764b09855a10c2549c1ff07b52546162895086232a4c6df831116123662188c3050606369a048c0911cce0c446cb46b18e821ac2169cb1f05a60c141848e6a963f0b4c58f8e5e9a5b34b472b4c759b6e31d26dfc30706020c246f44db79b6e36fc1818efa9b6f0c141858db098eb3b9477883111b5d2d3607f82e2800f31d40038d06887f10fc2208743169936ae3e884410c5e0fba64dc3131935326626383ce86db0db40ce45618d3a04c42b084b694b3326452c4cc79b3a3a3c23e8e9697b32f645764475999a332423a8cc695cb341c7478fef15ca40226d1c20117e11cc639883569b3f06540c7804c9973003465c40c7818e11126bfcddf06263eca1e6c3cd1ced334e1d882e295e709744a04af19bea0bec7a145d395e2174c5794cb1849a0d6a52bc76d249101be015806e92c70fcc66948b194ae258a40bd10f11610fae40b80c9019a0faa3cbc79722922502458c8b1136e15ac92a4b4d836e1562111cb4d1de9086611182191951044e5e88112993305fc0c08d248f9b3bd478c830f1c751e466498bd08e5f326418682f51b9108a611483230f9914d63978e9d0f2232c2157cb110bfa0abc29a47cd8f9a2492651c17d030237924a0c941056108be11d822f194532062a98c809157283c6bf895288ef227c23b88aa805b00b401b8c789b0f07b410182ab1629360e1918b1085ef0bdc1ae8e329b032a8c1c589e686570cac1ab4d7f859a2ae2458d10f136e1e5c45882b09afb1b8c3ba4ce58f1238ec78a823519892f164a082b483830c9419383390382072a359c6b3178929ee6f783cb1b39031e0638ce485f30be453d4d79861a0c3c6fc4cfb801649c2519ce771d56087467c437983ba156219cc1cb06f2348a09bc137067128c65198a3098e71bec2fe4a89814e0362019c0331a750be617c8a888d631d243a787530d6114de29b82e68a0b14146048e97062236723f0cc270a65172e3f08cfb085a31ca077c0ef0b963f3c1fb8fea89db1c042764d77946a1e1451f4d4193a2029c4974c23928a029c4ed4b4f969e15725bacc230e4d275e2058a3c927b1dac5ba474581261d1240ec0fb0a811fee49e87fb1039248e49189d688f3343423c8d069817402c23d8e0a824b04944974b75804a00545ba493988163ee2484c0a30c9d211620589088e0f211483246a788162652017c02f0d4e1dcc8268b0e8d4f1dcc32785e181463212017c02f0c99157e3538d408a9b1c6432944638ec2153483e442f86ee1c1a017c939004a17b42f0846307661f4c1ed86d9037606d40e1802f024e10bc0478a8d1d9510be49c846307661f4c2f081b503760f6c01785ed085e237c7744463981624e42f6833d004a157c314808f08c626346738069125d157e2af8938981724e42f6833d1dd124e6605802508c609240b1892e923324644a48945115a24e2671c9df12f60d1c4f8493d9f0a24f46714d73812a105a6b8c0a9015a24826b5c6fb074535a64ea80a7127517163a485c49acb1a0c34585869ab7115c19e408f811e283a6a9c06913193546675831319050496092891a846f3ca472c82fd1f1108ae115823719510cf619e8a9e9a973e6c7cb842d1ac51c1e30387069a5b0f2c7b446d38da63cb232bc1ed0cad346680f8d191a5a3bea32bc6570d8d032e22280cb2261351671d8cc504623ba20b1c1631dd1350e24b85869a831aa41f74d399ac2196a1e0c04907812c7e1878f6e8da73e7417e8e5e8d8f1b4c36383df0a262c7a697c5a324f534b61848e369a4703fc174428f88160a3a68cd01f1dc9345e3a791f699fb127c2994ce9957a0e5c4f14cad9576174c55c4ca78942492227acabd156e13d455a4c559a520bec6ad417382e6315264ccf37191f0bec6f14c09861e3022282c8f11cd5140e282850296b7158c5ad4c579d16109474a43cd9fbe0bf47a04173803205cc0e54285879a0a12625c8971cdd309e0cb819303952e7e71d926319812d3e38c849695f7009469c80a3163113a638084e8953715ac87f49d985d227642a04a6f99fa364a07fc0ff153519a60f583290cd10c5e2b792608443088418b848314dd17562ea8ca695a7376473182fb1e6127361a489cc94cb2e7c5328425085637b2305cc19045e182a46ec20b15f522be14b8ce90539221e205822f079505ce19c817318ad20963fe841088e736cc2398db68d432ebc2be8c268cab259c33285378206) (ReplayFast.packedGroup 6 0x2aec44789b0857f0b7c1b4808e80cb1c245fa8411070e019415f88ee8823275c20886f115420e6c15f806488232adc4a981d90a12475a15fd02305b60b7466589d680cb1c2416f808f17ba005457b8065070e23bc0b584210b0101964a98ab703b21c2455d80651562104427a82be8823023c16f80150f0216020c2c0b502c2101c0c287ad1036210421b873910a509a63a2826887d321dc01280150ed61c9434183e884cf099c1358c250e89025620b8095082137b60e781d1123537a61ab91bb06b5379625d83ea9bbf4a8c0a74ddd81821a8a6edc7d713d12ea614e8ba9052d37662b5926120fd027604e82509baf085c0404dd385de3d7237ec1a10df91b3e65c86ce93b7276c4ea4dd18bda134a6e7c1a113a92df62538dff010a44bc5be4dc98db21a426dfc9ef14be24826d5c7410e921d3c0d147e5894a46ca11dc3f704760b143bd409381261f926bcc3eb24112fce6fd847d1fe9170614585c087830f2c64f8e5b0782399a22acceb05fa333a0e0c45503812d860e7899493a705bc86048a7821e274a430c741064e229a31cd1a110c118660128c5c896b090c53341fd8b3e2d82096c12d03f90f8e5f9861907c649ac25a86388b23091404040af8b2208d45e683f7015d01ce2c8823507ee01240394d5b8d5627726a1c01f0105137e26f8004988709040404afb95f64aea5e1c76b1a6129be44e8bc30d5921be621886f14dd1a362cf86d9093e318434641a383ca194c8d581a29757129c5d549fb93f626d2671d2bd0ca12dd61c787690bca17ac5ba4cd590f632fe89784d2994f4b7c88a42c98e820b22630c71d0e2e144c6a14c3f9af22c3210ec047043a01ca608c59f011a17ca5bfc02521d22dee041802e96db215c43b4b6b925a32fa5a3c6fb25190db61b681a0968316848744b2d9e9a2492533c5a11169294e2ba856d23562bfa4d6c72511521bdc37a8b4493333d3403e498999722eaa358c6b1099d243e125808091532cec39247e592d62c240f247938dba480a37ec27703ce275229bc5150a16299a0e0c1c10a6d1816837923f23c9086610c908e8bc3028c5bd458983ea01040f58cd489db1aac8e044658262241221cc0b520da10e43c94461810203921bdcdbf03c9071e13d837b038e0b8a220c63d1331107e97e83330cca161a1b0cd5b0695007e040807906c217ac81e801e881f107c5a38b4085c3166c2ce8f88803f02041228361003e17ac2f2907f004a2dfc5968c10828f0e3c5ba401f818602041b085eb0bca30fc03b8079048e2eec5bf80e703b6051c00c801f0db2103c2d3844108c2130c17089e91b561d0c3a7842714a61edc2f04441803e169c06180e703b62eec265813908ca149c27688a8881f02041b08b7f028e007c00c8589081e15f42c686fd082d103e5bf8589168a18142c641478186039c0ed83610102091c12282730fa617ac2f28c3f0de62ff42078b450882051c56a853310fd051e040824706c217942f5824504e61f4c06180e70de62ff42078b450882076c0a387e50186039c0ed87d70bc1051e1b08081048e091461f85eb04e61f4c06180e70de62ff42f2840f168a110436f890f03b62dfc22a814710fd1f9614b87e50539178605183a918e911060408bfd081e243c0618b7f162a008495e85e10dea0a5c1ce809b05c6110494186708de707b413d85cf11a50d861b092790102091c33b4361987e020412282470b8e2dac8e880c307fa2624222874f0c36005c379802516da26b41b08ce293132dac1fe8081048a474461f82470b8e017c1eb8c61004a0d7c5988b6d131226b25b5cb6b24f22c3a5b5c3e10102091c1228c3f24f219dc5b58fb8987f020431e84d924f202f461f85e50bd61dc43668b7f09e241fa61fc4d924f2009461f4a2d994e0212512c1e5064e17f2506c03103e501ce0158072940f014c8f143ad875a2a2a0c2c1d1014e0612163c2c7141a2894503884314590b1e5058a0514220b1c50b4ca5894a0212534c74119491d963b28a688b9304bc0e787630b91370e051908a987f2c1c61f907e9b83077c3d94dbf8c0e09a26dbc5230e5927de42a89f6986330c408786a69b4f16dc1b34a698ece29a26ccc40b148d35fe0ef913e9ad71cec8014c738ed24af46398b48961b35fc73445bb8ad615bc586445d8b761172686c3230a6d025e19280970395273e01289ce93b7142c4ed4c31881627521c4c3891861335e8ae8a48885f115421781e48ef70ee4024877a96b71c948708b5a8ffb1ff461f45c5a57a1712656c0251491175665685d5141d10c61b58b4c843308646e9438188620e041324a7594ea3bd2654c76d0e4d312e32f83ee951b0e3c2d28b74915314b443f45d3951a1b4a2cac8a90b2a174a266c4cd04a5093e1278f671d3e0bec70e47d58e4a35ac396408d8ad6023204bc09706ea1f5469146b18d6212fa31ac63513c529fe6868ca905fa335a44bc89714fe312a618ca3b0716275260bcc31182d27de4fb8a3c94c3401474682fd1ea1276e4ed8a609a8b3d2474282fd1fed32b610b8cac963b30dc58e88f6995b175465642eb839603fc1754173876605ca64dcc9b03aa2572670c0671989334e28f81a0993725644dd44018816100413d45c58e4e17145ba4c2b9b16382c0bd8fc097cb102c5254bdb85ea36b25d3c0a317b63d325cdc1ff23a12b8e64d8ccc95bb))) (q (q (ReplayFast.packedGroup 6 0x1e32305c041167d17f6020865e8bf7010432c449b8082126a2edc0410ca5159e02085fc8a8b01042fd4265808209922a0c0410a8914f602085408a27010428944978082125a227c041089d0136020804c8833010420c43df80820f7a1dec04107790ede02083b684b3010412c41e5808207920e5c041039511ae020846a88f301043b586f9092d0b0632685ed0102193449f82c10bda18e450242c18bb6182c01280150c9a179c3b7864f1876188c826893f0bda171c5138be1058228444c68069198a207c05186d90dca0f6450a84c3142611e467c903f2082002c646853d114d11e62f683c708f2159c33785328bb7182c326893f0bda01942ed8a0e8c7f019c4d842c1858201ac662460b804a19342f6860b12a518e637282388c1724bc040891b00da1b941a48ce68bb733844d845d980820aac33345ad8cf638321f9c2ef060e372c6e283f31b8d166617783071b95163e020874504d916360ea91708b03040c875453b92aa1a8a29ccc6d2251120e020858c863f0c7c2e88d6a881f002c207447586ae11060208b8a881f006457943b59b4620321d9c8a50c950ec60368c8286fb1744653437ba3aa01043b585390c95051e02085e3004a00543b58419028d079e14681e71b9d0bb62778ccd08ea120c23f8c7f01fa330a065c6272412032a167c3f511fd0a8600f80e484d30104134425786020bb41818d9484a3096c3cb42258a7615620e4c34d0f7d071612d837d037a18e20dfc04116120dea0dcc11712e504b6372824c809737b43d2897a808307240dc81bf0096039c020404b80961d1c0dc928e80832f7c1da8757025a1d1c32781e90766244c09781bf009601040fa874d06e2127425181c50496093419d805f0e4a3ae445841c58eae04b43a3864f009601040fa81c50ea6168411282490dca369c2f74225a4f2012a096c25117be01040fa83b510ba2bec02587570e8e192c14e9041037e012c3a683b10e8e1274251812c837f2f7c1da8225037e2174128c081213506fe0df804b008207d48d9824c844b2d8c0dfd0b7009504b60df8725074d012e32383b50762012c5e8840f1835012e2c085c7008207d41d9804b11ea2e5402583b306ae04b45928b1b0b3104b602085810b5a306c35f87c30efa1f143f387c10f96017c12b82250b1e1d343a387530d72182c2ec86370c7e0a5c56e80cf0d4e09442208d991a7e430c096425180822f2c15082ce8097095c2c08041044a171c0fa824b04a22f2459b8b8301d60a8402542578676176a025c2570096301a2edc5810b8e01040fa890f04a316042e3804103ea0ed4128802f213621722c0c64718a61d5c3a383b50b02176c3278f4c8bb7306c1d883b50bb5191e3de8c1a8bb70a5c5e8840e8b332ccc59382fd1695160600f909a82f705ec4ea4567804a2dea29ecbb90ddd14ce2dc8d3881e312e40784499803e02f40408b5717f90116337804483031264362417b82f6379c69581811c2913d636e8b8889cf127c3c9446981aa362a0bfc4b902fd119e54190bc82ff122c234801908cd05ee273817f02f6363a273cd6f02fa3f1a25bca31144512162428fc48927400480b84251b1912466948dbb1c26102c65189d4888f3b9468c8e3710da0c1c65b8db0828f24f42f48c61028d10de33281ef0b3e1b6424d868e846b0d441a18b8a846308d4118926118fd08c611a8217086e36ec6c98da9046243a43728dae846b16846c982351b7510de6c98235842e08d40408c7e8843159c249903f0016003435044118a52148422d43bb877614cc29684d312221da45d08cd88777127c67e871d0e2e24440f2438f939e00944cf4347871e274a049c1c9012501d601f8074868b07243fe40ab8e9a02aa071c76d01c50ce63b9904c85ef1d3c43042df86a2020215fc9591935083e3a6820e855f0ecc334413383b204ca149c59f0d8d08ee1da8d8682bb1c7c5a7415b8856302a095c3470fe5043658982ae815719b419c40a1870e0bda047c59f0cad0196032840b053a28f2032c40b00ca009451e80a107422af41cd8aa10de22ae43af864711d6023c1c38a730c3e26c430880ab17d6043431e8aaf0a7a04ac2878ab1098e2aec5fb870d1116130492e869d156504ae3788711108622444498ab51066208c8c5840509ce111c2488b011561043603280251572102c51e80a107422af4308839b15421bc41c389b117622ada055c065004a2ae42058a3d01420e8455e861107362a84378875f070e26c453984ef0e22224c428882301560a4c55b40ab8c7a146c5578bd5156902861c380651362009455c840b147a278c0e780a1157a0e745508bad02be04348f89095109642b455b80ab0e46148c28c8ab1010a2ad41a28e0d156619ec2628aba821b278c0508abd021a142c55b410d89de02ae52b80648143278c28a8065004a2ae43af87091362278c0e7838714e6187c3088bad021a4bac389871115622fdc39b84c7156e33d41dd890d0bb6213405580a10356056c3d1883b11d2130c6ef8ab3047612da086c0651362073c0128ab914e623a43238217019e224444987a310a21ed441190ad02ba47c4086818b156e06ac055863d155e1e143bd814e81c71be454e408f82d2038a032c2bf05be023c5ee80650b322ada032c2bf1576254c4eb854703b210444f18b69157a01940958a8a8823254c053850b057e) (ReplayFast.packedGroup 6 0x51a14cc041012602ec0e38529197d071e07380fd038e3d34141cf171e2610b46a7420f93d22efa0e3c09301ce00543b587070ac6192a0c9c24b0bfe094a07ec0fd0ac6064a0cec61b057e32d42e387d11dd1064e07e8093033a064c4049064833b03f4020809321c247020c9c04116d2024c073912f032640ac774840b118216fc48c4193808203f404980e7002a05963b489ac81fb03f402082d281fb066459c80418082064c1d0839f01fa1c8438d81c701461d5c32e40fd841e064c1d080fd0082024c2b18267033a06f40b282b503fe10c432e4267836e49cc15b420f81ce083c0c983a11e9a071a107ca2703260e7c1d080410126039c00a82670146158c314852900c609ec5208925041e360c8d990b70499099e32c87070ca1051e0a38ce2841f104430b41c7808233ca0c9c0410a0903f6372876901fa024c1a880e70da2071c5b4819305320a0c29487bf041e099c0518658841f071c3b480fd01260d4407386d103260a6414185290f7e083a141c769002a0a0c21e429981260d443b480fd0ade0b94020865c84cf01041424193838e024c1a8826701264af42b18197032618342c1426781ce2da4049876901fa0d4402092530ace2cb20e3cb690da21da407e809301ce005460681c70bc2028c22083df0dea1bdc29d41c781260d440208267038e2492141c2030e99071e3b480fd0ace227431686490532071c52042678ed203f4049835101ce083c1718d8319720932107c041124903f637d84da80832da407380930082083c89780fd062a1cb2118cf4d1909083e1238241002a1da43f285a501fa281c2e240fd8ef6478a020c09300820d4407e876f05f103f60cc904710fd010666a809301ce00540cc80fd0e0e410404980fd048606642b18195073e039c1078b070081083e159899881fb06642b1865121c20e7c04980e7041e08c439f824d2542409407e8f4d0ce2208a118c0e701260e7c0cc85630ca2083c01f818f032a093432387250d8a1be437b835725420abc7a68d730b0a0a0a107c19925422662049cb690462106c2fb81950332158c107827b06a60d6c5e0876906860ca4049420f846217dc0cc8563083602045b480e7002a099c08d835306b62f043b48477041e24b46988cbc84cf08c42fb81990ac6106c5b480e704ce34c45e183b284cf2da45208231010217dc0cc8b6904ce039c49645f788360d6c5b480e7002a2d245b68d310f99106e1188b6901ce106c95e82c90bee079437a86fb11ad17de5e18d18883708c45b480e70332106c2fb8769178633dc7778eeb085a351a2fbc41b16d244041188199225e026425290410bed106e118819921c20e7c5b4840b04f6241c85e834b13ba410420d42318462102c67940938e922fe404982b684632da4073823117862424698447796da1322118c92508ee0e7c5b4889d046211c414c84870f7e0c8c4ff90b7043d08c623b839f113a2da40738a4113fe1924496823101022b8a23bc87b16d2039c897886f1a62338c63284d288e7087c4ff446188ee11cc44f40e788c2076c07380bd018620cc2908c9c906721fc230c1db01ce02f4060846101ca01e45dd804d04e62da4419902717d60e7c132827b1136234c52c48338a520f42412c6cd07bd104620882989047234471d8cab1981073e7d18e6105fa3cba0a9c40b12761a9c08881cf06763664283854b109a1e8c96c8152825707d4095481f9b1218ec6c540f1891e03c240ec59f1189108628d816d03ba0672021cb4318b2010c2168c4e808731640218c4d084a3114210842b1839010e2158c1d085a010c627480b85222f323fec40b045a07ca055c74901560cd23f9c0690b1a459c0a747e18c0e120a3e8c54f078a239a3dfc2e310160b923decc6b07a1183e5818a510c1d1ed63a584e10fa10ec65c083b11405055603481d5109a213c3d1903502aa06bc2c6461597ba193a309c75f246517262a2803b01c1132e53b83b1899644dc4f380850bba18544da81cf0c2629040128acd159e1d8c4fd8ab10ba220542e48ac9151e06a43da8a1306b602041d847b58182061c5cd8a6f162e039230acacf0d222b4433c8e0c8c272b3c4fd8025159a26d420586131596075c18f8ab08c2718542058acf004a2b34897869115a219e43098f248c2b102c0128acd010a177430a8dbc899726740128acd018242e44f380850bba2b2c3b389b515623e5454784cb0aca284c040806d19191eb62628ac88f2f028c15a8f4c8a77080c29d443d802a093421e8b5a8f1b01445b342ff85fe1e3470682fb1eb91e3617e88e28b7f292c4ca8a490b7e28e21a1c74512d50bb6191834284cf0bb466440418082099a11ac04104690eee02083ba886f010421b4781808236aa3bdc0411b3d1d160208744834701040d1468d80821a323b7c04118e51d5e0208a248ea7010462540978082025a0e0c04103810e06020838088630104218442f808210ba3a6c041181d133602084cc8e8f01045a642eb80820baa36bc04119011b1e02087e08d8b010440e454d8082153235fc04118dd0576020815c8527010414946a38082348a047c041011d109e020842681ff010407f46a18082309a34ec04119751a3e02089d889e30104278466f80823222334c0411049199e0208b988cbf01045d941018082040232cc0411741195e02086d68ca7010458a46478082)) (q (ReplayFast.packedGroup 6 0x1c5c38e81e4859304c40ea806908710b1e03f86510a020fa215dc07f0c990abe3f08b4485331bb400b4293810a076c2e4428f868a41fa141c5a1193109a64538973022e2642133cc91190e221c63c4265853a0a5c1cd819917a20412112c4ab095e1c920e0c3a7186e0ea20bdc40b053a06840bd41bf9cb20c4c7c4407f80fe21fc03f81c1037e39da111c02b089506fe0e0807f037e127c7ef807f037e12840e08205862637ba0e0c07f037e127c25081c1038e10ac4b68b90838f382c1899016838301fc161417382e60a5a0dfcdd10bda1dcc30a807f190904d62348f1680ff2cbc61a90410b52410403f8c35165e411400581c117c2289c01280150e0e17a42f685e3026a06fc3b9861509e2175a09ad041216e01fc61a8b2f208a002c0e08be1144e009400a8707026a17a42f681c70ee62be446186150c9e188c5a988f705760ea437e41c787c2071c3709029213e0a5c29b89d4838f175c41c8e8083832f8401280150e0e04d419c85a9037e07045b784f30ea22ba20e0c9f30c4248fc1c887dd044506fe2988b6f124e142c28a897082e733b486d860911ee19c209ac5ed02e6009414b8a270bd2070426984d1037e071c102907f02e60a5c09a82450bd2178c86d8a69186e1e42102c48b08b214ba0e3c3d50e1e2d9a0dfc5ed037d07062f68773037f185493c8c8482e7289c12282470bda00940b983db066e081426881c316ce21146424173848e05cc09a83110bda091c0b9828d1f72410433b4173804a32e40b981a38076478c3bd811e82e704d41238b3882bb0a5c7124135826a127c931887e826b1b64608813502ba2b0419c8d3d004a00542cf87810bc6009400a86d90b3e126c20c8663044a06d4358415d95821dcc01280150db2167c3278615187604d433287231312028209ac5ed0d2103f6342867f18da2f02061c9d10716282a04bc1ef012e15ac2cf86850d160d5c812835b02060c9c192807700f2030c0b981df1bfd030e03c81ef018602fc60182db14de133a04bc075012e199437d85f91bba0ba400c918504ee32dc38b8041052a247c4ea409780ea03f43b4835b0e3a01040128097048e01e469a828d053a079c6188cd6812f03f43b48741012e077c0da81030cca1a4c247843709a216dc29f4103a04a32c207ec07509ce1caa04bc66500ea025c32a86a3064a1bec0e5837501fa0e0c04040fd80ea03f427390d481fb025c32a86650d461bec686802503822f043b6835b0d26093440e878e812f025c073c0750539025e0de809700ea039c860889d018602f40de84e717d1039e05e81c30cca039c13482650d3a0d5c16d81ef06b62ff407240978cca039c03a828d012d039e6ee80c11a19025e03a866501fa025c60f835705d61d143b486cb053a06fa04bc0fd064a1d141938075053a025c0df876901cd03f603a82950cca040c19180e70db60d4423940e78cca039a069c01905b609b203ac72310fe199403a82e9001a314203ac66500ea00341ce85a30082039c595917680eb0e741b587230082034c051827b01fa2cac03a89751b7a346c2168db881fb1994079c5a301cf128c34940d38cca0b9c2d187230e3e1c640f784c90d5e128c529409386a20922043ca43148e03cc5254063804a005461d404d853e04d46364041809a2da402080e701260e7c06990b1010e02040ba806306963ba2031c0150d0a19fc2a68c6d00c609ec4ff40d3808201340ae8092810f0054698815d010d024e020804d21622da407380150126028c6988bc3010e319435f859f09462dfa049c041009a42c40408b6901ce024c1a5828f16d5024e3b4809323322d1c2e685d681270134040804121621b640ba867f0ed2039c00a868521061a1c5b4912f088e2a940498717034628a463682c6812738f41808eea80b7092c129805107e1013602d80fd009a010478b84a30125010e02180d28363010c0d8419180861e0a0a3c0430f5d040638f871903c9016e02080fd0d0e2da42058e2500b6039c45c8673225e23045238a4906fa265202dc05b11f903f602d804101fa1dac92986bf0ca103f665f80fd009a0104080871903410406020805b0bb503f607e8b7d008103f6020805b01ce083400a91e304a609242dc8293150d013602d80410e2e176c0738b6900b6010438b871d0a5203f43288723051a07940a385130d2638942d1804d036e32143cb8f4d0b9a099c6ae404d80821c7428985290d2646ac38b80fd0ca21c8c2908b6901ce01340de819102d6219c60a81010f2e071a026c19b009a478a0a3c253049a195c195405b80b62da4051807d028e2da402080e70b6642dc05180151aca18042eb405b850601040a38b690e861d3c29086690146016c84542838082039c00a81470b3e28a431390be828f039c00a8041028e28a45b48283055e409412982991842117a157c0e7028e0a0c3198b69049a268c14cc0410cca039c8cc8cb905d10a0e02080e7002a051c317862b1aca28a43198b69225e1ca40318283014609ec7128dff1dcd0a0e6ff824b0f1a094a0e3c5a304f6028439184611481051e0a38b6901460a0a0a3c7430e9e2da402085210cd234bc6e140fd877a1afa050c35d01422f6c6c9409398b63bfa020cb6901fa024c07381c70532066402081471e9901060e382990332010468c429981ce03f414c8f4d0082121a0a3d2bd0592) (q (ReplayFast.packedGroup 6 0x3d466287c71006411c6248efe83db410464241cf839e36d44148c84839f32140cec5a302d3042c71d8a6305f63ba43c98edc81eb05a407a819d19e601f45c688dc833b05a45cf40f5990a498c78c816901ea36d20b4c7e5190905261e38c84828b127c03e401b9c76042c46e82fb1dba01d400d41299e320c4c71d41058b6e0eca07ac30b1dd102a605380a913a9025e3219081151101e619589c280ef021407a405b87c2025c082805b132a075c040801f16ae01e402f802514921d9c955884d10961e8c84a8077008227542858d15021e3e543608a39025202fc6ad8af506021a1c0a48caf14c501de0eb802514924aac42588590ece28f403b807900be29341088611120627547cd814514aa1c4c41b8711148a0c2c52086e90a3e4bfc0b8414586023a5202dc05b148d041604b8e25195a28f4525801f0ba23e6205fc1ab028a0d5204bc05b07c226545238025012e0f843b2833b00b6234c040835700f2017c8b58be30252042c08789d50082076c85c8169017e066c1d282db171d025e1f082df0676016c523805f004a28e44ca83dd1491016e04b805b03da46cc26c80bd039d025e31e810500b6310c0ce81ed012e14641ab876d2366133c35a866920fd025e3b687d5012e1cc2082c1ed033a021400f810483db06746e083a910aa007c1468206833b136402081df010201dc03c81bd017a07bc292877f02ce17ec0f6819c83df02f4020805b1886020403b80792366073c1ab873103de46b405f8c330fb1073e31e87710da24924337907e80b7073c31e90290102007c5ab805b02d201e483f83d1208e1c5202dc05b07522154040807903be073c12b8de3042608da12bcd35076e047c07b81bd01820e0211bc28d13a9084e08581cf0c7a40a402d83a910aa020403c810f182e0e3c81e85a31041073e0e7805b075209dc42a801f040f009453a8a48839f18f40ef84d9017a12640b391b3039e21c464e41cf83be136424c8167236602f4040801f16ae05a431e805b00ee01e40ce851b193906760ef855917d61cfc4f48bb482cf14940b341058752009442a8de314ea0af202dc76d008206740408079003e2d5c03b83a302de041446480750faa148c07186fb145a18f4103856d0afa14e402d827b1ab6073a103d1b314d50416020876d145a18f48148105236629942008974820b18f48148041033a0e8c37d808100f21db4291872518a204120cec08100f201043b68a2d0732084c0ce8005040e148c082420780820a344ba8a64839f25d47128dd4833b020403c821300821db4516801f121e09dc0e7819d0cca1a0c4ba820684270f4481e85a31b6d073e13b801f121e020403b8079068e01043b68a2d039e081c6e08974840f378c12b8dd4839f1db40ef82e50d460cbc147419d80ee01e41a3876d145a007c54692bd050a081c2b3418f965e038a0a0c69106e903fe18283031c1903d62ee8dd481c316e41d940038006091403f80592086070c0da81bb0b7203d419680ff05ce195417184cd028215bc33680e1031217bc26180851671038602c81b5038603d407f832d0282410c00182450b7206d40e180ff05ce19b42b7865500fe03842f78483098a028c0ce40f58b7207f40018245042e410c2dc80f5081604f40c78e6705fe03dc7bc8c2f232607ec11b9099039e11fc1e0418fa086000c12280f5027a063c17f80f70816085c2dc8213185e464c11b82e1059e3e3a109d043000609140c780f5027a085c2dc859b05fa084c8c98f2a8427102c17f82cf2082239209ec18f027a03546ab82fd1a6d063e22a8c9e8007000c8218e5e8007000c2dc805904260cb482181c3036a02040c784291baa347c17d8ccf045a020466780e11aae03544998115122d10a604280411b91063e2dc800300b2084c1969043038606d417f8545007e063c11b40038b720164109832d208611c421482ff00061294472442980b244c40e1859f21d2167c2254003831e16e4001805904260cb409f9043088e09bc25380f508aa08b41e583f5094220ac6af84291a89112e2ec8681009a0ad2223c22b094e03d20c7c5b900b2084c1969043010a01040c7822b1b9203d20c7c3c7053a11bc04c4037831e06540e5402d807200b201ac037006a40ca220c5750ada0eca21ec7db092d10ee2418439892e0eca038c76900e110de372807f06b510c66778e3a86cf070c1b3441b8696356c19e441191f21f3c29585ac86df07941b7853c87d30fdc704405780ae0fa474a405780ae1f943068b2f083616a202bc411079e0f4452890b70ad600241f784b900ae36141468a51053a341c80480e50c9a20147884057882229442b883cf0ad60f4400483ef097212ec8c9800b1b0a10947fe8057087610c436b86590d8d10c6803842d1b09104659784a50822106e216896e88232cbc252849d0b510fa6597901707d212941f8c3131c150fa61e783d114a215ac004928520150f561848dd2876717cc03f85ee8227482408943a18dfe120a1bbcd251bde10ac705426b86ee09aa1cfc5b703f90e6e38f85128723103c54b41fd83fa01fc2ae43758cfa3832115c40b13fe08ac040863906e90e0e2058a4886eb02043c4435d88162932115c35b0102102c11589fe868b1b2c080867f0d0a31b21a1c34313fa35421a1cc9f16aa31e2195c115022e25f2193c4e5143d0c563e9833c85d7) (ReplayFast.packedGroup 6 0xdea056c0ad0082035c2878a1e81af284c50f85091432287c06b84c702d2130450e898d142a24bc0ea875d0cf210240348a0e82d3131c1a540d7943e035c2848a1881af009406b816903b60c9c2878594864f009425b416982d228740edc0ad03b613bc5cb416981ae05a42878a1282d3035c27780ad14560c9c27c8a2f02da288c35c81db004a0f242fa81f724b1035e50f80ad098e13bc01284fd0baa285c263816d01ae009450d8a1d069605a206bc387158d02b64e880ad0a2a287a056c32b143213bc52b89d10a22284c4c684ef13a2144427f80ad098e283c2608a15125e01a450d804b143a17543b1834b20a902b650b8a13125e283c6a084c1131a285406b80ad14210cae28589d0862b1b64080c1fd153616d42d9810086170c541a5430591f600120fccc5f15dd008e0118201101903fe1fb81f8819701fc065409181fe02420b3c1dd02cd01c63438070844700ac3fe40398072088a180c6670b0d08a61148174830b13fc0c242f386760d82178c76911510b9e3e781e91162244c3ae92b085c30bcc1858d94859f38347ae82f105fd02b637c86272392419420680151aca11e432640a9815225240568928858f142451b42bd9142073c6ed42939b0a3a3c572829120150a3e1f48dfa84f70e9402083a284d7166c2cb901684af1844309423b9baa0c347bb4237860e0c046f1422786160c246d2421983aa26f2109c419175108465ff8456840f0ca415481ca83df070c5de41df86b61b9449b41d7999615f447b400f801e073e01f819d853a055e0fd887e82a7182483f412b8eee474420a40c5825e010a043c25f0475003e007822b0146055c03f81530d4e021c2f585e51182023c412835c810f08ac0ab807f018a054c3538f4d0b8e102c08e89d516c200ec0858e251172067409581ff0492021c40a81ce8257102c115815700fe054c45c80c50d4e04744ea8b610076042c1ab81e7025609220e7c4c1039d06a635585eb07bd055e01d80e5007608ac12980a302ae37a47a686510351055e01d822b04a60934062811d007e131c25084c31056055c16381c9810e3d320abc40b075227da062c03b02a60214020815703921a9c35c840b149a031451e41c9808206a6115840b0d4e2934047811082af08ac03f86a706ba023c4604153807603920a4c01f024301fc041403387aa1b4a018c033007200c46ba4033806639da08cc6ab050d023e0628679069a023c96d840b018a023c47989d503ae04841a686790eba0e1c49d9239247a15cc45e81191092042c08a81ab0e6e21045208cd302922914231842509b9023e205808f148d0486012840b149203141a686790816023c1be8a46811f023c2058e25018a1d7433c89a70242290c2608a41149204542e8815700be01a4072893a8243031433c875d0816023c71280a30392158444183d707b21e9c51f846510be24ea062cbe5011f023c06284c70456028c09092530705048631b8611117619f41e4901724fe3f72047c0c5098e102c3848025011e24ac02d867d022a35fc1e4850f091220bc41a881b10b6292451a8d770ebe187c30883d70c82405c93f8b5e818b366409080c50816009452492d900b6184468541218ec208ac051840b019e463451c83510d5647042f04111a5420192043c111018208ac04388b90d4e0d440f3812f1b320cec2058a490ece45b4460411181820316205893a810f03046cc833b08160674043835d0082275446086a7021e48f449d40878d721c243ba80c10676021c060822b01460d5c5d381ff03521ad406282b303ca181c13540878d72366420586791276076404340c180b60392047c08f0d4e028c0f78b1903ea275c012840b14920484525408f8d4e023c26380e503de00942058a4700be04bc3dc833f22d5023e060829313ae016c14f84cb011e07bc06089470816033c4ea811102a60cfc6ea408f83be023c8d99090811f0a7c26583c90456028c58c82032252081c047840b192e32b2103c29f09960f243b881df01460304262846b185107be051822b0b86079e2058a38839f102c521419d8ec629220c0c6f105b20e341b2417d93161e144c741698c221d7c33c817d1336190439b816882fb19e439d873911aa1af20b4c86b0e19052608584ef02fa373a0a2c08316ce014412540f5853a079a078c22b003501f62cf83b28037006c07a80f11e3201f4129807f0db2167c463407d80fa03c478c848f1c7601146da86dd11ba0bec34880751db9041e2d1818081e310c4022c1ed003601f407a8253049a2df402288d0803703c400d8db51c760c1c77488dd198236d4238819d171a2332078ce3b020e3ba40a48eff007e0c24078410780362df478c8145007e3bfc23f8f1303f61f32078cc511e31006e00d8db501e2041c01f81459a9a01f2083c0f51dfe089c71d8ce507c20f2a078c01b03da36d200dc0f5198a05140a58ee901e238ec085801b198103c608580f101ea331478a8f0907ee339471d807d1982123c51040f1821603c476e82fb1c7503c603e810701e233ca0a2c10b1c76330407a807d091e05142cf8ce51321051603e848f02d101f60e7807d1e32128c0a2412984321b945a0407d8ce6073c71d81ef025236d4250807c83df19cc0e784a51981073e0e78e3b198203d46628e3b005607b478a8ce503de0f8468241ef83da3c540e78f191e22))))) (q (q (q (ReplayFast.packedGroup 6 0x28c2058eab06c239dc1b2829f23a20adc0db81c3019207f404c82470b2633e4023802b10f216c48628fca83fb39dc00d8f7f060e37bc00781fd05de3d021b2c01b04560d84150c07f05423d321b0cfdd00363f6c326832c863f02cc1628cda84cb292c51e831f148d02e623880851e9a33ec0e7826501721bba1a6c6fb073a2d2219aca7112a22aa2182c3c31cc90bfe18382ef1b9908fe80a900908fa3822110cbf31fdd085608a83748427096c60041fd81f627a43a28940835325ec19f89de82a725ec1a689f0829735ec7f984251fd904fe61e8304827728a41ef40c780fe072400d4035806a366a055c04b049102660fe85b30af61b6422085770d1a021e597887e80fb0104296405599f2052c6f7402f82a60a5a00bc2431149000e0018243002e179c1ad40179032000e001829705560a7403e85a1013219646f28c8a8007005c001807d047d005e00b8064800701f4001829d005e15bc2dc8cab010e438419a821500aa0bfa043c1fb053901f600b88df0bd62bda017c187002e019400d40178b7200440f580170b42299c1d98b75073a0a5c04383d3005e06a482e866a805f2c4432e4017802200bc121807d002e07fc4db8633102e097c590856f155a21fc6f28658802f01f44db882b005e090c12285b903d64a2409f829d073a005c0d481650c5603942aa858f052d005e1ce905f113a1ad400887c91956006c00b8659044212c407288f880fb00bc1228e8314f201f41878b2280fb0e740178243048a29e40088e8303d62da405587c900f902ae0b28309062643e46ea402f8022012c00885f50ed22da4017882b0f321d5456d805d0e16197c2629075027e078462e80aa805f00442fa87690be216e40f58c5d0d9a084c004801302764af45f6802f018e1bec34785328277004462e80b70275084e00880b718ba44c4017813b873a01f653c8e830ba60c241898cab1ba900be0088c5d16d24af45918b350472030a008c02f00fe16e403e80f1234600445db865b226204ec00987ab05d22294616401180fe00bc07891a32262004432d86ab042501f6012801506c201f4311836481e301fc0784365804a005442b83bc805f00bc372807f0ed641343278625076616840a4cc85161e08aa017c025002a1dac32786230c4a0d842b18149186a00ba1b0c02100f90d561ce91908683159c0ed42e183b2444c17086c0866732e49504331a4120192197c0530ea50b9e1c486fb10a905063848140820b168408242b98dee1bd45a28b3a855f1da45ba837e850f0a1c036806b12390a1e4998069132108c601d806483af075c4b18cdc83af0fd41fc8f4a817b01fc025cd43048a49e400f8c2100962c3c15c404b817a49e4025855310fd012e12291d1009629f400f8c2110ca49e415781d70e9e1b3422087c9046223dc35b890b0661012e05e8865050e007c0258c21048a49e402f85c7098a0f6c220902b04622ea41738ee6855f007c6109279092e08c4680829683af09148e8801f184202f4432927903fa075c2638441046223dc14e81a303b5075e12291d1003e49e426782310bd609148e8801f1842219493c8297053a1bac21d860311ee0ccc0eb8c84850f02f400f801524f2020c2c88c21050e1dc42f585e50d9a0cbc8e882310dde0a5c2be8603055d0cbe278907e850f007c610859124f2110414382b996ba08c2143c6ef23a22c3a0ebc55b0ced02f600f801524f2350c122801b03ae17ac2f2907f10fe09f45ac809b0f222c7c30490db000a137c8e884e1186e1bbc14e8ba9017a2b54542427d852e324a0ebcd430036091c122801f24f241fc33b81d7152e13441ed834083af007c61040019ab200047ad41738cfa1bc41c689c481cf26a406a881e817b1a94338405b8012004410482868077193401d80e700b63d3413e403b9916039c0b98ba500762e9405e827d237e24e20b9c05b1606252c649827c8077016c5818cb9067600ec0b987e88077478c01d805105722eac65a4173860e2bf20aec61d0ece490205ec27d017a08aa073c27d017b02f45d28afd00b62c0c83f82971842182464588f70dde0fcc82783d4817b016c58180e70dba32e461080bd23c60a5c64581d70cb902f658180e70dba016c6108cb9002a002414b907f10fe2c3c6068c8b03ae137c5a880c680b709f402d80e70179016e0ae885f0c5618bc3a5874f126a4824581805b065e0d5436e8c0d10fe2ebc0b943559606057442f862f0c560ff40408b57196a2e8c31e8cfd10fd0cbe04d829682bb2c0c587805a82573f5c2158d84817b04ac5d2827d09b218f405e840b065e0572095cba510fe293c81540e781ce48240958b0f018104ae5818c4301ce0d540518c2102550d565818c2101ce4824621832f0565039e3268b0301020d547a680170f9e0d8452e80e718ee21fa073cb030102005c1aa8f4d0f9e0d8452e80e718861cc424f887e86c32c0c65c8afd0ce619ec33c830f11f222c42bc839d0346197417b889d0cb212c21aacb030102005c42f840b161e292464b84350856207a1a3c61120250cbe0a9841485bb003c8d640cb80fe1d54065426d8afa0b7413641a39972068a196c63b07050cae2cb8568864f0ac468b82b28373229c0dc42ff806e2282170c1af21410b3e00d82970455095e369803320e1076e17f82cf06120b820b4c1d1014e095a06bc07f17ba) (ReplayFast.packedGroup 6 0x2abc30e806109822aca023c8ad156d010e0108abb002a2a2c46088ab00ca044455e80e900862a82010c01515162304455802103ea011c550804f067626c416c8111063a2af447787ef0ff244e41b1404f808e2a8400a8a8b12a626c4097804f13c62e14095404f80822af40278ab7098e2ac400a8021008e2a8428781dd0ee226c454588ef170a043416c811510023cbc0cc8dd4809f011c5508041157a1bc44a989b103aa2ae492d82c6808f019402188c08043230403280210087096c14b4021957222ac00a80210086044455e875f067601948e88aaf0c3a2a2c55082d90de21cf455986ad1eb23d6a021c8ab0496008603288c1115617ac8e880151516008400782511542476416c8043170a3cb2021c01515160b6455c8aaf0c3a22ac19d809902223d7455e867d0ebe1bc4558873d09862aca010c065118222ac55c91d1155e187400a8a8b00420cec04c811113622af43af8043175a04540c38ab11542130c378873d1565010e55c8abd0ebe383433e8ab109862acc3ad84c7156d008600a8021170a2eb46ea402180ca23048e88ab90082061c55e8aa10ebe1bc455c8aaf0c3a005454589b1170a375439e81151566130c5584015918222ac032801503fe103c3bb802106a2115c08c81cf013a2d143328b388043019446088ab03fe00840c38aa10756011c4d88041157a2aec55c8b9b155e187447688e912a601845598c3909822ac416e81150281008603288c1115607fc3bb895313c6013c55089b1015618d45d68af7008604c45598c39057a08b401092a081571f244f1804f115601940ff89b101562a844558065173607fc4a9833b025604c45598c3914de265c174404f9182019445581ff04b60acc1938bef05b6332a023cabb115601944608ab7037a278c0bc804704b6013c8df8abd19d20cec2868288837b254c55b81d9115601940ff88c11572010455e8187154223bc37882c6830f096c6348188808f171c4558065156e2aec46081ff081e085c20589e302f2096c15882b3064e46fc064883d008e0cec63d8bad14f505e64f18ab715722aec3b18953154218d4451413f88a60e7437d81b3037a07142d786550e4d044602082bb118201940c3833b13c626c4028c953154204ac0978a8a80430aec460806500a204440c380150096272c125820317460082088c2bb0082278c4608065002a0d4465c8187048e26c41718635021e378c1a289c716f2093a028c051048e013a028c2bb00a2012c12540518082278c03281ff16621fd46ea40218ed200841a0404f80a20aec4608065030e0aec460806506ae0ccc08881ff17362c3c5b39261009e23842b7874f02f1014657b8253049601445b386768257043c1c5804281db12146f140e581320b4a00fc01f005603948d9848d005649842d180e101da015c08481c701c216a441c813f052d042669d8e95085a3a42076c60d0055007e07283c701022eec139829d003e09042e7829710fe41fc3c8809b09be0dac5fe81fb0211007e00d801f078e03b401d8331161d03b600f890f105612cc4db83fd0c7a375c04090870a4e2d5c1e3826f05860a5c43f809b000a137c5fe84d501da04ac23883ba82570ffc3e08827078e1144095900a845b0e9c3598de28447043c4e8421d867a1d3c6b085bd05e5081642a816b072907f63088aee81a7034c66541eb8466283a0bec421074d05c614586e6825301a417040eb903e006a070d047005502262d080e080df16841d940558e0205c2018c041010900be10b802b1bae33940948238805700c4015802f102e09741f58089073e01541f38e771fbe00ac1e68205008f073c4f44031806239dc0f58088806339dc04485c7005e0f5c018801b1efe02642c98047042e01fc123824319f23aac11187c10f961b9403281e90f9e01a41fd88bf102622047be86c30d3647f2023cf7f008e39dc00d80890132164c01780eb19f2088c3e287e70eaa28cc62e80650c6e01a416a40479cee006c04480990b2600bc0758cf904461f1c3c587551d56011c51985c707ae102c10e806f07f63174372880f1026287440d884f179e05f419c89928113193400d8c9701123f6c116801b20fe00ac0fe82171aea0a7c73b8c190f8a1f9c16880d519f209041c8422d811200bc7ed83eb03fa3dfc549854e83fb00bc00d80eb045e286a044c02b053a39dc017802b10fe41fc14b845d17a230dc1b98f4105f60bbc1e68def1efe195c6cb402f83fa0224015907f052e00bc14e809b11ee0c541e641fd811208c400d41eb81320c22067c92f1aa6283a044d20900ab2c3c015403181ca00c400d840b1cee015410b801f1fb634143e287e7019e325c16a4055803639dc0408cf9045a009450d8c9700aa3dfc73b8081004a1e542fa833d0fa622d42cf830880ab009400d8e77010233e41168a1b0c32325a015c3610056006c150822a8057006c11581fd1cee091467c805503d648245ac802a80ab088c2cb8fdc8057006c0518ec903fa08ac1228cf903d63f2c02483b91cee00ac1218f7f0f821a9c02a800f178a03b40448d7483d707f400d80a303d606dc15a822b03fe090c7bf8e7708163ee42ec830986123f7a0f5c80700360d940fe822b040209141218f7f03d6072c1ba844302de003c02a86a686eb07f400d822b040243121b2c1fd003608ac10080cd218907f600d822b042e)) (q (ReplayFast.packedGroup 6 0x641a4833d0d56016c07e82cd009628643b884c50ea5012e0a4822b02e6425c505818913a1000e01b80190bb61bb41608003003200dc11587770d921b5402785430096168c20f822f07620cf408a88291ba9012e1158019058208bc03b89cd06160bcc42381c30cca012c1584077800602043fd8014806f0b040018037043e286c04080e70291013e25184c307d6013a01bc003003200dc2518b3d009d00de03b80370032000c330873f0b821a5474485a3009d01de115910f019a097490480570f6a21fa02cc7b7045500de001874b0e92006416080410b121a14343879d209e08bc2ee8631139a375200cc003196a08ac00c82b3056e096c0e187d3067a03248ec8058803300dc1158003196a1aac02d801900b302041198058806f01dc19e822b00062cec65a800f016e00dc064c081046604f40a440b78312096c4508bc502de03ec1c2407780062cec115807703120b04117833d0466088c6ea407783b600de17182e500261f7a001c22b00061ddc01b80c90e9e16cc05b859f083e08b419e807681930b041178037000608ac15982b704b6070c3e9830b028e282c4e8814925e204aa05bc081006e000c8e88015016e003c69a88a120820bcc8628eca816f0204001821b00b3033c1a14037858208ac0018187045e00dc1a48a9f06160bcc4238058806f0b041178041059a000c01b81dd108e051c50d875f1412286406790c2806f0b041158003030e00dc22b87d300b3070c05b86a2806f0b0402082cd0456000c0c391d1006e0acc158861b0b6603241f681471436282c02c875f0de2282417182e50e7a04e450a40598102016201bc0810dbe08ac0018187006e051c02cca0b14120b640678cce806f1d1c156856680070264115829705820bec11585b904ba097c12d82a900b204fc5338003115e00dc0ed86a3032e21fa02cc2fb04560aa4155825f04ba16e42b78243115e00dc10781da806f003c01b819500b2182a17dc29d0455083e3368482828f020410d4039875e02cc0a34019839e2fc400c820e806b00d401c8e61060639b201cc30d060e3dca01acda1046e3752016c02d007200d20a2c5dd1b02378a045c08b1b0502ae37980aa804300840a240558de60152067c021019d0b8637984e882771bcc09d40b9804202e2063c021018d0b6e0108334839300840e4427d804209f215cc6f30571068e01081a285ab1bcc18040238de6008a054c02101510b4e010841085a31bcc1d041938042064a07ec6f301f905963798164812b1bcc04a416f8de605ba167c0211b7d0b360108bd8826f1bcc09b42c78de62bfa15fc6f316090a8601082be853f008456e428f8de62962144c02119710a1e010892284e700846114261804235a212bc0211ae109463798d64824b0084092424780423012121c6f30ca5090601089148473008464a423180423d32117c021140108b63798ad483e31bcc38041eb804222e20f4c02110b90796010891283c300843d241df804223e20ebc021129d07160108888837b00840f4419980420dc20bcc0210f9d05ae37985a6805300840144163804230820aec6f307bd054e01081e08293008449741418042251209fc6f30b0d04d60108964824f00844a94121804225a208cc02112ad0446010895e81e300844a140eb80422482070c0211235035e010895c819700844b040c1902e013a05dcb9305fe0c12056c76706760b344e88a5f015a27c42e88bcf20061134426869f1022277c5cd897b13ca01a40ae841d080502b61a889df231a25ea055c0bb01ad02760eb8f431e7e0fdc6684083814e27d203fc16b0e29012e12d86a2804b009414e807e804b012c08482bb004a00bc05680250c9a026407085a90097012c041864c8097027432682bb1b3a03841e3804b013202ac83f8bd106d6229412b40ab85760b3a041c025010502763268099086e042c59c4083986a00aa012c64d0106009400f842b07e1020e04c8b71003d009615d864d078e020c012809d20f20f2443f84a1050d02761f0859d078e020c00f90790856027480781351119027602580cb0291020e01281210c9901fe078864c8097193403f804b234a289c49f87eb01120d9c093404b90fe03c48d1829d052e2c3c64580cd1af212f435088ae803f012c6c6801f01321932025cd3b061e35b433980c0803f02ac04183c710fe012c00f8d63171a0a7200fc083078e21fc04e804b003e34ec367811080970f84524809d009603aa04ec083078e026404e4111860e3492060c083078e21fc0fd896e815725bc0558d8d018234ea029c053021b00848f140bd817a350a074cb8d10fd03061878d6c8157020c1e38156813b31f40304083810634ec6c680e112d9020e5978d7480cf029c0a9406591b203841478c8c80c3005400d405183ca12ec197404f80760052023c59b0655010e58e829704c22d9200ac0150043007c0604015802a0aec03281df002a0aec01080810436237c0b189308043005403282bb0456010c02380211579011e00a82bb0086232c04180470132254c5078abb1362019c33c8cea808f005415d81ea8087005449f8064804318a432890e90132000a00ac043002a2a2c0108abb0d3e2ae43b183ad12a62304455806513620754097804703e22ac40278015004226c459888c100ca010409f805113c5013e47688e912a62af40748aa122a6) (q (ReplayFast.packedGroup 6 0x722064c041018b031412b8260818b35546a4830f1a6501c600c872d09de36dc0268041092a01c2033c02500cd01c60128c7500cf102c35381eb1b32019c4ea40198a3a1cb401280e30032072400d401980e20314020801b08161a9c4ea8e2500322f4a062c51d247e09ea05bc025016e270205fc02503bd02ce14c839a811f0d7404786a6815b054409785de813707b4820819d208221fc0fd8025208241fc051822b001e08c405680fb178a026c01140ad804a410483f809908ce09f440c8f7881570bd47ae40a593fa089c74f407f8dba03ba036c14900da0382033c261111d018e03381d680b700ac67387e524c62ce2027c3131ba900761d4807f074900462e88763002221d4442831a80231e6c3d4858d035e2412001c0030082004426380850bba20c44bd4011803a000e00d800306d2013c0348011000608c4051813903ce04bc1c1840b008207840268769021e0cfc13d814d0df61e7c14f87ed0d520c8452180cd107e28fa008c04f002201a402081e1009a0e1c1ce805b05b6066408783ab02be13140e28131029e1e7c3d08191212a03440c1405b809a0e7402780690082009c087805b00c60af41238a7e80c732341448cfe809f0104001840b13aa018c1b482cf009a0e741c3802701c627844f5805b13be06a402788ce80b7000c01383511ab602f4064404fa3d24772008c04f0a8e0042027c54700c6000c034804103c2043c0278d150f46213402d404f809a0e1c013833b02ca13bc2a5884d10961e8c84a80bf029d0046027801d00d2018c020835f004e02cc00880a5067609e419d841a814b055402dc50b0a95013e00e801b00c6043c02683870816000c523839d154e013c1a8805b0156066202dc0030aca04f2027ca9511ce031200ec9bb00c6013406d801d073a01341c389b5135e01c44dc84f700b50076052801d01b6018c020835f009a0e1c01387690faa13bc2a5884f206a02b40388995009e26e2056ca13148201ac06c40a580c601041af802708160294283854b1096425498680ac814b000c03182bb0d4e26f4026839d070e1d9c05289b900e2228c55140a5920221243fb804d073a0e1c4d7913922790076031804d070e0aec05289bd0ece007206dc06300820d7c02683870a0e045c2a5884b212a029c0c540b3809a0e1c52d810f02521d9c56684c300e22b5c56f8131225a0a9a052c069137a01341c380270ed2240442487f7014a1c940b286fb0df20d444dc89ab23ba26ba052c063009a0e1c01384ef0e6a0294056c9af069a2652052c4ef1202212c84a8063009a0e1c0a040638036000c15d8003008203ac4f1806306be009c4f780ad02ca43e459c4063808227b202dc0a7077d013e052805a809b00c402680270e5a010487c83510ede0a12026c031004e0aba018c0030035009e04c804f0dba094c0ba8031004e19fc342868700821da4031872b0bb601d40268269043a3752031c04f0dba094c0ba803102321a1c02087190df6030c0dc8de280631a1c018404f809e176c37c86850d9205743b48dd902c6109a027c0410d0e0214342867f00c61d2c9318099016600ec55c8079009d02ce3b485fd18061f8c09b4027804e1c8c3438041010a378c02086870bb9009e34280410d0e02140138119022a0f3c1bb402781c219fc342813f02d6046401385190166045c0a240b38cfe1a14031804d02d61d3c39184ef0082261c4bb897f13060b14421840712f20a8c152825503ea160486081bb0dba0cda013c67f0d0a04fc031804d02d6186c27780410d7204cc4c2898712ee25fc0ec854b0ece0c7c06d857f01660b145bb80dd004e218c2c58270826719fc342813f00c626f40e8838b072619fc342813f009a1c8c2778132828b26cc0708185137104ce4dd80e1134a22cc45b89af0ece04ca09fc7170bb5046609f85db0d0e19fc342816b009a018c0ef814502322afc4da8ab105921eb20a2c6870cfe1a140318acd15961d9c02681df008204642ee89b502522ac2099c133221505060af924c827f010434386fb0e3202140a2413d83fe134403d8139237e092c05e87028277168c251869482730d4427641378d0a04ea095c0030471047e1fb83e281fb07543f940f98342124207bcb29188d039e7df83f919e1033e2058a3a819307fc04940b78c2226f203bc1d303a2050202dc16109ee135a02cc287003d013e8ae801a8097009450d4037804a07a2001c2c1000607a200cc00f2071000e11580370582000c04086d10dba1b9400c822f06a6013c060804b04ba087c1148209051d013e1a9822f00820b3411583b1042a003c16e8297024607bc227829c80970b0401b8041059a286c3af800301021b7437280190676131c261801507d6286450a89a101de0c4c3ad403780061b443728019045600dc4e8804b001e0af4042811f0fae0d4c09b84c7018203e40a9820680970b0411782c11436000c3728bfa806f000c1a980030dca006410f8081181a1b8c36e822b0452082c04284a101820b1c12d80588033000c00c80370582286c0a486e505be039a01bc00300320b0416f80370dba08a429a84a5194a0ec4020867d059900de1608c5d000500661a98003806e006400186810d1201342ed400380060064160822f076204540258dd5001e46b4042820d0246010407b828b15ea1e645f3404b85820ec41178003006e) (ReplayFast.packedGroup 6 0xe46844011810204dc06c80410022032c55d802f80d63422008c02f0076035c5738ab7002226ea01dc02f01ba0a8409b8551078a213439d887d1826232c09280d9008209d41eb806b179e213440892dd078e00ea017c02f008200e431f812680730104035806c805f00c4024800101b204dc027812915de00e40658abb15c200bc1e4805109fa2b3c4f885250102343a028c611012d013e040804f00820d3c1ad8ce6809f04dc06c8001016e344a017c02f008101260248157098e0314066814d0082009403580010122032409781370eba415426080ae8093009402083c9005d0106025814900921ae409b804f143e000450c80410afe28141f089ff00a20e1c14080c280a3013c50f80011432052402486b9026e012c06c804113a20f844ff87631f7e0e744518a0a809f012c02486b9026e03641a340498252006a023c2b90c0e07c45c34005814a39940278fa48007140c60480ec8003000c291887f00061ecc0db8523098e1db489783c70946015c017810901c6340c39287d5003e09ac222826f00c622645068d4b0926052c3e083570f960c640d382fd00020c8c75784231d65000e897808500b2000c015800502b6007a002c003008e41fc002887e808f44bc04280e308b61972001d12f010a000c03b804708b6041c32e4047803e44bc042805118e242dc02b806900b2011c2d18cc7047e088403c80490ffe3232024c3b90092071c405808f05221f04224809f11b501e61dc801f0526402c683900d0cea023a023c01f225e02140288c71078e00bc85b805700d2016481f8079198e08fc1108007008e0ee402481c7084a202c04782910f821f1c3e188db0ef21e2c3be809f0892047a03cd03f0016000c03b801f216e015c89780852356023407984170cca315c03c87230e5d01e6028876d225e10fc03181511bd22dca03bc76d0a32038c2ac808d0b46041c0d982e080d3016402883c900560f3c1e890b700ae15bc006860f031e11b202cc00300a244bc02c8157010a01a409082410ba20ddc85b8e0880d3055c00f80a7130227e403485d120f242dc6844059a25e007c0418134800744bc02c808500ee000c120837680ef021403c837680b344bc042802701c61314028828314a2015c3de860f00f23812028d12f0eda016429185190c1a058c12380bd20fe0ddc209841709c201e43158051007501660b1912f0eda15640db80591886021c3ea872d0e4a158c14b82b70dd501663b68559036a0a2404080bd010e0bc439690e10ac60dbc561902b1a9500e60698aab0192032c01c89f102d22bbc28c80a700b22b3c2888117010a349a02cc03913e2034c35d80cb014e074402c84c115b226fc098810f03061ec43d184fb157500e60b680db0e2a036c4388039137e032c2528abb034601a42e54039937e036c2608ad90262032c0ea80c9225e07f4577816d0a36077402c80d315560eac0fc894d1122224c44588950fe206c43fb8039016202d40c08a8103962b1454c807723a20ca41a58fa081b7032489781fd15de146c567850f01bd01660698aab02b2057c4f8851b00b2036a06fc6910cfa406a06dd12f15de2b3c28780c903fa077455d81f707923f9202cc0d31556057c4f889bf02b206ac0d680cb00b22b141f08a4b15761c54085811b023a03f406d8633076a04a203bc4c115b22e6c8e88a9903ea40ac91b40598192034c555815f13e244bc577875f0a3607740ac81a5035a032c219861d00b20b2c39f8a4b09d61014892881b10d2191403b8a8081a705dc38280c901a62bbc0fe801b0252036c5f291ff04262e7406f84eb0c0a07fc1c840df819627c405385171fa22b3c33e8d9081a714641aa83e1149502a6020904f0032021204ac0d3052d01f614b82a9025a092203bc73f0d2e1d0c0b6912b17ae40a41478a91056901662928378800b0014013871d0e46420c06f84ef0ce601f404a82eb0d320a3400f8059029e275405482730ba201dc87240958146006a03ec723053900160028723052a009c03e91ab0a5212a425680050e4602544ea801f005610ac61540958e4609da03ec0df012a1a2c03e409581be1c5c38e807d0d06025412840df8e46009c2918519225e00148d584e3082e430400580df05360e2463140958bfa0252012c025157102e601280b882af00945664155804a09f20a9c0250659054601282d4829f0094524414d804a08620a3c0251881051601282d2828300946be413f804a231a09ec025096904e601287c8826f00942ea4133804a22d2097c02518cd04ae012854e825300940954119804a08c2088c02504fd03be01281e481d700940e240e1804a06f206ec0250f0d036e012817881b300942fa40cd804a0442064c02515d5031601289bc815f009456b4091804a2bb2047c29103c616ac2c5880b015e0f943e04023851a0a7401189d5072e031404780d106ba0b9c654408f9942003c0484023804a0a7402087cd0456028c0478f35012208c41ca80fb001e098c011408f804a0a743e68041051a03440ee8871046208141ca819b033e098c0078525011e29b48d6854514c203346f0407180e2006a047c0251a2101c600c8067811e005200cc01900e2032406c801b01a2036c020840b13b6019a06dc22b0ed20ae4112815681b3006c01280c903922ce2064c0410eda148c3ea40719b6e01c406480d1804a)))) (q (q (ReplayFast.packedGroup 5 0x1600f80050027006c37281390882005c452815506d609ec17282e9012a2e6c00990c514de0634267800102ce22ba00fc0610056007c1fc8bc6803f003483c400593fa00146ea8313005206fa006c00f0019007614e80f502f6054c07c400d803a003400f829d0dba009407a802f81a20004033401f801a0a7411b8dd504760c34772815301323efa00ec00f001a005660488f0801b003c0069263105a003401e83d124c201c42b78c3705120ba2006c00d01d20072006c1a3001a00bc05d801d002a040400f863b028e19da00ac0bd0022005405d802f003e18ec0958676802b00bc00a8457042209141f98676805f347c17783071b59007600681a30cb900360d18289002200c403a8967005e0cec62183510d22050c03a83e11966055400e82a1001900be144803112ce050c6598011237e00ba018c1a3006200e414482f71886058c1ab8037064a0dac3dd82e904f615dc13691d1180612fc26884cf000212c429288ae8073068c0188c4305120b7c171836b006f055400d403193fa3754002831300be016c014c42b1acd009663b80011c3d007e2cc8ad2801b09940a7400b850a41bc0014007a4f200342d0813f000e002a006c00d013241042d088a50dca0a5c14e810500de04e4014801f08720dcc21e817d004900a63728139020a003414e8297114a02648208001073a009632e811314de01ec172401f8282154c2ab865d06da0702006c00d114a031c00080670035003600385a124f204fc005c2490061001e82085a124f20f1c2e383e10b7204f40448133001a0f5c02e809924ce1b7c59e81db062240fc16b83870016006c00a80a307f6007c00382d10876203c06a80cf03e21fdc83980f0801716840068089167a40fc005813d208202640ed81330b720a5c61b80470cd6120a006c5a10266022409e83e12082026436f81db0622009414b814f0036028c168903d001a15040ff8028804b02642dc836b0226011c0888482801f003c00d80a900cd003e008800f0136064a007c33b0022006c085803b00821b9401b8351049a0a840fa8015001e00e407080ef098602b470180ea801f00ec372824d0dc61b4400d800f1a9a2df41018201004a12942508b3d0182303402a82bf00fe2684155842f05fa0272012c03b010a00940ca829c808300ec0ce801b094a41046f480388077068c14e40378076131401b403b898e083408686e5021601140328014807302e405f40379056014c1f580390dca093401b80448073131c3b88001041a49941f7855f02e100be08c801a804b073c091807d04b100460188081026e03640208011019a00bc0124011810204dc06c8011002a) (ReplayFast.packedGroup 4 0x93200ec00319bd005e0018c54800b1b7427a80b30009005600a829d001e000c050801d02a6005a00ec2f5191d005e0018f3b061a373200ac017001e03a400a4017801e2cbc001882c802b000c4e4824f1c1a256c17e842b1a39002e001830f0155000e008800b0006001c1f0829d002a168c414802b095203d400e81a11f9a1a9a00ac3e10006001c005829d029e008c7df8015007e01c48d6401590de18ec410400b8006001c0068253049a002400d80a3046a4092004c32305da010c14b82ab08e9001609d802701e5000e00b801f00060014007801480070014001800f001a302443780f71f7e208431d804a80070f840018005001a085c8dd800f0052002c1e58c3e8007004400b8005004a11c4001800905ba006a004c00d049a0264238800b10de024c0a2400388e21d6419185bb0056000c07d91ad0012022a015d203009a3482012c00f000a009400ac09900290096006802d07c2085c00b8005049a152458581f306b21f0c1e5877d004a0c346d982671bd637dc07f8df48053003460480e7161900961f0800d19e23efc0e68fb101fe3e9a00bc00507c2003c072800d046e339c6ea830d1ed23efc1fc823d1a5a045423d848100e63dc401a873302fe3daa002c00f000a005c00fc6dd013200340814017800a026400682530021)) (q (ReplayFast.packedGroup 2 0x1c001865d05120022005c2530042000a004c3171995001e007829d049a002432e400385860044006800704a602640018032800f000c00a80070016026417c400b8006225c7df8b7d0015001e00780070006005c04c882c802f00540018af1003a10ac00b4007801e00540038003138e21cc0068005800a) (q (ReplayFast.packedGroup 1 0x28c03380010032134c15c8482800b000c00d802f0015000e008800f000602640018b390cba004c14e40038006002c00d829d000e498c00240078016) (ReplayFast.packedGroup 0 0x44001801b005e000c00280990036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30516 : (runProg 6 (evenMask 217) (s30516,get4 s30516 0) p30516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h40 h70 h76 h82 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30516 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R (R Z7802 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z949,(R Z5198 u100 100),Z949,Z949⟩,⟨(R (R Z1843 u40 40) u44 44),Z6452,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),(R Z7150 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3862,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1087,(R (R Z5462 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2154,Z6735,Z2154,Z2154⟩,⟨Z2994,(R Z7257 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4541 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1299 26),(R Z5954 u70 70),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2358,(R Z6854 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z7525 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z4914 u76 76),Z691,Z691⟩,⟨Z1496,(R Z6184 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2536 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,(R Z5270 u100 100),Z975,Z975⟩,⟨(R u38 Z1932 38),Z6556,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2826 63),(R Z7176 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3982,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1130,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1130,Z1130⟩,⟨(R u108 Z2175 108),(R Z6753 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3031 63),(R Z7308 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4757 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1366,Z6026,Z1366,Z1366⟩,⟨Z2384,(R Z6891 u70 70),Z2384,Z2384⟩,⟨Z3219,(R Z7563 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z722 u70 70),(R Z4951 u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1546,(R (R Z6226 u82 82) u118 118),Z1546,Z1546⟩,⟨(R u113 Z2570 113),(R Z7049 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3433,(R Z7683 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1004,(R (R Z5366 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z2025 u104 104),Z6598,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u40 40),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4094 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1188,(R (R Z5728 u32 32) u96 96),Z1188,Z1188⟩,⟨(R u108 Z2269 108),(R Z6795 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3095 u44 44),(R (R Z7409 u88 88) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4793,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1398 26),(R Z6070 u70 70),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6932 u70 70) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z7095,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R (R (R Z7716 u40 40) u104 104) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z146,Z3794,Z146,Z146⟩,⟨Z1057,Z5408,Z1057,Z1057⟩,⟨Z2119,Z6670,Z2119,Z2119⟩,⟨(R u113 Z2943 113),(R Z7234 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4328 u32 32) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1280,(R (R Z5745 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2329,Z6818,Z2329,Z2329⟩,⟨Z3115,(R Z7498 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4857 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,Z6134,Z1468,Z1468⟩,⟨(R u49 Z2515 49),(R Z6974 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z7627,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5127 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1785,(R Z6380 u88 88),Z1785,Z1785⟩,⟨Z2678,Z7120,Z2678,Z2678⟩,⟨Z3536,Z7755,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z7820 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z960,(R (R Z5236 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1879 38),Z6460,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2745 113),(R (R Z7155 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1091,Z5492,Z1091,Z1091⟩,⟨(R Z2162 u44 44),Z6739,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3005,(R (R Z7263 u82 82) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z455,(R (R Z4546 u32 32) u96 96),Z455,Z455⟩,⟨(R u26 Z1303 26),(R Z5964 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u38 Z2362 38),(R (R Z6866 u40 40) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,(R (R (R Z7532 u40 40) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z695,(R Z4921 u76 76),Z695,Z695⟩,⟨(R u26 Z1505 26),(R Z6194 u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2541,(R (R (R Z7019 u40 40) u70 70) u104 104),Z2541,Z2541⟩,⟨Z3352,Z7651,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5296,Z980,Z980⟩,⟨(R u38 Z1942 38),Z6568,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),(R Z7185 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4007 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1167,(R (R Z5660 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2179,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2179,Z2179⟩,⟨(R u127 Z3050 127),Z7340,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4766,Z512,Z512⟩,⟨Z1375,(R (R Z6036 u70 70) u82 82),Z1375,Z1375⟩,⟨Z2393,(R Z6898 u70 70),Z2393,Z2393⟩,⟨Z3226,Z7568,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),(R Z4965 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6236,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2596 49),(R Z7054 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3439,Z7689,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5370 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2084,Z6616,Z2084,Z2084⟩,⟨(R Z2885 u40 40),(R Z7217 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1195,(R (R Z5732 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6802 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7446 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z576,Z4797,Z576,Z576⟩,⟨(R u26 Z1408 26),(R (R Z6096 u70 70) u118 118),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6948 u70 70) u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z7601,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5038 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1723 38),Z6302,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2653,(R (R Z7100 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3496,(R Z7732 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨Z1072,Z5415,Z1072,Z1072⟩,⟨Z2131,Z6706,Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z7238 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4513 u32 32) u96 96) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R (R Z5749 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,Z6826,Z2344,Z2344⟩,⟨Z3124,(R (R (R Z7505 u40 40) u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4887,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1473,(R (R Z6142 u40 40) u104 104),Z1473,Z1473⟩,⟨(R u49 Z2524 49),(R Z6982 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7633,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5142 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),Z6404,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2686,Z7127,Z2686,Z2686⟩,⟨Z3564,(R Z7766 u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R (R Z7829 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z966,(R (R Z5260 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1918 u102 102),(R Z6488 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2767 38),Z7162,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R (R Z5602 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u108 Z2166 108),Z6745,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3014 u90 90),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z472,(R Z4561 u100 100),Z472,Z472⟩,⟨(R u26 Z1307 26),Z5990,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2366 38),Z6880,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3201,(R (R (R Z7546 u40 40) u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z704,(R Z4930 u76 76),Z704,Z704⟩,⟨Z1510,(R Z6202 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,(R (R Z7660 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,Z5311,Z984,Z984⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z6576 u40 40) u104 104),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2850 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z4062 u76 76),Z300,Z300⟩,⟨(R Z1176 u88 88),(R (R (R Z5710 u32 32) u96 96) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,(R Z6763 u82 82),Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z7376,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4774 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,(R (R Z6048 u70 70) u88 88),Z1388,Z1388⟩,⟨(R Z2398 u102 102),(R (R Z6902 u70 70) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3232 63),Z7575,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6256,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7084 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7695 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R Z5380 u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2105,(R (R Z6640 u40 40) u104 104),Z2105,Z2105⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7224 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z356,(R (R Z4210 u32 32) u96 96),Z356,Z356⟩,⟨Z1205,(R (R Z5737 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6808,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7471 u40 40) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4838 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1429,(R Z6104 u82 82),Z1429,Z1429⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6955 u70 70) u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),(R Z7610 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5062 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6346,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2664,Z7108,Z2664,Z2664⟩,⟨Z3506,(R (R Z7741 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z1077,(R (R Z5443 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2136,(R (R Z6714 u70 70) u82 82),Z2136,Z2136⟩,⟨Z2961,(R (R Z7246 u82 82) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4524 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1291 26),(R Z5771 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2349,(R (R Z6832 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u63 Z3128 63),(R Z7511 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4900,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R Z6164 u118 118),Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z6991 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),Z7637,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5146 u32 32) u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1817,Z6416,Z1817,Z1817⟩,⟨(R Z2696 u100 100),Z7131,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3575,(R (R Z7779 u40 40) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7839,(R u65 Z28 65)⟩,⟨Z971,(R (R Z5264 u32 32) u96 96),Z971,Z971⟩,⟨Z1923,Z6540,Z1923,Z1923⟩,⟨Z2775,(R Z7170 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5606 u32 32) u96 96),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2170,(R Z6749 u82 82),Z2170,Z2170⟩,⟨Z3018,(R Z7282 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z481,(R Z4735 u76 76),Z481,Z481⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,⟨Z2377,(R (R Z6884 u70 70) u82 82),Z2377,Z2377⟩,⟨Z3210,(R (R (R Z7551 u40 40) u88 88) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z716,(R Z4944 u76 76),Z716,Z716⟩,⟨Z1520,(R Z6212 u82 82),Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R Z7042 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R (R Z7670 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R (R Z5341 u32 32) u96 96),Z988,Z988⟩,⟨(R Z2002 u40 40),Z6588,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,(R (R Z7207 u82 82) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1181,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1181,Z1181⟩,⟨(R u108 Z2217 108),(R (R Z6786 u40 40) u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,(R (R Z7382 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4786,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,(R Z6056 u70 70),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6906 u70 70) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7585,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6268 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7091 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7704,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,Z5401,Z1048,Z1048⟩,⟨Z2110,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R Z7228 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z376 u40 40),Z4303,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u26 Z1236 26),(R (R Z5741 u32 32) u96 96),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2302,Z6812,Z2302,Z2302⟩,⟨(R u108 Z3111 108),(R Z7491 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z618,(R (R Z4853 u32 32) u96 96),Z618,Z618⟩,⟨(R (R Z1445 u76 76) u96 96),Z6120,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2504 u104 104),(R (R (R Z6964 u40 40) u70 70) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3263 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5081,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R Z6364 u88 88),Z1770,Z1770⟩,⟨Z2669,Z7115,Z2669,Z2669⟩,⟨Z3519,(R (R Z7750 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨Z1082,(R (R Z5458 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2144,(R Z6731 u82 82),Z2144,Z2144⟩,⟨(R u26 Z2978 26),(R Z7251 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4537 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1295 26),Z5850,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u38 Z2353 38),(R (R Z6841 u40 40) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3153 127),(R Z7519 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R Z4909 u76 76),Z671,Z671⟩,⟨Z1492,(R Z6174 u82 82),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z7642,Z3318,Z3318⟩⟩,⟨⟨Z927,Z5176,Z927,Z927⟩,⟨Z1834,(R Z6442 u118 118),Z1834,Z1834⟩,⟨Z2700,Z7136,Z2700,Z2700⟩,⟨Z3591,(R Z7794 u118 118),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7813 u118 118),(R u1 Z9 1)⟩,⟨Z950,Z5204,Z950,Z950⟩,⟨(R (R Z1844 u40 40) u44 44),Z6454,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),Z7151,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3863,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1088,(R (R Z5463 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2155,Z6736,Z2155,Z2155⟩,⟨Z2997,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4542 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1300 26),(R Z5956 u70 70),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u38 Z2359 38),Z6855,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3165 127),(R Z7527 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R Z4916 u76 76),Z692,Z692⟩,⟨Z1497,(R Z6186 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R Z7015 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7648,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5276 u100 100),Z976,Z976⟩,⟨(R u38 Z1933 38),Z6558,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2834 127),(R Z7177 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z259,Z3986,Z259,Z259⟩,⟨Z1153,(R (R Z5656 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u108 Z2176 108),(R Z6754 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4758 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,Z6028,Z1369,Z1369⟩,⟨Z2386,(R Z6893 u70 70),Z2386,Z2386⟩,⟨Z3222,(R Z7565 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z723 u70 70),(R Z4953 u76 76),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6228 u82 82) u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),(R Z7050 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z7684,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R (R Z5367 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z2027 u104 104),Z6600,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2882 u40 40),(R (R Z7214 u82 82) u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4100 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1189,(R (R Z5729 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u108 Z2271 108),(R Z6796 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3096 u44 44),(R Z7410 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,Z4794,Z567,Z567⟩,⟨Z1402,(R (R (R Z6075 u40 40) u70 70) u104 104),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6944 u70 70) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z7594,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5014 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6294 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7096,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R (R Z7717 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z150,Z3799,Z150,Z150⟩,⟨Z1063,Z5409,Z1063,Z1063⟩,⟨Z2121,Z6672,Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R Z7235 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4426 u32 32) u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1282 u90 90),(R (R Z5746 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,Z6819,Z2330,Z2330⟩,⟨(R u108 Z3116 108),(R Z7500 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4858 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,Z6136,Z1469,Z1469⟩,⟨(R u49 Z2516 49),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3269 63),(R Z7630 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1788,(R Z6388 u88 88),Z1788,Z1788⟩,⟨Z2680,(R (R Z7121 u40 40) u104 104),Z2680,Z2680⟩,⟨Z3542,Z7758,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u65 Z20 65)⟩,⟨Z961,(R (R Z5247 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z1880 38),Z6464,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2750 u118 118),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1092,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1092,Z1092⟩,⟨(R u108 Z2163 108),Z6740,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3008,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3008,Z3008⟩⟩,⟨⟨Z459,(R (R Z4548 u32 32) u96 96),Z459,Z459⟩,⟨(R u26 Z1304 26),Z5968,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u38 Z2363 38),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3198,(R (R (R Z7539 u40 40) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z696,(R Z4922 u76 76),Z696,Z696⟩,⟨(R u26 Z1506 26),(R Z6196 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R (R Z7653 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,Z5297,Z981,Z981⟩,⟨(R u38 Z1943 38),Z6570,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2846 127),(R (R Z7186 u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4008 u32 32) u96 96),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1168,(R (R Z5661 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2180,(R Z6760 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3051 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4767,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1376,(R Z6040 u70 70),Z1376,Z1376⟩,⟨(R Z2395 u102 102),(R (R Z6899 u70 70) u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3227 u118 118),Z7569,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6240 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z7056,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3445,(R (R Z7690 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5371 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2096,(R Z6622 u118 118),Z2096,Z2096⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7219 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4146 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1198,(R (R Z5734 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6803 u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3101,(R (R Z7454 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z579,(R (R Z4802 u32 32) u96 96),Z579,Z579⟩,⟨(R u26 Z1409 26),(R Z6098 u70 70),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6949 u70 70) u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z7602,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5052 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1736,Z6314,Z1736,Z1736⟩,⟨Z2655,Z7104,Z2655,Z2655⟩,⟨Z3498,(R (R Z7734 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3827,Z160,Z160⟩,⟨Z1074,Z5417,Z1074,Z1074⟩,⟨Z2133,(R Z6710 u118 118),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z4514 u32 32) u96 96) u100 100),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1287,(R (R Z5750 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2345,Z6828,Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z7508 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4888,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R (R Z6144 u40 40) u104 104),Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z6984 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7634,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5143 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),Z6408,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2688,Z7128,Z2688,Z2688⟩,⟨Z3566,Z7767,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u65 Z25 65)⟩,⟨Z967,(R (R Z5261 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1919 u102 102),Z6492,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2768,Z7167,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5603 u32 32) u96 96),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2167,(R Z6746 u118 118),Z2167,Z2167⟩,⟨(R Z3015 u90 90),(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u26 Z473 26),Z4724,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1308 26),Z5994,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2367,(R Z6881 u118 118),Z2367,Z2367⟩,⟨Z3202,(R (R (R Z7548 u40 40) u88 88) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z707,(R Z4933 u76 76),Z707,Z707⟩,⟨(R u26 Z1517 26),(R Z6204 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2546 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7665 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,Z5312,Z985,Z985⟩,⟨Z1977,Z6578,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5711 u32 32) u96 96) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4777,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1389,(R Z6050 u70 70),Z1389,Z1389⟩,⟨(R Z2400 u102 102),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7576 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6260,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7085 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z7696,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5381 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2107,(R (R Z6642 u40 40) u104 104),Z2107,Z2107⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z7225 u82 82) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z359,(R (R Z4270 u32 32) u96 96),Z359,Z359⟩,⟨(R Z1207 u32 32),(R (R Z5738 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6809,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3108,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4849 u32 32) u96 96) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6108,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3259 127),Z7611,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5066,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6350 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2665,Z7110,Z2665,Z2665⟩,⟨Z3510,Z7744,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z165,Z3831,Z165,Z165⟩,⟨Z1079,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1079,Z1079⟩,⟨Z2141,(R Z6721 u70 70),Z2141,Z2141⟩,⟨Z2965,(R Z7247 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4528 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1292 26),(R Z5772 u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2350 38),Z6836,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),(R Z7512 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4904 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,Z6166,Z1482,Z1482⟩,⟨(R u113 Z2529 113),(R Z6993 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),Z7639,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z887,(R (R Z5147 u32 32) u96 96),Z887,Z887⟩,⟨Z1821,Z6418,Z1821,Z1821⟩,⟨(R Z2697 u100 100),Z7133,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3578,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7851 u118 118),(R u65 Z29 65)⟩,⟨Z972,(R (R Z5265 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z1929 38),(R (R Z6542 u40 40) u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2806,Z7171,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R Z5607 u32 32) u96 96),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2171,(R (R Z6750 u82 82) u88 88),Z2171,Z2171⟩,⟨(R u63 Z3023 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z492,(R (R (R Z4740 u32 32) u76 76) u96 96),Z492,Z492⟩,⟨Z1356,Z6014,Z1356,Z1356⟩,⟨Z2378,(R (R Z6887 u70 70) u88 88),Z2378,Z2378⟩,⟨Z3213,(R Z7553 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R Z718 u70 70),(R Z4945 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1534,(R Z6218 u82 82),Z1534,Z1534⟩,⟨(R u49 Z2550 49),(R Z7043 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z5352 u32 32) u96 96),Z989,Z989⟩,⟨Z2015,(R Z6593 u118 118),Z2015,Z2015⟩,⟨Z2872,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4082 u76 76) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1183,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1183,Z1183⟩,⟨(R u108 Z2223 108),Z6792,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),(R Z7398 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4788 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,(R Z6060 u70 70),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7586 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7092 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,(R Z7710 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1051,Z5402,Z1051,Z1051⟩,⟨Z2112,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2112,Z2112⟩,⟨(R u49 Z2927 49),(R Z7229 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z377 u40 40),Z4310,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1273,(R (R Z5742 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2318,Z6814,Z2318,Z2318⟩,⟨Z3112,(R Z7493 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4854 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6124,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6968 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),Z5084,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1771,(R Z6368 u88 88),Z1771,Z1771⟩,⟨Z2670,(R Z7116 u118 118),Z2670,Z2670⟩,⟨Z3521,(R (R Z7751 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3859,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1083,(R (R Z5459 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2145,Z6732,Z2145,Z2145⟩,⟨(R u26 Z2981 26),(R Z7254 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4538 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1296 26),Z5866,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2355,(R Z6846 u118 118),Z2355,Z2355⟩,⟨(R u127 Z3154 127),(R Z7521 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R (R (R Z4910 u32 32) u76 76) u96 96),Z688,Z688⟩,⟨Z1493,(R Z6176 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩,⟨⟨Z940,Z5186,Z940,Z940⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6444 u118 118),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z7795,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7817 u118 118),(R u1 Z12 1)⟩,⟨Z951,(R (R Z5211 u32 32) u96 96),Z951,Z951⟩,⟨Z1871,Z6456,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3864,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1089,Z5484,Z1089,Z1089⟩,⟨Z2156,Z6737,Z2156,Z2156⟩,⟨Z3002,(R Z7261 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4543 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1301 26),Z5960,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2360,Z6862,Z2360,Z2360⟩,⟨(R u127 Z3166 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R Z4917 u76 76),Z693,Z693⟩,⟨Z1499,(R Z6188 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z7649,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z35,Z35⟩,⟨Z977,Z5288,Z977,Z977⟩,⟨(R u38 Z1934 38),(R Z6564 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2837 127),(R Z7180 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z4000,Z261,Z261⟩,⟨Z1154,(R (R Z5658 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u108 Z2177 108),(R Z6755 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),Z7334,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4761,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1370,(R Z6030 u70 70),Z1370,Z1370⟩,⟨Z2387,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2387,Z2387⟩,⟨(R Z3224 u118 118),(R (R Z7566 u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6230 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7051 u82 82) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3436,(R Z7687 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,(R (R Z5368 u32 32) u96 96),Z1006,Z1006⟩,⟨(R Z2028 u104 104),(R (R Z6603 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u40 40),(R Z7215 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4104 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R (R Z5730 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u108 Z2274 108),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3097 u44 44),(R (R Z7427 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z568,Z4795,Z568,Z568⟩,⟨Z1403,(R Z6080 u70 70),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6946 u70 70) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7596,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5029 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6296 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z7097,Z2645,Z2645⟩,⟨Z3491,Z7722,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z152,Z3800,Z152,Z152⟩,⟨Z1070,Z5411,Z1070,Z1070⟩,⟨Z2125,Z6690,Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4460,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R Z1283 u90 90),(R (R Z5747 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,Z6820,Z2338,Z2338⟩,⟨(R u108 Z3117 108),(R Z7501 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z643,(R Z4861 u100 100),Z643,Z643⟩,⟨Z1470,Z6138,Z1470,Z1470⟩,⟨(R u49 Z2517 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3270 63),Z7631,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5140 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1789,(R (R Z6394 u88 88) u118 118),Z1789,Z1789⟩,⟨Z2682,Z7125,Z2682,Z2682⟩,⟨Z3545,(R Z7764 u118 118),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R Z7822 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z964,Z5254,Z964,Z964⟩,⟨Z1911,(R (R Z6466 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u38 Z2756 38),(R (R Z7157 u40 40) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1093,(R (R Z5600 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u108 Z2164 108),(R (R Z6741 u40 40) u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3012,(R (R Z7270 u82 82) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4550 u32 32) u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1305 26),Z5970,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2364,(R (R Z6868 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3199,(R Z7542 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z697,(R (R (R Z4926 u32 32) u76 76) u96 96),Z697,Z697⟩,⟨(R u26 Z1507 26),(R Z6198 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2543 49),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7657,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5303,Z982,Z982⟩,⟨(R u38 Z1944 38),Z6572,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2847 127),(R (R Z7188 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4044,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1171,(R (R Z5662 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2181,(R Z6761 u82 82),Z2181,Z2181⟩,⟨(R u127 Z3056 127),Z7369,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4768,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1381,(R Z6042 u70 70),Z1381,Z1381⟩,⟨(R Z2396 u102 102),(R Z6900 u70 70),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3228 u118 118),(R (R Z7571 u40 40) u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4988 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6244,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7082 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z7691,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5372 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2099,(R (R Z6631 u40 40) u104 104),Z2099,Z2099⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4148 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1201,(R (R Z5735 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6805 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3105 108),Z7460,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z586,(R (R Z4827 u32 32) u96 96),Z586,Z586⟩,⟨(R u26 Z1410 26),(R Z6100 u70 70),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2477 u44 44),(R (R Z6951 u70 70) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),Z7604,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,(R Z5054 u76 76),Z758,Z758⟩,⟨Z1758,Z6316,Z1758,Z1758⟩,⟨Z2656,(R Z7105 u118 118),Z2656,Z2656⟩,⟨Z3500,(R Z7739 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨Z1075,(R (R Z5432 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2134,(R Z6712 u118 118),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R Z7244 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R (R (R Z4515 u32 32) u96 96) u100 100),Z406,Z406⟩,⟨(R u26 Z1289 26),(R (R Z5751 u32 32) u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2347,Z6829,Z2347,Z2347⟩,⟨(R u63 Z3126 63),(R Z7509 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4894,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,Z6148,Z1479,Z1479⟩,⟨(R u113 Z2526 113),(R (R (R Z6985 u40 40) u70 70) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z7635,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5144 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),Z6410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2691,Z7129,Z2691,Z2691⟩,⟨Z3572,(R (R Z7769 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R (R Z7831 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5262 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1920 u102 102),Z6532,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2769 38),(R Z7168 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5604 u32 32) u96 96),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2168,Z6747,Z2168,Z2168⟩,⟨(R Z3016 u90 90),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4733 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1312 26),Z5996,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u38 Z2368 38),Z6882,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3203,(R (R (R Z7549 u40 40) u88 88) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z709,(R (R (R Z4941 u32 32) u76 76) u96 96),Z709,Z709⟩,⟨(R u26 Z1518 26),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2547 49),(R Z7040 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z7666,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R Z5316 u32 32) u96 96),Z986,Z986⟩,⟨(R Z1998 u40 40),Z6580,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,(R (R Z7203 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z5712 u32 32) u96 96) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z6772 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4781,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R Z6052 u70 70),Z1390,Z1390⟩,⟨Z2401,(R (R Z6904 u70 70) u82 82),Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z7577,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6264,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R (R Z7698 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z5394,Z1023,Z1023⟩,⟨Z2108,(R (R Z6644 u40 40) u104 104),Z2108,Z2108⟩,⟨Z2912,(R Z7226 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z365,(R (R Z4272 u32 32) u96 96),Z365,Z365⟩,⟨(R Z1208 u32 32),(R (R Z5739 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,Z6810,Z2295,Z2295⟩,⟨(R u108 Z3109 108),(R Z7489 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4851 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6116 u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2493 108),(R (R Z6958 u70 70) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3260 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5077 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1762 u100 100),(R Z6352 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2666,(R (R Z7111 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3514,(R Z7746 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z167,Z3832,Z167,Z167⟩,⟨Z1080,(R (R Z5456 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2142,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2142,Z2142⟩,⟨Z2968,(R Z7248 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4530 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1293 26),(R Z5786 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2351,Z6838,Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R (R (R Z7515 u40 40) u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4905 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u96 96),Z7640,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z917,(R Z5150 u100 100),Z917,Z917⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨(R Z2698 u100 100),Z7134,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3579,(R (R Z7781 u40 40) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7852 u118 118),(R u65 Z30 65)⟩,⟨Z973,(R (R Z5266 u32 32) u96 96),Z973,Z973⟩,⟨(R u38 Z1930 38),(R (R Z6543 u40 40) u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2814 63),(R Z7172 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z250,Z3886,Z250,Z250⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z5614 u100 100),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2173 108),(R Z6751 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3024 63),(R Z7291 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z503,(R Z4744 u76 76),Z503,Z503⟩,⟨Z1362,(R Z6022 u118 118),Z1362,Z1362⟩,⟨Z2380,(R Z6888 u70 70),Z2380,Z2380⟩,⟨Z3215,(R Z7556 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z719 u70 70),(R Z4946 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1535,(R Z6220 u82 82),Z1535,Z1535⟩,⟨(R u49 Z2551 49),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R (R Z7672 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R (R Z5363 u32 32) u96 96) u100 100),Z990,Z990⟩,⟨Z2016,(R Z6594 u118 118),Z2016,Z2016⟩,⟨Z2874,(R (R Z7211 u82 82) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4084 u76 76) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1185,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1185,Z1185⟩,⟨(R u108 Z2224 108),(R Z6793 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3093,(R Z7400 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4789 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1396 26),(R Z6064 u70 70),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7587,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z7714 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1052,Z5405,Z1052,Z1052⟩,⟨Z2113,Z6660,Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R Z7230 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z378 u40 40),Z4312,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1274,(R (R Z5743 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2319,Z6815,Z2319,Z2319⟩,⟨(R u108 Z3113 108),(R (R (R Z7494 u40 40) u88 88) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4855 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1447,Z6128,Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R Z6972 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5091 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1772,(R Z6370 u88 88),Z1772,Z1772⟩,⟨Z2671,Z7117,Z2671,Z2671⟩,⟨Z3524,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3860,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1085,(R (R Z5460 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2146,Z6733,Z2146,Z2146⟩,⟨(R u26 Z2984 26),(R (R Z7255 u82 82) u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4539 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1297 26),Z5890,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u38 Z2356 38),Z6847,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3162 127),(R Z7523 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R (R Z4911 u76 76) u100 100),Z689,Z689⟩,⟨Z1494,(R (R Z6178 u82 82) u88 88),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7644,Z3320,Z3320⟩⟩,⟨⟨Z941,Z5190,Z941,Z941⟩,⟨(R (R Z1840 u40 40) u44 44),Z6446,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z7142,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R (R Z7797 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7819 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z952,Z5218,Z952,Z952⟩,⟨(R u38 Z1873 38),Z6458,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2744 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨Z1090,Z5486,Z1090,Z1090⟩,⟨(R Z2159 u44 44),Z6738,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3003,(R Z7262 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4544 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1302 26),(R Z5962 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2361,(R (R Z6863 u40 40) u104 104),Z2361,Z2361⟩,⟨Z3175,(R Z7530 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z694,(R Z4918 u76 76),Z694,Z694⟩,⟨Z1500,(R Z6192 u82 82),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7650 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z5295,Z978,Z978⟩,⟨(R u38 Z1941 38),Z6566,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4006 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1155,(R (R Z5659 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u108 Z2178 108),(R Z6756 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4764,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1371,(R (R Z6034 u70 70) u82 82),Z1371,Z1371⟩,⟨Z2390,(R Z6897 u70 70),Z2390,Z2390⟩,⟨(R Z3225 u118 118),Z7567,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4964 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6232 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2594,(R Z7052 u82 82),Z2594,Z2594⟩,⟨Z3437,Z7688,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z5369 u32 32) u96 96),Z1016,Z1016⟩,⟨Z2083,(R (R Z6604 u40 40) u104 104),Z2083,Z2083⟩,⟨(R Z2884 u40 40),(R Z7216 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4112 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1194,(R (R Z5731 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u108 Z2280 108),(R Z6800 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3099,(R (R Z7437 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z573,Z4796,Z573,Z573⟩,⟨Z1404,(R (R Z6094 u70 70) u118 118),Z1404,Z1404⟩,⟨Z2454,(R (R Z6947 u70 70) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z7597,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5037 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,Z6298,Z1712,Z1712⟩,⟨Z2647,Z7098,Z2647,Z2647⟩,⟨Z3495,(R Z7728 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨Z1071,Z5414,Z1071,Z1071⟩,⟨Z2130,(R Z6696 u118 118),Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z7237 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R Z4470 u32 32) u96 96),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R (R Z5748 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R (R Z6822 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3119,(R Z7502 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z645 79),(R Z4866 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z6140,Z1471,Z1471⟩,⟨(R u49 Z2522 49),(R Z6981 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3272 63),(R Z7632 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5141 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z6400 u88 88),Z1809,Z1809⟩,⟨Z2684,(R Z7126 u118 118),Z2684,Z2684⟩,⟨Z3547,Z7765,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u65 Z22 65)⟩,⟨Z965,(R (R (R Z5258 u32 32) u96 96) u100 100),Z965,Z965⟩,⟨Z1913,(R Z6486 u118 118),Z1913,Z1913⟩,⟨(R u38 Z2763 38),Z7159,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1094,(R (R Z5601 u32 32) u96 96),Z1094,Z1094⟩,⟨(R u108 Z2165 108),Z6744,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3013 u90 90),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4552 u32 32) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1306 26),Z5978,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u38 Z2365 38),Z6878,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3200,(R Z7545 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4929 u76 76),Z703,Z703⟩,⟨Z1509,(R Z6200 u82 82),Z1509,Z1509⟩,⟨(R u49 Z2544 49),(R (R Z7032 u70 70) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7659,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,Z5306,Z983,Z983⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6574 u40 40) u104 104),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2849 127),(R Z7190 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z268,(R Z4060 u76 76),Z268,Z268⟩,⟨Z1174,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1174,Z1174⟩,⟨Z2182,(R (R Z6762 u82 82) u118 118),Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4773 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,(R (R Z6046 u70 70) u88 88),Z1382,Z1382⟩,⟨Z2397,(R (R Z6901 u70 70) u82 82),Z2397,Z2397⟩,⟨(R Z3229 u118 118),Z7574,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6248,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),(R Z7083 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,Z7694,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R Z5379 u100 100),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2104,(R (R Z6639 u40 40) u104 104),Z2104,Z2104⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7223 u82 82),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z353,Z4190,Z353,Z353⟩,⟨(R Z1203 u32 32),(R (R Z5736 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6806,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3106,(R Z7466 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z587 u44 44),Z4836,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1414,(R Z6102 u82 82),Z1414,Z1414⟩,⟨(R Z2478 u40 40),(R (R (R (R Z6952 u40 40) u70 70) u88 88) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),Z7609,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5055 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6344 u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2661,Z7106,Z2661,Z2661⟩,⟨Z3501,Z7740,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨Z2135,(R Z6713 u70 70),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z7245 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1290 26),(R (R Z5752 u32 32) u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2348,Z6830,Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4897,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,Z6156,Z1480,Z1480⟩,⟨(R u113 Z2527 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R Z7636 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5145 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z6414,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2694 u100 100),(R (R Z7130 u40 40) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3574,(R (R Z7776 u40 40) u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u65 Z27 65)⟩,⟨Z970,(R (R Z5263 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1922 u102 102),Z6536,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2773 38),Z7169,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z5605 u32 32) u96 96),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2169,(R Z6748 u82 82),Z2169,Z2169⟩,⟨(R Z3017 u90 90),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4734 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1314 26),Z5998,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2375,(R Z6883 u118 118),Z2375,Z2375⟩,⟨Z3209,(R (R (R (R Z7550 u40 40) u88 88) u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z713,(R (R Z4942 u76 76) u100 100),Z713,Z713⟩,⟨(R u26 Z1519 26),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2548 49),(R Z7041 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R (R Z7669 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,Z5326,Z987,Z987⟩,⟨(R Z2001 u40 40),Z6586,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z7204 u82 82) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5713 u32 32) u96 96) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),Z6778,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4782,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,(R Z6054 u70 70),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6905 u70 70) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6266 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7089 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7702,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,Z5396,Z1046,Z1046⟩,⟨Z2109,(R (R (R Z6646 u40 40) u104 104) u118 118),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R Z7227 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4302,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1235,(R (R Z5740 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2300,(R (R Z6811 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3110,(R Z7490 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4852 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6118,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2499 108),(R Z6959 u70 70),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3261 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5078 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z6356 u88 88),Z1765,Z1765⟩,⟨Z2667,Z7112,Z2667,Z2667⟩,⟨Z3517,(R (R Z7748 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,⟨Z1081,(R (R Z5457 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2143,(R (R Z6729 u70 70) u118 118),Z2143,Z2143⟩,⟨Z2977,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4532 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1294 26),Z5835,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2352,Z6839,Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z7518 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4906 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,(R Z6172 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z6997 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7641 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z922,Z5175,Z922,Z922⟩,⟨Z1828,Z6438,Z1828,Z1828⟩,⟨(R Z2699 u100 100),(R Z7135 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3589,Z7793,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R (R Z5267 u32 32) u96 96),Z974,Z974⟩,⟨(R u38 Z1931 38),(R (R Z6544 u40 40) u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2815 63),(R Z7173 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z251 38),(R Z3976 u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R u108 Z2174 108),(R Z6752 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3025 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4749 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,(R Z6024 u118 118),Z1364,Z1364⟩,⟨Z2381,(R Z6890 u70 70),Z2381,Z2381⟩,⟨Z3216,(R (R Z7562 u88 88) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R Z721 u70 70),(R Z4949 u76 76),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1536,(R Z6222 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z7047 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3432,Z7677,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z994,(R (R Z5365 u32 32) u96 96),Z994,Z994⟩,⟨(R Z2024 u104 104),(R Z6596 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2877,(R (R Z7212 u82 82) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z331 79),(R Z4092 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1186,(R (R Z5725 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2241,(R Z6794 u88 88),Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R (R (R Z7404 u40 40) u88 88) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4792,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1397 26),(R Z6068 u70 70),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7588,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6288 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7094 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R (R Z7715 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1053,Z5407,Z1053,Z1053⟩,⟨Z2115,(R Z6668 u118 118),Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4326 u32 32) u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1277,(R (R Z5744 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2326,Z6817,Z2326,Z2326⟩,⟨(R u108 Z3114 108),(R Z7497 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4856 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,Z6132,Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R Z6973 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),Z7619,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5116 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1783,(R (R (R Z6374 u40 40) u88 88) u104 104),Z1783,Z1783⟩,⟨Z2673,Z7118,Z2673,Z2673⟩,⟨Z3525,(R (R Z7753 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3861,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1086,(R (R Z5461 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2153,(R Z6734 u88 88),Z2153,Z2153⟩,⟨Z2992,(R Z7256 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4540 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1298 26),Z5918,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u38 Z2357 38),(R (R Z6849 u40 40) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3163 127),(R (R (R Z7524 u40 40) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R Z4913 u76 76),Z690,Z690⟩,⟨Z1495,(R Z6182 u82 82),Z1495,Z1495⟩,⟨(R u113 Z2535 113),(R Z7012 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R (R Z7645 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z948,(R (R Z5197 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1842 u44 44),Z6448,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2719 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30516 ok30516)
