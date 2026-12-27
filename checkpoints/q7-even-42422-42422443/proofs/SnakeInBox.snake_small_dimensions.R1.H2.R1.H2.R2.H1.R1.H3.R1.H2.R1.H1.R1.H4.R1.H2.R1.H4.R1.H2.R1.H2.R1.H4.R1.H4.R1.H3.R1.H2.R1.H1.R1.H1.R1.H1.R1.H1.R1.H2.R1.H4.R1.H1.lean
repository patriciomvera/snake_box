import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 188431) (lf 102259682131992) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 113257214492724) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020816129425608) (lf 114360618450986) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 90068884532266470469812234) (lf 85767007666204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418129) (lf 116555749425228) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 134155988795496) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 1008922871206674467) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460931489812) (lf 819747496258879528) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1540295949585793046) (lf 8560181037701221892104) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16846250171) (lf 8117513262709334491216) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 8265042144118633463824) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 8043735273822407524396) (lf 581699) (lf 581699)) (node (lf 140752589553824) (lf 103364025614356) (lf 140752589553824) (lf 140752589553824)) (lf 3326221))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 6509830169) (lf 954876376337989656) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 900819986133090358) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 129754318340146) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 107212852920344) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 7600959364060951412764) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026200147) (lf 1117005965339525198) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662549) (lf 8117450201319434911804) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233932) (lf 954842291477086224) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16644489384) (lf 981877083783921704) (lf 16644489384) (lf 16644489384)) (node (lf 121510733439179) (lf 8117234002149041668108) (lf 121510733439179) (lf 121510733439179)) (lf 16443482301)) (node (node (lf 10537361547) (lf 1116971880479064080) (lf 10537361547) (lf 10537361547)) (node (lf 954873085387358340) (lf 8264961095818015064110) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 15302230148) (lf 756690504405811228) (lf 15302230148) (lf 15302230148)) (node (lf 44535523139655) (lf 1116994970222952506) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906676909) (lf 120959433146436) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 1008913530189774888) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 9150512887853136592924) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8707773037675025088580) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 8043537100045640073232) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 963862686750916648) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 97865930522636) (lf 51133398294605) (lf 51133398294605)) (lf 2105591)) (node (node (lf 85835946946058649289785356) (lf 92364077334552) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 8265096203806836424750) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 115458653700116) (lf 1876165) (lf 1876165)) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3195245) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 7895981168451274506268) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071970524325265550) (lf 8265096218100487585864) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 70926084186217) (lf 1704016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723143) (lf 109956263641155) (lf 5301723143) (lf 5301723143)) (node (lf 102816619585683) (lf 7822194198753371848744) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 127552476479496) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283625) (lf 8707908145663846449220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 116558232961156) (lf 7822203192758487072784) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094074925) (lf 7379535393577343860780) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 8117504218126684389388) (lf 15101304989) (lf 15101304989)) (lf 3162371)) (node (node (lf 121508719763613) (lf 837765192095219736) (lf 121508719763613) (lf 121508719763613)) (node (lf 44535120437257) (lf 1116994970222805044) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 114360350015526) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 1319055) (lf 109956263641112) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 1008922871206674484) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117020815994978472) (lf 129753781469226) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 102815948431499) (lf 1008892084880834588) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 117655261069388) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 108863597101106) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 981902379597906006) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1396146124410372118) (lf 8264979106917989695528) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 118211594469526) (lf 8117504215927661133832) (lf 118211594469526) (lf 118211594469526)) (node (lf 16846332093) (lf 134154378182736) (lf 16846332093) (lf 16846332093))) (node (node (lf 1261021641035644936) (lf 963849490866470928) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1630403) (lf 8265123224305089069100) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 114359142055956) (lf 942187) (lf 942187)) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 10805813393) (lf 1008922871206674456) (lf 10805813393) (lf 10805813393)) (node (lf 59928820162629) (lf 1008906378532192310) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 114361826410556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740152582155) (lf 5100822552) (lf 24740152582155) (lf 24740152582155)) (node (lf 11068532865973856059404) (lf 9150485866255372320796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120410953392339) (lf 981901274516242516) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443547861) (lf 114361826410556) (lf 16443547861) (lf 16443547861))) (node (node (lf 1812111379) (lf 6346382602065745772560) (lf 1812111379) (lf 1812111379)) (node (lf 2031784) (lf 7822347321140702724136) (lf 2031784) (lf 2031784)) (node (lf 121510733373595) (lf 93467883945996) (lf 121510733373595) (lf 121510733373595)) (lf 1153058959936684220)) (node (node (lf 14698111123) (lf 85765396856856) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 837765195719196718) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 107762072190996) (lf 7852630117) (lf 7852630117)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 9150566947541339553850) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 115462009143366) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049477) (lf 954858784151855150) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 9150539909450900865052) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 81372987424776) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 8707800059272789360708) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029715) (lf 6420241635954756255760) (lf 29138736029715) (lf 29138736029715)) (node (lf 846779546229620890) (lf 1008898683024703528) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555767837) (lf 8707709956493916209164) (lf 53332555767837) (lf 53332555767837)) (lf 2023663)) (node (node (lf 85837127663780156267462668) (lf 92366493253656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7896134315035445444742) (lf 1008901981559586862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 127553281785876) (lf 6912794663) (lf 6912794663)) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749927) (lf 9150359765465805717532) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 981894677446475848) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323242088) (lf 134154378182736) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 1117002671837872200) (lf 11745239183) (lf 11745239183)) (node (lf 102266796662930) (lf 783718699239850024) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510330671253) (lf 103363220307976) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284712) (lf 114362497499206) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910035) (lf 79169937899536) (lf 1677910035) (lf 1677910035)) (node (lf 103916399599773) (lf 7822320301741961707564) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313297) (lf 120955675049996) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 121508719730829) (lf 1008901980485435416) (lf 121508719730829) (lf 121508719730829)) (node (lf 128106595147973) (lf 109958679560244) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 134151559610406) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 87971266216078) (lf 109958679560216) (lf 87971266216078) (lf 87971266216078)) (node (lf 8634058124478159274122) (lf 117655261069364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 8117504234619358806058) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 819740899189112860) (lf 129205167022219) (lf 129205167022219)) (node (lf 123709085524113) (lf 123152819290188) (lf 123709085524113) (lf 123709085524113)) (node (lf 16309182643) (lf 9002947954557074407474) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 123158389456992) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388631) (lf 7822320299542938452008) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 127552476479496) (lf 1794139) (lf 1794139)) (node (lf 17248985325) (lf 134154512400466) (lf 17248985325) (lf 17248985325))) (node (node (lf 1946378259) (lf 1116971880478769168) (lf 1946378259) (lf 1946378259)) (node (lf 46734412161093) (lf 1116987273641852972) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 127553281785876) (lf 1990885) (lf 1990885)) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 123152819290136) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 900822185156345914) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 127555966140476) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42334217707533) (lf 900827138327379996) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906218155) (lf 981870486714155036) (lf 15906218155) (lf 15906218155)) (node (lf 120410819158163) (lf 1008926170815397978) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 129754989428796) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 7379400270195359711248) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 9150512894450206359592) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 107761535320076) (lf 990912328639266970) (lf 990912328639266970)) (lf 1056891)) (node (node (lf 8043618171440365453450) (lf 927827290380009496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 954858784151928878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 9002893894868871446548) (lf 16443580645) (lf 16443580645)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 6420241642551826022428) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 981894675969966152) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 129755660517446) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907278172292) (lf 116553870114851) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130853629149326) (lf 1008892085954936860) (lf 130853629149326) (lf 130853629149326)) (node (lf 51132995510293) (lf 93467615510536) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 9002956971651933814852) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 29139004465157) (lf 774698305845559312) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126002723126591642) (lf 8264925065921484406828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890978005) (lf 8117450174931155845132) (lf 123709890978005) (lf 123709890978005)) (lf 8658034785)) (node (node (lf 121506572230805) (lf 94563100622872) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 981884780365135924) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9003001981259928535060) (lf 15638257831) (lf 15638257831)) (lf 3162419))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1908905) (lf 783712102170083356) (lf 1908905) (lf 1908905)) (node (lf 62128917192783) (lf 954876376337989708) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132188991568) (lf 1802332) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222791) (lf 117660831105100) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322962) (lf 900812289283096616) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 990909030104334484) (lf 7748515291257270468616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 134153707094086) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1008885487811067920) (lf 3691175955) (lf 3691175955)) (node (lf 103916332482716) (lf 954857684640301100) (lf 103916332482716) (lf 103916332482716)) (node (lf 12987084341976316379168) (lf 8707854071681992327180) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 113254932578328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 936859236700815496) (lf 117653516156980) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108807751456828358694338600) (lf 111061815083046) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 270365) (lf 119852807847960) (lf 270365) (lf 270365)) (node (lf 44535388921869) (lf 1117012562409111604) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846266603) (lf 115460666966066) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 878294295977984016) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204810) (lf 7822257242551085383708) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1008921229322158224) (lf 954876378217087054) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724918087124272316500) (lf 134152364916786) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 114909770817673) (lf 79168327057424) (lf 114909770817673) (lf 114909770817673)) (node (lf 16577388695) (lf 9150485872852442087464) (lf 16577388695) (lf 16577388695)) (node (lf 67626072694811) (lf 81373255860236) (lf 67626072694811) (lf 67626072694811)) (node (lf 17248919741) (lf 129757136912476) (lf 17248919741) (lf 17248919741))) (node (node (lf 6107127827) (lf 8265096187314162008080) (lf 6107127827) (lf 6107127827)) (node (lf 97926681115941660810297348) (lf 954858784151732270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 97866467393556) (lf 1990891) (lf 1990891)) (lf 3490073))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 15369347241) (lf 6420223628153316507676) (lf 15369347241) (lf 15369347241)) (node (lf 59929625468941) (lf 954865381221695546) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749316948012) (lf 111063828348996) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 81000834017453136196747268) (lf 954848888547205148) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906349229) (lf 7822347314543632957468) (lf 15906349229) (lf 15906349229)) (node (lf 8043744303020015894674) (lf 7453115184498247565320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 8560181070686570725444) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 6420223621556246741008) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446215706) (lf 954855487496159272) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1810525) (lf 1146892) (lf 1810525) (lf 1810525)) (lf 1007727)) (node (node (lf 33537050976269) (lf 1008892084880637976) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 7822347324439237607470) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 8707773011286746021908) (lf 15906676933) (lf 15906676933)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 7379472334386467536924) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071971074416656582) (lf 7822347338732888768584) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040714415) (lf 120959835799626) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 123151745310772) (lf 1140973575) (lf 1140973575)) (node (lf 32439284441139) (lf 6715389554328785485864) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262509764628) (lf 108860778528776) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756607080) (lf 134153572876356) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 117108525670547) (lf 774698308261478416) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 981879282806980652) (lf 4094124061) (lf 4094124061)) (node (lf 121510733455517) (lf 111060070252556) (lf 121510733455517) (lf 121510733455517)) (lf 1056865)) (node (node (lf 88521223348365) (lf 1008900880973791256) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874311) (lf 954865381221548084) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 103365233573926) (lf 16577781927) (lf 16577781927)) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3309941) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438613270539) (lf 783712104586002460) (lf 32438613270539) (lf 32438613270539)) (node (lf 62127843418185) (lf 1117005965339246668) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 127558113624156) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 136352529055820) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 981877083783725096) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 8707745983091911983112) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 115462277578826) (lf 2056379) (lf 2056379))) (node (node (lf 12282159239) (lf 7822239221555506102288) (lf 12282159239) (lf 12282159239)) (node (lf 175930450870304) (lf 1116987273641558060) (lf 175930450870304) (lf 175930450870304)) (node (lf 140752589652176) (lf 91269397528596) (lf 140752589652176) (lf 140752589652176)) (lf 3293449)) (node (node (lf 270359) (lf 7516618776) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 136347495530548) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 103365502009386) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 1288047087359016974) (lf 954865381221548056) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 129207314800843) (lf 1117005965339246644) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 1392682) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 900812294115631236) (lf 3506553) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 102816082665643) (lf 927827290380206108) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192777) (lf 1117009263874179148) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846332147) (lf 134156257230956) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 1008922871206674499) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 819747498674798632) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 111059801817096) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 120960238452816) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330320810210796666888) (lf 900799097828081680) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 614467) (lf 8265096202707324796972) (lf 614467) (lf 614467)) (node (lf 876645) (lf 107762072190996) (lf 876645) (lf 876645)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (node (lf 270353) (lf 1008919572671741976) (lf 270353) (lf 270353)) (node (lf 51132458688525) (lf 7822320307239519846454) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 107764756545596) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 94560953065496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7822320292945868685340) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033483997203) (lf 8265105231896812109908) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712114405) (lf 8707746011679214305340) (lf 16712114405) (lf 16712114405))) (node (node (lf 936836693155233928) (lf 1008885487810838544) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2031798) (lf 1008898681950797864) (lf 2031798) (lf 2031798)) (node (lf 138003542139091) (lf 8707529812508821061644) (lf 138003542139091) (lf 138003542139091)) (lf 15906611389)) (node (node (lf 12550643867) (lf 756690501989793816) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 7379535394676855488558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 7453367392674450538516) (lf 7315726437) (lf 7315726437)) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 7600815248872875294748) (lf 1368103) (lf 1368103)) (node (lf 12322785372643846045710) (lf 8265096210403906191418) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 130307833233580) (lf 127556503011396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321394720901) (lf 107213658914856) (lf 86321394720901) (lf 86321394720901)) (node (lf 1360147563759878158) (lf 8043735265026314502172) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 51132995625029) (lf 7231790284410349322248) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 114362363281476) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 8264898028930557345808) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 8265123222106065813544) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 7231970430594467725324) (lf 51133398294557) (lf 51133398294557)) (lf 2105583)) (node (node (lf 85837127537679366701088780) (lf 954855485616750616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007486173319) (lf 954858786031042606) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274567) (lf 8117513229723985657876) (lf 7047274567) (lf 7047274567)) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3244397) (lf 22541666164741) (lf 22541666164741)) (node (lf 1333122667058085896) (lf 8043555121041219354652) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1712209) (lf 954873079682203720) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 120960238452816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 109964249628744) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 8264916056523206393896) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 129751499767816) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 9003056050843736145988) (lf 17249018101) (lf 17249018101))) (node (node (lf 954848892909928580) (lf 8264925050528321617936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 837764093791649836) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 8707800028486463782924) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 103914386137229) (lf 900815587817930776) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 109956263641140) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243881) (lf 1359910) (lf 62129454243881) (lf 62129454243881)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 1269911) (lf 927851479636181016) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 116555749425204) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 134151828045866) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (node (lf 129205167038635) (lf 85769423585308) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573321) (lf 1117010363385823308) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880243) (lf 111062620389426) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512712200) (lf 117660831318102) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1396180759362289686) (lf 837761897184313384) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 135254360342678) (lf 8560226073697495678984) (lf 135254360342678) (lf 135254360342678)) (node (lf 16846266589) (lf 120960372670546) (lf 16846266589) (lf 16846266589))) (node (node (lf 1261025489527685128) (lf 981863889644388368) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1663171) (lf 981879284283686956) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 115458653700116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 116555749425176) (lf 15100813469) (lf 15100813469)) (node (lf 44535388872717) (lf 100063074943030) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 115461338054716) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 119859854393368) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351139265865949196) (lf 927827290380402716) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 133605092925651) (lf 1008922872280514644) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004498644) (lf 8707800054874742849596) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 6420169578360718196752) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 8043708250025619996712) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 93467883945996) (lf 138003407855819) (lf 138003407855819)) (lf 1153058959399813308)) (node (node (lf 12550627467) (lf 837755296490422296) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 900815588086579246) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 8117450179329202356244) (lf 7315693637) (lf 7315693637)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 8264898035527627112476) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967755) (lf 927851479636213832) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 1622086) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 107214061568046) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 8265105201110486532124) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 8117233999950018412552) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 115461874925636) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 774698304234946576) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126003273486450858) (lf 9150593959243499175976) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555702301) (lf 7453367388276404027404) (lf 53332555702301) (lf 53332555702301)) (lf 140754267586798)) (node (node (lf 85837127663781805736230924) (lf 1116985074618007576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486430125394151096454) (lf 1116988373153480750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 129752305074196) (lf 16040927463) (lf 16040927463)) (lf 3359023))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 783712100559470620) (lf 11342766217) (lf 11342766217)) (node (lf 44535523155985) (lf 1008916275210747976) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 1720402) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892722831) (lf 113262784528460) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 7822203205952626606120) (lf 133053390700723) (lf 133053390700723)) (node (lf 134705007206549) (lf 7305793433487435923464) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 8560226107782356140102) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 927820693310439440) (lf 1677910023) (lf 1677910023)) (node (lf 12685107373) (lf 8265042159511796252716) (lf 12685107373) (lf 12685107373)) (node (lf 1585337444088905808) (lf 127552744914956) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 95665028186136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128107132035271) (lf 1117002666804314164) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 7748515307749944885286) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 113254932774936) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 1117010363385823284) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255266859) (lf 103366038880306) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 837765199746654346) (lf 7822239228152575868956) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123159329751240) (lf 1117015860944044108) (lf 123159329751240) (lf 123159329751240)) (node (lf 9224480056519836713138) (lf 115460666966066) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 1117015865977405536) (lf 88520417976457) (lf 88520417976457)) (node (lf 16577388723) (lf 8043681228427855724584) (lf 16577388723) (lf 16577388723)) (node (lf 51133398278219) (lf 129751499767816) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248985309) (lf 8560280157574954451026) (lf 17248985309) (lf 17248985309))) (node (node (lf 3959660571) (lf 7822347307946563190800) (lf 3959660571) (lf 3959660571)) (node (lf 42336097181701) (lf 837765192095268910) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 129752305074196) (lf 1876163) (lf 1876163)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 1117015860944044056) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 7822320309438543102010) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 129754989428796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 85767007526940) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460059277) (lf 1008892084881031196) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092909203) (lf 1117015860944175200) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896983) (lf 134153036005436) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 702640711807500304) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949035) (lf 7896161319033439420456) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126020867820241050) (lf 108861046964236) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1056887)) (node (node (lf 1286173) (lf 954848888546885656) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 1008901980485681198) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 7674755343157132083220) (lf 15638241477) (lf 15638241477)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 774704901304713244) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967695) (lf 1008916274136842312) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943791) (lf 134153707094086) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523460) (lf 116553870237748) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130853629116558) (lf 9150593952646429409308) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327672045589) (lf 97865662087176) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623476) (lf 120959433146436) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 46732801187861) (lf 7822194185559232315408) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 837764092583641132) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 8707745985290935238668) (lf 15101305051) (lf 15101305051)) (lf 1056889)) (node (node (lf 103914386186381) (lf 954857684640038936) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 1008906378532012084) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 9003056024455457079316) (lf 16040911047) (lf 16040911047)) (lf 3227955))) (node (node (node (lf 79791760605869320014209028) (lf 3539313) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15637749897) (lf 7822203199355556839452) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412305) (lf 963883575726948428) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 1900648) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 119859854393420) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 92364077432872) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364884) (lf 107761266884616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 114362765934666) (lf 2056435) (lf 2056435))) (node (node (lf 5838921751) (lf 79172353818640) (lf 5838921751) (lf 5838921751)) (node (lf 21475328032) (lf 981879282807177260) (lf 21475328032) (lf 21475328032)) (node (lf 1585337444088807456) (lf 91269397528596) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 116553870114840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044945627757707400) (lf 119852807847988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 115459861659686) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)))) (node (node (node (node (lf 873778601320824964) (lf 3408207) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 6509830173) (lf 123151745384472) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 123152819290164) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 1458226) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 107212048302096) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422538) (lf 8264979100320919928860) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123159329702032) (lf 963883577471844430) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724904574675183108148) (lf 7453367414664683094076) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 720655664502898824) (lf 837748699420622864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986125593821334) (lf 927833887450169384) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765561280206010400794) (lf 7231790286609372577804) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248788669) (lf 134155183489116) (lf 17248788669) (lf 17248788669))) (node (node (lf 6107389979) (lf 954842293356625936) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 981880382318608430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 7453331363877431509012) (lf 1925315) (lf 1925315)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 11544100996) (lf 756690502795198492) (lf 11544100996) (lf 11544100996)) (node (lf 100344237589254090412032012) (lf 963872580610654266) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 114362363281476) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000834017453136398098436) (lf 963877533110681628) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906218125) (lf 7896134290838605381660) (lf 15906218125) (lf 15906218125)) (node (lf 8929188018558074372242) (lf 76974940848136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 7674755369545411149892) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 756683905725431824) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 9150539916047970631720) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 120955675049996) (lf 53332555817045) (lf 53332555817045)) (lf 974959)) (node (node (lf 51129237020685) (lf 85769423388696) (lf 51129237020685) (lf 51129237020685)) (node (lf 118210990497927) (lf 8265069182209072152622) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941733) (lf 114359142055956) (lf 1941733) (lf 1941733)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 1035927981128999046) (lf 774704902915325980) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 936862535504150670) (lf 8265069196502723313736) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1076488969238724782) (lf 127556905664586) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3154255887) (lf 136352529055796) (lf 3154255887) (lf 3154255887)) (node (lf 63225610018867) (lf 6862963506918730334248) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510330785989) (lf 114358336749576) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554793) (lf 8560280149878373056580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670533) (lf 783705503489703952) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064504365) (lf 1008900880973856812) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853149) (lf 8117477196528920117260) (lf 14832853149) (lf 14832853149)) (lf 2105593)) (node (node (lf 121506840682645) (lf 94565516541976) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535120453641) (lf 981886979388424244) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 58827831877675) (lf 9150368772665060474908) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388905489) (lf 963886874261880908) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986896947) (lf 129757136912476) (lf 7986896947) (lf 7986896947))) (node (node (lf 9346855575561) (lf 113262784806990) (lf 9346855575561) (lf 9346855575561)) (node (lf 1387141674136125460) (lf 1008898681950601256) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 47834326425623) (lf 9002893888271801679880) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 129755928952906) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 7822257235954015617040) (lf 14429642887) (lf 14429642887)) (node (lf 21475885088) (lf 7822347323339725979692) (lf 21475885088) (lf 21475885088)) (node (lf 123709823778976) (lf 9002758786880050085908) (lf 123709823778976) (lf 123709823778976)) (lf 3326217)) (node (node (lf 270351) (lf 136347495333912) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 954876376337989684) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899561) (lf 107763548586026) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))))) (node (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 1319067) (lf 1008908577555300376) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 963886874261880884) (lf 120410416439435) (lf 120410416439435)) (node (lf 1049465172316979368) (lf 120957688315946) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 96218878664843) (lf 954848888547082268) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750363153) (lf 981902372551442508) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 7674692309255023198258) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389073414974177288) (lf 116555749425187) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 837761894768394280) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 8117477194329896861704) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846332141) (lf 127557308317776) (lf 16846332141) (lf 16846332141))) (node (node (lf 10330320810210796666888) (lf 927820693310636048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 680003) (lf 954857686519414828) (lf 680003) (lf 680003)) (node (lf 876647) (lf 108861583835156) (lf 876647) (lf 876647)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 6509830161) (lf 113257214492696) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 954863182198439990) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 108864268189756) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 94562496643096) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 8265042150715703230492) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026183699) (lf 963886876006727764) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114389) (lf 111063291478076) (lf 16712114389) (lf 16712114389))) (node (node (lf 936836693155217544) (lf 79172353589264) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16644489384) (lf 92366493548584) (lf 16644489384) (lf 16644489384)) (node (lf 121510733439131) (lf 91268860657676) (lf 121510733439131) (lf 121510733439131)) (lf 1153058959936815324)) (node (node (lf 14698127515) (lf 774704900767711256) (lf 14698127515) (lf 14698127515)) (node (lf 8412670170696942895236) (lf 7822257252446690033710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 7674728321559367811092) (lf 7852597349) (lf 7852597349)) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 7822176177757792567324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758551566) (lf 954865383100809274) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 107214061273134) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759845390) (lf 8265096193911231774748) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327672045651) (lf 7453151213295266594824) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 8117504248913009967172) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 756683909751963664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 981877085260431400) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 7453331359479384997900) (lf 51133398229021) (lf 51133398229021)) (lf 2056439)) (node (node (lf 85837127663781805736280084) (lf 981877083783626776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023044231) (lf 9150539919346505515054) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 8560235087493820203028) (lf 7047274535) (lf 7047274535)) (lf 3326251))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 22541666230281) (lf 22541666230281)) (node (lf 162734700568584) (lf 8264916049926136627228) (lf 162734700568584) (lf 162734700568584)) (node (lf 44535523156041) (lf 963880278936961096) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084186193) (lf 127557308317776) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9731956875) (lf 954873085252239432) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 774711502401011752) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 134149546344456) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114409) (lf 9003074065242245660740) (lf 16712114409) (lf 16712114409))) (node (node (lf 116558702747780) (lf 783705507516235792) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094009373) (lf 7822257251347178405932) (lf 4094009373) (lf 4094009373)) (node (lf 1008927827197329564) (lf 9002947933666353479692) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195139)) (node (node (lf 121506572181645) (lf 95662612267032) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874249) (lf 954873077803057204) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 120957419880486) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 1269903) (lf 954873077803057176) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 1117009263874179124) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976939) (lf 97867943788586) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 102816082649227) (lf 1116978477548339228) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858284177) (lf 1008926169741606988) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315731) (lf 114361155321906) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 119859854573658) (lf 79724190736521) (lf 79724190736521)) (node (lf 1396180759362191382) (lf 900812289551695912) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 135254360244374) (lf 115457848393736) (lf 135254360244374) (lf 135254360244374)) (node (lf 16846266557) (lf 127557442535506) (lf 16846266557) (lf 16846266557))) (node (node (lf 1261025489527668744) (lf 1008885487811264528) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1728707) (lf 1008900882047959084) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1212436) (lf 1892581) (lf 1892581)) (lf 3522833))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 1008923970718318616) (lf 15100813457) (lf 15100813457)) (node (lf 59929625501773) (lf 8265096208204882935862) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722712141) (lf 1540156) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 24740957921293) (lf 774704900767768604) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992683) (lf 954848888547278876) (lf 12684992683) (lf 12684992683)) (node (lf 118211795902611) (lf 1117009263874408532) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 9002947960054632546364) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 702640710196887568) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 8265069178910537269288) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 97865930522636) (lf 120410684874907) (lf 120410684874907)) (lf 1126034063100707004)) (node (node (lf 14698111115) (lf 900805692213133336) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 7822320302841473335342) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 8560172037099036901396) (lf 7852564549) (lf 7852564549)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 756690506821730332) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 954873077803089992) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 120959567364166) (lf 7584210991) (lf 7584210991))) (node (node (lf 774698310208405636) (lf 1116999921649516590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218677297294) (lf 963856089681149980) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158293) (lf 8707529810309797806088) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 8117513256112264724548) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 6862963493724590800912) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 1116985074618597416) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51132995575837) (lf 7674728317161321299980) (lf 51132995575837) (lf 51132995575837)) (lf 2105473)) (node (node (lf 86322065875085) (lf 783720896249823256) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 100060658843700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375)) (lf 3408175))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749927) (lf 6862972507520915324956) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 9150593976835685220424) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323242064) (lf 120960372670546) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 116553870311459) (lf 11745222795) (lf 11745222795)) (node (lf 133053122240658) (lf 8264925063722461151272) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470204565) (lf 7453367386077380771848) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332443) (lf 115462009143366) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691192343) (lf 954842291477315600) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 900814490990870572) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401323032608) (lf 129751768203276) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 109955995041816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107132035269) (lf 113254932774964) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 9002893904764476096550) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 116553870311448) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140427) (lf 1008926169741606964) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 107764085456946) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064430763) (lf 7379535384781250838556) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912791167120) (lf 136347495825484) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007157) (lf 120958225186866) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 136352529055856) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282290327) (lf 8265042157312772997160) (lf 12282290327) (lf 12282290327)) (node (lf 67626206978131) (lf 134149546344456) (lf 67626206978131) (lf 67626206978131)) (node (lf 17248985277) (lf 9003002015344788996178) (lf 17248985277) (lf 17248985277))) (node (node (lf 6107144219) (lf 8265069165716397735952) (lf 6107144219) (lf 6107144219)) (node (lf 97926090784102505085681668) (lf 95662612316206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 134150351650836) (lf 1925351) (lf 1925351)) (lf 3424537))) (node (node (node (lf 1155205) (lf 3539287) (lf 1155205) (lf 1155205)) (node (lf 417827) (lf 136347495825432) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 8265042167208377647162) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144652) (lf 134153036005436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 81000834017446539126980612) (lf 85767007789084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 85769423781916) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361344659) (lf 76974940848136) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 7674737355146901635140) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 7822122127965194256400) (lf 10403094675) (lf 10403094675)) (node (lf 67623924883483) (lf 8043735271623384268840) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126020867820175514) (lf 111060070252556) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1056879)) (node (node (lf 51131384569883) (lf 963856087935844376) (lf 51131384569883) (lf 51131384569883)) (node (lf 127007486189767) (lf 95665028431918) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908965) (lf 111060607123476) (lf 1908965) (lf 1908965)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 6715389547731715719196) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 109958679593032) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 114362765934666) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 117660831105076) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 1116978477548830748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 103363220307976) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693419988264583272) (lf 127556503011396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83418980840614172431630340) (lf 8043555114444149587984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124085) (lf 94563100688428) (lf 4094124085) (lf 4094124085)) (node (lf 123709890977949) (lf 108861046964236) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 121506572230797) (lf 963864884028997656) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 900822184887795764) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 93469628776486) (lf 16040911015) (lf 16040911015)) (lf 3375413))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 7895990175650529263644) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1008919572671742028) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255348851) (lf 1933420) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 123158389325900) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299827) (lf 927833887449972776) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 8117450172732132589576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 8117504252211544850506) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 1116971880478572560) (lf 12282159251) (lf 12282159251)) (node (lf 21475885116) (lf 1008900880974053420) (lf 21475885116) (lf 21475885116)) (node (lf 141302345474257) (lf 7231871355800711905300) (lf 141302345474257) (lf 141302345474257)) (lf 3211529)) (node (node (lf 8117414157133615890572) (lf 119852807651352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044949476249747592) (lf 123151745384500) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915945) (lf 9002956955159259398182) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 2214797329) (lf 7516815384) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 1117015860944044084) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 120958225186866) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 85764256006168) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 837755300114546716) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1008919573745631310) (lf 1728595) (lf 1728595)) (node (lf 16712114419) (lf 7674728343549600366652) (lf 16712114419) (lf 16712114419))) (node (node (lf 7674566190327676371080) (lf 79169937670160) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711606441) (lf 954855485617045544) (lf 16711606441) (lf 16711606441)) (node (lf 12765696388745191374874) (lf 7453151215494289850380) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16443613405) (lf 9003056064037875679324) (lf 16443613405) (lf 16443613405))) (node (node (lf 85232590957988797898440714) (lf 1008885488885170192) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 125908377215173) (lf 1008901980485484590) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 7674692292762348781588) (lf 1990851) (lf 1990851)) (lf 3244315))) (node (node (node (lf 1613957) (lf 3293533) (lf 1613957) (lf 1613957)) (node (lf 15302230184) (lf 6862945485923151052828) (lf 15302230184) (lf 15302230184)) (node (lf 100344827939109294114897932) (lf 1008908577555447866) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148748914294828) (lf 115461874925636) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 86321394720907) (lf 107212853608476) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884109) (lf 8265069172313467502620) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206032956583854226) (lf 8117197971152999383048) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 111063828348996) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 756683907336044560) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 8043744278822639026216) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817037) (lf 129751768203276) (lf 53332555817037) (lf 53332555817037)) (lf 1720445434587955310)) (node (node (lf 51131384569877) (lf 92362466721816) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007083520135) (lf 7896161322331974303790) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 8707800032884510294036) (lf 16443547845) (lf 16443547845)) (lf 3424553))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 7600833263271384809500) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1071971074416656526) (lf 927851481917931592) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856946281) (lf 129755928952906) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 900827140072210486) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 7379472340983537303592) (lf 63225878437907) (lf 63225878437907)) (node (lf 134705007206611) (lf 1114120) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130805) (lf 8707854102468317904964) (lf 16712130805) (lf 16712130805))) (node (node (lf 85771907383428) (lf 6862972500923845558288) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 94565516607532) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305045) (lf 8707773006888699510796) (lf 15101305045) (lf 15101305045)) (lf 2105569)) (node (node (lf 103914654638221) (lf 1116987273641295896) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259986953) (lf 1008908577555300404) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 108862791794726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506487))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 837755296490618908) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 981901273039798348) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255332435) (lf 134155183489116) (lf 8255332435) (lf 8255332435))) (node (node (lf 44531361898509) (lf 1117005970372755534) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387172460931489842) (lf 92366493351976) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1540278906820018198) (lf 7674737322161552801800) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16846315707) (lf 134153975529546) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 900799095412162576) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 140752589652128) (lf 93468420816916) (lf 140752589652128) (lf 140752589652128)) (lf 3178765)) (node (node (lf 221207) (lf 100060658843672) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 981897974504865844) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108474212521) (lf 108863060230186) (lf 128108474212521) (lf 128108474212521)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 102262098051096) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 981901273039798324) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117020816129196200) (lf 127554758180906) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 129204361732267) (lf 981870486713958428) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843385361) (lf 1008923970718318668) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 107764085456946) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512728588) (lf 116555749425219) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 7822257249148155150376) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254360342726) (lf 114358336749576) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846332125) (lf 129756331606096) (lf 16846332125) (lf 16846332125))) (node (node (lf 1261025489527685140) (lf 954842291477512208) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1614019) (lf 963864885774172204) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 111060607123476) (lf 942183) (lf 942183)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 794657) (lf 981901273039798296) (lf 794657) (lf 794657)) (node (lf 51132727140421) (lf 963870381587398710) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 111063291478076) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 109964249595928) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351139264859291660) (lf 900805694897848348) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102158438020455122562727954) (lf 8265123246295321624660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641205973) (lf 8707773033276978577468) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 6198808649475800924176) (lf 1204243) (lf 1204243)) (node (lf 16644489384) (lf 1116985074618302504) (lf 16644489384) (lf 16644489384)) (node (lf 138003542139083) (lf 91268860657676) (lf 138003542139083) (lf 138003542139083)) (lf 1153058959936815292)) (node (node (lf 12550627475) (lf 783712100156669976) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 8264979110216524578862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 7748515297854340235284) (lf 7047258181) (lf 7047258181)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 7895963154052764991516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920481182758518798) (lf 9150539925943575281722) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211051) (lf 134153572876356) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293082253) (lf 954858784151683107) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 954848890426392604) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 7748299118475156291592) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 8560226106682844512324) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 9150341744470226436112) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 9150566937645734903848) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555767885) (lf 103363488743436) (lf 53332555767885) (lf 53332555767885)) (lf 2056431)) (node (node (lf 85837127663781805736280076) (lf 1008898681950502936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489772093634) (lf 981880383795314734) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 9002956945263654748180) (lf 7986798631) (lf 7986798631)) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384615) (lf 774704905331245084) (lf 1384615) (lf 1384615)) (node (lf 53331750412365) (lf 8265123239698251857992) (lf 53331750412365) (lf 53331750412365)) (node (lf 111225898279995991999184976) (lf 129756331606096) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956871) (lf 963880284506996808) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 783718697629237288) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 97865662087176) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018089) (lf 111063962566726) (lf 17249018089) (lf 17249018089))) (node (node (lf 1237015) (lf 837748699420852240) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 900814488574951468) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 115458116829196) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 121508719730837) (lf 954858784151683096) (lf 121508719730837) (lf 121508719730837)) (node (lf 114912455614661) (lf 1008916274136809524) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 129753513033766) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 1237135) (lf 1008916274136809496) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 1008923970718318644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 103365502009386) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 7379517370382741323804) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573265) (lf 119854284357708) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 8117504239017405317170) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 1117012567442522202) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388647) (lf 7600959370658021179432) (lf 12282388647) (lf 12282388647)) (node (lf 1108003719927611542) (lf 9002956938666584981512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846135485) (lf 129756465823826) (lf 16846135485) (lf 16846135485))) (node (node (lf 1269787) (lf 79172354015248) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 120956211920916) (lf 1925349) (lf 1925349)) (lf 3293461))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 123156108116112) (lf 117655261069336) (lf 123156108116112) (lf 123156108116112)) (node (lf 51132727140365) (lf 954863184077553718) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722712109) (lf 120958896275516) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 42333143965709) (lf 774704902311346204) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234445) (lf 963856087936237596) (lf 11611234445) (lf 11611234445)) (node (lf 133605361361107) (lf 1008923971792142422) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 127555966140476) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 6862891436130552741904) (lf 5570256915) (lf 5570256915)) (node (lf 33539064422427) (lf 927833889731887144) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126020867820241098) (lf 103363488743436) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1153055660864929980)) (node (node (lf 14698373275) (lf 85767007469592) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 900815590502498350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 8707745989688981749780) (lf 15906709733) (lf 15906709733)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 9150341751067296202780) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 963880277192048712) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 127556637229126) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907479523466) (lf 109964249595956) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130853629149350) (lf 8265123215508996046876) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327672045637) (lf 9002677715489687502856) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 8560235113882099269700) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46732801155093) (lf 7379472327789397770256) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486385306) (lf 7822203208151649861676) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12839366271999003951132) (lf 107761535320076) (lf 12839366271999003951132) (lf 12839366271999003951132)) (lf 8658034801)) (node (node (lf 103914386186389) (lf 94561490010136) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 927841584031383604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 8707854076080038838292) (lf 15638257863) (lf 15638257863)) (lf 3506479))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384585) (lf 7379481341585722294300) (lf 1384585) (lf 1384585)) (node (lf 62127843434569) (lf 1117002666804641864) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209296) (lf 134154512400466) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 116553870311491) (lf 13892706443) (lf 13892706443)) (node (lf 133053390676114) (lf 837761893560385576) (lf 133053390676114) (lf 133053390676114)) (node (lf 1098999269653364932) (lf 7674728314962298044424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8255332411) (lf 127556637229126) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 981863889644191760) (lf 5838675991) (lf 5838675991)) (node (lf 12684992669) (lf 927836086473424940) (lf 12684992669) (lf 12684992669)) (node (lf 1585337444088905760) (lf 134149814779916) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 5100699672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912455598217) (lf 116553870311476) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 108862791794726) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 2214830097) (lf 117653516156952) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162635) (lf 119854284357684) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 114361155321906) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 109964249595939) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 837755297698627612) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123159329751184) (lf 8265096221399022469198) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528305913909) (lf 127555295051826) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817677) (lf 702640708586242064) (lf 114909770817677) (lf 114909770817677)) (node (lf 16577388711) (lf 900812291967615016) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694859) (lf 8707854069482969071624) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248919773) (lf 9003056058540317540434) (lf 17248919773) (lf 17248919773))) (node (node (lf 3959644179) (lf 927820695592353808) (lf 3959644179) (lf 3959644179)) (node (lf 97926681079912863791333380) (lf 927837185984856110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 7674647256766074994708) (lf 1990887) (lf 1990887)) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 11611218053) (lf 6346436651858344083484) (lf 11611218053) (lf 11611218053)) (node (lf 59928551661581) (lf 900822187572265018) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 108864805060676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017453136398098442) (lf 954848888546943004) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12684992653) (lf 1116978477548535836) (lf 12684992653) (lf 12684992653)) (node (lf 8929206034056162730178) (lf 7231754255613330292744) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986798679) (lf 108864805060676) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 6346436645261274316816) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446281242) (lf 8265096200508301541416) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1126020317460381850) (lf 114358605185036) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1007735)) (node (node (lf 33537319477269) (lf 981870486713761816) (lf 33537319477269) (lf 33537319477269)) (node (lf 113812943986823) (lf 1116988373153185838) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 8117477200926966628372) (lf 16443613413) (lf 16443613413)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 6862963500321660567580) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532717199) (lf 1117002666804346952) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1654858) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 123151745187875) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 774711498374479912) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 107761266884616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693423836756623464) (lf 129755526299716) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 83418980840616371454885892) (lf 8264916043329066860560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094124077) (lf 954857684640104492) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 7674755338759085572108) (lf 14832853205) (lf 14832853205)) (lf 1056881)) (node (node (lf 121508719730843) (lf 981879282806915096) (lf 121508719730843) (lf 121508719730843)) (node (lf 40136939708425) (lf 102259682132020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 97867675353126) (lf 16577781959) (lf 16577781959)) (lf 3391797))) (node (node (node (lf 110510650499207) (lf 3277173) (lf 110510650499207) (lf 110510650499207)) (node (lf 32438747504683) (lf 8264925057125391384604) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750395977) (lf 113257214492748) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679251) (lf 1998964) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 13087146060) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 954855485616848936) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 8560172030501967134728) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056411) (lf 8707800062571324244042) (lf 2056411) (lf 2056411))) (node (node (lf 14429642899) (lf 819734302119346192) (lf 14429642899) (lf 14429642899)) (node (lf 175930450870304) (lf 94565516804140) (lf 175930450870304) (lf 175930450870304)) (node (lf 123709890896033) (lf 7748380189865518874644) (lf 123709890896033) (lf 123709890896033)) (lf 3227913)) (node (node (lf 270363) (lf 123151745187864) (lf 270363) (lf 270363)) (node (lf 1044949476249731208) (lf 7516815412) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608430249) (lf 97867943788586) (lf 128108608430249) (lf 128108608430249)) (lf 3195205)))) (node (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 270361) (lf 136347495530520) (lf 270361) (lf 270361)) (node (lf 42336231399437) (lf 136347495825460) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 127555295051826) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 85766403489816) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 900805692481929244) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 9150593980134220103758) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 107764756545596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 936828446616682632) (lf 927820693310210064) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1491112) (lf 963862685006004264) (lf 1491112) (lf 1491112)) (node (lf 12765696388745191309338) (lf 81373255860236) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16443613373) (lf 9003074085033454960744) (lf 16443613373) (lf 16443613373))) (node (node (lf 10537361555) (lf 9150593946049359642640) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276696404162) (lf 1116988373152989230) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1089999768121016514) (lf 103364025614356) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375389))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 15302197380) (lf 7379454319987958022172) (lf 15302197380) (lf 15302197380)) (node (lf 1695823) (lf 102262098198586) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 1605700) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 927848736896958504) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 927827292662120476) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056095482002) (lf 8707493781512778776584) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 8117477227315245695044) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 7822176171160722800656) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 8265105207707556298792) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 134149814779916) (lf 53332555816989) (lf 53332555816989)) (lf 2105595)) (node (node (lf 51131384569869) (lf 900812289282998296) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 8043735274921919152174) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 9002947938064399990804) (lf 2007269) (lf 2007269)) (lf 3162411))) (node (node (node (lf 22541666164743) (lf 3178861) (lf 22541666164743) (lf 22541666164743)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 1071971074416623758) (lf 8043735289215570313288) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856913489) (lf 115462680232016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301723147) (lf 109956263641123) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 774711499985092648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 120955406614536) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130793) (lf 9003002007648207601732) (lf 16712130793) (lf 16712130793))) (node (node (lf 116558702747794) (lf 783705505100316688) (lf 116558702747794) (lf 116558702747794)) (node (lf 33539064438813) (lf 1116987273641361452) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890928797) (lf 114358605185036) (lf 123709890928797) (lf 123709890928797)) (lf 17249018081)) (node (node (lf 121506840682637) (lf 95661001654296) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874309) (lf 102262098051124) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 111061815083046) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 900812293645844612) (lf 3424633) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 90068884478223274941366282) (lf 900805692213329948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395921) (lf 1008922871206674508) (lf 53331750395921) (lf 53331750395921)) (node (lf 7718199347) (lf 129757942218856) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361898505) (lf 963886881576763476) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950764785684) (lf 1116985074618105896) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1540295949585891350) (lf 108860778528776) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16846250203) (lf 8707854105766852788298) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 7822320286348798918672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 927836088755142700) (lf 565315) (lf 565315)) (node (lf 1153045214430625952) (lf 97866467393556) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244301)) (node (node (lf 221199) (lf 954863182198259736) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 1008919572671742004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835670185) (lf 111062083518506) (lf 136904835670185) (lf 136904835670185)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p30870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6a6bdc7fd10f135d66ba8d7aa0ab16e41d35053835a0592828c04b00ae0fca165c74b05960842827c0570bb60f3a826c0f101da006a825cfc920690e661bf8398a0931d642b74fd18aba15f2799c47d1fa137ae6c78e2f037234ea6e0c1ab1e6535de6bb84cd099236a26bbcdc109aa3b2a25dc38d097535d66ba8d7709aa37aa6bac4cd099235d2823c365208b1524817504384320d640c981c49d9b1334766504189aa1334767503f835a0394108502f844e40ba81ec19b0de240ee24f851ca0731be41a5428f851e0d2a81bc84510ff220443f5035843615242b74f158ba2180a76fcdd11dbe132c78a50338e821d14392415586fe00a40aa8791073112ee34884ba9beb0e341c384f49bdb1b1c1dc850c9af735ec6fa84cb1bd939be7238d95099639ba25dc143097540c61f983f708920f3a817c7590ade40b67d38378a0570e2c313859e8f8b1f943e25029807a0e9a813c139097940962ec85d50e95408e141834a988f2b241ac8c46a0431be41a64c41956e0d64620501f871a12ea80ec5c3008617c4038885d90ba1de641f877890af036c162467b8b8e19ec183858b048e1dc442b501b8df20d3a80cc1a303e1405e31380a10531405611480c70241404e2df8240a02334a469782a11a79403e2d385f0a01b0b3c805c6570ca6167a1cac37f0729401e1fb83f3089e0f3a802c97d153e02b45b34eef9dde3b541ee8eb68f7f0a8c3df4eef87c60f5c7774d71a00a401c6a8841d1ae1401e80290070836354a804c3e30b4e0e62803c421200b35746ad84331a95400e217842b08323afa800c03902b93b76211841f1db93ffe119808f05013ff615b8ff49ff716ac1cd47bf886e16ac308837f0466021c01382810f7e0e6a3fec83f0ff93fe62e0803d047d1e3e41f878e9fef00d411d4ff5806a09027c3c37f086a06ec7c38f950f231ffc3f28790997f10cc21a8cbe9e8b176c7a2485382a607123e5c5af0ba23f123e0c7470e8a095418d820f05a91e26075845c82e3122411287550c9a036c1958841108e223c43787a90f9622343c4886d1fe60b1408381090cda19bc13a85c50082021c00f86110b460a043e187c1107e21ec3b688530f6e001c2c5824702e21ad4101873d031e1bac1a74ff38c9a036c1614ff18eaa12242b84fef9a620adc7114fed8b5218ea7f5cfc50eb61d2a7f4c22d1f853f9e36f86e70e951f461428287081d049644387d0823f0494104811e9fcb00e411f4fe381d604727f0c143097d3f7e011839700da3f763ba87f69fb7008c1cb4fd98712014407a83ce9faf0c3c7a24f0388663c0a7eac09708153f4e7a8801b033e08427e8c48908e226127e7c7e71f9b223c3e54fcb8ae2070c7e4c8430f43222c3d04fc78cde3dae7b588189f8b1bd4379859e96e714fc5b94fc381d2048a069c61f0cb5033e067800b01a53f0604b840c9f6f399c20e8e549def3bdc7648fb71d753bde77b841f083a358a77bcef7086e355a7dfc5b10dca180a7dec1ff020d3eee37b855b0e553ee60ca851e9f6f109420e8d4c9f6b19343374f7181ea3dc27d9c097081d3ec637d84af0a653ebe2ad836f0e593eb630d86429f57089c7d28fa98ae23e9e3f78849909621227d2c22706f53e8e378819b066d3e862af857c9f3f1c0c3a54f9d80760e8a7cdc5f30dd13e6635287289f2f1a440a182ec83eb1a042cf86bd0d5507ce0f9820503e9217e2c5885f0c753e5617b84d50256055a444c5c9008a0ec23bac8890ee93e4e019815c9f2312442c04793905e223c3c9485f90be221c4274f8f8c220a8c31b4f8d872e3e2e31d8f898ff2218e43d88628f7f3e243df476b8ed621dc34d4f89910e1fd27c3c5ad005213541cd4f858d1e1c0c1774f83899a04b40ab4f818d9605f4285480d901a221c3be46e18db61b843a54f7f806e0e8a7bdc7991096220a0b2c6f70a65057e2da823c81070594006815e8103020c00480808c7b0e2c7bd40538ba209b418a805304b518e631e85830c713df67bb815c9ef7189c050840c9ef31c041a54f77826a04cc1084f7584ce08ea7b9c5bb04813dc632c845c8f7707940f1872c8e5f1964230472d8e5a1cfc39747718ee21eea7b7c7b9101320fc4044f5d9eba1efa7b6c73d0cde22347b5c88f10d12006443880c8ec71d8c4004f699002221c42c4813870e204a7b3c8870f7d203e401880e9ecb10847204f638e861d1c39348258ed6209242dc5c3075d1d9e3b3885a8b0f17c42c386989eb716cc7ad48038ece200a7b0c5c104813d7e4068f5d910e217a3dac8890f693d6e1c383ed0745204e2de84ed074d1dbe3b788128f67221c3d947d38fa621ec3e04f598b8a17c27abc57102163d564238f5390de1e227a8c17702f6006a7a7c17902ea006a7a6c0eb01ce006c25885330a62188c2064f4b8dee3d260d285329e8f036c0844f4580ae096a7a1c07500f2006a7a0c28505a13cfe09b8f3d8d0e0bb274dc4371d353cee0e881db04213ce6104820d03e13cde1ea83e319fd3cd618783229e671cfc144834e9e6338cc3318e309e533ca462d8f2d1e5f314c244897c9e5b120c2378c749e533ca4648898f090a3152794cf291e5731ac23f89829e5311dc23d84651329316e23c847d08d2316a793c04f00a60842792c037074d3c8e01981629e430a941508d289e333c846b684351e313c8621b84331ad1) (ReplayFast.packedGroup 6 0x2a343ae822d06d62f844fd90e10af9443e1bb910da10a062a870c1930aba154c6068c19029a0fec378904321c2147a885cc1f2166442623e8bf8a16742cc546510781c6111a881c353213d417e60f8a8d06d62f840c9821906a625d485d87ef0f4e440c3ae905f220a118c2bc5105951a41cc2bc505f8a72417c0e35073a1761fbc3c58757043241cc5fc80af21e20374601848b17d6019c4fd5103983e2a344ba8c1d091242ce8598bf89f93086c24480ad1fe23f2442381ff1ea6041a880c0c5017e006a87fc3ab21fb1ae40b98500a1f7122484f50f98c96427287bc0dd088e0f7433750f581b643c2879c033019543c61bc90ab020d43be37e81a705ce0d42876c0e921d70a0c16850e997f22a345af80b3019e34f2873c2bd1ccd439685d90e3a12219b23d1c7a30f2a061a870c8370f3d437e0d78534a1bb1e843d550db983e118c240846908f225d46018beb00f608b40758122a1b3066c37883388f4b1e94083503d8336147a025c04b04b1304e81e8c129f7b3ef40e350d78ba2096286ac5b9073d434e0b7818aa1a308ac2c050cf8b7608f2866c1a50a69432e3258444a193176c1e650c5841a0472338c6710e861cfc3a68c1f06a62fe48628c1d08fa1c6c8598a8d044e427c1b6836f06f214f45af87ed183218cc43381a50cda14d4325864d218f405c6018b9f01ea0b42862c75d0ce1430e10f89faa18312a40b250bf8e3e13da7e4c21b1f9142960d787030a693d361d9845a8e6b1d24286467186a62fe47a68beb0ce22a3485490a5183919c657f8c1f17d617ac5fc847906a61d5c85d87e70fda1f7c433866b1f6a19bc3198b9f0e7219143258b5f18060dac07a8be103260ce413a82d08cd719c439a866aa17b086c2b850bb843242b27a6cbf9183e0d4c7a68c1d21731d5423e8227216f428c85ac7ef109215ca859c3532163086c2a5909ea15f08844fd4f4d97f2307c57f8f4d214a2a327a6c353211625d410b80af09023d347a987ed215b1d5c1bc4f4d9e9a042a855c78b0fdd42a6113875906f21fbc42484770ae5429e07482d0a14b158484147c986f20aac3e487eca1471d641bc50a1805e08fa7e4cff11f92071a84fc7591f533ea41bc509d81ba111284dc8670cdd426604b80d0a12f10a46985095838e3f242b850938dee14d2848c7f110e5423e116857ca11b00bc80e508b892242261168580a10f41e42b950858f321fba841c22b0af94206121831aa0e7118c839507f88c6123c60f8c030bd641f6325866ea0f715c483cc84910e141de40c8782a0eb19641685073a0be042a737c64f058935de6bb8e6ea0e30adc7fb506f8b660e7a836c1090f1a19ba3d2cf530f4941ae7f890699eaa0422831c7ef1092418a833c5390af91eb63fe87aca06300e480ec5b5047d40260b781869eaf069460c4049844a11fc0588f56808f011c02482109ff7001c3d64fdf8b5e180a427c203109d3f6e083866d0f1b1e344394f158b5e3c527e5c3b30a193e6e017823a9f3302c45fc4cb5996a338c1518cd09f2b03b41664f8d88fe2fe27c3c1430d220bba7a6c06513f53d1e052811e9dbb03947a64895871640c2449c26704b122461bf8f8c8b0f16942c3467b846219ea447c3dd2039223610d8fca91170dfc7ef48878ea215ba440c4251db921ee011900890ef0dfc7fd486f86fe3f6a436c0291f0d1f461c587d090b70e0442d484b80523e5241fc6bd1f3520ee3ad8f98850308cc140427f846609fa3f9c2231e8d0ec61c083b0848f08c41234245846209121ffc38307fd0b7e11a82de872f0dfc1cb439b86fe0e6a1d7c381075d1e763f9879c8fe31fcc3f8479b8fe61e6a3c6c7f30f19080e42582028f4f212c3d3481f9096207a3f2c84b10751e2e425878a8f33212c3cc47818fca1e023bdc7e50ef5001e41f8006907b20fc41e486790de21b240ec86f10391f2643787c89057220441547d991021f62418c881106120e644588389053222c41448179116205a3f0c88b0fc11f5e44587d68f8f222c3e347b1911e1ec23b6c88f0ed920de4478836905f223c4174819911e20623efc88f0fbd21564338876833b21ec0ce481190f620423bfc87b0efd1ebe44387ae8ec3221c3b04823910e208a39ec8950e792146448873c909f224c39e47b1911a1cf22c5c8510b151ebe427858a8f5b21542c542038f5e080a3d4c7ad04051e763d882028edb1ea4101419d8f3a0672003c76d000d1da63b480068ecb1d9400347618ec2001a832c03b09d20e9a796c4791e5910061c18400894f0e142535055870e4152831c22720913c961c38f24a0530e1c8145027871a409a7ebc5db1fad3fc61128ff09f4b1d647d24fff8c2a3ffa7eac38b1fa93f863488fe09f670e2c7d94fa184563e827e0c38b1f8122261c088889f3b0e1c7ce4f7f870e3dfa7a5c55b1e953dd601c8f74874b0e1c1d243a3870e0e8a1d0c38707410e9e1c383a6873f0e1c1cf441187161042205c38b081510261c58408896f0e3425b44bf871a12fa25cc38d09710f361c483cc879f0e241e743cb87120f2a1e3c389078d0f261c483c8881b0e2c206440f8716103a25ec38d0979413e1c4904ea0c316fc7f248138076204a82fc0af17f1013e091804f04b141760c3905b908a1e564408794a0b307fc0e047ab8f56080a3dec8810f79415e13b8be09067212c41947db9102)) (q (ReplayFast.packedGroup 6 0x367c26a8e9e97f308b43ae857e8343068460f4beb841a048a4bac031074106864ba81a117f211f423c8c1d17d63e46116875d1f2143963ca87eb06f5437e313845c92eb25d40d08bf90902307a868c7a1038d427e113909ea18f04dc0b04fb79f6e38ea861c22d0eba16020d0c1a11cc142be2c785990d5541fe2df823c9f330a5c149862721bd3d5e11d823d00163cfe2c782968ce30a243384ec9805e3dca72dc8311089306637a8298980720e44214be180ca04225cfc379038e2d7e3d387ee95ff03740834a8d8eba434246dc2090b0121ce3a390ea90d320bc42085728ce30b8400d4257909215c20d0d0c3183e1d5c12b8f57091e300c3258bf9045a19c446d81a1173e03a44348b5f0c6619b4439875d0fe242b41b28357151a2f842b081a320321be4108834d03de02f40618f3f0e5121a612b8f57045a21a48638a8c90d306845cf8c1f0eae095c7ab8bf9091e300c2488beb0ce221a457f85eb20fe21cc3f890ad06b22f8487682830cae406c30381af0356306420583fb1cb521a60d08b9f183e1d5c12b8f57091e300c3258bf9045a19c44348ec90cda439443883590f4e2f847cc82830a8a406c0d78c189d931d5c5fc862b0eba3b247cc87a10fd20dea764c6710a721514882486981d209bc08d41a1983e1d5c12b8f57091e300c2488beb0ce20684857911e8343038c60f87570c962fe45af86330cda21c4434881f1f9a3b220cfc19f03423d0a857c0e30c961fbc3f690af103e219c08a84470cde0f7466e511f983e446e3ab837aa15f038c32587e70fda3f34433911f054d42a6141901a9f3303a433888db014a446c5f090ed05061d1c166834f0496069c8804f57983a42bc12b8c1f183a2fe47cc8a8d04521d5433888db226e2d7c3198f570cda19ac322864b0c9a300c5cf80eb091a0b441698beb0bd642a457f835704962f840d186f9051a08441a6813b00363d0c061811a9eaf095c114867111b621c443988490fe215c4851853d1eae0d5c60c80bd0186043c5f081a51e961bdc108834d1e9e3e5a89bc257183e30745fc8f99151a08a43aa80c71eae3eaa89ac19f0342006a7abc6711ead3e662a58f989eaf14e429e8f56a26705b40c547a99ea61ea2898c839103544be2f5806920d944a60d1901a9e7f3d3c79f51218c9a036c42088471f9a3d4c4338ff3225e041a881c7410e8a1caa839c63b10cb1e044325057a2123fc2764c64f054e3b2482b4d3b8eba1be43954d359a7634c420d8d3484af44a412b5017883e3912609c6c30e9530361fd89fb8c9e11123e8c6fd069a1a2e345874a854f193c1614257983a25d411190730ce2307c89087551826095c5af8bf9092e196407a82d105a609d415385390a7a30647a581a50dee14d480b89fb069a3e5c2b98249108e2bfc7a9806502150a9e3198ff110861f1c1534257982625d41119121183a307c839867111b62fe424b849b0cb203d4169910305a22f8414287d11a72032415a872d1f32151c29e8c0d18321aa43508f4b034a1bdc29a902b0962095c00d4f998eaa3eaa609c97518263e645af512f854619b2896c0390481304e05289750446448460f8c1d20e619c45fc84970936196407a82d121d62f843e881f3182610d42a3853d181a30647a584e31c7d304e60982b11cf5304e31584370e5a204c72047d181ea196429c85630ab63fc46068c190fa2210423088370766304a881c1a3220544ae01380b8a25308ac8395121a0e62e7c1159120a24f449c21a84231c71449e720841f1cb14496312829aa2471c041a75121983e25d406d8c1d2242041c7a987ed1f4944863aa864d014a44845af91230cda21a44398fcd0fe23fcc14f90a2a2470a9415190a31f9e3fca890c7550ce244842b94f579eae07c2890c64d1082211c7e688671fe6447e33682750c560afa88ec6f70aa61caa885c0db0c9a3f6a839d10b17f22a344ba9073183d446e0c98359038d41ce83980af22362e7c338821706ca0d645af8be10506406c10690eb0c8a196460180dd1d9241dc083511b8eae085c88b91199ea61fb41bd511781b6041a885cbf9151a30742a58975015e085c60f84971fe2211c7a990fb020e0d941ac80d501b62d7c5f08b9f0cb243aa884c84710ce3d4c4208fcd01b619347da885704c20422882c72b0dee3062881c28321d6436e3a3834ea167089c3ac85728ce319c4859822b8456431e3ae85610af942ce60f867106a630743aa910906da0dbc5af8227215a427c3f6853910ce2fe4319853d0cda3064322864b0c9a1bdc0d290c70a69421e1139102a0bf421c3364f8d8ae6416c0c54ec98df242ca430c76710c119c6338910b183a2fe486d8c1f20be2d7c5468f8d221630745fc80b30eba422c5f5822d0c6644142bf87230aba358c60683911d92445601b83a0a20b3e348858c1d17f2417c5af8633151a0d4c2478c030c9643a63ab90e49f1b307c7c6897509022fe27c6cf8d183d42ce22283f907f630642a990de9f1b3e3460e875d20be2d7c4ba835317f218cc874872322093e364ba8f8d2165444e7aa8572a223154c2be50678de20fec28f505f983e417c8858c1d0eba422c5f5906708f22fe2833d05f221630743ae908b17d608b433890670afe15746068bf9072243841d08e3aa1c301e4062811ea0cf417c8858c1d0eba08b4833910b183a417c2478c0317f2) (ReplayFast.packedGroup 6 0x4a5e289842315614a5634284bea527052c57d52919d7e4a3e417887ca51b16fc133823e933732646558473133501fe137807ea5170a0c8c8528988d22cb2943c5bd1e494a161338ff88c6b1fe44318634a5071ecc3b95281812a0a5a405c77b101521e6261841b10f149fe18782eaa4fb16e47bf527b9f12400293cc2ed06a149de0c3900fa10a0dda08ec11d201d49d600f888ea4e700540ae5271826e0572814c5c1205149be2209260a4db0f8c43742458b8a01041308244a4d7187414c5063844e1d64831837a894b1d8425287ae904320842225055807641528ffc51323fd49a63439267826e0bba850c26f214149962df9262a4371a1c90d5263805e090289bc0b9226e21da930c0450b920eba92fd0370dad49762b18ab2a4b70adc926525997ea2a0429f8bf2a4af16e4832525587de00c2929c599097d494634382eea49f119c2388a1c81c3284c23e8a2481bf037c0708760a49b16fc7fa524b86760dc2924c31b06450a9e07182a6a48f00e48095245a0f215c2921c12d0cee3fea920c7570c96088c23a923fa1360dea91ec75509123fc483cd0790cdd222e020888aa4771d5c1ba509ba1361fb291cc13720013f861c68fe0a46f0ae491ac5bb225948ce30d8408a4631abc0b7875306f61fac3ca883110fe062c28083dd0dad48be38181af069d449e15e80ce8c6f183c2d586369a6b449c69a522d9a32361c20f8d82a193015c864522b823a17ba862c205218948a60228244a44f173c1e552258dee14ba43cc51318f91e3e3c788790d35488e30e8642a443186c206521f8c4e103a90ec089084a02d290dc33b05dd48667c082ec87ff022430783fea3df170c1ee8043075d3e0e17c91ef037221e43c78f82a42f129c412885aa42b0c3c12d52138b8a4582908c5c307ba17c2907c7b50ec90ffe21283fea41b0c3c176520b886e0e5a8c1c6cb230548262c7858d08920f2c008840ca40f0a240d58348a40b005406852038ea60ddc8fb86d2a4031a941914b9f802a033213dc219173d09e613c827b1ff547fe098867f094d47f620e860f0c75001600282dea3f71d4c36991f986f647de3f88884a3eb1d4c1bd51f38ee21ffa03ec02b00f93e260068015019518de1cd8f890c6d47c62d78600a3df133433b869aa3db01bc42e85eea3d7170c2f7480f901e0ffa8f4c6850b3d201e01183991fba01ba3b5c76b100d479e0048240a3cb05bc75f91e39ef6061a8f0c521096d477e0218070a3bb1a1409c84e5203d476e004801302c1476604380b4a3af189c050829aa28345042f851d58c2a0ffa8e9c595081920964128806a37346e42f851d181c6080a8e7c61b1f6547362d983ed1f3901f603e91cb8022032a8e4cb5f0389013602683cca38f023c30a8400a38b16f42738f2485e3050c34882f0806300c41d151c38d0e0baa8e0c5bb05763fd205cc087017146fe27581e5010546f600a8160a37716c435551af8b7246ba8dcc6cd064546de1ee85c30763010c1d851b587aa170c80751b389ca46c609c8160a35f00c41d351ad805e46ae2df823ea353193433651a78eae43c611190f08e7b1fc439e468f8966143a345c68f0d153d0600d904d1e8146960578217038d468e2de8f7ea3431a84354900aa33f0b441698287049a167a8cec64d090e19ba4fdc0e313f536a621b8da8a3371abc0b78500a333010401180711fba0e528cbc1af0e0614ca8cac0e501ce006a8c9c55f0ebe420a8c8c36b2035463e364831a82e71ae40b9830ca31b05bc35784fea3172114423887f10ce462636b873b0ccd461e7a8850ca30b0254068507d8bd241f28c1c17d0a1d3bfe110818a9d7f1abc36941419ae2220475f84371dfd04f60a0813d0421405e77d90171ad946062308492984f05b40b78c26a2ff1d447c6c2211f1945f6004801101a145ee0d1834ea1bf019c8994ca1852e194486f49a188c62a344d08ca122f6327c2348c92a2f732848bcc47d08e231e2650c463151a31b66508cb29343118c5468c6d1342267a8bbc65901ea117a4d0c463151a08a4075812300f626826bdcd7b0d31452e0b9914aa2eb0ce41bc91738fc21fa24d0cc951342324a882d105072d31b62318a8d133e08a40758c6d00f6048a8b7c61d052d31b68b78cb308f231b28b7c9a108ee31ba894c36d2251428e11390a2a07b1bc481e4ca1992a119c65049a188fa120c62b499fa2de267c4d0847d132145c60d19020a2df45bc23f8489192945be6598481192545b634386aaa2d7088c7f9875722d33f343f3837a8c1306542a188528c0f181c2c686089f7b085c3c587a71f79415e10b84890eaa152482b4f559eaa041a854c1a32151459e1e68460a2cb03c412982d28f531ea40835113844a444c08451638952142a8b0c041048d453e32c914ea2bf019c0c5515d829608540e247a38f46072a7c2c2ef1f0a1a44299515b805a01f240ec81d108d456616c8fa2a2af0b6419b515582fa14328a9d04d05a545461c6838b0a61453e07a82d2a29b0804084514b8d720c2a8a4c1ad0a69451e009815c90431e7441051458c9a090c42b5143808217147fd51418ece162a89fc4a91f0144f60cb8336a2770a0c83ac0f520e944e605a91378f021ffa88fc2810082001c3e151058be204763b387f680ef07cc79c81f1023a00b403b9134a1d700dc82a4c1f805a011c00d4c1d9d66))) (q (q (ReplayFast.packedGroup 6 0x4eae2cb85990cb521460a58363264d066e0cd86f110a14c9e10a83770fd61fbc3ca87a7264d4db60b686b126d94ea6103850aa74f155c7d84b53a74e294c1ac8b52a74f0d8c1aa8a56a74b2d741b193a1205d4e8e1078122a743152c5bb539f8956142a9cec19306ba214a9cdc0831b3d4e667c38f80a72f08542b7884510861e543d09327a64e061a428c83910a14e562e58602a727172c30052a98c2e190a82dc65525513a9e3a187490bfe1ba2751c549029a15b40c2d05b030935267538d491d454e462578f489ef73dec9595349892201ec7f4487d90fa4d229c6c21f27194e3e0a7869726d94e360a5836324ed4e2e285850702f60f2a9c4c38d0712141a9c3c3e702454e161c686910b3d1cd61038734a7070024008938183aa03429bfcf81063d372e2f4937c90fb1abc417887d0dad36a61e783f2939f1edc4e789d302a6269236ccdcb1b52347a36ac6d90e661b529bec6af0dad4dee2cf84ab1f014de607b82109f53089c1b18fa8a6ab14349aa8506a6ef026414b5131833644c46065375829e291295cc16d25714dce0a7814d14d54cfe059933e809f1f6c185404b8096013a9b8c6a91a214dbe2ad90cca6db478c369536b89d6020a9b4c7510ae54d9e0578a58a6cb05f418d5363a6ca4d8c5455365829605346055363829e2b1a3dbd3630f6e294a9b1c14b029a2d5a9b0c043236e202e405806ea4532024914535f840a14ca9aec49f09fd4d6e11492b4a6b3157427b535788de11e45b7535582ee12f29a4c16f26914d4e105831aa57705b495d5351829a4aca3bac06f0ecb1dd43b2534f8a6a14bc0d4901ea69b0d8485b4fa98a963ea29a5d08525654d261d586af0a014d1e3aa8572a68b05b40c353438eaa15aa9a0c5530a693bbe10084468ed33bbc3b4533f82960632974c04325d247aa99ec74906360d14108533b891e422299cc3b30cb5403e10f814b06c6403c0c45337827e084299ac363205d3ba677483d71d854cce1818322a66306bc0d384bca65f1d1c3a1932d86da1caa914c5c924514c6e09f931aa627046c989811ea65720e43f45329827a12f20e4c14b030506360e481f7039506260c681f903114c9e0fe81c4a64b02bc56f5323a09e3f6416640f1879603c41665321834e3d0a887c753221d4b9e59792e71691443e10f910e819b025c066531f9f0e0c6a98ec26f1f354bd60d78350a5cf119c5924fdd80ae0962039cfdd00e5267607692f4932f265c4ce8467131d3cde1bb91f70dad34463a3874325cd1da66888f3719e506760ce8768a6370cf4177531984421ac40b687510ae6211498bc7950fb621fc95d818705ee1b4a98ac77300dd4c4e1168492a623123432d530f8ea24c361108572a61703ac984c48d02454c1e963808290131ee44048888a60b052c180530386360c7a980c42508894bfe04981d301a14bf62488fe886830d0414c52fb8ea24b8297cc7f106ed4bde0f38082a5eb0254166505da0ba15ca979c3ab0a014bc60c381fd03813e56225863d1f2942de11390b6a5df1bb420052ed8ac6033a975c20f023542de3ac90b6a5d3217403752e78aba1c923d1c14b042a1e8a972c13d097d4b8e3a187490dd14b8692f85728f6f053c52f477f889618f205dc0010efe1eda05bc6b10dad000605d8001016d4b7e011806f25bb3f7443752dba06e15ca6a2c0e90599199e42388670ccd1ff63fe926c858f0b1c32d4d439a8a10746a152d98452048a96bc36314cd352620f8d48a5ab025406652d3840a083408d4f958cb63e5420652d182760bb2941c02307c60104122928300dd4b3e11481ea9f83112c7e0522ba4560e5a966c03904754b2e114811a9dbb083476e50f7890e43da8cfd00b233d4afe30f840e912316ac448529b8d864afa7c1c5a91f0518de20e8636a1bf087486f50f5844643d2763c5cb1d8d33de2428cf69eab08947aa51fd8a7e4a6a833c5ab23f930360718c0c8337066c83351178446445a87dc22521f54b261b290baa4270984909468f8d861a3a854c36b21510a3e380828ea58f1d747e8487b86fe21ea936c5a724d94b1601b9098a58717047fe52c18a42103a95fc59d1ea2006c1dd850c82c73ddc0b14077845201da8aac6cb22a94af62e585cd0e954aee358830a903b15c440e8446a57301ac77f4cff80aa0f221e9c3d307c20f6c75b43d399fe0f4c679508d8416081c0f64eeb8c3e1042763c6170b5e167a75ac5d30795342e3a4817b0a1a3406028821099fb33f4242848308ee263a67eccfd133a11e44c64cfd890e11ec6484cf788fe122462a444381ba11cc2214cef9cc233740808d3899d708a4073821087b333ac1ec8d0b07ba34021eccceb19fa33bc1ec8cf699d73ad46754eb984de020275acd0b1d6a3402675ccfd19d53ad668583e51d6934066808ec69a170f841f183d71dd534061f283db1d7133f66808d0b07aa33f2680c3df07a63402139c27321194ade34582eea56b03ac10852b3843e061a958c3890bb63f12957c2190446087c48b52ad86aa0d6454452ab8c4e02842ad840ea1ef192c06e87ef0fda1e2c40f886721ee0422954c6510b3d3d5606d84891eaa3fc27d5c7591f554a9e06e84750c96111a952c09f0a52103a951c7430e8e1c92950c75b0dd14a7e29e8ff0a537065494d529d8436071294dc21b038d4a663a88ebe90d31d4411088692319) (ReplayFast.packedGroup 6 0x180a922c75504364912a49c1bb037e360277bc3891ded52462f5866a9f0700947c142c78c420b1aa2fc75d28bd4e7e361939ea6831bdc9a0464f8c9e441aa1fc75f21154e4637d9390a6df1bdc9b74fdd8bb63f727e0c61f1f811a3e0bb868ea2e30db48b844a5870a1292897c487225d401ea1f9006a8b7516c9a3444f889e3ad2a44c5a320e53bde2e9859e9aa73bdc6a984290862105c6a5457f845a15fa0c2c221030916ce2e585b30c093cb629281b096df2dbc5ba847116ed098e13187bd0fd53b0661f83591569357630f840896c72d8c52d4d539aa610642158ec09aa7354c2098d5c88db2c5c58a847d16191196a448f2d08ca11b463b548f9abe3bcc20f8ec2a91b172c32d548b8b5e190aa44cf2d08ca324264ec47916911196796847708ca3272a43c5b9006152168428372a903082c2994d578836355a653c5450a96329aa2cd459290151d65d2835914e54b9e1b28aac9ba73c5c2658dd2a5134b9ca3a847d25113656a428d95099e360aa42c4d309a2391aa41c2190ccd52065508aa708d22a7aa3fc22d091e3f8aa3ec0e9023519a6334911aa0f71d5483d866ca8d3188415f4667a8d2446a2eac7550cce15c2163c5d5058d51ee2e585b50c094c9e0a69326a8f316d49ca54779f562c8aa3acb2308e22c6aa39c469193d42462e9844f0cb519a68488668a8e3292c1b28ae2a8df2b741b28a3ea8db51a4856546b80d6062a918c21f24615126a248c54a8d34244a2351d5811e4752941d0532441343e2dc92a8808b01147fd4cfb970a2e0c2388b7a99e3320463f847118e1055609684cb02a9333e1309282998f33c46618cc70992333a678ccf109aa132c6874cf199f613346784d8b9cee13546c648799b0e363c6c188791b154816006920487af392c71f83d719b9519e7258cdd07ba39caa32ccdd1ce609846f14f058b9616bc30243e196160d6452643df9e0a0f841ef83e519ad0f8667083e11c85316e62d8c529613292c1ac8b08a77331346288c57153e2d9c50487532771518e3288fb327f531762338c5ca8bf15742bf4d0b878e3ad49c5945f0a4a342a76ac5a30b563b52a30c45501a501ce437802300e5517e75a938b002612f2a0fc691283d41ce30882a3010e41cc05a545d80824f421eace4b1c7e0f547394e39882e10a471c4f219bf20a8c719429f853e3c84704545b8eaa41e284dc757213642eaa2cd45908f211bc5555459956a119455f4c7d8a7e31f25b0d45906ca0d645b0545994b20d5c54a545788d23032a2acc810a922ad2a29c21f22352d8e1ac836516c512e609e84b8a8a34d1c2f39078a89f179c337538b8e92174c9c593e898b7316c635544d88fa3eaaa25c21f043226b26e1cdc3099236aa94ec1950a7e4a72a24c4711895511e3ab866ca88b39c471f8e5710f239aa85ad0b51f49417e3aa905e8cd31d5c33454438eae19a484890aca8831cdc19c4c3d987a09dc5d9543f87120e1c1f9543d87120e1c1f8543b828613d28bcd17918d94ce62e99338a5b71d4496d9298a8731d0c2c0857d0aa650de30f844b081142560fe83369ae3155c3924881844a42520a0cd710282220421c84351d8142560579094a86b0d8c6cf5433808a091aa18c067031150be2ae8728925f0d8c1aa892e8397052c0e5542d88d63272a15d3ab27aa1aaa8fbd1f71d7d50a62ae872aa6d308949b45427844e15caa12c7470e860aec15b8726a84719042cf4fa98eb23ea29d9c751276550861d99154a83f050c25e541d8aa61c92a0dc3c100b14bc610a814b25e150660a5938d03fa4f3aa0bc13909dd50567c3926909e1504e1db8058a82318447fd51cb8012472aa07cf8905dd4cde09d9336a64306ac990540d845a03ac2478120a81709ac18d5409827e3d0aa03cf81064550163a98376a807351c752841f1d3d50060a58d9ea7ff174c1e753fd883e36ba9fdc0eb08b54fe62348abc9e6f1d4c79b53f781ce01629fad23906d2499a9f9c01f0042347a6f7c043008237ba774ceaf1d3e0f8c6744d078c420a6a1e9c3d31dd2341a782cd071d860f8c78253938b624e4a9f8c5b327254fbe11480c702354fb614d801505dd4fae8478492a7d3174c1e353e79f0e13c2975c20725d54f96073817900b14f562c693d4a3cb0044004824f1e9e01626d9c753043e47926d2cdb31b7a10746d253e38e8e1d0c35087268faf1f5c3f45187a712461a9f0c59f05ca44029d1c20727454f7e10f8219044e26e29eec16f27194f6e133831aa7b3169c96f5385a70a0c8a9d6c7530eae31ba803d0070ba60fca0e5c363275a2d7c0e553d7857e0d3414d53d58b1e196a624c195032631229e9c6a925454f462d592dea79f08641b193ad16be070254eca9d15160d645ef4a9d86c60d5454e53cd8c3e10329e5c0eb09254f26049809104210cf609f833d05d14f1e02883ca9ddf1abc1d58eef0a014e060499380a78b0b648a553c38a962c729e0c09d04214be697c8834a77f409412e53bd9372054c4fb4beb840a2faa9c2d385063536861f18cba9b37366c20a8da09fa308b47e853bb832a080a984c0eb00f64c2284ac54b21294ee61b2814d0a864c9a485d3891215478e357816f23c61b5a9dbc14b029e2a4a9dac14d15ed4e462ac9390a62f05b43589316a72f15249cb53b3a6d21abc92f53b186c618229d7c5cb0c094eb610c836306ed)) (q (ReplayFast.packedGroup 6 0x109421c8385025a5624021950d1d2e3a5474585a30b86139c3138e991c1a19dc11980871ff5552622483ca904b10c474683af0b1e20921d7c3af2052560426d8e92875f10e474a85c108620ebc7468825a4aa339a1d7c4311d1a54341e8902909ce04b42608431084a56240218e991d163a5c207840d0b86144421f83af104a5522ac4d50d2b0f0f9c744558589b63a52ac1c4311d19560621c8e94a0df0fb4837557f8ec647ba74bce8d07da3a5aabec52109794eee12482d28c77037410c911b24821fbc9dd87ed10ce1fbc40f878b0eae088ca74864b01ba168c22281070c1e02b4053863b1ebe1002abdc5491f5542ae8558104a9571abca55510b842e02bc885557986b242ea7aec2a10c763d747ff557789ce40a2abac4c101063652ab9c47528d955c62db8642aadf02cc13d556d86c60682ab5c4f7258213d2a68c17d0d960c6c1248328a94f139c927c5bd074d141628283ce83f718cca23410b845207ba082c10503f6042a511c74f0fd61fb443f886729a21b5a3cec16d0f3920a60708a31143611a451140e1a49e03822b7c56f09b220a44214c0381ba529a28fc5711806147a7b2c41d1ec955a639b8336910311fc44055678c662852ab2c5a707c6201a7b5cf6b1819095e3aa8256aac703d4994c6892651558614993c181324f02aafc7470e863efe95e8fbeaabb19343aa94cf091241e2890c755299e122489041898312439610f90e4aab7186c20754e1843e5382aacc5f50bf6167a78fc5ab0b4e16b478f4f07886e3c1a8f8c5cf23e1555e73084291c7d3bc62ca858f0c053ade7788eb69ef71d4c0b78f7b26f9555689a81eaaaa73ddc0168160aaa3087c1118922aa9f184431d554da92634640de8d2eaa1b00f4a8651398466021c3b04045846201125bec47d16f921be89c886eaa9711f4a834ef19de2132477655498cee129aaa3c9c9149a052c57e5545a99e3e9c88d5019a2e2068c80c81ef0066431aaa1c6bf0a0d5506353869f0b3d54fe32b874aaa7b08a406381f0aa77173c1e355398eba154c2bc55258aa60592a87c1ad2a4900ae015950eaa6f1beca8b8534aa6b052c6045533954a2f9c0a58a0eaa631bec2cf84030a6954be0d78703069954b635f8fcaaa57198c6485529928612045a455278b7a0e7aa8bc38b0b6e545a406c7430e822032a92c1a9003549ce00592729fc708a47f153a9a9321afc9d4552396be0ddaa72c75d29c900c6018811eaa431bdc29b46fb8df61bfc2cf551f81d6117a80ac0eb202954762e686c30b3d546e01a823eaa331d7c2bc55178c36167aa8ac5950c8500be017807eaa271d742bc55118ebe487231cc2a50c71543e04b801aaa1b17041d1550b8122025c22e41979ece023414081970ec110063078400aa13007c0374f61807a3d8272dd3471cb61402a83c7550ae1541634e86a320b5540e360874aaa031ab43a4830d04860b4aa60c7572981487e050921ea9f3015ca7c54ff81d61d0c22f4b9f801a2e7aa7ed4fd129602cc49654fd815e02c4529536781624d9aa7dc1bb252d53e62ed83caa9ef1b1c2864c19868630626e7c68b05d536be6e78daf083636e2344c68d0d121d2aa7ac5b9074553ce07682d0a9e30ab4a77c27102bd485e4be8b0d00ca2822341c6830d021d2a8fbc2231dff1d4c8fb837a9cdf1be41a8467d9f661c04313834e8cbf038c73745158eb2089c1bd87eb10fe1abc36b87ef109215cca70816f1dfe179c3578759044e11c432f906306f61fac3f3879510621ec4959919b231a19f428a812d0086485a3c9c14d030e1e4c27f50b58eae089c24190b4a33b1af435d859e8f1b121c3ab87f30f1a4672a76c37b04021faca75c79522bd437e11190e521bd508e31f9422a9d3192c23a866ca10b088c84254e7844603743ab864b08ea41b298fc6cb263d53962ae8578a43b1afc374480d87663f2c107845e87ff487440683fea9c7088c0329085a232042277fceff210a3e92a70c16f0d5e1d4c1bd87eb0f2a20c443f92b3231a133436954df87660fd28afc21d22bd5376842911aa9af17cca6b54db8dee1bcc3a292a10d4a1a8c9aa83b91f89536635292a0a99f1d54a6751f98ea247e494c54d78bf23f12a6ac75b0e49534e1d99176a9a31cec33754cf844a12242b954cd84524b3c39181eca99703ac96c54c98d3a4a82a63c6bf0a19531625a8536a26f10dc89b54c38ebe122c2bc54c18c9a036c89754bf99ba39cc1f18e3ea97b186c20854bb8c96438a9f4c3c727d252e62eb874aa96f4af430054b58b1a08faa59c75f0af93c5e26184cf1e2d52c6111946ca52b13dc94a84f0a89f088c1bc4eef8e9e513a435c64b0e9e179c337886b10e220c477754afa232041a777c81f1ddd52b6a568b5706aa2d92a56c36106ae2f62a55c5e70dad374e6e98ee29b17362c71f54a98b2e4f1a6cacd951c8239f426a8d8ea94f11d48d34e6d9c8239b42658d8ea94b00ec1d054a38c461022a50c64b08de19ba84ac7eb0fce1f6c3ef90950615527e352949d8ac61cb2a28c74f0906514298fc17d22aa3e047ee931ea9371cfc3a286e8a2eb1d1438392a08fc31d4c3e6c227216907de1ab82770eae19340fb82c303f607fc8ba41f78f9a3f343f087e7067207dc85647cf854e27ec40f87cea9331d7c2c050e38eae438c1ba5497981625b49208bfaa92b16bc2ca86191fce) (ReplayFast.packedGroup 6 0x47da45fc023117d232e1b682292031231673d8f651cb1230e3a28728918306542a283652add066e3a7819a917b17a479b47658eca01c245dc753264d066e325819a91633da490848ab891219b2453c22120b922861ee850090b7158c278476b8b4a1dac42d489b8452031ca3e489786ce4cfa441c225224121c60b792b28fc7089483447d381d24eea027c04f0fc51676325957284af095c43840178cfe005a2cdc493093603ac23045938eae19ba2aac481221510668e4944e871b02bc7aa42df843206540e2427b815a09ea098d5931a9d005e098832d05be1f4c7ff400f8b26003c11f826f002d0e2e4418ed887133bcca478ebd0832353a1bed01706fa3af42128d4e870f158c277417182e21224884437d883a10dc6ac401989ea1c842784017802e167400c859306fa0e1c007838907160e3466e8e3f1cd60f5c7258e570086008c44b855504be166c46e8241119e0bb470d813105b2226c3b987f510b201bc8ef816d043a09c41338e731bc646d42d391eb10f60c1c3a7938e91370a747b387611ffe022470182af1a71166e00b838707120f5c71f838b1cae0e3473580190b361a5426488e509de37d480081e511c6226620f8d388b37005c1c3838907ae155444c81470b35226600b838707120f5c467838d1cd638fc6c684cb114e23940a584f10ac622c22cdc389071a460c18e88e711d236cc45345558b26003c11f40178b26003c00b825f047d145e6798d03083a344a00bd43d07120e1c1f98899002e15542cd8516910735bc20f8efc8b37164c2cd8387071638fc72b889b083e39d469c82bb0c85145e2ff85df08c623d447c874f110622848ae88f307160e347358e570a2e3db22aac01707120e1c1f988990bfe177ca1e84630eaa155447c888324be1d54a1348a18c9a192c46295c111d5220e35686af271223c22aac389070e0fcc44c85ff0aaa005c2ef943d08c6220c9a1884710ce1d54337864d0c9623f4ae088cc910714e429e95c3121d155600b943d08c60e2c2aa888310924d1c9a1930f043614f4450936f115515561c4838707e6177c2aa86ad0d5e4e2445d88ff0daa1a5c46a48bb8aaa1ab49c486af0e6e005c3aa8389070e0fcc2ef943d08c60e3436a86951bea13bc0a38539268621048c588370aae158c48488bb032a3ee4212888c91370e1c1c588079c7e107472b4555802e1d541c4838707e6177c36b401787120e1c1f988990bfe177ca1e846307a20e2c1c688f7122a230c00b889b27f6124447d89131222201c486853d07f615ac6818ebd1df23b9c422804310fe155436748078716201c9b788bc900f0e241c383f3113250f42ef85ff002e226c248891112262454461846304364b822aac5ad0992201a00bc8f7002e0e1c007838b01f22304488848b11f638fc72b841f07f634e448685550195230e35686af1215230607c891511ee118c2b39369092e211cae08f5311960e1c1c591171c7e107c72b48bfa5ba01c244cc389070e0fcca1e85df118622fc44c95c90446551424588c0917f230c3ab846327f6124445f88c10c9641e4a1355c9917e490444c54338b9250caae3c7450e4d4fee1c4838b091a4fea8aec5532b85214e1b3885297c308745f0506d8e9e037423a864b0bd241b286ec16d21ba4572ae2c749059d244eae289130eaa2452ae2c74f0ea22442ae1c38b071a48928a8c283057d15562aa9150ab8319641c4838b01ea1182adfc20b040e07ba78dcf0b1da6132478d5151834a4542397c0f50e5d45ce8b98fa2ab7b49447c3813f02c956ee34684b6ab733d148a755b78dee536425e4eb5a29e3ad4169452b8e9614acad855b58e2e1c2c3a555b3885625f2ad8c68909793c262eb86cb009936ee7618f0909aa36eaad7c53d0a96151c56155ad845a5262ad5d251063547a61c483b923d24d9aad4c6170c321d2a9bcd3c926f1569e805859f0c3a0b426a3d3631376054c4fc40b59a8e02d474f55a58e0a1c2c27b55a38e221c5c27b55a18c2e18748534c3f86aa30faacfce9502863e02256c4ad2b3b05dc9b3559b8d0a12f2accc69d0d46167aacbcc1b08fe25caacad14f0c79564e6b384c91add564614b82930c4a0d32ac7c5d70d7e0f3a8d6c26f2359563629084f48b0718742c14e198b3238629bdc38907724deaac5c029072d562607580e5081912ce1c483b902ee142c259859eab0b169c2e2922a9de756147795587855e4a02ac2c413083e357a779cef308563562002c32d000a0a022c1d26b052a026416940b5804e021c05a877d0f023d9c3ff827f0b060e5aac1c75b29361c9aac0c0e905a5504601e83a0a6cf1afc28553658ebe4cea8e9d54124393a5e24091a8853f0d4c14f90109d2b1b2c9b2411d87c604749364e938a42507a746c3b31d171234a8f4e899d0634fc1518e0a9d0f1c041a84e19850e40324a7d367129d149e3118527081d383690f90750815113604d844d081518062cb85910c01339e29394a2875f10dc74383af1b3210e474a85c120c9209690484490746002400591d307950ebe41283af2b0e560a1d7c42508620ebc005882507463a2c74492091d1920961d79029004a10c4212958109b62094a868e971c32170c2d48381010a04b433b8e8d1d160fbc0508ce71c1a010c1199410904b40a4ac084e71d310ebe81484392b0a560c7498825075e182c81480250862)))) (q (q (q (ReplayFast.packedGroup 6 0x265a0c2c185261957be36e86e30e95160e2c182ceabdb18742cf55eb802a05faaf4c72309ed1e3e38687190e95055e3c781569ea33d4467f5195a32a0d3a6d0c04327a124c605980b11261353e6b58da11a9d579e2ee8fc4abcb09bc13883f6abc74b4c96755e18c7a0df2aefc58d04b5413e82783f2abbb54842b255db8eb61c9aad0c5bb2b41576612d91351e9e08420f7c20d041207ba0eac1df03aa0842aebc6cb2b5123fe47f8c0aa5d30f7497455d58d824a82ae9c365154d0b9e173859eaba346747f555cf8e221a0aae6c461092d572e7f38fdeab43568432155c98d06167a915c5a7245547b602085c523d9570e9d58ec6ab8304dc00d55a7ab4e570448c8153122d57060a6814f1259569e490896d029624d2acccfc50e49426e325909a85230b84148801aab27004c25f55738146006a9cbc13b02fd47662ca829a9f0738b469c8e771cea3e0c7354e4987020e14724477da3b244e43be51118d160bb2886c62308213d763088f5c84c7098c1bd4fb7835639760d3801a806349f42dc80309c733edc71c8e5d0826391286dc48321653e9e9878fa71f493d66032821d221a40626e8c14f0eb20d8c9cb428d851a06ac86d82d09b8f0cec7c34dc38eba4442227c5030a4614943a58d01089d36c6157924c96fb16947ac484b88d22df23c8c4d510961e444724da79b8636c46e384cf1b4d36c626184c51b61370e6e18dd0839308640e4512f81ba192c897556f881a102c3118532aa47084489a8f7c9a0b08641ac9523208533b610c83631bd63d9265ccd0519da10d465c52e58d124b92a39cd01079545e68bc9472aad3165c2c88604aac70fc42e78602aab316443015555855e4a042c78ff4aaa3165c355554d84e23fe2aa2c6e5065155061388328a28f00248a355378012096289bc2a3226d54c62e783ce8ba31744302551d8bce17ac527550f8b4e00a41cd5277843e49daa82c8471ea6471aa79c475192d425635c82d9212a0ddaa6ec21f1435229e0b788a6a9b7088496d4c7d8296286a558c22728d914ee29d854918f914ee558853b1559535e2cc85910c850e861d0839f001216341e554c98cb2558aa5dc53d2a9515fe2a9857ea6c311a4a5d51798ace45e243ac0af03951a6e7ee9154824b16d49b040058cf216a4308869b10ea3d9c0928004a98b170489646c389c64152284c6c302ee1422a60c4391c8952e63be80b8a3731ecc3b39213060646e293bc16f24ed471e1128106871b152c1c64f5faa9e3d7c8e354ab82963632a47c353216d518e32688f29a030154680543d8bf217cc2cf50bd8eaa42f2a13c0af1f7912be35084af09dd508e11188f2a1e302b48784c1f983e07b2a09c0a10c4e0a5aa05d1cf081e188c39554098c9618cca3653fb81e6006a9f0c90d10754f76100818aa7770d9484f53b188fa3ea29c7c7210d0a4cc48105389a9b21a947f38ec72545147e0ca821b0a3d41ae244822520d54d861388fe48d87141c8aa86c305d93eb62dc8fac894f04b4253534b8dee1c9a9a1c5510afa081c8b1533f829e05bc993d34b06e54c8e1b781f2a64300ec09c84e302c120264049432a5c3174ca5c400f801e569a96ec00f2b314a3e0079422a2a7003c8a94e19801e38628e9c00f23a5497e0079558a47f003caa051f7801e54da015c00f005547ae00795308df7003c37d51e5801e54728efc00f2a1d47260079554a26b003c89a51b5801e535a8d0c00f29b54676007919ca33f003ca824671801e19c28cac00f2641067e007819ea317003c8f2515d801e4f8282dc00f20b501de00780769d8f003c7635121801e46827a0c00f1e8144760079194a217003c8cf500b801e402a60fc00f183d44060079100a01b003c80647cb801e1f2a7f5c00f1fd53f4e0078fd283eb003c0fa4fc5801e3f127a7c00f1e9d3b760078edc9ea3003c7a84f43801e3d0a00dc00f0035167e007859e9adf1fac3f387db0fbe35ba706c63d1c1a3574a7950f784460dea46ac21b11a9164e3268592a1631d3ca554d718dee35c283cc2272a89417611194c092271d4c9ee45d7834e244a282c5d70a0941361139550a033088c88d50178352531235dc6bb299120961f388249fb7003c8264d0b8ba6342a751c2151d45316e2328c5a9edb518ca8f41cb843e072a7b5c3dd26c1329e2a68ca69ed303cca094f6584324ec277ed075264538ae7178e2b0986388a77cc55b2a79213e24080b10c663f6a33dd5b5211d0ce63ae911c866714fc7dc43318fde0dca13ec337067209f433d43078c56199a182c33106660c14183884e9de739bc1b84ee781ba42126fac21f11e523ae111875711d51676111859c9bd71e843f483729b671bdc3944d7588fa42c20c1c21d00ca060a6b7d5690615344e11692c69a07003c075817d0d96502c95a9409012604824a8c6c1063d247e0a6814f15012456aca8d4492270b841a849118cb24f32487cc9318f211c4636490d801e1a943a294d72541242e11384710c9623ca484d37d251e466a31ac5850c6923fe604848912d923f6244847d12a123ee35e85dc8b9309846ba40458b92011247cc023112123deaa68dea91eb4abc1b948f38eae48fa478c48108d2247a475d0f7223523a6033908491cf087ca6e92b291cb16b41cc48e38a8e3eaa3e6c7590f9923763268f6b288d23562a4939c919f1d1c39448cd8d2e) (ReplayFast.packedGroup 6 0x122450d56bd8d8256a2b5dcbf712d212245fa56b99cea395c2128d38ad6f1d7c37456b58eb61ca2b59c015203d5ac635d928ead5f1904b3b46ffa79a103420586ff2bdd56e6adc91769937119c64d56ad9c7e34e421b8e74850f156c0f94255850e0952b55c5950b1e1812b54c63d214d358671f8d611b195a9e4c68c7508ea3242b52cb7711fa2dd2b51d21f2a5e475ab50cb7913a23e9c5ba569f8e921d1c349905aa893512462955598b2e5562788c4c31e215a7663f898709123202b4dce771c7e133c73856778eb659daa79c48929e554765d88c8129422852768ced1291517b6a8e8ad50bda2932b4cd05b08bd5a5e80582d2ad2b34c40128d82ad272c9449e84891645459655a8aab08e22aca7a0d1651e8158c62db87112c615a4671d8e171cd21e446c4568f99062c742f48c80aa2b1634a8a425584aa167ab46c4f709ea154425f568b8e920c6ab44cfdd0bb63bf2b30c4c12cc1597e71696039cee0be46c648999cae226471f55b7840e07aa878c36521e1147e29f851ea81311a4a04400585ea001246ec46911b947e637991f8a943087c84b4793842a1e4a20ac46308292d4e5a983612cbd1e460148790a71f13749c744af8aae12ba70cc58f1c313c1e3ab8f0690d711bc43551a1a36a468289bc027226d4b5615792d4851b03b4146457f8eba15fa81ac751206943e623a90f88a0b0fbca43405580aa1412a4ac52109b6163c20780150b2212f220cc2170831437610a90dca3d347a4a63463b88ea18ea437c02310dd47e63a295b6a12f193433341978466065a3c9c16f0f2541f63a7907c91571d54455427b86ca09ea6a3c4c11a8d3c1e2f594a09da7089c8fc4ed18c2e5252173c01b034e0b9a762cc7f18e211cc4c34e9d9d8610b47694d61899639aa3dfce751c7e380c3df8d389aa33ab474e84d51b3905163438144883f105477a8d61083e3b1220ac4151aa1131e26396031da110ae2158d3d212e34da215c42b1e0e38ea215c43108563912b43c69126623e1a00cc36b1f0e0062b42c2d9032635bab41c6890a150b9e173834ead03027c31452ad83962bea93cc015035649e2620cc93188242da54dca9b255a0d8c5ee4a9ba55a2a6ab3fd669069532e62118cb89d4b3a94758841d1d3d58063a98d0496bf2d7c0c650038e5a3b7e9a58564869b29ec3278ac085cf0a2c173834c9d9b3b7cb008ecd1b4d356e278813d252935466a890031ab5046608c81110421304e609874aacfb4cdc174567ba33a53620a2c685028959e63e68b6aacef4674b1487050e95027e04f840aaceb02f4061801a867f0cfc95b567384320dea5c7c7cd171d59c61d4919aacdf1d1c395566d99d23abc1f28ea886eb1d4c1ba4cff99fe3f748c783c68d371a6c74a533f843e4cfab35c5a5101d354676290031aa1104e6fc8e231c52376471284131c4d59a6171831e805b07c40f9802d2269028e10580a31e9d599e29e854b149159961ab8365152d598e05e80c32cb5598625d8d76acbf0d5c1b28a7cacbb0d3c0d391110695596e7a7801b042204fc18d50178036488480b5659802a48826a5cde51cc6381472c8e41082639324a8c9510dd110562178415084e352aad7d06318fd54de85b8c7ea78714ec6468c7f0a862aca29dd5af0a75151e9e18a410a8e29129e1c54927852d0e2a2853f18a51b1e5a1854514950ee62cf86c7077112d625a8164a21f05bc887486d9a6e38ec7348d891c2e21b4731526fa5ba1c9a8f6cf77027a13d2407c26123d9110611e823b0b1a54da0bfc31902fd104e2098615011e1104407926eacaf4c6c18d42958c4a0a52b2ad06317e901161c080449d3708f42df86e89a87350c2128e9aaca73a54a7c9154aca3152c7d5564fa13e314a808c9c116463e9c5934f219c6233541308dd8853f0a7c7909010ac9b158c27b564ba58235dab24c6bf02fd591e2d385a31c89591688e92caac873eac63f56418d960c8a1d7cd2d075e3882b1cc7cd18a5044e0899638ac7f083c02982d2868302741a0563d924e019c51f52f5928e019c58c529ba5ea306a347c6c5063512ce94d84b30d1d1bf638086fd28790c967a78324ac771d3c36b5639821a3ddc7a15373a6e6269c0a989deac6f16c438494b6abfb0d4437e95fcac6b16d489656338d061a2427a5631ab52190a20dc41b1df558be2da8ffcac5b4a8c7f554f78b9e53dab15c6fd06a1589e3a29626ac5346743744d5b8826356a1a1c6250685589e31486c4a5eb28c40a58ad08e071c0c97a56258bba167a9e4d3c901a157ae00895ea86870d0c14a56238d12407ab10c31322210a4e14982950016163c120561fa6c6351c51541b1ac2a4f240d84f3f8012004479f824083db08a40f6561d8e8a0cfc18d561bab1e4a82b0cd56f0281585e3ad83229a471c3c6915615822e043c10856138d8a1d2ab08c73f06a1583e68083c8abb3030caec560d8eb6540aaefc23b047a0024aef560ba40a3e4ab04d02504b5581e10d82171285581618b874a8a133e5c284560389a2369ab00cda709aa3b7a609cc130d8e167aaffc59905310ee61dc85dcabfb1c042cf55fba5c23f62afcc99308e2266296ac03525a94ff63448db9827a407a691c71b0e9534769fe8db89a37346c691841d1a3957de97083ca8d8b1b24362859eabe33cccaf855f58cae194c91f92e2abe7188c3a555f188fe)) (q (ReplayFast.packedGroup 6 0x599ebab849a919f1d0c46746c7acce1b1abb7c363153d425e3e690969edf484c7b791eea12f306c84b8b9caedb1f3454d48c38e82230abb5c71d2a3218ac62a8bab18a6089c32686672892467cb5753eba7d61252b2cd2af0ccd4a0e9419232a69f12dc80f9659269d438e812928e9af7193487148e591ca16b46bd56ff8b5e5bfabb4cb29127e490459c57679d2a5d547c051bd801646f2bb2d0250cb53b6e76d8bac8aab2a8c6318c4d175a15544bf5573876e11442249572aec74af47ef576192da2e646058223212d5d6669a97588e5319047e28728ad0308441a396faa9072b1c49a859d1571414e7a7831a9ed32a145f78545180d3c7637b905302ca14bc7a791df1ed2488278dca2328a53c5e6058bfb26c22fba789d681130e019450a4f118026485246eca73158e2ab455c88dd15853b6e6318aa30c9a520a767cf171d9d133e2678f1a9d9f3b3c2628ee29db33c7476d84c91e253b2eb5a87cb2541133e76c84cf1d953b667888ed8994f14ec65393c2aebf2834588806512fd5d76bae83552252310ab7cc7412df14cc623c866a8d1b48bca0f834b06921a349984acf8bd23ed22a0d3c30a8215345675759aeb231fabaec36315895d6e23e87ccaeb3320483c8986aeaf0fdc1f983b5092d5d56a0f922f1f0d5d4e0578104aea312dc9d59724ae9b5d34ba7c2eb2756373aba6c34f2cba08349d59712ae9716dc31f91212de15d267b79432ae8f1a8438292e1251d5be63a287491825565e6318c61189a4ec45514ecb898a3b2a820d2e10b3d374e67c96ba882b556c2b2841499f35be4acb4cbf997e33e421c8cb69b8b2bbc1ac8a3a9b5b374c8208dc5099236b2b11c3cd0892004cb1146fb958a02b44cc45378df614da33fc1e72065011633f8044ae8b255c0578a64ae4326340568ab2929f3e2479147d18fa25c844a757439f8a1c9aba0cd2f1c52040466a497d989a25f462b8c4f119a2f8a995d32b20795c4600983cca00b1524831494f8fa25c42498d0051262253ab9fd1d7057d5cf600980f7266d1dae33b876aae771f3457142d585aa2904056893cae7357cc7d940f382f603ca67ac43719e95cde66484d51a295cd668c81011b11506e6c98d7d05463462879c1e521e503ce079941a987b42dc61e57338df20dc2b98c1f3248e1cb2b97d01b245e027ab96c7450bb948ae0ac81cd1a02006a7a4c4b11e9118d61cb8635245542fe39190beae570ce494a57298d421aa42cf572796462904590853f1f555a0e556835918714796a7b859f23ca5a0ab00cbef155a28546418c3902965802b92c689096d5c8e33b812d00895c86145859e900f201c73a571f806a4072b11c5652c465482b8ec5b91f3915563ab8554873f16e41cf5715a87e5c52b8dca1d2e33247423a8a12ae2f5c5c05980b112695c5e55680ad130d5c5611580ceae274cdc17656938a9243ea667d5292d251ff695e859e85ab02cc0588926848b091466787b901621ff207ac65901ea0b52b88d1230b3d3cb600880131e5a3402b87ce451c460a94698506d80ca0874836570d83c6582ab85c5c50239534e24694d284af095c3355709a0b65c1e2468788ae0b3c9c86b57038b7a0e7e273839eae03193482f56ff8b9e1812b7ec0e926ed5bee99b82ee8a5b57cc206852d08ae0842b7cc48108fa25c2a16cac506b2310a8b4d11b06f61d4c6594f01a0c6314a758cc6118c63c0462c4d579d623abc3318ea8931f1204a16441f8ea645a41534415882a107c6ab898eadef11d477355e7a546579a780c4711f55329e6538ac49deb11a464b4c7388e231ca747c47d08d22ffa708cfab1705005e7808e111dea005c74756f5953a2a6c23e85d4ade7054c0a789aeadbf0054b6f8210adb75ac42e99676ad5f18fcb575681adb631c44c3847519014dee1d9968126f55bc638887052c255bbe90f8f709aaf10d46ab56ed832a146aadbc20b2b6d327623b8c9cadd711dc60d452589ee149427a56e9a3be14dab73cdb91aed385e3318e3a800b38a47348e171c02001473341dd83ba074c10847938d72127c3c956278e92589ab72c2ef27564adab71cd811c6a5b8617b8e12aaaf119c5bf4ecdaaae39d26d3cd811c4638d43c88e12898f3b346d384d3098d5b06b6083289a3b1b043744d1b9a36347421284371b455b7e18d81ab24a15756af98408aafb3ddc0b052c1a5821664abe54458a5e5112740d5d50651387e6c88e8105ee387aab5d31b05de0d1415f525389ea13dcab5852124a55b7699b8f3c8a4b149425f54c1abe6103a78ccf191a62530472056db930e320463887571dcd5b6632286668c47187c3118fe71de15b5e5068be502962a8aac6d58d09ed5a9e9d58682abe7187caf9447388e65a9ab6ac46d164a120c5914e539ca63652b69c48318990b96172831a9d7709cc75d510da21a3baca8156958652575418f50739a6239148398dfa9ca714846bb4d859b0a394c17c8e249e675a5401480271a313aee18f83290d8246b49504d4d8cc639d24c7cd4d08463aea239cf33131e11cc63b56d1ada21204234896aada325cc2358c00aa5354a423f847d128951262329448ad9f2fb45fb847117e95b3660d846718015b2eb06831ead931c24a4d56c78d76402cb3b56c58d463faaa1dc1372875060e3ca8182ad87189431095eead834b8c3af949b2a060c7ab5fc91d143a) (ReplayFast.packedGroup 6 0x28c007834b257a59a4947400f818a02fc15a863f0b5e003c12987490b96196c763848d09660c7c9d183f1076e4574afa42538e2e1c2c95e95ca801f1c5c385871d018a02fc15a863f0b5e03a485390751a8a4af4007874900a6399408b8253095e0b1e8f681b084a70af46df8253063d02d66e686690c7e028c2d7811f25d64b4c23180b506d61be48c8902105060b1c3a086e70e2e1c447ef86070b9e123431e850d21263f8427784cf0a823ab2163d2bd0fa24c4430240b58cd2047c2318dcd014616bc31580b50c0e3c142e886e50dbe5604ada969b024a131c76d40b58cd2373405184b70dca1b9c2f980b505721ca205ac0a30cd2373425b863f023e12342f986df0b5e3fac32d93df0c8a118c07c85df0c5614e439185d5016a0ac465340b585820a74163901d001624447079403016912de08f848d08c64b4c97585af1fbe4e54aac85cd1bda56d409284c7096e4884b599282896f424c25b44c789ee568cad28fbe896f150425b8ead0d56131a756cd352c853a662d787050e2252da68ad41709ed23fe68a84c91a1919a6334849b13023982334cdcd0cd20dbc0d980a3024a0aec1588287287607cc99185390e3a1c2c38b97631d320b346c588ff203a002caad83892d3a590a47fc1250e3a362c29c862b08c6590c80e88ff0016556c9e14e998dbe1c7409295b51d32196486b800920393a6624b847307e23f5cb4842cb80a60b2cb824e6587e212cc77e4669814619a437c8dcd1cca3a163038f051fcd39966e686690df20dac31f80a31cca50f4158967e9ccb37341944e358d8a0b8c9a990208cd3028c2d78dcd0cd2181c78286050936260437386df257a56d437b8e630a820494ad246698c7e028c6e68329287a19cc8da86e50d9a177c315812505724074b5a801d0a72362c18f960d27be19143348e2311ca38d26e6c2710145175654e85d5153536666cc8eb31b9a0bcc74c4de19fb60b326cecde11cca098466d498f931e367475682f71d0926067978f2b090211f44c053e7955e2adc4d794db156515aea82856a9b33366417c96e09b33366417a8d9ea787573ca0146d38ea21b4a958ca4f015e251a827c4f709de04e48004e3d8982020c60e4c5d8ebe58a239ac22d28f9160639a8580982738f472384c51c81028e62e8c1301461d7419496c12d621c7438295ef0caa4fac2bc4c5d98260fcc31f8c5c98270ae415d8c129cdb39b4261ce6b098638fa609c0a3045618fc32082b104ce304cb3d92c70aba0c8c10282072b2e1b1480d93e70635304e05192b1182608ac3ae862b01064f0c08f85790e3a413a9e1c2670562028c9588c130eba18fc32093c32d624674b14871d0e0a4fac32a874aa78708ac04183232ece1b149e1871d0d56599c38296f10d0a112ca2253c384561d74315904f25d6423c116831b2b6a50e4b3088991899413e6c58554982708ac31f864107ee0fcc245909118260ac4827967b0646565cb789358a09f08ac3ae8083209e59dc191504f8c565d9c36296132de256d437b95bb099e23dc46e4c1387e60fdc3ae8c13209d4ac631f86412d8e0ac49e14c13a562304aa24d67b065131763209600882b4b4c20a92ce81470ac40514c5b98b6512423e8c5caeaf00cc7c99271026a0d22ba5cf932db749ec09981352c29599e3889645ad4e1aaa051c2bb01452f565ea835914fd5806b6d8328994f41d46a284968a8314ec2a08ca6abe32e641aa8ba4a9530d5451e5017a16e3022748c9e900ca2bb26dfc6f3119e405c2b24d97a0ea53e480694a90599263e4c78d9705f23a424c7c2f305ea36fa239c4732be2263aafac31f2d120c6aae7d22d05f20e2aae2ce3b1cca336cb858de08d274a3c7e28692ab6738c466a8e232e163762acbc6c52a4524be54d8a9d08fa24ba991c563264547ce8f99212aa4748e480081330635097612e831d04b133966608cd719a61e44672543b841a08240f553c386520c8c11b826705cb571417248ff91fe5d82228c3f708a20fca7f2d5f5059d10560ac815b2c890e1e7ed82d08147190431f80a306461d6cb589629070e047cb6d967707e6467c2494387aeae599ca1d40a3857218fc32086c5082a099c18e8237070e5d9c17289970146578c96992eb023e406c18d916d2eaa59847f2959717c93f961f9848d212256d49418f1d1a6a4f0cb0040a38c8218fc36282e52a4618fc32086c50936125cb3383f3251e112484884512b9e028cada831b2cc25d624cbd1bd02c23d3c09b831a85cb4034166820f05ca3f6a1c3c63f0c821b147f2899725a64bac80d831b1f0e0e1c27a871d09e10e1e7c39269070e49c24cbc9972b465694bbb9522932f265ca91c3f7287733bc69c8e3f2b6639824cbc49b092e0fcc2248451076e028ca918997045d3f9631f86410d8a5d2c166820f1fb650ec18d44158c7e19043628fe506521d6ca6c92a10d765b6cb3b96c7047e1c74382919f07e645540059323269e4facbb5840d0a5e1052bbbc49b0d8a5bd41f9568186220c4cb40874aaecb1d04924504f8916413a4cbc15b02b244d4ab9499581de11824c7c98f132a11a44cb53fbaeca1d2a077c0ef27f55bd6ad490910e953b0618786928cd35bd43348ec088ab11549195775a28e0f3abb9c35515293cbe67e8f2f18a95aee23e8a9c925f5aec54d8a9d091224babb8c2e3207131ce6448c73190d))) (q (q (ReplayFast.packedGroup 6 0x2472871c2b91e3913262648e3aa1bb1c7c67750d78456020a84bd2dd233a54fa0b0c03302c13c7684b8237057633bc388863f0e3a16dc00791ad04ce204c81481f30d4a1a8427083230d8a3c746e695d5037d425e7fc800ea12b064c86e4103844644640814e5d8692481c72e5055a13e2fd2806d59706453f7e47b89b29db354c41f8494f83ca253a767cecf1db13f6e31f95d09faf026cb4c4ca785c2329a7a4ca21145611d44904c5b8d421c1438890e288cb119462d402ba39600aa77cc63d2e5d12d60d28ef8867f1cfc19f41a9835212d22acc5591e910b2631082c89f7f08a4aec427d8e6e09f20b8c75502e13de63a096209edf08a4b3141b1822e06c2259c59109653d6e38a96369e5f0d5484a4f2b812e502a78ac5b723ed0cfe3a3833e9e271d6c93744ab8c8e19243d743b989560ee24cdc99b29e657e255ec5af0bef17dc2cf492f95a224bc55e4edb9c82363c3c88e1c81df0edc0774ec986ba2b6a0adc15b02b2006a732c36306c229925b1d66516c52dee52d8b6316f2274445d8b7095df15145324953815e254a56bcb8516f624be325965881eb5bbc07a48fd91fa5a9222bccef246a115a3e4ca3b15ae0d7c577445799de115c867458385da0bac09f901a88af18ac6778e651ec2160c3e4858319de16ec3218241001254547648f611cca0c8c22b875d2b521b2c1388dc088af08bc2dd86430c36488c7b080cf29ae099c22b8f792dc61f2e6c594ac88af5d5422b8d7711ee34d45564583864633bca8a85bb0f9624bc6e98e6527be190c91192a90c563b6c7bc82670b06425a76dccef0b76090400692230c863d84a6b82ef1db6406a497c3231cca33bca8a85bb0f96190c9118f611e263de4b71892f2ed93c4ead18d4a9db7568caeb85248f93362c3e44db38eba154c6d947c9950a2d5c4b68c0b2e2e085c3ab83650f913b2e0568b549d672a145ab8c0b17de301c3ab88c09d0b02c4496445786260c442b287172b6a352c7429755245e0bbcb7d8015027e548422b840c9d5b5654a094e8585924cf4b7d42c985924dda732d1c11cc923f674288fd08fe2562742c95709022e32732ccef246a06cc67794d707a207cc14385630b7609047b09223001a44a425e82ef1b4f35dca568da69c1f55fc3fa41f18ac207c2706d56307ed3736362859f20b617dc12883b50bb937061f983f709160f3a0b1c03902c536fe99c850683071d5c1bd94e30fd608040c148f191e25c626cbc5b91f3a4c8a30cc6191ef259746a5c3132b51345692c853d0a962a1a22dc45d08b619541e64cff893606aa67ec303085d33be007803b0c7e1d6c2dc8ff904e258a246ec8dd09351f4654e907b153500ee01d832883571a4c730403b84e20ca4007803b0176099c19182b904de1f44a864059a2463de4102820d03560c4c02c965a994f370400d49958d5e05bc94885008fa316e431f86c506062654a72965f0fa126561f389950f96157446785dc932b0f9c24b843f085d26067c384f28fa3374c73047cb8eba3f14a17469399fa2602165cde31ce6484c66e40bba052003a01dc00f24ae00ec05d869305960ca42dc83a306de4f82361c3e7132a125a165c00f017600ec92b86c30fa23d6c37386df2a3208bc18f815d24e204cc09a831b0f960b2a3e8c6c325c65aba361c0bb06511a4e82a800e8177049405d45d588b21ca205dc2b9001e00ec2dc83a70c7e59ec92b88cf0d860e8c14e83230d260c0c2ea9271036608ac13782bb1e721f44941843f01762094217ccdd1ce6378c7b78e4a817733747308e731bc639c469c8cef085e02ec90947d18fa223761f395cc8fa31174394c4731cc11756461831b0e52082c103820f0baa07c47be469386463cd412888c30d251ca64678728837f38b472b8d391ce239ac0df92968e53230c2ee86928b2f00349068597242919ee8a3915a81df03bc22f46699b12397c2658e3a8a6f477c29b4285850a37822ead27b0182094a2aad55303d51436b2d832280573e2401544c784de3aea03dc07b1d75003e0078ebb04de003a257c7112e8d0c96970804c801f003c1eb84af064912de95a960e895f003c1e882712dfd11563ae908e87173a5467f438989de345425f43278b9e0f5a192d4bf001d03c683a80f0864340348778de081e3365ca7c858d01e1028eacf8322801f003c115800f0eba028c2d78dcd0642181478285cd0cf6028c00785af1b9a0c842e886070c0a1b942e68f050c560c9409282b126b20b3c2aa4321801e1d7484582bb06410c96ada969a86433734051954505720ac40518125001e37343ae863f26b20c8436f943d236a5ad42a983251b160c9cae18fe6864f122c1f8967f0e9611541c489872d065d02192c00f0146373431f82b105720c848da96b50aa604949ac85df20ea38346c597691e260e2c916940305f2525a190c12526b21d742d7862b28f23f7c78a82cf0b9e0fc46c5848b0642237447b870b2c260c9a190c75d0dee4af2173d18b2cb5094e0ec922a816b475c05082e6801f028c334800f06de031c09295e2801f003c05a82bd056a373433480a304a61b9437386df2d6a233c3948ecb0dee46d42e791cf06424e8c6a593f70a8234548804321821e4602129c0c5017e3c547ef8607064a173c2e693f707e2045c087965b0641003e6e680a30e163a1438b870b016a0af433482b51b9a) (ReplayFast.packedGroup 6 0x5604069800f0b760dc412096770eb6003430e91111d0d034e971949b06a6047c81492eb25a6034c3ad92a10d76535435f86bd0ac21c64116848f1b86046c25b9751089a35dc9e54719823e118c9698eb309260824b11846123c235dc3b491228ac34a843ad848d07e61584ac78f3f1de5034e971949b023e08e415680d3045a317408d86291b861132069c2ad023e40a40694561a5c61ba488880132b1d034e971949b06a6118c3ad92a10d760daca6a96290d7e14e431491e10aca35dc2019016814740a405185bb25a6003c19183710e3254542b040a3823e40a4975826701a608b4248848f0236039c051832306e21d746e1961d089a57dc3b4837d2771028e069822d023640a41338237223a028c116811b023e124497584b71b861134620934e81a7034c1a9811f2052118c6c5909481a71f24133811f20520fcc246835308c64bac069957519f6481c69c40d386460dc4b0e85390e3615949708f9f0636348c19d8d451b16034ca0bc37d2c853e7e3a486cb2b023e7c79f83cea12b52fc89147c984ce40a484a92eb064640cc18d836b06a6047c23192d31f0e05942a087c8a12b0d4c1b5811f0a72118c3e450739ec636f2770cee120e5405e80b90b71782325c6218a29158a30b40719094a817181cb5585af1e0a4674ada5403aab246ea1abcb6918660d5c5b045c9a8ee1724b2153f98e6e1b4264ccc9908ce32aa9f5c6f91d931d743934c1da5c20f325b0cc63245a3b24626486b90d62d8460e53e79f5631829eace95231e0f3a9e5c3d506fa31325eacbd527870d8cbb9486b90d62da29a9c6012375476681091d92e854d3e3b4837d17c531063b48e7706fa315c34b8c4c8f9339dcb568c4120aa1a5c3e451798ea62d343aa8b4a98db45e4636533d84ce0abc166446d88da5b5299ac7cd28590f2637c95da878f0f241e3800929692aa6bb78be28bdb17b451f8aa90bd22a9a988d0d5001d448e85b8c608dab179c36a486b90d648b46318aa318b20d949b04cfb99f638868918a5f06c62d5a587ca3f161e2c5ca378add1c422c32972c713252f1c1c3a54ec9a6c231623e4caad266a31fa02bc05700350d6e3e4835b1d9228da948d3f72cb549be3318a9c8cb7196c7f55259a7aa4eba435cc4d18e2320463d886b190548b66268b690c66318a915c58d2aa148867e296b4a42b42dc5525207aa6e02cc85b8ac49d9f179c767409d813a0d14aff96faa4034fe456843c187824552772caa7154a11f454f4ee39e3e3b867728ee30b523b82772c5a30b4a3b92718ccd51bb201047118cd52aca38c27aec41d1eb9477e6c883e319812d868108b60883710cc20d4b438ed22d0a04fc529013d2d0eb278a9f168631428e7c5032de9459e48695daa1df536483ec7410e8a440c27587269c1f383c43d4d4996b60d945444d439a863522445ce451bce222c67144b7a5a612da77dd2d31de53ace877811e9d1f5b3c74796cc9a2b3eac60d4b89992641f463a4aef97122bbc5ba4c9d9a2a3aca211c43908463bea236cc9d08d945762f38a22a2b716e432192a92a2a53d430d800922cd319e55288c118cd3a0e7418c90a1df4f2c08d5083a2024baa5b7c41723a9212e5b7884b2aae2e327d0d49b1e253c5e3a396249d672a2460a854517e93a0e6598b8d19622b443a988c09c430864a0447919c8a3a0c71087911b2500167338e291c020a8400247d78fae0dca213c4271c893aae831898c9b7b1c9cb9697429ac7358c6de81b91d553736af082be9b6f10cc20e8db68a1345542844dc1a3be09bc0284ad78bfe0fda497c5b722b9158691186431a9657f2297c249229d01468ef80512bc910d6224849680a3438c02885b7086a457438287110b6e477c2ff86dd0d3a473a21ac0510e3a1c4438f85b721c61a8421a8fa12a2a4aa43219223019e545c30c8d3516c638b221ac52f092e508402886a121c6477c352871d0e3e16dc34a92351fea10d2297d20100a110d6231862b03e623dc21a8dcd240e4f9a21ac1f311ee1f344974051a1c6477c21a85ff07e6014490a84632d364a8435f949b25c61d6c31585bb04ce3fd4b148edb0c3634d4a8e4051a1c648d4297843523be17fc95086bf0d7a0fcc35d831d08c6438c3158d8b1e2e122cb8a85611b8215dc2a98ad71d665c5c02897131bd13c5e6c5852f0e4614e421a91df0bfe4a8435e83f30d761d6c87184972b5e112497185bb1fea58a4af694030c3252b2297c43523be17fc95086bf25c61d6c871855d0ac6155c24b822f08a24b9491a84f488af38b481094ac886b438c22b87190e1a10d4a6b832322aa1b2c2dd9040886b115c386871906a648848ad90e30c5610d4245908329ae4d3c04180cf099e4a0c2978f17290634d443c814b21dd10d687192352442115c1a9915b08c6438c6ca8e3f1ce254dc21a85bb1fea34e2910d15b21c6485691a84f6a40f186c69a4de99a3234fc17b8d2c930b197c42b89849baf37a46b982f71bad47de6c78e7d9c3a0bdc73e4531aade14c28efd1df21c63b428efcebb06525a5435d87050dba1b8c2db91cf87e64106ad49040a3030d84a36415d839e05728aed4d70d553b6eafd82d29b5b335c0808d30998f3b6c73e45c9998e17246d6515b8e46115a51ec6c92a7d0d6e1b3835b1479448e85b8b829f3f1c0c1898f9ea2330024077c01301dd43be5098a1d0b3a)) (q (ReplayFast.packedGroup 6 0x155c0518117021e00d41338239017e0abc0a183a3091a0f9c8b38fd50646589c1734143814602fc05a8073006a06040a195830645060605182af017e02d4039872d0aba3d8c08b810f006a099c80d86f92072069caed8f7922020c8c17397710a4a0eec079c0f30925050e39685630aae045c0878f4f058d02d6039872d016a4e8c03980a3006a099c12f8f632b0206047b082410b1e561c0a18a8d045a4f220a1cbeb20364e8c0cd81df256a1f2c0a18d5110523a3c0a78d8083372d4c0a18d511e62351c6c0418184ce01cc05a8beb0146097c06382af232240a4861853927462fac2b28edf0e821d6c191831b2eaa54840c08a9b153a394ca269682830303e47298e30816b01cc05a872c828703e471840b5814640a408b810f00e600d41338f632b02050c12093810b1a163cac3901b03021244247875d1b8651cc9948d7701690606051826700e63d8cac08035028609042c79587270258542c8858d022e043c7d0832306325d9c7a781791ede36e404b95dc828701cc7b180a3022e043c01a8267047202fc0a18491091e1d743938dbd0e8a526c37986f91ea20c8cb7d831a8287028c15780bf018e099c0399029022e043c231803504be03e42b28edf245e1d043ad83232cb60b9c7968d77266a38c2039c0a32586099c12f80f900e60f7c71f8e7519ba378c766945c80e7028c7fe858f04ce01cc95195812b0e40cc2c882b7006a4a8419181430416595a0a1d61506223d3c05e8ef2816b1da41ab407381463ff42c885a125860adc1a98035014a099c12f81e921321c3c0a1855d0aae034404a80b506e249e418e8e390a7203e4b2a819b00e640bc92e407387be0604039419ba05e3a0a039cd891c7601cc66d40b5814600d415b80b48287028c0f492c3028657941ef8d8b15462834a558be4830306043318d9119c201cc72141819116364c67181810f45050e38780a3006a0adc0f480b59ffa164408b93c901a24bfc04a83711de60c4493c40a3823e066c0a1803d29ea0f9c05180b525d6099c1dc88c3119e13cca6c85dd1ec216ec133863f27090ee608f803d29ea124420a93df07ce12341e885bb0c56118c97592d304ce097c07c85390e161c5c2ab92331ec218fc158967b1a8a0d3c19186c52c260c6c32293ab05de1f440938d2f1bb233547138e250f9208c404487748337028c27b8143001e16ec051811f0e161c5c2ae85572b42535ca8a86432552186c1dc848d03350ee6007951529ae047c75984930412118427a91cf2e2212fa0cdc4f507e6473c0cd4143814602d41dc8142930339c469c84391ce90ee62e0803d082a047c23192eb04ce1cb42ae83a307ce459c9fb90731c5a1d0429c803d1ec20c8c18d8ca71f562a6a1cdd1df1b05050e05184f7297e03e412f80a30982099c05a8e31082a4bac0a196ad082a047c23192d316c63ccca5f84f509822aa49ac902122ce3e5cb50830307365c3a0a1c4f504ce08e415f898106fa2aa47b1855722ce560419181430e820c6c7c38fe105160ee24c0d58d243d02d605180b505723d84af440b5814602d4969856303d90f0684f8b74816b02d44358d3901460f047b082ad09b6047ca8683e704ce1f247018e771b1a39d46f18e6b1c96184404385a92e4521aea4d94d48eeb0e040218774816b0f0405a950c8f93007c0128cc0816b0f041918f6101464bac133836b016a1d0438d8981063502d608f83c107ce170413380b50e331c9481995e6816b028c6b883c11ec20dac08f8491091a0d4c2318539016a595485b8d8d18fa497205ac53906460d4cb5c95d50d5a0c4c1d78e771b1a0bdc05a43c181464d640518353078213dc27a811f08c653642ab86bb0d7e1af425f8013096e0f34b568b42896f12346d443c1814613dc13383230e3613dc29c8353023e118ca5f83c108af5ab4b2743c19e6635c418184f509ee130408f92eb01f212341e087491aba0c6c1be8dc71dc20e6e78f839b0fea1ecc16543c1891a0fcc38792e12c66348c365819bab260f3a069d43319b101ce0a58072816b06848178bdd17fe30540cd8c1a8147028c11592d301464b3c133902903da08a4a3e92d325d608a495a8ceb06da1c6c3878eb307e64b841e780b52c360c8a05ad59f2dca4f52051d029016a003c2dd8241001a002c05192d304ce034c18e949b25c656048b7834f05d24b4c95086bb0d7e407c6bb845681a740a405a800f0b760904006800b0012028c133832325d64b4c08f87191a8a406cbb380d3078208b4247875d096e5b943b4886a8e3345bc30e926b2b0238d480540d3823e118c969901b2ece0f045a980d2878312341f99515079d02d605195830146099c05a811f20523d8c39695810a720f04116875d1b86046c393844d01ca1bd437c837d052e0a7c5bd43c18646047c814846325d61cb429c8f632b023b7c3a0831b0782504c1be85619b16590a1e0c29f2ece598471040b58646028c8148267047208dc05a40d39dd238f489140b5857e4bac08f8f630e5a56040a1857525d61cb415f811f25a6034c05a41438e4e5d0c37a86f30df24fb48c740b59ec6560439682bf25d64b4c08f8edf0aca3acc24987410e7e082418d80b50892548425d8f87078219c205ad3f708c2177405a40d3891a0fcc76f85650c7a1d04a90831b0d2212ec0a182ef077619c2051d02925a6099c051831d25c6) (q (ReplayFast.packedGroup 6 0x29440298a61115e22b43a786af0c9a036c10e816f28a645ac3f587ef0fce1e5441882030f62062c8c6808d0a3204bc19a805d00c20672028c05314c205bc10f8e3500a21d4c53394530fd61e54418887f0316466c9be8a5b00b60ea42ef83f50916303452e40519c6a298c3cc892900a62984534875f0bfe0c7452a8a5304d6299ca2987eb0fb6452c16b878d278a526c3748a5700a20d4c99f8a5f29ca157424594d514ba18ac2ce4051851e3b248ce85b900a11e365318a6914ce1d5c0298a61063a2954529821f0f1a57bc3758f2f0df2295a135c05b04d6453c5338a5d0eae5bda71ac05314c229643cc892902de457c3ca87eb1b9740645334a638f3224a451b805314c205bc7ac8a6691b724a43ab84811dce3aec52e848b19b51e6610f805314c2299c3ab8799146e514c3f5879510fe1f7452c943f1b9629a23eec16f28d51e6610f805314c205bc3c693492b02092452c824314aa1ae40b987dd10661e64979818b14ba016c507405380a6296446d8a690f1a1d7c35f91a10e95014e46d8a691c6a24a452d8a6726ca4d5c52e822d043e014c528875706f61fbc40f8dc314c5014e9b2875f211e0f4435f878d0e963994a7c94c70a0e05dc3448523097a1374029949a9ccb1e34ac04e3591b629a407c806707a238d418e808119b938d6533875721be295246dca670f1a38d452c880d14ba303452d480d89160ecc40688db08bd30363258e651f2224a2531cc0d14c538d65328a671c43179c78d4dc7843a019c3a994ed21091e36533878d14d2388452c85e71b8e19146fa89a49b8f38845328a588f1b388452c878d14cb299c23c8a5a8f1b38d42ef89a514ce388452c8a651252019c6e386590f1a29426e3c92914ce539c52e4a659c4229647418a5f1c6a371c5328743211241bc52d8e87872238fa741cdc714ca344c71a85df134a299c3228929043a23ca710ca67134a38947108a5d0e8619148458a5b12523996235821d01ba514c71ec6670fde1e2c40f9301020d38d64d28e350f6e020c6c64e358e925362458c8b1236d38966e38a649c43122c730874314ce38842408a5a9c43422c494458189160ecc2c04dc79b8e1f322c0c7430b01371e52d847d14cd36f68318c6a9b73186cab84da9852e3bca6a8c0751d75352675d811e9a8f3aec0914cfb9db20fda675c1e52e953386115930699ab18943a54ca787d6489a62ec505001d0a06308828098271fac7d24b6b844e53725a1c07b08c92b4e3a1966e926317e48e948fb8b9e0facaa446e78dce181a44dc55109524d0c2be874526bd21763a583131b9d1c6e4988d3888af085c05781c28717453c32c960486af3f741c5407380e6047c8e0835680e701cc0f8835708ae099c91a85bb001e3e741f38ea711f63f6a22bc5fb0dbe1b9c8e695a9001e190a1abc073024a0d5a0f1c1e32e950d5e03983570e36115c39681e5023d115e22b871b86ae07c4039811f01062b4c877435786ae560c0f8435786ae115e0f88073082b079c435406f80de2174908435780e607c41ab90ef01050d5e0f88073228e020c1ab848d082a0fccac794d8882b020ca4d84e929a90d5e1a9835703e201ccba58083228e118ca869001095a526c82785390e3630743b4845686af01cc68980828573163c89641f180e604945a1811f00e60ae491a82b9168601cc1ab8083237a476c11481f104ce00e4a6282412b823acc2c68cd5064507c65a1807306ae020c114947d0572097c07c947f092252941338039048246c4965858d0b42163c9e393772b1207c497b814118ba32d43b48def25be304c626435786ae2d0c039832304ce10545b146258c4a0a5a217c55d0e590d5e5a1807325a64bac1ab82b900e600e4120858f04ce2d0c9759273247210bc14b95812d160c8a217c07324720ae45a18efa86af33ac65392ca85732d0c03992d3085e0d5c0079257057254f4133863f201910be5a192eb25a601cc2178267057e00e411c8b6b010646f4863889b2eca47620f8c22925a607c25b5c41516d5335674a84b6885f01cc217836f010510be5a192eb25a601cc66a927304ce08e4156923906460c0ca918b7b0e8235c4205843f089210ba66acceb27de329e072815a994354348274c7d8e960c5c9df4c5d96ce2dc45bc8ecf16ed2deeb13831a968747045a1807316f6582c620c1e50e592dee03980c71686099c0418b6b86462d8e83e9522968701cc0f18ad3856e582a565c22d28bd2a9655289b915a648c4565407384e201ca546d2a91fcd283e11680eb091e048a461c73b25f5222e2108ebc8fa339946a447cb8c86186cb8447a3942211f450746c5956a120c55945d38ba611e4b7545d397ea120c5fb4095812a3282292c36515490eee1b28aa287732db423e8b6a83d708a40f540318062003a0f5d0c503d50d5e2dc800e85cf174ca3042c78cc6203a0cdc30f2e250276188809d04210606533854d1709028e284939680e7028c8e080728287152c57740b587ee1192039c0b5098201cc051803504ce097c07c814317d606047b082410b1e38c4163819b1ec6560494042c78ac6042a0cdd01b213238e45b14181828602d403980a3055e031c5f5872d0aba464429c8e2d15362a74730847d2cbe59520a1c0b5098201cc051803504ce097c07c872d0ac6050c7b0938101a2025480d8b531c61050e05a80730e5a) (ReplayFast.packedGroup 6 0x9bc02c81e5048e020c86381612362476c0e681d914c2058c0998f7726f20354a5f845104a619cc61984c31ce119ce33984c312fe318c5f2848106aa469a339ce2f1c3a0cb47024253989a2f8c61883551c55091e02c894e83cb3104133899c80b30aec02c8e7482b71fd48dc87f680b304947398c4105760adc02c8323293e49ea02cc26f04ce049411c825f055e0aec15b829d00660c0c5b181e50182056c129803f00b208c42e282471ca21ed466c8e251c9901662d18dd51bba379411986110702170c33980591c6919ce33985992722217c20784211bbd394615b82bb055e2d8c060803304a60c0c2d181250462171490987b51c9a016433986911c9238942c586111bf9393615d82b70066030471ad07d20a538961c083a9055e00cc2d18125056e48e402c86730b161844701405986220c4c93380591e2e45ea707c43311f1058e0b18348933b0abc15d82b7059e26748798ad29883418415d82b7188249ea6cecd9d2b893836191832904ce265a377d10315a63faa16ec6ef05ba44f20d1d053063603149754163840a08340d181628a4708b4291908e9b8f142425d4db781d2351a692cde71baa349489b8dda89a336342688e7087fb38546c182f71c8d057604c83fc826b04d40ae4929a46e3d8485f471780e60ca2385c70b05761c2c03d800f07da047a385ced100f617fc0f842b5856a24a43858717204a09b4bb18ed10dbe4a3c007831f09b63b0215ace0d1b6e38346e387170aae1c2c03d800f1c1e0fb415a465bad76341a15ac6410c7e047c7b682b52ec64af46a286df0cb5383e38b8a509c1b01ec0394dcb9ff20fda6e3c07b00e61c5c6db807b001e0fa45284db79da224a638b807b14a11a2e34589289b5f3edc80d4dab9b564dd451d4dab82964ed2558d04b11a911c632584711561368e352856309e521ce43990228e7b1d5c358873d2031365e035821f0eae17ac1314d079a0e2a5c1aa8a809a0f0d641b18bd699fb58fc98145d1886e4f42134c2690ba106e60dc8050858f04041634c3b84e24072430c8632a9d17be2d185ef10c23e3a60cc26f00e529a6a6080152b61299e133832890cb39fc6718e0f1ca119f673c8cdf1c1e39322ead0ab20311416044906710ca44aa216c3f308920fda1e9d2ab057d03be007807786de03bc1e990e3018e10b492b80772a7a1414969442d81de0f4c87180c706de50ec99191af27dd03be5338c19238a16f47bf85d507ce03bc0f5822b1cc239c473a8e73085a54aa077c36f1832299c2de8f7f0baa29a48e281ef14c213847a595bf2206142c35280c9018e1a541f38ad304561ca4077845d226a19f47308dd3133e39c473a8e2d1da610b41aa8c3a8bab0dbc5348a67183247140f785bd14c213847a58ad3018e33f422f8fd50456175267eca670b7a306453084e11e963dfc35280c103d60fbc683840b087e3fe41338cfd0645341e60c8a6706de29a48e281ef15a6031c11588dc983329a49919028981b402c6834a699026299e1b7949d205129963ad85f50bf65d0a531d0530645263e82681068e4f41341bd41eb84e207aa36dc27300e50f4e53190d4850f1d04ae341ebae3e16d40f59031264507ae139903106de4074005800d07a60a1c2e786050c063f141f5875b03d50f4ea0186db06de07cc38387130e3a1d2c95e946925b90a1e1b78a650eb60a1c3a287490d7a3f6c393428786de50ec1438ff904561d6c0078f632bb6530437c91b508c24adc2328493131e354c1e98be294cb0dbca1d82871ff208ac7788607272a103c2308e0d2bc6125a3fec7130e0e1a0c3fe41eb83d63c743934a63a4fa365a530c0c9074d297e033893c94bb1be49964a5b942a32046268c83115e261a52cd22b0b7e572252bc72d0e5648ac2df8fc494ab36bc6db8dab0842368a467cc3906aa2fba411c32323160ca2255c6f50de6497a253c749119e58c456943fd98320b243a540b981722194aa740df825a00842e18763104612ac3d791ef094e0ff406f8444838f11fc5aa40fd83fe03f40e3495392a62dc2529c4c1203e133a1ddc3bb16c129460398951065128de0cf8eba934b15dc27b4929ad025c4a406c5910b1a3c4490645818b02203246dd3991d2922be2438dc6915b065481d47b7aa0659223ccd70320de5442291c52326511e3635f874b23ca45d219ac4950af509ae1fd8783103243e2028c051134906768ae901882af0804889412989363982029c6790256055a028ce2500a229440298a6102de0cd4494812904d62962094c3351252372c0298a61033a1a5428c8a690252014452883351252036c10f816f0fd61fbc3f6879510621e2c40f886721a6140402d8065075228dc2ff83f508c6122c88b8a5d14b6299c32584450eae109474b412980a229440298a61066a24a406d821f02de22bc45687330e761adc35c90f70fd61fbc3f3879504063f3442b82c3011a087c0b792b321a604a402e806500c2483c8b045b982de457a28cc21f1dfd0cd65338d1300a629840b78334833b06740298a6102de299c19ac7b711cd0a3e75d8cdc833b0144528805314c205bc0ce8a591a2624a4135c21d01b6019c532810929d61e1a0cec19d1a2624a20cec19d146e019407c8a6711b6296a0cecd13125209ac2ff819d14d109ae0288a5114ce0674534949b14b61204a50862b0aba53520cec05114ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e6688dd51c12382c7038d2902c638027aecfa3066e064c5614f5992da302c6018bfa9ea32ca459c8c03127d3d1e78c92ab06f93cfe4998aab08ea2ad2797c489216d3c868b184a9290106a600a90af0d5606a42084f1fadca0054b9e4f1da7820a6a21ac43506f93c5e2c190389e23087c8994e338c9611a4a588e33180538f6111864b01ba38f480c4e33884a43e2711ce331a5e10dc7114effa016429a07bd1db01ee55f277dc21526893b7611082151565230ea2885e70906230a142c00b05093aa66f0939a861b1fac3f387db0fbe5104186432184ce08e411b832084d31a8c34e82689d2f01ec42f40b581d202d2142c0150509397e0e58af29cbb1a743518255063d37860d98de1142a5bcc4f74de1829605345f74d9d82960d8c9c6900f216e07f402d84631e8e4f3a681cd03141d366e89c94b896bf05bc3ac938c92a71d6c35286db243921ce53086a50dee1bcc1c4457b9a0e0afc8eb837c8993097c75d9464895b0a947f6428980360a24120441384ce203411f43d9801e48d202bd0c9095a015a1d3d4370896154c24940b585060b443a380b486430a0c19043498366052c5af88f4851b29340568ae4834f118c0d390c31589069e563847d155905161b593ea826f5c5c4a98050821b0a0c1a4820d10e502d6141828d069e069c11b801b04963782025c6e52725005e09b8017006a447408680eb01d2043c1078209041a30ecaaa804b0b7e49340a280c707b20e9c05a919128be341c7478829280245921d3c3d9009600d400b8c3b026e00d488e820f041a05142df810d01d6043c1048413016b1aac1d394990169104e92680c7006a0434075810f0412104c27383f7258e1192209c0eb021e082476e857b1faa3a3c414846706c6052c6cd43d98096493401a820d018e03a4aaa8137021a03ac08780e507b240a473a91c509c255bc2098e6308423952209d1911a0e3aa21eccc3b07b2464471483df17a90f66af291aa809703a4aaa8035187604dc086810f00e63fdc11f8ff9018e16342c795890095068e71c8d9c809701cc104804b01d60fdc9e383d90e2e104c71c8e96826f043492d807320e1001672f8005099239a200bce5d006a447409c8137164203ac074810f01ca082410695550346491c92d91bf018e15ecab78531193a3a3c00b8e2e834700d488e8137021a043c07282090345397601a911d026e043408780e5041239740d1c073259a08fc2c6804b063e1c5c36081a29cbb00d461d80e92aaa447409b80e7021a043c07c928d248e418492d80c71cba097c0418813098257941ef93c31c6133562fe8cf096430a74582c035202630647fb4b01a49e0fda56fc2c919a924f67a98847299d07de1b68ae9164a2b7c579864d06a62c14115827703ee2c8c37890a316421f9c9b78f4b034a3f34a098f871fe60b0c1538df7127a035458d82d904524d6c09e8b011d7605e4b3a92ea9deb0bb47cb80131932401a4dec15313793bc687292b282c7007c33181629dc317047924edf8b4e441276cc7572ce53a6e12f8e9a926f031c49b81ec8cb7196c54d4ecf8d563bdcaf74ecda35600349284ec1935228ec032892c9d7b546c15f47fd8b6a09c437287fc9d37485c034806b12391ff6aaf8ef10ff93a5e1e48d069d0716ac7ae4e79806a0abc8c24e65806a3f5404b8a0f0195014e0108052996f00940108029196d394610c91f487bb3c84718416387ca058a037c3dd008601ba534c521286e29a2726d64b1b293606075822d1a8d203e6c082a11af90f8e020826100460f8c407863325bd38d62b2890d0d4a0ad4aed4e2b82be3a6a19ec2e9067a5d3c09d92b4858b19341624e258326341421c93ce9c3b052c1b18300904f1cc49fc47718ee2209a702c59f1f8a56a43954de58c22007c44844dba92a136c1d3800b001a4b026efd6db1e4533662b1855b283d32e61058207041e4cdc188901b05d13266ace92188b3301dc7b044b38b3212ca025cdb700950ad638e82b49883087c1bd48ad8a8622b2618c6251f3125fe3ae897e96e70c7475d44b586de12d2296c7490a5905c611281708c6b168c31a4b639f4a45a230cc7491ef1185e30b86188c3f187c7ca4aef8a7232e255fc13f2ad52af6ba4926087874b74a6a42e3846e0a2c33882e30785298635294d4933b08b42a894b2929f08ac4a7497f8dee50724a7c229018e09bc7594937833e4b4a45fc3f926810f0e11c826f0b3e0f0c8c5479f81ba06541fd84570f3e206441b84450e723ee214bd3c1052d0b5616a8051264a24da437c40f1fae10222fecc9908fa3bd2233d20108fa119c55f45f78bfa17da42fc073063d0ac615885bb24451ed607496968ce718fc29b90e300f6003c33983ed0f6a43ac08f47b58e161b943508abd065119ce29b80bb0cc31984320863f2891198615d90e3001e03bc03d8073023e4b4c273871f09c212340b29283037d14dea86800e815302a43b04513a0b61e22134c0e92215072610f8363290a0722129d27d001d091e02080230b5649b41f182610b8a1fd4ac292df117e04743d98661043a4db490941e58b6a09a2001c3e30b4e000a0eccfb123d5073628984211ebd000e96f800310dd058e080966a82c3002c04b853682870144577814316e504ceb4f8460806700cc92391c10f7649ea02cc451093500ce6208239055e0adc01980a5024a) (ReplayFast.packedGroup 6 0x2c740748ebb27de018c52289c3043e2ce43ab847d0a9640b4a834063948a0d8c57b405f81be0a1402f806304f20d8457b4279966e270c10f8b390eae42b43f78849163a11f42b9406381be017c0318284825f192c23790e880c7270c10f8b390eae08ac58e8a4511820d9459a94090afe123c594405f80be037c0af405f80c604bc3ad80df059a017c7c8827914522b14a2987eb0fb228a46048e1d0d2a254213cc4fd04f2018c02f847d155a285463d850196be2fba27ec12f01be1afc83f92a084f304bc14282cd00be3e442aa850104f213f2280c28500be140413cc63304f1140606f805f059a3e442aa911b0fda219c03186670cd6140432285df091a44642468d4901d6123422f83b52e0e01ec962889480c70a14166805f1f2201ec114806304f218cc98585018aaa1d5c88d86670fde192c4248573192d13f63ad86bf23425b643a54279859a3e4407ac7cd18fd018e114812f0eb6037c166805f1f2201ec231811f017a09e45d88cf100c603a432c9177223203d213cc0bd08c608a406f847d0bfa2f04075865922ee4464a6980f5876a4ff47df8f4b01e904be06f832880c72ec4a698cf080bf0b34142805f287e32b43a98491045615fc640812f118232a202fccab0f9a2f0c166828500be30bc13c94d300c509e62318cab1f4a1fac4188ca521fa0ea48bb806280bf118c5158cab1f4a1fac43f88310eb201ec02f86ad0d821b2c6568ca50dae466c2ef83a907e9017e2318cab1f4a1f9c3ef87eb10621e5402f80638bfa320202fca2b043e241c482865929a645dc65283a9076a05bc438919b21a6140427e8cad00be018c35986b7025a3facb0685a10df21bdc6228ca9295a09e486c42cd859a14c46558c630f9a11dc6404531859a14c42aac227043e28a2298c2cd050a446c3f688670a6228a450684832ace5242298c2cd0a623184bad8c4c8a63446c3f587bd04c90b3614280df059a279c5e18bad043e3aec88d8a0f0fda2ee44338f06859b0b342988555043e086411589b28aab1d5c88d87ed10ce155488d87ed10ce3c1c2f5867518e1155662c864b245a3134234866c8a6328ac631821f0aaa1fac3ca85310fba3292298c2cd0a6228ac10f85550fd61e54631806b1e224554617453181d214c22aac37306ca08ac5634531a9f208b418f817d1d2a3e04b438210859b123c1168db6850b037c5a78b8515c2274c3ab8c410fd61ef41428b6904cb01ac2f58264850b0a1411684911b6d0a165c2875713a631043f7884917062e14859847d16e1037e06f82851832099c2aa91ad01d20b34158914f269216fc9239697249a09047b0868525964b4c00589152bba14c4b0c8657860a21e22aad1ad0aaa03a432b88092b020b343a485bf1b6245b419192eb063520261369527297d195e3729411297d15560748c63141a514c3f587db0aaa308c0b6950106461b9432b824d0d761a8c80596c48caf560432b865325b915565b4852f17ca0d845b044b58452067c08a8554850b099c14280df01d20b3415895810cae1d1c70c82ad1e250c166f08aac850b037c142824906450a1606f9581050a1d241918239046e30648b6905281bf037c5e088091761037e1828b4f01be50fc25a894f14e512d625a880b86c62e62404c4b5178611f45cc95f106c63eac5398539119512d61828b4f13ce087c5e190ad0fde21244048bc1176235d4a5d8a73096a2efa404c9e7043e2f0c85687ed10ce0c145a780df287e2eb45d884791012511c3258bb9091e50348738e2890132f0c3ab89e7129e29cc5cc80830296367c712836b17490c1606f830510122f045d889e7043e2f0c3af940926762ee2404cbc321722ec2182c3611731037e40487b107a2279c5e28bc30eae087c12f80f9176221a45e080df08d20dec18287eb02de1e5441892b30316466c01081a681bf1ec45d88869178212444f38bc501be2f0c3ab821f04be202c5a7863306f6199c3f586450c9620c45dc83052ce2547a405c07b092243844054869aeb62f0a404c9e7178a2f0c5d88809178211f478d480997621ec45e2825f1011202e58080729013279c5e18757043e0dec3f587ed10fe219c9be83050c9611a433747b1978a2f0c5d685e713ce3c6c5d68677978611e45d846758c664cc206fc9e704e6231c4648bc304be03e413680730dca42bc9a985b122da2f14191868f07a23a549d18bbd08c6124406f8bc08c270b646bf45a59e4e5822223c27300e6181a078c0e929f203c4ac08eb505063cb49c5435187f636d206fc22102de1abc3a793471cb63e344228841008621fc40c816f0d5e088472d88690e9e3afc9d988a71f1a19dc2f2802101be4c52162c2c51f9e3b62182c3050b022ca49a48bb8860b2ccc9a48bbc834f47bc021880a825f1244a1f807b045a04bc5078ab8825f04bc7e18a72825f2b1c32589b3043e2b243a988b9116e038ca2987eb0fde1f9c3ca88310fb621fc7e6865f05860c1454981a70d5e14640b7937d231a4acc86987b10b4a19d48e8812f0042184c0469142860b09d4071816d0d624aec8e887b105ae0c140c786eb06a22a620d3cac901c61934a2987ef0fda207c4338447034e2b3a223c303159231f42238eef101131f62348aac8a571afc32c8fcb07661cbc0bb852b2a85093e128824f1f8a31f26ead1030bba3812694c72d2e661c9219bc193066d)) (q (ReplayFast.packedGroup 6 0x4840b1811502261d4c4cf412188c6126c24b957302260f4421f8abd1bf904560b183df022623f465a8ef1233236b448e4113987a5a82088c5fb1519042e1ec8077298901e603c92cd021601e40af410b82161d6c194410b8226042c1b68079005a08ac0888f9b1ec2433c11d823d001600342c7859105320bbc65a81150a72156c2b1840f097a0df46bb8bef130e31fc6f481011f55045603c823b001a042c1b6823d0b220bbc005858f0532163400490cf1ec2044408a802d04564234819831b112641d4239849710d9045603c90cf022a1d1c0858079005a08ac951853903c207a42ad856303ae16942648ccf1f363d8411d823d001600342c78591081e12f41be85c8822b042c03c90cf022a1c3c090813d059e3fdc2648f611e3207da09ec74506860574169412180f2577a08ac07902160db486787250e9607840f4855b03ae04542ec8f2704b504562648f61047608f4005858f081e0a641be82cf03ed044e085836d00f2044c194811520e2057c3ad86cd02422b6c68e815f1c3e433c7b08f9b2bbe2b646eb82d90b8a385466983af0239048611e858d047600240af875b0992096c18b8e2a822b042c1b680791f0e0484115802d00f2042c1a9836d05ae3e1c7a5813d0652088c1b987e70fbe368c08a413d92ae25344aa9173214504867b08d76822b0db45b2835305ae3e1c7d18f4b1701044e1948079219e1d6c03c810b06a600b44a5811304562d6c85187ef10921c9437b8b5916ba4a7c5aa411384562d6c29c81c7213d042e03c90cf00f23d8c085811128760b4c168823b047a002c2c78299101a45c2088c0791fed042e03c8ff7045601e40168f57053e057c22084c911fa5cea03cc36f03d603bcac18328809b0fdc349402d805a031c926810b00f20134016810f017a030c39681dd022a3d3c42f410ba38200b203cc04d005a043c05e80c3022a031c0ea8f4f249a217a016c599009a08ac03c802d0ab6158c0f3810b259603a4072811101de0afc01c90c722e20a6c2c7823f00e65b0c8574111889a48d4088829f05725bf2088c46306fa1f345ba410b80f200b40f38563009a3aec08884b4805b00b49658f3906de01e401c92cd20263062016c2291d7601d4016836f263901e603c81ed146e4b4a03cc04d08c608ac2ad856300f201ec96592d32bc61134a6683530e420df46c5953680f308a41158eb31d7601e403a91c90e423062026ce61045208ac090867701d6351c09193090216074c0f4807501d602f406182291e863f4c09e845b02ca0132085c07501d602f406182290226067c7e9810b08b6156c026cfb31eda16540264677845608a409080c71642212a090c11f024203ac5a146758b863772336d0f103fe09ea329c4fd118918de1f38f7e8bfb3b1c74c87050dc117c6ba28b748b43226c3a0873f1e41155667385750e9515062c08c7a8a77009c2d5920a8a63123487144fd8836222c76b44b994d20df222fc58b0c9a200c3b383b10be23f1c327445389725c9422984948787088ca574393a1c64c42159c64508bd018e02f896113ce087415983730fde1e2c27e8393175a019c33b8105176202bc031439381be13f402f896113ce087415983730fde0f0c298853929862ee41c98bc28a6308ac539805f12c2509c5d844fd9782017c4b082b31e5e2f0a159c05f12c2279c10e80df05661fbc4248b992be20d841b18b4f14e603bc3ad822b14ba2f0429c90488727017c1c9896085673e945e0822b05650aae79283f284cb4f7484240df84ca2d3c02f8bc312c240643f487c720f22f0406f8bb1016218cc15543c380be25845e1848117610e4e71e8bb084cb2f0c02f896120f22f041158bc300be258413290791781099653989e71786017c4b090190fde1ec48718bc5176212041c98e3d04ca2ee40a285810d2a14645de439380be25845e18481103e1ec45e28e33284e2ee42a28581177e2ef44bf86950a310c1e68092268567202c5394265845651d206fc36500c708ac539405f80c6017c4f38bc328a61fac3de80df04ca2eb2142c5df099105de0bb910081bf037c194805f13ce2f0ca2987ef10921d5c10f943f178215cc02f943f17822f0c23e8bb080bf017c07480df1d764fbc03182850cb2283c8a7907504860c1c1598393091a0f0c6558d9718c10f0e0748ebb27de0ac4194831f1cba1d6cb0690030dee0d4c29d909e872741d41578d48860f196483a84631ee256e490f86f72c1a0ca2142c0df00be3aec031828525fa335402f80df1d76018c14292fd01d24fbc1598393060e2b1c6058fa919010c1e02f80e901be3aec9f792fd0aaa418c29c85410dee0ca418f875b2a0628f43228653060e0f0a1c9c08319562b146048c7f192e1d5c0a5836326c2367c712836b18850a1614284631fd21192142c0e927de0a142498beb25160acc66d806b18c22f5485b42b3945227cc4d98fa914290a160749313014a4fbc7f482b3050a28344f989b3144217ac1b1909a850b1d5c62087ed10ce0a141c98be51e0e2fea1c9c1cb059b14e422a42b3a22a03a49f78083053a28ac6318ac718164d8c640806b06c6330c6cf800f07260acc66682d10c6e3f04662428595463c1c55c4279945254d4562406380be037c5758279166e3aec7f480e927de1cd46ef80a500c6291459c8757138636ac57b8d9f279e0dac0c98b0684f3) (ReplayFast.packedGroup 6 0xdac34387150e12455436580cd0d52416cafb80092025044e7368656821701444e88b5502961f5c17f40798e421c5434382ef2b7a01e2077c0ef02161a1c07782ef001a493c39085bd0d0e03bc82d900b0e2a3c7c02681150e4203242de868701de0bbc006905b2b7a005477583a30d4a13041e882eb1f0e3e0400993ff181a044c181812724d2013492a84970ace0dc414e927f0652097c090815b1e1e34347768df31e163c3421c83810279056e73983851ce2108c66e813d1af253ec6f8413d84624fcc6f792130f721de441e80072a12029c2a741219ad635646b38d6d1a56168c0e68d6882271a1c07782ef001a16f438a8709009a044c805905b1e3e04841f683a50d4a52da090c7150e4204562bc822e822703bc085c7090e2a2172077c36b1ec1037e2ff91ba81930134064836b019d0326343804d281d030638a87092a06467c8864079802a1044886858f0351016641185dd0522167a016c0db0785001601680050b6e1c4402c831f06525af4321404d805a016483f8004805b0164002802d0e3a1c7c92391c103e500b600280c10d4a0324026802d0456413434a80ef00f2042c85b89a101be47ec35680cc821701641a9973081df001406086a5045600b482680c9009a1a5406f80cd0d5a47ec02c8005045649342cc8f191925037e00280c900b24934b9840cd8e2a1c243a540c18192013402c8005249a16fcb9887150e121a0c060874a8193013400287130e0e1d2c34185630b7e030636e86aa809b01640029247000a013406086870b7e416a060c00500f203040268655233e196402c87490b7e0904004889324910306adb8721211901e60028059249901363a48059000a01e4026932f01821a94191924704ce404c846800d2b5503060268ad306a601e402c8005005a08ac23990292026002c06093cd26dd030678c800d2b36491c7369536809b01e43a18749000a00b4115855b0ac6575402694a710260034acd80c0809b08ac01684730ab61d243a195d5000a1c840d984970099030629c902906fa0304762964280f301643a18749000a00b411580790a72156c2b191bf238a2e7caea959b08e6125c0608e392c85030623984970cd101e6002925b15a501de8cf95ee80b3016407781eb00ee0dbc002802d045601e406680c901820abc946912901be2b4c881810b0dee56f4af78a62821716fca8d825f014a46b414e8fb308163cac305843f0eb6337419190af06061304085844907be044c08a88f91fde38ec7218e17187e374a08ace7f1b2639146f3964701ee543a089c1131cce109c73d41139d3a10a4781410b8ed2042c4328e0f0cf9042e6ed8abd1c6d037e2ad85630e263ecca6086dd215d033602c80ef06de0f4c0f94079800a0164077836f005a00e401991b3057e3d2c90f405981de01dc14e802d03660164019837d1a72395c73a85051c7d016602c80c1019203bc03b80050b7e0abc946912900f20c8c7a78b7b1f0e216c8b6407980b20324002928d235a16fc07781eb00ee00b411586cd0eb61a7436e8079019a467c94b40cd8eb607ac1b7822b15a607bc6ea845d09360ed43774079892e11cc0d1405981de07ac03b836f000a08ac0f982bf2b6e4c8c1be85bf235a14e438380590d3a5b0c76794bf07e63c0202cc32922da42bc191826703ea0c6a029cd831b0e10746c9404d9aa639547148e3b1cce34dc152850480773e0c6c640058076166403c826704e209bc0268005005a08ac02c84970936014c1b78faf046e1cb4a4e82870a72033406081df07e611441db850c819b125c24d8463057e56dc90f832328420c6cb30941680a708ac016859900b2126c1e8807908c600ec1388ee304de00140858053019a1cb429c80df053e3d1c2b040df8a721664002822b1b163842066c00500f209bc01d82710b323b8c02c822b005a126c1e88267092e453c085805308c601341a9836d0526033406f842d06f9037e29c8599000a08ac82a9643078235dc744941b19b213541fe40cd9b2a3c6406f8c391902261c5b8827722d5014e2318599005a08ac0d9803525aa03347fa8b9f22524dbc2c884bd05de35dc6d38ce5295a07a40298cc7083654da085c599000a593202cc0592bca01e207bc5c502b5016601d807904e209bc002802d045654343498e691b1238ec1ef8e6709aa58e42198e630ac64f9a01dc07904e209bc0268005005a08ac0d9803b0b763dcc7b0800d1b821a4ca6b9223093644a41778058809b001403c802d045606cc18e804d01de3d8413794ef1ee63704006869329ae126c176805987be5a42026c04d03d653ba029cd831c8e38541fe8052809b01e418e875b000a00b411581b325c64a8414390330d7e0d4c1b7836d03d2156c2b197251b9e3d841378d77297e1e4491695e507e6118c21a9536800b042c002836f007207aca4e804d25423832002c07904de0012026c67f050d00160858079000a0134ac180790216001420a804d94ca17ec2fa86df03ce58b2002c1250216044c143949d00f2001419182490072265a002c22b005a53140028463009900160858113293a08ac016872d298a07440ed8039237a46c4863957d01ee564402c8004822758d408581e7254640cc0e7836d06a61eec0a3807904be00b411581b300723d848968f750b22499c1918e0d06060c6c260815902ce454c1498f191a4a))) (q (q (ReplayFast.packedGroup 6 0x66c087848f018e012c116827300e6111cab4925902ee0b040d18f771f25068e116819f00be47b4b46419f89825b9a0cdc04b045a123c139947d00e649620bbd4c725d605ec0bb415d809605747b18273091e01cc0cd925901d24c4c16093af02ba078c6c5937100bd066e1398163a7e216cc372807282bb1d0c3a495a92915056e1be861f0855055e1119202827f36ac4d189bd138504ee1f985bd0555046627786890711042e2688e3e81e7099c7ee40ef809a033a073cead06f90326351869d2016583204cd41f271d01e6244875100ca055c8bf40179b8a0d8ca5440138b7e00643438017040a081c03c80130df20bbc93f800d002a1ed489280992c2a030615f82408133004c34386f905de003403c8019009a30ec060401380f2005c1028019009a004c04c875b06524284138811f1b620d3c060ce751ce638b49378e60813301e400c872b0026005c1028019009a42843fe811f238a36c41fb83df069e01665ea8e2c802701e400b8209040e081400c86872c2a046404c801300b21cac3fe80c106463cd435583130f6a139c3a5905b0c4242441f993128183006403c80990026016439587fd009a48e429c8017040a081c08c822d0d0e1a94b6195ef20523b3c82d83f30ed2371c0ae40598d0e00643ad8f350f6a1c4c3a187410e9a005c102820702325854231822d0412084c026805900321d6c1948271009a48e434386ab0982097c79a87b50e2601e400b822d01f2002c01e82371862504c064814111ee38c41b08a8080b30ca4138923906460b8479a86870d2a0a2402c901307520a2c171859f077a0f1447b8aa50ae62114420887f10320d3496d86d3157629d439d91068027026400b8205040e585400c804d0d0e3e1c17782eb24fe003400a801306261ed460691d70e965ba438981be8133005c10282072c2a01e400c8687069e0afc177800d048101e600b8207040a006402686870e3a1c4438282b1069e3e1c17795bd10ba005482d94bd018258540df401780321a1c09d80170e221c1415880ef2e9a0c4c6a590410e96523403c834f05de003404c40c1a38246b408f40998482003c814866129e901e618782b1041a04fcb7d807925a64f948808642802f1a1c00c804d0216005cb6e93372df6066c189831106561be410896df068a06bc03c92d302463e4c7fa80352a36440461d9291063a1aac06f809925ca356c9bd80f281331a1c18e86ab0982097c00c80f920b63bac7188e031cae38fc7418e7480f3465475d4017802e01e407580e702161a1c09d8019009a0afc85080990df20a2c2cf80c10d9a1d6c36e86e52bde4fec9708509200e1da40ad8dcd155105766b08eb082b7132471195b281830c8c19482370ce1026600c807921420afc072820f02161a1c09d804d01f249fc6068f1d224a475c76696c310ba097c13886ab0e2613040a08d071c6101e610680990216013400c868702b6160c80d830f24d2057403c86a50dca0c744e784c906b6367a03cc6871f0e0134028821901d6039410682d70d2a1aac03c96190aae03020aec687041a00640ad901b05de0034026820f2791056e072820f0132042c343813b0032504c14b95610c4a5b0c19186ab0626037c56f8713214a3fd4064c32305c20ca47a180c9023d0266085868702760064026829d027a504c0ad809916425bf4312837d2d8644b493183230d56047c18980df08c62b7c38988f715664d34540415b813a5b7209ec29d1fea0a7a09dc7b501d2066a090c46722c904560a594348217042c02680190d0e36c47b090a125d62afc81492b509ce138431e8165037d042e00c86870b0632e4189830f1ff23d848508237057e543400b80bf270e4a42077d05b01d61a2a06fc75d2851032623183232d423c64060c3130e2653041be40799a0e042a012c6a50651006634380c101be1c7c00c80ef0e42032403c925b023e0fb401240dfa4b63d84060871f009a0dc4195924b09821efa064c71f00f201ec06080ef0d52006493140c18d0e048406087150e121a1c0649503027a0bb2064c71f0e2a1a8c343870900f2030408a80df02ba056c09d80c920fd056e35180c124c5037e34380df20fd04ee17680131f2e4b449b383f325c2167c77a88950c5104560608f6081930c7435540c18d0e0dac177800d249e1a1c1b582eb0e2a1c24060950302410306343836b05de004c00a82eb1f0e3e0439095bd24d20dbc03c871f018216c4803807b01924afc0a0811281831a1c1b582ef002a1c84ade82eb1f0e49a41b7931b0e3e1aac82d80c1022a586408941158d0e0bbc09d801305d63e1c7c0807926360324b0a807b19f501e634381150d461c54384815b2a06416c02687210e3e29840418ffd2822058c78c836b1f0e56f403c811282c70c7411e415d8d0e0cec90d80151819056e34391c305da0dac09ec00d2025045619181150626033208ac71f027a03bc06481150d0e4c6c39087150e12056c2d886a9097605940ae82ef002a004c95f8c1d02820f544be415d86760cac25d8e7109861efa0adc71f027a03bc06487210d0e1aac260941506560cec3df401986d649a400c413d822a1a1c390871f1eb616fc7fe86ab20b60094120912d1ec2002c006929524a24f34852402581f24fd41568d391cea39c47398e031b1a009421c9488822b1a1c08a81218b7e1aaa08acf811f0e) (ReplayFast.packedGroup 6 0x2854676818886b750fc48e818903261d6c50e86a513de28540418de106ba367c39094c30afa284c1028757289e10643f78543103e286445f90f886671d6c8b3900282a30b3c4e8867313de0d5485187ef0f4e1f943608a1d11aa285435294d9121a07bc2ef8fe71432242c32286f123fa0ccc94e944302a20ffa1a6c36303110d1607c89d1090e198cb5f8a09068a062406780ad03a634f21a2c0f904565afa154c365015a0aa21a1c0dd21e208ac0c4433da0b63a2a0f9c8f703e60622189ca1d142611c450d43118ce63d82185c04d06e10c262248493013e339c2bb85751a0257da17ec4dd2b350506a60814085db12647948e6085d745ac5ca42e38eb61c24351909685a30a2c1a540e9a5c6194432a923e816b03a417180b481d328fc07482ed09924a34168803505d50bb6372860685a30d4c2df8ff92a362f54007915081d303a41a98ff917aa003c7b190ec81d338b407482ad05a20ca4a3d92e285d73aec6a4873508c6485205ac0b5055a099c6a240b5954e512c85687eb0fb203a405a8a95183208e4133933d005e1a54b4b8a7f1c324bac17e868705b21a3c54742e386a602d45ea42e19d520622169cf451e823f72167c04d031101d63568156805f3aec03a802e858f0cf4074967c8573064c8ab42b38866338a155d1f310f50a6e2608d95204e133a058c0af0162014214cc1532dad0a5e0c48e8500a10a4e026805085231e8c504428996a638b20f5c1eb08e509de2fe869d0c0109be00f85a307ca0b1a12dc48b0aa908fe50e891d1806284a0bbc177258e081c6f6822b047a16040e99273081608fc35484e52e523f1428580df0e9218a41569246847f4b1c1038ded0aba1d7411581d32b320e748274177a58e081c6f681d302ee1a943548fc501be006419183290d964f6a0bbc55d0eba074c0bb9358847b15442d0423ba42e3a6c52f89c083ef4d8c9cd41f5815e469a0f7c75b1ae107b61f6950c83d7438c7d68d0f08b107a6862853283cf013404141d783ae3d820efd6cb065107761f383cf228e13c20ebc6410c7e003c1f681dd03be59dc0eb92e283bf438c03d8717001e07741f681d683bb003c1f3863f21c6190403d81dd0026316c35283230d1e4f940bac1752105077600790e303b701ec0398ff883af076c8718711056201ec29892eb20520fcc0eb928f0d0a5a9c340850b1df9076e8718711056201ec29880bf018a43ac09d81d7251e5a9c34084b31df9075e03d87110e0a075695e92e107e5074e7c881d1a1c63d846e041cfae3623c4512846b12490736285850702f6329a0dfd1551f02113ca0f869b2992594a084c0db021241dc4fd415d9aa606220a9c15d02a626b20d4c16f26b9068e3ad86a5121a4704392418ba1a21eaa0c4c18b155e06240d18ab3156a14544d741a3935e06243a9818b155e087ca70816f0a320dec5568ef10d2a1fac0a38831231a12742ae84f2831706240c58a9f03462acc36287e0834706244d78753043e0dec0c58a9f03462a4455a85e7115e288c499846328b208b468181890d9a0ca20d1c18b135e2a7c0c48ab50d62179cb1d888503371fc4a29418b831624cc0cd81a91565066e0c592af03121d4c1bd87ed10ce1fbc40f89330b022aac06e84f9116622d455a8f3f0346192ca7490cb24824a9c1e1860f0bc217941d491b7011245544028803152220442c592ef0e79062e0c5819b0e863a347c881208337062c0c48ab50e9e26bc8458ab31dba04847d287eb15024c5ca108a90831726bc0c48f911f4e2aca0c4c9af037e24cc55a81890ace2adca2990b50f9a1fac54f8463024220c403d818b14820c742ff8a9107ea0ea41d9819a831706fc4998189156a42d454f807b0f9a118c55b825f03161b946e5418b8312159c3e68121156a42d454f81bf1266062c55794211d2d062e12f8189156a514c3f5879520c614e4438814703163fe427b418b956a062c55641c78b1a163c49841bf831206a683c8ab4833743f4557418b82de247c4734189956e2acc4d78ab50eae087c0c48c410fd61e540c5893300ca066c54f81a30b02434c55741a392662ad43ab8aab1e7e3b9a0cdc933156a1d5c10f905d1b2e44bc5388243229e2aaa0c5c757135e31043f68867287e2a7c78393651555062655b8ab3135e2ad410f875714820624a1f8a9f03360b5c18e945315022a443f587ed05b205b43ca883110ce2a5c0d48aaf034643f487f818b07520f6c555866f091e03ac15941a9935e50fc116821f0ebe1afcad69365211e118c555864b11e6177ca888d130d76370c8ba938f26aa4e2c3a541a382de087c35c94530fd61e5441888a10315066e55a822d287e26bc10f875f063a514c54887eb02da1f6c8a5830b155e1ab439d95ad26ca423c23188f30bbe344c35d8dc322ea4d54685874a8313290455a8ab715661d5c4d788b3116a24cc0c48a9f063a514c54887eb0fde1fb40b687db103e219c0cd914b06160c2455785c70d6a16045558f3f248243e495394e91dce183c91485a308bd066e55b89af156a290418e8a9102da2a044d788e7123e0bdc55686a51ced06264d78757063a437c5484177873a56620b1c7530311054e0a6815313d905760a6814f14fd03c6a3d86db009603c4328849281e34e4c2e592dc809709cc0b1815d045a123c3a1804b0336031c0bb86db24b203c42be417782ba)) (q (ReplayFast.packedGroup 6 0x121c565891c80eb01d44e88a1d025e08ac0c492c90fde1e9c1b2821901c2157404a8a09011e1d5c96394e508aa247406780ad21e207fc0e08147134a0c440f69033254235ac2f38a1e825f0254504807513a2287450d8483009a06241b290b681c301d44e88a1501c2054450d40e1942a0254504808f00ea274450e822b03120d9407085390a8628644bf862b025e284c0ce848f17f1067650e8095141201d44e8818906ca04bc50992c90fda219c3f487c70eae247424382a9235209d483a89e481c301d44e88a1d0456062496487ef06ca025450480e1123a121c0568fbc81c308ac0c4822d01c206546e18a1881c301d44e88a1d0456062496487ef0f4e086450a885313dd02560708f9100ea274450e80e10456062496487ef0f4e1fac43f883106ca086404a8a1f011e1d5c48e80cf015a08fc245858129ca285c50a86af033a0d1436781d104f606340fe84cd09fd074626984c5038207f427f419d815a1e9c1b290f11f7a35940ff84d30381038603a89d1143a286c070891d009a06241b28f2e81c301340c48a1b00ea27441b28b6b011e42dc07081d1142e067474685bb2551074603a89d1143a01340c4836500f6025450f808f0d5e22f40f889c082a3411c167408f8d2a01d44e88a1d0eae27bc1b0808f0456062485d87eb0fda21fc43381d10d4a287c0a88a090bce1b4439d94e508c63bba0a8ca1d00ea27443ae8757211653940a8891d09160d0c50941d1943a01d44e889ef06c2023c115818921761fbc3d382190d2a28540418de10c12367c50c872100320dc4852870328260284313891105c6033450f86ad23f5023e03a89d113de0d8450e8a1b21461fbc424808f012a436c504408f93de0c8c50d8695143e3b4c50b86cb02fa2dac50e88c3141201d44e88fcb10524d3203ac075011e0ca20cec07b01d6123474694d307663d343a492a30ca236fc26d83f0811f19cc03a89c1143a025450485eb011e013435286e50312020c6f08dc8811f01d44e08a1d012a28242f58757011e0d4c1b7836b2476062450087ed10ce067432292a30cde14e42418d05143615746f0419d812a282450e89c106a648ec3f688671e0e284c3f387df04320c7c36089ef0bd61d6c3ab95031a461bac37b833714320b5c6768a15033a14fc50d9519091e4b1c11d82072102098a0cece7d1a09023e03a89ef1382287404a8a090bd61d6c14e87572bb61cb47b1934b0df214e450c8a0106aa48ec3f787e70fda1f943ef8867207a436478383f9011e475430a8a13102a1f1413f905d1f6a2474231878882a3247423181cf29ca160450a88cd142d01de243819c80eb28740a8822b03123b643f6886703a201dc50f80752186123c2488a131412192c777407580ee0c8c48e8077143e28740a8822b03123b643f38fcd0fd61f644f7836304fa01d450a8de10d2e233417f8a1705ae534474a914513c909f60a8822b031227bc1b1891d0ce6287476c87e7067228646768a150aba0b1c35086a90fbe08ac0c482190eba440c19c872b1a76381450c8a0104a2065486c8fa304ea0b5c3e0831b13ca059c06d876c80eb0b1c34a807702a208ac0c489ef06c6247450f81d1143a3b643f387df1f9a1fbc3c5821904be0dac500819304fa01d4066427d8d521a8434a891d143a22a4322912120b652c4a1189e5130a168c3f9804104fa47ea163c151045606242ae89ef06c601dc1918a1d1db21f9c3ef875d19de40cc39281450dd6280419b82d704ce0c6c10392c680ef05443ae831d13de0b1c03b855d0d4a33bc8198a6109561ba203bc0951412287448e88eb142608ac0c48ed90fde1e9c50a83931eca286437b807712fd0b1e115818913de0d8c4fe875d1a2608b417080831bc20dac50082c70c25074650e81510eba118c0e880951412121c844891c83a3118c50e8151143e430c48e81cf090e2824a728581142a285c46689ee82a3287450d8fa50fd61fbc43f884903a25afc24188291412013404a807b0312287c0f890350d2a285494c86a10d52054450b41d18f9a286a0a8c3b306790256026818903a250fc50d80950d4a27bc50a8363208902560e8943f02a2280404a867306d60cca04ac1d1287e06244e88365012a18aca6b83130b761f2a04ac18913a20d940e8943f143601ec0a88a010df21d6c3928539213e118c41480eb00e6217c52881df0bf2047c5f5838b20b60254b34962a83a3054450086f903121d6c50e891d06b607440e9897f0e4a051450c853913a206543ab827a86b7062435289ef01063784a1a81890d4a37840418a1502a228041a9872106d60d7a0a8c35b02a10d7e48e818913a2033c0568d210a92286ca61823e83a324740a88a01009a062450e8a1b0eb60d7c1a9836b13a23f2429c81d11a510d7eb5f8151140201340c486f914360cccb5a86730a724eec4e84151809a287450d87550312054435289ef156228520a8ca1b0312086c0a88a150a920d7c199835313de4e743d087e921450d7e0c481510ce627441af82e106222854391957482a30d6c50d8189065624340a8867313a20d7c1b6883b0ce60dc21b6c67313a2287429c82b51f9224720a8c90d06b60ccc0f78a61143214e44f7835303120d6c50d821b0656287487d90bb06e21f9c14e87df02a245644fe435b8eb6074c1ad836d0aba2434392436d83a60d6c4bf8a1913de) (ReplayFast.packedGroup 6 0x4e94028418180a208540c08d1302ee53944ac8b6d05be0dcc23180670fde07243c5914c83031d740288215170a060496b81f706460dc41b98ced0d7e1be43f78b8b2a721d2c40f8553035e4d04231844b0c8a11541fc8b7f213a25620c0d2d703ee05f43658083170a1d74028814b06e21be4676874b1716154c0d79341232e06d44ac805116ee033c0ce81811a4106d6116903f03d106b60d6804d274201420d6cb5d205e013416f419d816202b45bb419b852e53f40ce4165a6e6018a00bc04d002d055e8c9832881ff085c48980d901ba0a84357910f0fd61fbc0ab8f3700ce03fc41881f90ed6466a00bc5390336005c2a681b50d8e2cdc0d689c702ca250c0579607169254a48d390bb03fe1fbc3d381d8835b0d8c57d4165938e08545a481ad15c651c485d80b30fde1e9c0b2818f03b34a4c0e04165969242ec3f58831138e1bdc0b282cd030e07bc494883a835b271c10a86f703b2190431f81ad1076467415e8ebb25a64e9c9c441ad856218ac5a48757138e061c16781af035a2c241bb87eb0fda21fc43382d1162a11b42f3918885a301ec2988bea859f05948c882cd16124be20ecc9c7042a07bc0c381d9059e06b40b29093059a18f441a91910fe22c2415041ad965a4a245a48757138e06bc0d68b0906ee1fac3f78831103e0b3491283f90c7a4f344fd90a715d90b3e03d81ef030e271c37b848d16c61fac41882cd17d614ca166c49d0952463459f41d9830e2d244e38b1508da38820dac2cd002e15340da81d9127e2c44057847b16722c4416789c283b3005c0da85390a8a0b44a72849506521bdc0f792c710760db410286bd0b760762168cb13128211ec057894116262d144e282cf80ce17520dac75d0a8a153429c81c3138a2cd410a817729ca422c5a28b3d08c6122c4a0816f165602bc06e8c03036a1ea20e1c1c3092215fa0e1c6f70eba15e40e9848b06720d4c0e182cf0651070e49f80af1ea1005e0cd8a4b0eba14e400b8a3f211e070c2bc4017802e066c525853913460f4422a80812c7a36ac03bc0831991005e0cd8a4b002e344c0c382d1147e249c03b8a4c85a31d74a72908b0387122c5268927058e290a00bc19b1496005c51f8123921a0b3a00bc19b149614e4a598207040a344c493951908c61a9416a89a307a2019c04082d1002e291ca8886bf298e4e7ca7b81ed27123f149048a4d0246175200bc3d10d4a13e47f0801714c221cc0f6949a802f070c6749021002d070e89381c306d90b564d186f706be0ca4530883b059e449c1b680812c7a070e3a486bd1976070c16a435f8a220d7c4d1875d0afe26748458a4d091e061c51f85ed0e9e21f4521419b8a96268c1108a4d08fa4d1c0cd884c86db1e3c78294d886bf291c11e8a488587215c88f82c286b71224751820120d50d164568737035107e6419878b09fe08040fc8106862332fc188434387ea119219ed62720a50cdea6883228667125ca10849a862723fc6794311997a33d468b42ff9d7e40dc44342e3892e1ca2125ccab2482325a0dcc2a50371006e00d824b22a50b7e1b1836100a10b462ae94e509de13cc0f6971d10d50b3e2ae81d314c10ae61ae82b88133137404c42c788d238f20e8c46b03a100be03d802e85531c0416841ef8d4a07ba025c49100950a8610f940485231d6c3c6427d8d86126a13dc07b096d08fe3db874a81730a8c05c423b854221820c1c21f030507a63a1852c83a315143cf41618022058207ec21701f9070e3208fda834b187430b4123814a2bba05bc1d10ace14e40e181fd016e048c772854b05221bdc2b4846318aa3b643f787a70fd61e545f18aa9201e052c93b92f100b6313c05284a903d102de60981d108ee120c0e181fd024606240d28c2b143a15a42b38795106221fc95c846d1e220f941ed80b721fa32544a98c88834b11dc24181a5227e32220d2c477090628742b38b5f0ba5048e0e881fd0ace119407581c30a72118c0d28229047e101413d951f0e8e156411d8d51024509ee0e1856708ca118c29c81d101d608fc20281a5045207f468086f70ab208ea11fc45d0e8e433211dd675047d07f62b381c303a207f40d2823a847f08a460f8fe2847711949ad8463202a118c98e93a283fb159c0fe854b08ee3b920fec18928aa1524b6941d18ace1a4a0e1c1c308ee120c0e88c8e8387070c62881d18a7e0b3a0e1c47d0a7a31a20cececb12d1061e5938187169608ac527956d030e2d2c1158a4f043206740e18b4d0eae0de43f781d1128e4ac4a138c030a9a2cc459d81f1891653920e8c1871f222d2a0cecb4d0eae061c5a5822b149e08640fe83790fde1e9c59381d103e22cec29c8553168e067416f41f183fa061c5a5822b149e07c458c81d1167615341c88ea121aa549c39641fd830e2d2c115956d149d07c60f88b3b169a1d5c0c38b4b0456293c593854d139621440d041f186a62c9c0e8cb4d030e2d2c1158a4f21761fbc3c589cb038607444a392f52ea507460c38d131695070e5a681871696118c0e18b19090e11bc4a38d811661070e593818716962d342408469128e2cc403d8a0e833b05344e54187969a013452781a127622c9a0a8c195110104be42288430f2a1e840c381fd038503c64e4894500ce2c5a070c0f109290256590811e811f0f44a5f83a128cd01d650e809514120384097807508c6)))) (q (q (q (ReplayFast.packedGroup 6 0x190c30d87230e3e08ac1b890a524461d7438692a929ae009403b81112a223d8408c407786e256a430d83231a961b2c2eb8ef3097e083409991e71839009603b90cf19de01dc8678025072501e60eb80ba80ef0ca402a90cf001e01dc1298d4900aa435424981ed01d25aba03bc22d00ee52cc194407780aa433c007839f28165b0202dc07900ee02ac031805b0642233a02dc0ab00c601ec03b804d01ea3094297805b01ba31c207ad33301ea01ec111837317de01e403b831d00ea30940b6804d06d60624b428c3881eb013417040ab809a01ec06d805a814f0dac810405b80f6088c5f7818906c60dcc3f787a700b601e447688ef00ea0c1404182e106d630e40c98203038205ac0b480a701561d843fa83952052360a03dc077130e01340c4805b189a01ec03980751902514c3f587d90d2a38745f7407997de320407a898700f2118c5b8805b189a11d4b4e8c710b0231ec07f8189026e0d9c0ce816319050676a8c80750a720d220b1c189122601d207fc0f500f208acb4e40f580b6313403d807908c602545b8407981ea01e40c48c8116e2016c62680ff287e04dc02d8c4d287e261c1b287570cda300c29c94c318e103fe02d8c4d0eba422c03c8b7125ce01d46408c830e9e062402d8c4d130e04dc8788c0301fe15046384079845603d202dcc8100b6261c243875700ea019c03c8189210a2fbc10081c880f308ac03c405b80f208ac03a821f19021d5c1bd87eb0f2a01dc0c4830500b60c7477d8c2480b701d410f8c810eae0dec3f5887f00ee320c36a81630d2a016c039407987a201e20abc5eb28c501e663f87cd03fa418a03bcebb00f2013403b407980f2055c58e807500ca261ca1f8c7f1902017c02d94530fda219c0d982850b26118c66a93a317d654b40ce41b3963a01d403289871902514c3f38fcd00be0b0403c8157287e31fc02d82431fba197c638848d27462faca63819da6b631ec280818882af2c74626828f00d601d203ccc8319021d3c0ce846300f231fcb4e8cd51d764e8c5f5807526b606246ce8bee80f30674b478079163a3aec641807519021d3c0ab87eb10fe4df463d81b318e2283c2c08a5a836711bc8368c4d2116261a0ced68f1902320c78d807480f32c74640968f03661d7463f8c8300ea01e4110945b033a261a0d9d68f0e861d34641875d08c6320463f969d19aa120ca8f8c4d00ea0ea41d9890918f501de182807680d35d7c0d9806b00d224820d9c93f00ce270a0d8c5bf2a3506a68718f608317177c0d8418780aa438a0abd45300e903c664489890912321a040c9c901022ce40268a4d029a06a44a2808301e20a340678d1881e3055c1b581d301e1055e0268a4d1392020457e836303ed03c64e4808116720134526814d0352251410e8b0b07c237ac821408182ae2d240408123009a29341b290a303661fba040c15716921d640d4894501020d4c1b7836b03162932040cb25002e055c0d48ccf0386061c9f0808101e2126c68441c3830e1a940ab8b490352158c2ab8ccf149a2d140ca8a4d164a14e40d489450eb24eec4408ae506a60f8437c8cef2bb5061e0c389c8836706a44a28b25199e005ca13418b9616064c4408b24830f061c0ab8b49035225145928ccf002e4da4422879503162c5c04080f1093650c468485632a8d062e0ab81a9199e061c5a48afd26322c0c4a2936910822064592818b168244fc8aa9421168a0ea459783fb0885062e0d481571692333c8bc88a7009a551a0abc1d302ae15740d481b301e225144e4821d164a130405794e5038605dc2458b4516822cbc0ca816f01ba07640c541b39d7606cc0abc157149906ce0d48b25128a06cc0578cbd24f6551c66541d986c62bf20d4c1a91672344c0ec41a983ba2d2411589c90352061c3a98a4d164a005c4288afc83bb272457e8dd1009a29320dfc1bf063d06a60d48b4103ba07a4116875f2b5a52cc5928fd1162e2ce43cc8e86835327240b781a90fd61e540ee92b315fa551c0a78b39232607a65a4846d0f990776a1f81d99692418c0e9c017164906a64e4816f03a620b441a821f06e60dec7d283530e662d24a1f8d1304562c5c5928b39149a005c1c8814d035213645a286951b65074e4e487f10f363e945a48d1304562ce49a88a4c836b14e484341b1836202ec13b8e72836339cc0f68e6104ee1b940d881ed00aa074c0f541b187d247c205dcdc100ab06c405d805500f601cc74041b180f6217c02ac0bb00f6015400781d7205212bc1fa40558562004c38f870506961c7402680bb00f606d424681d72a2a58c46dc83f300aa07648be81b1079e140c91241d980f61c74a6b951503b24b4c78a41d9836a1234b18807b03ae02ec1f980550e0a1c7c38e84a72bde535c009832303b20c5c365959327a9076603d81b503ae02ec1f987050e3e1c7425395ef091a5454026892f06463e040ee41b1a40a06c20dac0bb00f63d841fb40bb81761c7c38540bb817606b63729540817701ec03985af065217cc91082b501763b420cec64d00bd060620980090b2d048e0c08b8713b60a4c0d9812316ba0b7c99f4123970a06b40918d1312b1048e14981b316ee276c0c08b87033a06d45b694e508c6122c5bf80dd07861d4c0918b90836b019c2dc847b0f2e3d4cba941ad835a2e320c0c9db009a06045ae41af840241a20c0c181171a) (ReplayFast.packedGroup 6 0x23e231848f0922023c02584c700e61a54035810f007e1154b81800f045a04441be92c7215e370c204411188c6123c248808f0096131c039869500d6043c01f84552e0615d4007822d063a1b741be95d52be61034af5903e821f097c03a8c4f11be23845d58c4b18aa087ca2985190c9a038c33387eb0fde315c47985a30fb6207c18e84450c9e30845f1860f0b86452c16d914080d701ac24884c7009601cc24783230026594a035c4c7009601cc047822d0922123c3af86dd296601ac3a5810f09ba4e2caa1410fad4e342c088406b80e608b4a5981ad22e9012e047822d0922123c194806b021e012c7f3831f263e45541ab8347060d043e2488329045a52cc035875f2a224dfc26e81be80d7123c11683290ebe01ac04792c71b865d42072d2d32c1d02d6673809f081650dc22682110022005411f406b9a2608b419494b30ebe003c01f8491091e131c07c806b00be01ec05580b501ca012c0f68fe719ce0df2072c0e528221da2072d17527d102d65068c5928a61fbc40f8dc328ae317a035c22d007e131c03580e5023501ae007808f007e124424784c708c6043c2ef81ad2d5607b4a9d8313081a0df403a80b500d63adc58d83ab163d02d605a8074821f08b419494b3001e00fc248848f098e54341e396c10ed21bfc39090610456054c68d8aa91b3d02d65d58c550c9a37d2047c03f045a131ca3e405984aa560201fc03f011e031461d403f8922016404786e7045a15f40f6848f098e00fc1eb83072706489a01fc059011e012c2488607045a07b4ab481ad021e123c1158d13007e377c05a819f16d102d62488059011e06b40f6822d0456181cab4804b021e123c01f8ddf033e0eea047c0a50922131c0479467045602d45538c551422085409981232ba60dcc68987ef18c61e9c0a6854d031904ce68980c50922131c0479467016a08ac02c91151bbe06cc63140b5898e12440479467037608ac2648243001e123c05a8075141626b476c87e71f9a344c32f91151bbe28344f1813302a6014a05ac1bb0992090c263808f28ce1244247846303860624550864b28a6087c33387e70c663f34028865f016a29ba0e1cb051a2603140dd84c90486131c047946700b2124424791151bbe06cc02f8c5901c60b120ddc4c7011e519c0078059092202045868e750c662b740268d13018a44546ef8b11036746ac6c5408f891e1244052805929f213240dd80c7098e06cc689808e8367020451f89bf161a1d5c00b81b2837708ac247849129f2132402c84c7161e45f41e5858d1efe52fa0d9c1cb15e104ce2478fc12d510166582810f045a124424784c7018e01cc0d691a31cf24cf415b823902661d7c18e857d2d4e344c3838f172bde342c3b48058826708b496381328177019c05d41af8bb656747ec825c83571ee48b041a988d62bfa0d2c0db20d506765ef903d182d0666b3c911b22ba2e3a0c5c2f12b3a0ba2070c44b01c106169de814d029e2a220bdc69d20163faa0b9d4270661058e3258fc7219504de026856482671d74b2241119b864d52081c497013e585207fca53099e04e46ca40b9837602e207eca0306b226ca051c36b1a75022602680ab133202246218ac5285a01e460495790fde1e9c0c98999044607040a58a28811302ac3ab899904460224031864d01b6028c5c1884f00b5028e60480ab13321d5c51487270fce3f3404480631fe609d4bae80a3158a020c0a5836b1b3d028e05589990eae1c9c3f38fcd0112018c7f9827522510226604808906c20d8c5c190a91589022605180ab0eae266451487270fde207c3f382231202240c36680ff02de03f44cd824b192e192c163859d1806037477392a7088a0eb42d18089003e538c3b6921110b220043b08199080103f632c907501461b0407e82830eb61d2c37e949b063a41fa07fca2901fa328ca108102814728a460480fd01fe328c051828317060d84081875b0a55028e07e80ff194628a4604975d020654b429583b3041605ec0519610820702ac3ab89990e4e1fbc40f86cd1336092c64b859d01ba3b9c95385a329c622c207fca29185a05b405587571332302439387ef0f4e1fac3ed914b02e6090c07f8103158a07240a5836300ca2cdc0888321170504465628999044643c437d905882070b5c8b840ff815626648a794f281fb02ac4cc80fd00c6036c63084870eae23a451440fd815603f45c18a291332318424380670baa013437d40fda2760bb207ad1a500b503a610b83730fde1e2c3d380af2ea603f408140bb844a121498681af030902ae02680832c3e363203cc0af00b5013e0c9821906c605b416c8d6f06ee1cc4399804f057100fe3af86bf039a148c3a54031849a453a012d0a5219a0dc2007c00f017600940d4400f801e00940d58025001e126a012c0550a6e01e401280ab031616dc15880550062003c249907501d6013407c825f2a2a1c746dc96310e3e4aa438880132072118436e8b5306463c241278e9522b60f3474f8ce91d5e34d4774803f27b101e602a8078815700c4012807318ba4c72018c055006201e61298b048063047c02a8031263901de2e28ede801f16ec339864304561d7400781a50511003e0128077030e003ca4390dd0e3e01ca03bc75d0e4615e439184550e3e01e4321861b0e4608aca6b9127092a0dc4852807721aa0a6c69a805a80ef)) (q (ReplayFast.packedGroup 6 0x3e20b5c003093504a62ae875d18aa15e40b593ad025231a41158aa71182048c2a28c6f1ca21fbc3c587a7032a118c0018983234a02bc1ac92c7222e30dc102928b175d05ae2ae86a50ebe423c4c1951908c6464c553812918d231542a280af001e10bc1a98fbd0fde23d2094c0f90aa21bdc094800f14c104a607c822b154e284411e8c6518de244c5f440f982d631ac67b80f9025105ae4c18003159600fc63580b71b7905a60a082b7019d054e01f802f00060d0a0a0c003005e047c15b8b0480ab00bc02a4127a14a30c414a9148822f10dc6f2410f9aae02aa081c035187503ce8578a588173099c0c0408b815e06a203dc21906b20de2037d14f05d9017e1ea871a800f05a40b5800680b35cdc67940578006430a02ac003023d00fe730800380b20ca404584c700ae06b402a805f00b252fc079804d06520c8c009800f007e03e418b83190d9201bc26086a9046e5ca400180bf24b60abc19e910307ba0aa4081848d17a9000e02c8323098e015c0d6805f01e601bc260831700f60134009800f00aa03e496980a7000615ec1ee400380b20c8c36484c700ae06b402f832901e601bcb94860b0d960154a5f804d04be0a7400780f906a61c841568f1902a602e48a3900104f6049c1e6800319b902e678c829d1e6622446fd8e431b0639047f79647017103ce02c83290e92022e133805f00b20c8c02b8013098e045c18d407b80be0164194832300ae004c263808a80b3015c02f86a30d3a016402b804d0d4a020c079872100f603cc02b86dd019a1c841a9804d0d4a020c0d68055007e131c23182e70ed20fcc085912281e7015c36e875b00be003c02a84c701e657cc96e810f0e561bdc37c97392e7d043e38392e503aa0e9a079c057009a1a940418013007e118c07985390282043c6cf85652a5e341a0a0cfab030903ce02b804d0d4a020c03d40e59a0e0b8203dc00f00aa03e4085865300f501661348eff2016016418f408b8fa6092408b968a80df42bc3a08a5880af015c007846300de0d4c02b8463216d01be39685391f55015e02b803f009a4f7c26384630e2e1d6c037848d18ea324432588f30bbe2942037c4c700e6015c01f804d27be118c03a8c911646022c249406b80ea01ac5fa4057809a01bc072814701e6003c01f805f098e1c5c0598a9b00ae3d8c02a837d056e017a08bc17902e9015e263885f001e1c5c36081ef00aa00fc02b84f71a4638d202bc4c700e6077c38b875b10be015402b870f09ed015e01f849301d6166c360805f001e01546a18117018a02fc345805720a503ce072814700de0154ac680e5009a015401f84c7286e01cc42f871703be1d6c36094a329821234224800b2a6640743b440e580de013402f800f00aa00fc263885f0e2e1b043ad81ef01662a6c07280f329aa540ca1b810f19d60df2087c00f00aa014a079c1ef0eb61c3c27b81e324e60502072c00f00aa1cb4aed8d9f19d649cc2938d4281670dac1e4406f80be003c026803f098e1c5c3ad900306d60614041805500de364c60480ab18862b143ab8e2480df0134aba81850aca394c029405f80be131c42f87170eb653bc68e405f807e118c03786a5009a4f7c07280b31f56238c2a580ab00be014454286330c9a4602059c0e500de01343528083001e015401f81850fa2367c00986dd0e420dc40668a55016650da072c06f009a062407c86a500f600fc231957b00261b745fa87d119da0b8464687090e420dc4066802501671dfc381406f807e118c037848d01665a8403a8b6b16c61fac3f687d910ce03943e68bf5171206cc59140e5807e118c08840b38d2a118c07280b31f5601342a58ad51f4e26ea059c123007e28c460d8cb306c214641ba8caf0fde1e9c026803f0ea6048c60d83611462087c94d8ad10166230444b81c1196214e4055818f21810396037848d0d2a00fc23180e501e648ec3f587ed0fb2219c087863303f64d846bd866b0c8a327c5dd85e9165a1f4c191410f807e2d6c4ec804d1c3a0142079c0e5007e01343e840e580de123400784631f5603942a5804d01e60d4c77c8b5281e7089c028940913623e9c560406f807e124c191832900de19643e9406f8d2a0c8c026801300de45540798e9480df00fc9ef84630f9a043c3e88b630fde1e9c3f58795154a01bc0df8519181e06ec64341bf8342324c0ddc0b325e106160c282788367013460c81890d2a0d9c98241a7809a582a0cfc3d106121da20ccccdf0566335a0abc0230731000e0ab81991c6e000c7274199803e0e04021877d0ba237ea0abcd311b4234ca0a9ce4519c639fc0018d3c826706b4039411b923e01d2088c7cd1921043e091803f08c60662072c05509f9023631982568117314c6cb81570486453c5d9406fa16e28b451986af24050156a8681db2a1a0f9c02a81ed098e03e44098e7501161b347fc825f1ce633746c68e4b0b460084037408ba05203e426381ed2a1a01541f38e75102612341e8803f08c6139c27080e507f218f47398cdd1b1a39ac7258e030b46008409682331ff23d8412f893725d2069c3ba8f6b0cba022c04684fb27be2082072c4c703da139c73884e109824a140098323060639ac70d82cb1cae1dc48ff408f80ea01ae0a5818880972ed463b8c95043e107a01fc491098e012c03981ad007e08b4247806b08aa5c0c04780e50ed1) (ReplayFast.packedGroup 6 0x4adc37a8fb304f201f488a81db1e4635dc02d80c91b3227cc0e480670a2d03260948aa317ca0d746194053845601f401687130e0e08ac0ee8c1d0e4238b48e281ad0ed208ac0fd855d0aa62aa414c91c5001e3994029403195a63752016c279005a00d46d8804d03ba36ba016c1b1006203bc02681db24a200d4aaa82670472032c74a8097005a585c02681db24a23a540fd81ad04f2003c064833906461a9436e92872b624b943298112805b013401a80cb012e076c92882671d2a00c40fd8279014a003c3a38ad3238a05ec19c80df05fa0c8c9d4846301ca003c7528053153a078c0b28757005905ee8d681ad000605ec0d6933907e505ee328803f07ed032606487450c525be2064c68325ca375470283bf002500c606480ef009a076c9288337063e1b74351869d02f6442c805859500620824107829123d208bc009417d87e6000a064c04d03b649440be81ad066e4d9c8fc80c884f301340b4427783ee3982001c00319fd09a600192ec80bf000c02f406f800601ba12ec0030cf503c600180f08113000c04440ef800603ba12bc0030665066e001819a84ab000c7a442538006114a126c0031eb1092e00185f0839f000c0e74069800601a211fc003255d08f60018ec0846f000c7554033800600ca117c003066908b6001898e8453000c8264227800623f2110c00311b9086e001827c8057000c015420d8006520a105c0030d25080e0018dd283fb000c67c41fb800649ea0fcc0032e4107de001847283d7000cb6841e98006333a0f1c0032b4d077e00188f483bb000c8e541db80063e220ecc003133d032e00180ca819f000c06741d7800608ba0eac0031241074e0018924839b000c4ae41c9800625b20e1c00312cd070600189708377000c48c41b3800624e20d4c0031275068e001891a82a7000c495414180062522099c00312b504be001895e8243000c4b1411f8006264a086c003126903e6001897881d7000c4bd40d1800625da063c0031319031600189908187000c4b540bf800625ca05ec003128502de0018968814f000c49640958006248a039c003122d015e001896480ab000c24a403f8006125a01bc00312dd00be001898a80270b8c001c057000600bc08f80130452031c04a4013805e02f4099807300aa004c8d180c28027034405f80bd005e04cc0398057001e00fc00181b3018a2fac01b8013014e196c0a08d56806f043405b803700ae32bc6598ad11226306a062c0bd01a200bc03980eb0d520312075c0bd005e1a8403940c5817a02fc001802f0266015428992c5018502fe02b803f017a015409080b7014a02fc18e81c31d1e1d4ca0c40bf80ae00fc0908465016e00bc05e8073000605041918e8f15ae204c08a40b7805e02f4099807300aa031401b8057007e20a405e8075146202fc001802f02660fd41da8073016e28cc02b8037007e20a403a8a31017e000c01780bd02660fd41d98a2d0d5e4f7c039869523f502de00180f8806f00bc05e80730d2a04cc02b803f00060344075803700ea11f423b87a313760fd41da81b30436152c517875905fe03e451a4037806e03ac068802f017a04cc0018073016e0fd41da812f0366054c831854b0d4a322a05bc0b7007d054e01f8153016f02dc8314153806e03ac01780bd0266000c1fa83b5025e068c5af81a0825f03ac068802f017a01cc01f8003031211f456a80f9a47e1b7437186a70d3e073201bc0eb005e02f40398695026600fc001812f031211f423b803707ea06cc1d480f9159904be3a88221005e02f4039869500aa02940a9888705fe04bc0a581a8836700bc099800329bd06a607580d1005e02f40398057007e1aa435085d320b600dc746965508fa30420a9c0eb01a200bc05e80730d2a04cc01f80030a9602dc29f83f5076a0ecc1d480f9190a1aa4350859f0806144a075c0d1005e02f403986950266015c01f882902a60ea406184e10346070c07c940701d5068e068810d805e02f4352807281f31d444ca40eb80ae00fc0e4847d1935034601780bd026601cc02a80c5a50e030a05ec055020603ac0a080c5063e034402b803f005e000c264830f01f2043432d80bd1b9600da07cc0d10992015c0018fdd01f253fc0a940c580aa03148d540f9805e2942075cb0500a9025601f802f00060252068c05500ae00fc23680d10a72005c591854703460ca2068c03f0102015405280d10eaa11f403a8e5f0311034602b8055010202944e38a4b0eae4ab2061c02f00060fdc1ef8037806e03e205fc03f08f200da05ec02f000659b201bc003218600fc2328003005e047c075802f00064b6401b8c530eaa029401f8075016e06cc0c44037814a003c01f847d0f46514c3ab87ef0f4e02f40688037018a030c1dc8ee50c66109c0d440bd814a00fc0018093017e025c05e950b07723b942928c670e8e14d429c855705320632068c03f0f46514c3f787a708fa03440dd803f1dca1e8c10f80a503a630d41ac81930381074e1b5803f1dca1e8c73c9757022a2f9a068c0d1000600bca6541c1aa6607020e6d5f30a2502569d18beb012a4ad442541c998e600fa0e1cc6d121d06fe2da8602837700bc00180c71fc506ce0e58be28353072c5f3411b8236016a03ec02f00f905d61ea8174830300bc75c417986fe1eb429d417585323632094c0830532367a07cc0ab0252))) (q (q (ReplayFast.packedGroup 6 0x9cc0cc807b01fe21cc02d407b8eb616d48f2405980ee0f44026806700b2000c1a985390aba020c6c693631bc21d5c0744059801e019c1e8804d043e01dc1a980690eb6062423d807d02d609e402c8d29016215740828f530fda01ea02cc3d102d601340c4800f00d21d6c02c808304ba1574819831103da1ba202cc07706d6003c03483d102d601340c4875b01120164950949b206615740458975064a05d2045c3d12822067c1be405980d225fc0c4821f00ee0d4c0f6827306fa4d6402c8cbf07f201ec54c932b158502260b5807700d2544435f81ed04e60df40cc80e11a4501f6026818908f6398203dd0ad015501e60f7805a80ef01a4007828700ee299495040778eb601a400795db050e3d8c37c949b236a003c61d94ef02060794006807d256e33f2034c6a520521a94026808300ee042c034407780ee1c847164077809a1a94041807700f201a40a78d8c80f301dc026807906c601ca03cc0770d3a1a8c03c905b00f6154c03a81cf06c61a74351900b20b61c8429c8069009a26ec4d389b1136e44c4a2b83fb1356206c3e78099107209d478b901b031e146c24f8f81136901ee34e86a300f2402c82d86450a720134366882900f626e44dd89a7136208942b68755034a3d54aae80db103a442400f888f0b46417a03dc36300ef1a7435180792016416c322853900d201343668077135206ec4fc89df13e2085c06d847500f627dc3aa923d034a3d5482b905f103a168c93a407b8376154c03a89f5011641dca2b40778d3a1a8c03c900b20b61c8429c804d00ee029c5458a6b1506087423a87cd1512154c0c48a8722620fec53e81090f9e08f413a831d1e2d01de02686a501061a7435180792016416c322871d0a7201a434a814d042a01dc05f80c30266038c03d8e8f038215b43aa88410ade20641c7844507f202dc01f8da480f7030c2a980b71aba0d4401b4077842a01a40a6869d0d4601e4805905b0a7201dc2a980eb01b601ec5fe8bed032a07ac05787a508ad01ee351869d00f2416c8058069029a154c07580bb01b608543a487070e4214e434a847501f22fcc0868be1020e03d4056831d00f61e4c044410d832a08540a687870f0620c44158819106e1db426b92a7068a059c24e83a90a1e2fc207cc1d101161e0c3c28fcd0f423fcc22b8275031e064c1a78bda817730045fb81d1182d01de34e86a300f2416c29c8e8f1a2a1a8c34e807920b601a402686a52016191439086950d9a01dc12f8e8f042a053429c80f90eaa491483d835b022615bc05d80ad015e23e42c2811c81f308545ff8b9d153603e43f3911a81f33f3440c882f106e3fcc9538275075248bc3468f17182a460c1a28c0e80ef1a8c34e905b1d1e01a40a6900b0c8a14e434a86cd00ee060c57d4077842a05342b68755248a0d6c42081130ade02ec03080651f9a02bc573807710ad03d657c8af503a22bca075cb9b172e07445ca408997a22f340e88bce80f7154c03c87490e421a7435186a5009a2fc46838b5526aa026477b8c99055101e638395ee80d301a4af786a5009a01e429c8089047e1a8c34e905b001e01a43ad872b00320d4c80580ab00c61d2403d875706f21f9c7e680f5021a047c0ea865f054e090c13a857d040a081c737831b01d6013c07c40f58d4a01e429c86a30d3a003c034875b0e560d4c055900b00c6036c07a805b090207d207ac6a30d3a416c00780690eb601e429c872b06a61a94055804d15720834601843900b50226351869d20b6003c034875b00f214e439586a519aa523c0444079821e03d4352869d0d46402c055806320b6013410c90bb0fde1f9c3d38fcd00f2047c15382750106078c6cf81c5208600640c78e6f01d501e608780f50d4a1a7435180ab21761fbc3ab905b00f601e47de81cb04a9043e07a86a50d3a1a8c055905b009a043455c820d04461d5c1bc8c030fde207c87c842500b503d6352869d0d4602ac82d804d01ea043455c82c700b503d61b1807b80d21a9434e86a3009a1d6c54281c900f60d4c1b2835916ae2f64087905b001e2fec055872b0a7203d419c805b180e09ac045410faa061d2cb2e828b233903d660488d311a2072482d900b1d1e018c0558171217901ee352804d150a01ec60480ab1aea016a03dc6a5009a2a1403d8c070aa6016c05590bb0fde1e2c4f981c9090202bcba9824d00ce530c5f2407b8d4a013454281950a22072405590bb0fde1e9c07a86a5009a3da2034c6a5009a1be437b8069150a07245ec80ab0eae01ec3f787a71ed20d640c980f480d301a43ef87e70df21a94026823f0156098485640698d463f1437a86f70df21c2438386eb0d4a01343ad810f04f6020c1308d9f04fa093c7ae82d7050606b40418d9f03c615f4103831d16e61a3c09f8ce90bb60194034813b1fbd0a0e9db89fe821f013435286f90e1209841418705035a043a141c463009a1a9437c8261216d09f6501814b153109ee5628083022a28a2130c35506c62a62127c2b922b22b0a03dca8500f62f62124ce910241022e10b808a845f003c15f4005800a3eea107c00f1ce903de13080f68413092412741b1858e18ea0bdc5ab07c504a6244893d238d049e24487e3299d044e44681ff0ad50396a09812681931afc8c3407d857e44940058c3a80a7014c13c822b0aba076c06785530eba05147b18ec92b62) (ReplayFast.packedGroup 6 0x13a4966912d098e58d47ba80391d4e163c0e3817d1db649c409a92731b51002600e804d019e00240018025001e006c1a98f61259a131cb1a8f7509de57940be853908c600fc224914f06fa03a2012cf61003a0134067800909e90076026875d0aba003c6944009801e39d4004804d003a00942718f191a7201b473840258006002402680251bd247dc21c806d828606240fc853f015a00ba00ec0030012137c00e80259fc23e5c28483b304ae09da00ece770122363200dc00f0e5a09a429c842f00ee013400d93df05be2d8c3f78849003a3d84711902f03f100760288123044e42f4125401b9a7e34bc17c82f51a3248e469640098aae0024007872c8013003c004801b003a0c2c19584c12e1a1efa00ec5572642465c185401b8012155c07286f700724b3489692350b1e4f4c3968341004a14cc05084b1003500262ab8f6109ed000607080091b16000461d800d04e2003c2da94ef1d7a0cfc06380b9003a13d403640c784e251ec7f3860680db30ec0068271001e16d4a778ebd0016040c13983f100da030e1be805a80db18640078623017610342258d22803b040c138800f0b9e06fc27a8fe702b6016a000cc3b001a0384138800f0b6a53bc0048ebd067e000400581031f0e1a441b4801d0b9e18142cf83eb0c46030c730815d0296073a00ec5091b8e494c1be808e80130004a7782ad1cee0be471640019cee083c2d494ef053a30ec00e800b0012038405c8103001e09cc2ef80cb1b06330468c8d730a7610dc02087f50ffe1fec3fc87630ef61e0442a8863021635f41568d9f0c7212b42c285890c1618343078d8701f601b4000821511ee524c0638665021e23942608e931aed043e1398cc104e2177c36691e3037e0ec42e78d84818f491472680c7085e016a07dcd871a32177c0658e77020203ecb9a88fb1c9a361434c92610e9e058a085c53b0ff2218c21b85a92a9d038613980cb1cee36641fe962f29e216b4a77820f1bd20a7429d84370ff2218c070954f1af9038617b8cd3022e37da065c0cb04e616d41e88271064e1812065c3d1030252fa049c2ad01c1024617b8e1a80d701a4194405d84f201dc194403785760adc01a810b006e01742ae82b7006a00dc8d582af009a07746d781db021e07740ed80332a365c7c2c6859104b20bbc2648d99010228ec0d48afb15e60e34573405da3561cb201bc04d006e076c087403784720adc03b804d02160abc01a82bb0066029407181db03ba36bc02e8037085e1d7406f855d1a0e1a8437a8fc50ca63dfca7285f70c6e00c41288322806f0aec15b8035021608e402680e30196024401b806b1cc207dc08c845c80d700d402680e30312032c048803f023208844034037814a00cc15d82b7006a0abc0858239009a038c0ed80cb010a024c0ee8daf00ba39d403b829d006e35f46c3806b06ba3a0c7ff8d830f86004c3b7843f23aa2dbc2108e611b1e086c273942480d701340d08a9b0ea201ac5eb8bdf17260e340e1406b84060cbc196888d1afe14e47c28c9c806f000c1e8807709820a740db81bd00d604740fe81a1022637fc72c86110aae047c3a885711082210c41b8817033a10ec318802907321fd47b3827f05020e3481e8036823f013454d411d837a052c1ae8a05140e068c7aa89e0822701dc0d0804d153606f408989f913be3d540dd4113882e3e9a035c1bd009a01d4035814b17ee02dc7aa8b9480bb01346cf8df91c4e08cc1c18113023a062403a806b02962fdc05b8b950406017208ece271cea105c7528e610436004c08cd3e320b5044e73a8077009a15747178421031201d40a58bf7016e2e540d08c3b1e621d3c87a410f82160abc01a838722425092086c5ab1f1621da085c2b7021a01dc02681130b7e00d4355922b0d0a043c2b2810a821f01340b080ca8217043c019810a8227044c087c0350576013408741138066044c085d0290215044e15d8053006a30ec15b810d238a131c15783f70aea122c2df8035235603cc946811300ee0c8a089c31d05ca50aa086c04d0576043401a810f9dc2038c403805a821b40a40198d8a8213075c7be40d3a2c2034a079c07701e504161b780768137362c02d40118022005404d817f042103fe2e2867481f31844921408b80d2022a07ac7ef0fce207c7e6864f1112197a074c1892d42077c9dd87ef0f1603a2075c06925c503a65ba80c7176607e488b40e3812e032a070c33b0615030e3288628817f1d5c20c40bb899e3c6402d406187ee06b46bb405d8c9a036c1129347024e220cb80955d02522104426805d00c23f347f988570c22021c05d80a7832e029ca5c40bb8f3a1db490980070f71029e06d819303220b0a038c611010e007c03887650ee61ddc7b387af04760b74140408b801e01dca6a91b52d9102264868a6080fb12243578e5b040204a203dc0350195016603e805900ea01dc13c807b001e0f440b5842a80fb0f44a86407b809a08fc007805900d21d6c4bf807d29ca4b1c688855d040e40cc39286e90dea01ec0f6811880fb0f44a08804d010601dc034807d00ea09e423d8d5f1b7602bc4d9407d87a20134041800f00d225fc3ad807d1b2a35dc029857704a601d435f84b880fb118c026807706a626cc03a81730a9a1514513405987a2003c03380690eb6000c02c95130afa40cc95194d5040e1ba437986f503da)) (q (ReplayFast.packedGroup 6 0x460f680770dbe09e469180431a35003600281ad00c200441f5848b045600540f1961f003200940f685df0aa615dc231875d047e23cc16386450c9a05940068d7717f628840a58ab8801b507cb9293292b620cdc076800d0191004600c800f00a600541158019004a0014139806103da003c1be830907ae0a62002c015000a504400a80050456363414c8019004a003c029889900c20064263819e800b006400a8027000a016c00887211b1500460028015045600741708011005a062416f836516a900b600c8075002a016c115818900c2122c2a98539065208bc03782750642045401782eb00950046007801500590016013800f04560044002809311310046013801d00c2122c00c85530aee09e444c804304b6027c20596410021009e00a9028803b006411580692d6e01dca8886c106a600740128189043201d46139326803b00ec00a80190aa61d7407580692a225c9403b827900c215dc24580b5001e35dc0614005803201840028043050e096a00cc019002a1d7403b800f14ad0066007801521ae08ac13c89810236363200ac019258e084c0bb81f100f601a434a822b002a062403a80910fd61f6400e8e1d17e1007628c816f192a03140d88c78802b0064963820500f6003c0bb81f10aba08ac00a801d23ba009c0ed82792e55009e007855d1e31007627881fb24e6586200ac07b00d20064194875d0aba0c8c0d692c7040a003c0f886a90d4201841f384e12a4a005413c8ad3041200c200ac4e107ce0fbc27681ad041e00746b58d691976359c68f8d550b4610849f9812d1ab255bcaea8409010a005430c83170c1635040228d26803301ec3548027006e157400780a30d42018402a905b00d21a5411580470646299c4c081f31a0e00640668e950d5a01fa013c07b00d2157403084630456033c004823f004e025a03fc23f031201d41b991fb0fd601fc64540978122048c5b3915d16f101ee007822b0aba018403d848b194101ee2ae875d0e4a1bcc6b8806100aa05dc1c481ed07ce0e74942871880c3539411580832a26018403d402f816e33b40174061807608ac0078061012610aa030c06129ca08ac041809a80c3539411580832a2614e4a9c84c7001e01a43908005012e354c0ae806f00b601d4170836301322fdc05b81a100c222bc55440978456024e01b80ce805b08ac0c4821903b63c8c06780751bc2024413c87eb05c204543ca8d07201205140168bf0812347d488d8c9480ff05bc3ca887f2566052c5fb8be32162068203dc0251b1901be02d80750312053468388bb192a031462480be80db002409140258aba046a004c009009a0a740cd804d053a033c69c4009801e0094026829d00da0024b0f8e750c66023a036c025009a0a747b0924d00da1c8438f8f19011d01b6007829d249a41fc7b0829f04ce039c0268025053a49947b0924d1cea06b4037907f04ce5c3c1bf85ab196e01b41cb87f500f6384c6748d2f1bb23abc11a812b02f60104054407b85e60a94696406f853a353c0dc8ee880db16fc03486870d560a74120800d24a21be406f8f3d0c32493414f8025028e01340eb809d05924b940f94025809a0a74007801b1cea0094004806d02d239e4407406d801e39d473b829d2c063464a0d8d9f098e53bc7b080931982387c6c180cb1afe10dc93682350cf21fec3fb88550ece02ac6c18e750b5218bc0bc85e10bc6362c2c34025801e39d414e801b0d2a06b40368d911b3e1c840128d19004e0a8c2638f6120fe0c0466087c91b060e6c12f82670faa18d46b98fcd02f63fcc122406d9cea0d4c152880f1b62346200dc04d008e006a02fc567000500ae121806e804f00ec0078f188017087c1bd87eb0f2a0992002c1ad0e261c84013800500be4714015800b006a0fdc1058e6080bf01a438e87210e261c1c01a800b004e155c03690af0a5216fc07986ab0d0e017a036c40504ed017e48896a327ae398414f8226804f487c390871d00d201b48578563004e017c15f402780d201b4857856309ce13ac260858f0c16487c00580350e421c74067807b00a2089c6af8ec31ac6009c21b810c80f71c8438e813c80db002c03686a9026d01b600580350e0e1c4c09b86a100f65ca2005c7210e3a01a42ae8553243e01b4857840f001616fc060407ba5c221ba036c553243e08ac390871d019e017e04b807a806b00d4036803e806b013401a804325ca1c8438e844900fe173405082bf01223d84245805e806b00d407140918e421c7415f8f610121028602187130e42487c2ab80f2812305ac93283f280ff16fc026871300861a0c390871d0b3e40ac203807b24ca01fa03dc07b057d010e2258043286d01fe0d6806d02d600fcabb842c80db1c4c390855d0aee50e40794047806601349b580690b7e00e494684c7028e06b434a800f008e1aac2768e751e3233747398de3048e38fa023c04d0d42020a021c553007d00f603a803b841e02e4048806d015a168c31580a1086210947308e571cee136c4128e491cd6392c2e1803d003e010c2e092851ec241946f18d8d007608c41568e03010e03e201eccdd007a0fbc92a80030b1e15dc952804700fd02e6abb8090815b39cc0f68e61086202860368d38812301b400e8d3880db00dc7b04025853a03ba00ec4391ce1006e0418009804a0074026801b00060024045875b121a) (q (ReplayFast.packedGroup 6 0x168c71f8de31b1a337407b958a800700047b084c704ce003c12f8003034e39cc3668e3f1bc63374b56970a800739cc3668001000e003c73a85a31ec2099c263800d07a2097c71f8de31b1a17140148edf00320052000c0050006000400e81e70026004400e80470072002426395e507e6007c01f8451009a042200fc75f23265444245883f2ee90046009801d008e4b8c01c8009030e004475d831f2d8213241f9831520a20b4c09c81af02123cec0198159017500760098069098e061c004801d006e362c1fb805b000a008a00ec009003a131c1fb401d802601a40c384c10012001c1e88ee32c06007c7168009098e0fcc156801c803f131c00a401d80220c7cb6084c904ae5a22004d0290012004c274808a801340a40048037000e00ec015965e801340a40098069007600f410f835306e61fac3ed87d900260ab49428009006e131c0038ff9063a097c0c383d1053a0074730801f05ae3e5c17d84f3011e34e429c81e10abe0da40c5967d01e203548a580d1185230ac080906a803f39d470f8de91bae353413785c50bde334200ec03b007a087c1b987eb0fb2097c36683d108c60f9c7258381003a0b5c7cb82fb09e63374010808f1a72052c0a485390abe37bc6cd8024803b39dc70f8dd701fe2df442c87630f66498400e80d28027004c002804d0106009c6c64013809a00142608187000e0c8c00984c7065239d41e88ed50029004e01e803b0026023c0c4834d2842007c0ec891301e100ae27381f28047008cb5c40099fca0022013c18503c641e4b0f4025846e45ac0884017861e005a011c42d007d00060d6954d024a000200bc4c900230044002800f03d2001c0268017031240445919727200a01e200bc0810eae005c01181cb276202bc05e40239f56292a008c081002200144e3848900ea005c7d5401d8ec63d9c3f38fcd054e1fbc40f87eb0fb627ec07a93c51ffd00567398cdd1c7e099c0ab80f71bc500260028015001200740268a76802b002400a802728a61fbc3c587a7003a087c0038363029600140908bb3090202bc82c822c802b002400e800513d10026004805f00ee00ac004c00f00120054012800500d22d4418e810501662e844f48a77000e013c011402b86a6009c797802b00c600240a0810502a6001c6e8801080570d4c00780270eae001404485390ac6001c11490ad0fde212401589e902422ecc43a8a7680573fc4aa5812e804f015c0368005001e2f243ac8007004e018c015810500ee07bc53c8353178e05445da402b800a00745e4402793d600145e4806d1ba200740828a788047008c002801d174d008e011804d14d9008e5d481cd000a01645d380231745007600e804d14f62f2c00393b1176d0076026801d004e00ac4f589a7000e4ec403a402b8eb24c3c83c884d009a1fc4b398a78804f007423f8489176900760038057009a054c9d8812e802b097c0028015003a2ed45e4847f0f9900760018015009a00745d981890912008c5db8fa700e9008e244807700460d4cb498062803b0054240804d001e009c53b8fab0a720072013c01504461d5c1bd87ef0f161204b2882492ea5005602b812f000a0134090801502a50096012800515d900960d980810912013451c8025213e0d8c0034025802e2ba2011c00f00ee06d404440018002001a00fc075022242dc3ab9277190d007602e89808033053c005c06d0012002c00289d88017013400884810162033c6af800b003218cc02889d7071a152c85e89cd10861e8440b801f13ba00741fc843b071e008c2ab8d688047003c4e98f190a4200d4098401f80a2003c0f7807706a6273c0c640198022033c058800f1ad9002e2b380110902033c0588d5f02d60f4411287550a7a4a7c4208843108e20dc40b8f5310ce0064028889d113e18cc04680491156041c21e85a700461ce4324864703fe035c06c800b0a390066008929f1086205c3d08841106e02c429e8f550ace12040678d5f02d60f443aa8195111a47f41a9820f0c66229445189cd00ee277400e83f92dda10ec2658018803b18cc2b380110902033c0588d5f02d600fc112872f07520ecc03e89d4803318b4318929f108220dc422887f0a7a1d54240841d00520e6428f96ed0fea1bb40aa87af05f21784413401588fa5942008c1d3000a025403a847d000a0254026965100e5001e00280110f9a001a005c4a50fea0e6425184a11ff5001e0048b5b0016306c00881c10eae40640038b9d002a0f0c0ff820101ba2ffc8a79075227614bc121827517ba2f4c08f830c802b07045fa80af009a2a22003c20f0382306c80c87ed10ce1f9c3ef8fcd0fde1e2c111800916b6002c12f801507a2004446b88d90c9a036c3f9916b0b26215c88b801f04ea021c30885a30b8a0104052822f003201c400e876d02da001c0d5401d90ae0104043801f014d00660e080af06de2a22005c1c11836004457d875713ee0194005401597ce306c00c8afb0bd6070400a875704464174131802b1739006600a8c1b002207043ab8ee7210a2ffc06d8b9d04ce453a00ac1c117ce019c4fb4011800a080a006c003000b018400c857719c2018400281ed001a06b46c5400d80c2003c002800d002a016c0f6801104f21b62008c00500c20064007800d002a016c008832904da0c8c0d685df04564fac6cf88db01fa311c1308f7b1809) (ReplayFast.packedGroup 2 0xe000c000806b1cee00146c682f7063e005c70d400180024b32002c00102bd000e00094ef0002001c00d8e730002001c001832306063d8413384c7000a002c71f8de31b1a33740a782aa800b00047b0800d098e099c1e8800f1cea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30870 : (runProg 6 (evenMask 217) (s30870,get4 s30870 0) p30870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h44 h76 h82 h88 h90 h96 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u92 := (R (R (R (R (R Z7507 u24 24) u28 28) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R (R Z4993 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R (R Z5563 u90 90) u120 120),Z1896,Z1896⟩,⟨(R Z2694 u120 120),(R (R Z7404 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z192 u76 76),Z3861,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1048,(R (R Z5106 u90 90) u102 102),Z1048,Z1048⟩,⟨Z2046,(R (R Z5799 u102 102) u120 120),Z2046,Z2046⟩,⟨(R u113 Z2940 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z4657,Z366,Z366⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z5238 u102 102),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6853,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3165 127),Z7819,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4864,Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5398,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z7084 u24 24) u88 88),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R Z5029 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,(R Z5608 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2739 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4052 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,Z5149,Z1085,Z1085⟩,⟨Z2089,(R Z5835 u120 120),Z2089,Z2089⟩,⟨(R u126 Z2997 126),Z7693,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4744 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u92 (R Z1442 u90 90) 92) u96 96),(R Z5280 u102 102),(R (R u92 (R Z1442 u90 90) 92) u96 96),(R (R u92 (R Z1442 u90 90) 92) u96 96)⟩,⟨Z2326,Z6897,Z2326,Z2326⟩,(R u126 Z3222 126)⟩,⟨⟨(R u79 Z646 79),(R Z4901 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1760 u102 102),Z5439,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2541,Z7124,Z2541,Z2541⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5064 u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1978,(R Z5678 u102 102),Z1978,Z1978⟩,⟨(R u126 Z2797 126),(R (R Z7527 u24 24) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z281,Z4240,Z281,Z281⟩,⟨Z1129,Z5170,Z1129,Z1129⟩,⟨Z2136,(R (R Z6734 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7746,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4779,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R Z5300 u120 120),Z1481,Z1481⟩,⟨Z2353,(R (R Z6966 u44 44) u108 108),Z2353,Z2353⟩,(R u127 Z3249 127)⟩,⟨⟨Z692,(R (R Z4928 u76 76) u102 102),Z692,Z692⟩,⟨Z1809,Z5490,Z1809,Z1809⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7158 u44 44) u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3521⟩⟩,⟨⟨⟨Z152,Z3811,Z152,Z152⟩,⟨Z980,Z5082,Z980,Z980⟩,⟨(R Z2029 u111 111),Z5770,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2870,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z318 15),(R Z4555 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1273,Z5201,Z1273,Z1273⟩,⟨Z2170,(R (R Z6803 u24 24) u88 88),Z2170,Z2170⟩,⟨Z3108,Z7766,Z3108,Z3108⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4806,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1511 32),Z5353,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u126 Z2390 126),Z7018,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3317⟩,⟨⟨Z713,(R Z4954 u76 76),Z713,Z713⟩,⟨Z1831,(R Z5530 u90 90),Z1831,Z1831⟩,⟨Z2652,(R (R Z7313 u24 24) u88 88),Z2652,Z2652⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z5012 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),(R Z5568 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u120 120),(R (R Z7409 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1057,(R Z5111 u90 90),Z1057,Z1057⟩,⟨Z2050,(R (R Z5804 u102 102) u120 120),Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4676,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5254,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6865,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u126 Z3210 126),(R (R Z7826 u44 44) u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4870 u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R (R Z7088 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z5038 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1936,(R Z5621 u102 102),Z1936,Z1936⟩,⟨Z2750,(R (R Z7515 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z250,(R (R Z4087 u76 76) u102 102),Z250,Z250⟩,⟨(R Z1100 u24 24),Z5155,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2110,(R Z5844 u120 120),Z2110,Z2110⟩,⟨(R u126 Z3008 126),(R (R Z7713 u44 44) u108 108),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u1 Z411 1),Z4752,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u92 (R (R Z1446 u76 76) u90 90) 92) u96 96),Z5285,(R (R u92 (R (R Z1446 u76 76) u90 90) 92) u96 96),(R (R u92 (R (R Z1446 u76 76) u90 90) 92) u96 96)⟩,⟨Z2330,(R (R Z6932 u24 24) u88 88),Z2330,Z2330⟩,(R u126 Z3226 126)⟩,⟨⟨(R u79 Z657 79),(R (R Z4907 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5451 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z948,Z5068,Z948,Z948⟩,⟨Z2004,Z5700,Z2004,Z2004⟩,⟨(R u63 Z2811 63),(R (R Z7533 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z290,Z4343,Z290,Z290⟩,⟨Z1171,Z5176,Z1171,Z1171⟩,⟨Z2144,(R (R Z6743 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z7752,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z462,Z4784,Z462,Z462⟩,⟨(R Z1494 u95 95),(R Z5307 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2361,Z6990,Z2361,Z2361⟩,(R u127 Z3257 127)⟩,⟨⟨Z696,(R (R Z4934 u76 76) u120 120),Z696,Z696⟩,⟨Z1813,(R Z5503 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3531⟩⟩,⟨⟨⟨Z160,Z3826,Z160,Z160⟩,⟨(R u82 Z1000 82),Z5086,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2033,(R Z5780 u120 120),Z2033,Z2033⟩,⟨(R Z2881 u24 24),(R (R Z7551 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4584,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5213 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2180,(R (R Z6834 u44 44) u108 108),Z2180,Z2180⟩,⟨(R Z3118 u108 108),(R (R Z7777 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4817 u90 90) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1534,Z5375,Z1534,Z1534⟩,⟨Z2468,(R (R Z7027 u44 44) u108 108),Z2468,Z2468⟩,Z3321⟩,⟨⟨Z717,(R Z4962 u76 76),Z717,Z717⟩,⟨Z1847,(R (R Z5548 u90 90) u120 120),Z1847,Z1847⟩,⟨Z2665,(R (R Z7319 u24 24) u88 88),Z2665,Z2665⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5018 u76 76) u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1923,(R (R Z5574 u90 90) u120 120),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z7470,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1069,(R Z5118 u102 102),Z1069,Z1069⟩,⟨Z2074,(R (R Z5811 u102 102) u120 120),Z2074,Z2074⟩,⟨(R u113 Z2958 113),Z7617,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z386,(R Z4712 u120 120),Z386,Z386⟩,⟨(R u92 Z1370 92),Z5270,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2295,(R (R Z6875 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u126 Z3214 126),(R (R Z7836 u44 44) u108 108),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4874 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1723,(R Z5415 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2527 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5051 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1940,(R Z5663 u102 102),Z1940,Z1940⟩,⟨Z2765,(R (R Z7519 u24 24) u88 88),Z2765,Z2765⟩⟩,⟨⟨Z263,Z4152,Z263,Z263⟩,⟨(R u82 Z1109 82),(R Z5160 u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2116,(R Z5863 u120 120),Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R (R Z7725 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4758,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,Z5290,Z1464,Z1464⟩,⟨(R Z2343 u111 111),(R (R Z6949 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3232 63)⟩,⟨⟨Z669,(R Z4913 u76 76),Z669,Z669⟩,⟨Z1789,(R Z5474 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2569 113),Z7136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z952,Z5073,Z952,Z952⟩,⟨Z2010,(R Z5756 u102 102),Z2010,Z2010⟩,⟨(R u127 Z2846 127),(R (R Z7537 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4393 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5187 u120 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2154,(R (R Z6779 u24 24) u88 88),Z2154,Z2154⟩,⟨(R Z3093 u28 28),Z7758,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z476,(R Z4790 u102 102),Z476,Z476⟩,⟨(R Z1499 u95 95),Z5323,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2375,Z6997,Z2375,Z2375⟩,(R u63 Z3270 63)⟩,⟨⟨Z704,(R (R Z4943 u76 76) u102 102),Z704,Z704⟩,⟨Z1818,(R Z5516 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2624 113),Z7169,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3553⟩⟩,⟨⟨⟨Z165,Z3831,Z165,Z165⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z5093 u102 102),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z2038,(R Z5789 u102 102),Z2038,Z2038⟩,⟨(R Z2885 u24 24),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4600 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1287 u81 81),(R Z5225 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2184 u108 108),Z6842,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4822 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5383 u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R Z2478 u47 47),Z7032,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3328⟩,⟨⟨Z721,(R (R Z4971 u76 76) u90 90),Z721,Z721⟩,⟨(R Z1866 u108 108),(R (R Z5553 u90 90) u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2671,(R (R Z7372 u44 44) u108 108),Z2671,Z2671⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z5024 u76 76) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1928,(R Z5579 u90 90),Z1928,Z1928⟩,⟨(R u113 Z2731 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u81 81),Z5131,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2081 u120 120),(R Z5820 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2986 u62 62),(R (R Z7626 u44 44) u108 108),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z397,(R (R Z4737 u76 76) u90 90),Z397,Z397⟩,⟨(R u92 Z1377 92),Z5275,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2314,(R (R Z6887 u24 24) u88 88),Z2314,Z2314⟩,⟨(R u126 Z3218 126),(R (R Z7844 u44 44) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u15 Z631 15),Z4885,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1736,(R Z5424 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3735,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z903 82),Z5058,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1944,(R Z5673 u102 102),Z1944,Z1944⟩,⟨(R Z2777 u62 62),(R (R Z7523 u24 24) u88 88),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨Z272,Z4163,Z272,Z272⟩,⟨(R u82 Z1120 82),Z5165,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2131,Z6723,Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z7738,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1471 u31 31),(R Z5295 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2348,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2348,Z2348⟩,(R u63 Z3238 63)⟩,⟨⟨Z688,(R Z4917 u76 76),Z688,Z688⟩,⟨Z1799,Z5481,Z1799,Z1799⟩,⟨(R u113 Z2573 113),Z7150,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R Z966 u81 81),Z5078,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2024 u111 111),Z5761,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z2852 127),(R (R Z7542 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4407 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1236,Z5195,Z1236,Z1236⟩,⟨(R Z2162 u44 44),(R (R Z6797 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7762 u44 44) u108 108),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z492,(R Z4796 u120 120),Z492,Z492⟩,⟨(R u32 Z1503 32),(R Z5335 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2381,(R (R Z7011 u44 44) u108 108),Z2381,Z2381⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z708,(R Z4948 u76 76),Z708,Z708⟩,⟨Z1824,(R Z5525 u90 90),Z1824,Z1824⟩,⟨(R u113 Z2635 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3566⟩⟩,⟨⟨⟨Z179,Z3848,Z179,Z179⟩,⟨Z1031,(R Z5099 u120 120),Z1031,Z1031⟩,⟨Z2042,(R Z5794 u102 102),Z2042,Z2042⟩,⟨(R u49 Z2921 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R Z4616 u102 102),Z353,Z353⟩,⟨Z1307,(R Z5230 u90 90),Z1307,Z1307⟩,⟨Z2189,Z6846,Z2189,Z2189⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7803 u44 44) u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4831,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5388 u102 102),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z7063 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3357⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R (R Z5557 u90 90) u102 102),Z1871,Z1871⟩,⟨Z2687,(R (R Z7400 u24 24) u88 88),Z2687,Z2687⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4995 u76 76),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1911,(R Z5564 u90 90),Z1911,Z1911⟩,⟨(R Z2695 u120 120),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z193 u76 76),Z3863,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1051,(R Z5107 u90 90),Z1051,Z1051⟩,⟨Z2047,(R Z5800 u102 102),Z2047,Z2047⟩,⟨(R u113 Z2943 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4659,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5244 u120 120),Z1341,Z1341⟩,⟨Z2229,(R (R Z6858 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R (R Z7823 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4865 u120 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5399,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z5032 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1933,Z5610,Z1933,Z1933⟩,⟨(R u113 Z2743 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,(R Z4057 u76 76),Z244,Z244⟩,⟨Z1086,Z5150,Z1086,Z1086⟩,⟨Z2090,Z5839,Z2090,Z2090⟩,⟨(R u126 Z3002 126),Z7695,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4747 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u92 (R (R Z1443 u76 76) u90 90) 92) u96 96),(R Z5281 u102 102),(R (R u92 (R (R Z1443 u76 76) u90 90) 92) u96 96),(R (R u92 (R (R Z1443 u76 76) u90 90) 92) u96 96)⟩,⟨Z2327,Z6899,Z2327,Z2327⟩,(R u126 Z3223 126)⟩,⟨⟨(R u79 Z647 79),(R Z4904 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1761 u102 102),Z5444,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2542 49),Z7129,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z917,Z5065,Z917,Z917⟩,⟨(R Z1999 u47 47),Z5689,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7528 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z284,(R Z4244 u120 120),Z284,Z284⟩,⟨(R (R Z1153 u24 24) u31 31),Z5173,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2141,Z6738,Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4780,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z5303,Z1482,Z1482⟩,⟨Z2355,Z6982,Z2355,Z2355⟩,(R u127 Z3250 127)⟩,⟨⟨Z693,(R Z4930 u76 76),Z693,Z693⟩,⟨Z1810,(R Z5491 u120 120),Z1810,Z1810⟩,⟨(R u49 Z2597 49),Z7159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3524⟩⟩,⟨⟨⟨Z155,Z3813,Z155,Z155⟩,⟨(R (R Z995 u24 24) u28 28),Z5083,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2030,(R Z5771 u120 120),Z2030,Z2030⟩,⟨Z2871,(R (R Z7548 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),(R Z4556 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z5204,Z1274,Z1274⟩,⟨Z2171,(R (R Z6804 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u92 Z3110 92),Z7767,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z510 u90 90),Z4809,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1512 32),(R Z5354 u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u126 Z2393 126),Z7020,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3318⟩,⟨⟨Z714,(R Z4956 u76 76),Z714,Z714⟩,⟨Z1834,(R (R Z5542 u90 90) u102 102),Z1834,Z1834⟩,⟨Z2654,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2654,Z2654⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R Z5013 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),(R (R Z5569 u90 90) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R (R Z7410 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1058,(R (R Z5112 u90 90) u120 120),Z1058,Z1058⟩,⟨Z2061,(R Z5805 u102 102),Z2061,Z2061⟩,⟨(R u113 Z2953 113),(R (R Z7607 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4684 u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5255 u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6866,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u126 Z3211 126),(R (R Z7833 u44 44) u108 108),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4871 u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5409 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R (R Z5039 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1937,(R (R Z5622 u102 102) u120 120),Z1937,Z1937⟩,⟨Z2753,(R (R Z7516 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z258,(R Z4104 u76 76),Z258,Z258⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5157 u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2112,(R Z5847 u120 120),Z2112,Z2112⟩,⟨(R Z3015 u90 90),Z7716,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4753,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5287,Z1447,Z1447⟩,⟨Z2338,(R (R Z6941 u44 44) u108 108),Z2338,Z2338⟩,(R u126 Z3227 126)⟩,⟨⟨(R u79 Z658 79),(R Z4909 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,(R Z5464 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z7133,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z949,Z5069,Z949,Z949⟩,⟨Z2006,(R Z5753 u102 102),Z2006,Z2006⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4360 u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1174,Z5179,Z1174,Z1174⟩,⟨Z2145,Z6744,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R Z4785 u90 90),Z471,Z471⟩,⟨(R Z1495 u95 95),Z5308,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2363,Z6993,Z2363,Z2363⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z697,(R Z4935 u76 76),Z697,Z697⟩,⟨Z1814,(R Z5506 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2621 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3536⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨(R u92 Z1004 92),(R Z5088 u90 90),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2034,(R Z5783 u120 120),Z2034,Z2034⟩,⟨(R Z2882 u24 24),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4592 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5215,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2181,Z6839,Z2181,Z2181⟩,⟨Z3124,Z7779,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R Z4818 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u126 Z1535 126),Z5378,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2475 u44 44) u47 47),(R (R Z7028 u44 44) u108 108),(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,Z3324⟩,⟨⟨Z718,(R (R Z4963 u76 76) u120 120),Z718,Z718⟩,⟨Z1850,(R Z5549 u90 90),Z1850,Z1850⟩,⟨Z2666,Z7356,Z2666,Z2666⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R (R Z5021 u76 76) u102 102),Z758,Z758⟩,⟨Z1925,(R Z5575 u90 90),Z1925,Z1925⟩,⟨(R u49 Z2718 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u81 81),Z5120,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5812 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2961,(R (R Z7618 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z390,Z4716,Z390,Z390⟩,⟨(R u92 Z1371 92),Z5272,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2300,(R (R Z6876 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u126 Z3215 126),Z7837,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4876,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1725,(R Z5419 u90 90),Z1725,Z1725⟩,⟨(R u113 Z2528 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,Z5665,Z1941,Z1941⟩,⟨Z2769,(R (R Z7520 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z267,(R Z4153 u102 102),Z267,Z267⟩,⟨Z1110,(R Z5161 u102 102),Z1110,Z1110⟩,⟨Z2125,(R Z5869 u120 120),Z2125,Z2125⟩,⟨(R u63 Z3030 63),(R (R Z7726 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4759 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1465,Z5292,Z1465,Z1465⟩,⟨(R Z2344 u111 111),(R (R Z6950 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3233 63)⟩,⟨⟨Z671,(R Z4914 u76 76),Z671,Z671⟩,⟨Z1796,(R Z5477 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2570 113),Z7145,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5074 u90 90),Z960,Z960⟩,⟨Z2013,(R Z5757 u102 102),Z2013,Z2013⟩,⟨(R u127 Z2847 127),(R (R Z7538 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4395 u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5188,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2155,(R (R Z6793 u24 24) u88 88),Z2155,Z2155⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7759 u44 44) u108 108),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z478,Z4792,Z478,Z478⟩,⟨Z1500,(R Z5328 u90 90),Z1500,Z1500⟩,⟨(R u126 Z2377 126),Z6999,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z705,(R Z4945 u76 76),Z705,Z705⟩,⟨Z1819,(R Z5517 u90 90),Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z7171,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩⟩,⟨⟨⟨Z167,Z3832,Z167,Z167⟩,⟨(R u82 Z1012 82),Z5095,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2039,(R Z5790 u102 102),Z2039,Z2039⟩,⟨Z2912,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R Z4604 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,(R (R Z5226 u90 90) u102 102),Z1294,Z1294⟩,⟨(R Z2185 u108 108),(R (R Z6843 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7798 u44 44) u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4823 u90 90) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R Z5385 u102 102),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R (R Z2479 u44 44) u47 47),(R (R Z7054 u24 24) u88 88),(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3351⟩,⟨⟨Z722,(R (R Z4972 u76 76) u90 90),Z722,Z722⟩,⟨(R Z1868 u108 108),(R (R Z5554 u90 90) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,(R (R Z7383 u44 44) u108 108),Z2681,Z2681⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3682,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z762 15),(R (R Z5025 u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,(R (R Z5581 u90 90) u120 120),Z1929,Z1929⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4040 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),Z5134,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5825 u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z2990 u62 62),Z7689,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4739 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1393 u95 95),(R Z5277 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2317 u47 47),Z6891,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u126 Z3219 126),(R (R Z7845 u44 44) u108 108),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4886 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1737,(R Z5426 u90 90),Z1737,Z1737⟩,⟨(R u113 Z2535 113),Z7120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5059 u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1946,(R Z5674 u102 102),Z1946,Z1946⟩,⟨(R Z2778 u62 62),(R (R Z7524 u24 24) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z273,Z4168,Z273,Z273⟩,⟨(R u82 Z1121 82),Z5166,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2133,(R (R Z6726 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z7741,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4770 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z5296,Z1478,Z1478⟩,⟨Z2349,(R (R Z6955 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3241 63)⟩,⟨⟨Z689,(R (R Z4918 u76 76) u120 120),Z689,Z689⟩,⟨Z1800,Z5484,Z1800,Z1800⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7153 u44 44) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R Z967 u81 81),(R Z5079 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2025 u111 111),Z5764,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2855 u120 120),(R (R Z7543 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4416 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1239,Z5196,Z1239,Z1239⟩,⟨Z2167,(R (R Z6799 u24 24) u88 88),Z2167,Z2167⟩,⟨Z3099,Z7763,Z3099,Z3099⟩⟩,⟨⟨Z503,(R Z4799 u90 90),Z503,Z503⟩,⟨Z1505,(R Z5336 u90 90),Z1505,Z1505⟩,⟨(R u126 Z2384 126),Z7012,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z710,(R (R Z4949 u76 76) u120 120),Z710,Z710⟩,⟨Z1825,(R Z5527 u90 90),Z1825,Z1825⟩,⟨(R u113 Z2636 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1032,Z5100,Z1032,Z1032⟩,⟨Z2043,(R Z5796 u102 102),Z2043,Z2043⟩,⟨(R u49 Z2927 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z354,(R Z4640 u120 120),Z354,Z354⟩,⟨(R (R Z1309 u18 18) u28 28),(R Z5231 u90 90),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨Z2204,Z6847,Z2204,Z2204⟩,⟨(R u127 Z3162 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4842,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),Z5390,(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨(R (R Z2502 u108 108) u111 111),Z7067,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3359⟩,⟨⟨(R u15 Z728 15),(R (R Z4977 u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R Z5559 u90 90),Z1873,Z1873⟩,⟨Z2688,(R (R Z7401 u24 24) u88 88),Z2688,Z2688⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4998 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R Z5566 u90 90),Z1912,Z1912⟩,⟨(R Z2696 u120 120),(R (R Z7407 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z1052,(R Z5108 u90 90),Z1052,Z1052⟩,⟨Z2048,(R Z5802 u102 102),Z2048,Z2048⟩,⟨(R u113 Z2946 113),Z7581,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4661 u120 120),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1355,(R Z5249 u102 102),Z1355,Z1355⟩,⟨Z2235,Z6859,Z2235,Z2235⟩,⟨(R u126 Z3208 126),(R (R Z7824 u44 44) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4868 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5400 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R (R Z5033 u76 76) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,(R Z5618 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2744 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,(R Z4059 u76 76),Z247,Z247⟩,⟨Z1096,Z5153,Z1096,Z1096⟩,⟨Z2102,(R Z5840 u120 120),Z2102,Z2102⟩,⟨(R u126 Z3003 126),(R (R Z7707 u44 44) u108 108),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4748 u76 76) u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R (R Z5282 u102 102) u120 120),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨Z2328,(R (R Z6918 u24 24) u88 88),Z2328,Z2328⟩,(R u126 Z3224 126)⟩,⟨⟨(R u79 Z648 79),(R Z4905 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1762,Z5447,Z1762,Z1762⟩,⟨(R u49 Z2543 49),Z7130,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,Z5066,Z940,Z940⟩,⟨(R Z2001 u47 47),(R Z5690 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,(R (R Z7529 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z285,(R Z4336 u102 102),Z285,Z285⟩,⟨(R (R Z1154 u24 24) u31 31),Z5174,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2142,Z6740,Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z7750,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R Z4781 u120 120),Z455,Z455⟩,⟨Z1490,(R Z5304 u120 120),Z1490,Z1490⟩,⟨Z2357,Z6984,Z2357,Z2357⟩,(R u127 Z3253 127)⟩,⟨⟨Z694,(R Z4932 u76 76),Z694,Z694⟩,⟨Z1811,Z5492,Z1811,Z1811⟩,⟨(R u49 Z2598 49),Z7160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3525⟩⟩,⟨⟨⟨Z158,Z3817,Z158,Z158⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),Z5084,(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2031,(R Z5776 u120 120),Z2031,Z2031⟩,⟨Z2873,(R (R Z7549 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z328 79),Z4564,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,(R Z5205 u120 120),Z1277,Z1277⟩,⟨Z2172,(R (R Z6805 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u92 Z3112 92),Z7768,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4810 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1514 32),Z5356,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2396 u102 102),Z7021,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3319⟩,⟨⟨Z715,(R (R Z4957 u76 76) u102 102),Z715,Z715⟩,⟨Z1837,(R Z5544 u90 90),Z1837,Z1837⟩,⟨Z2658,(R (R Z7316 u24 24) u88 88),Z2658,Z2658⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R Z5014 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),(R Z5570 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z7418 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1063,(R Z5113 u90 90),Z1063,Z1063⟩,⟨Z2063,(R Z5807 u102 102),Z2063,Z2063⟩,⟨(R u113 Z2955 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,(R Z4700 u120 120),Z380,Z380⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5268 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6869 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u126 Z3212 126),(R (R Z7834 u44 44) u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4872 u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5412 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),(R Z5043 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1938,Z5634,Z1938,Z1938⟩,⟨Z2756,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2756,Z2756⟩⟩,⟨⟨Z261,Z4125,Z261,Z261⟩,⟨(R u82 Z1107 82),(R Z5158 u102 102),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2113,(R Z5850 u120 120),Z2113,Z2113⟩,⟨Z3018,Z7717,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R Z4754 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5288,Z1452,Z1452⟩,⟨Z2339,(R (R Z6946 u24 24) u88 88),Z2339,Z2339⟩,(R u126 Z3228 126)⟩,⟨⟨(R u79 Z659 79),(R Z4911 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,Z5466,Z1783,Z1783⟩,⟨(R u49 Z2549 49),Z7134,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z950,(R Z5070 u120 120),Z950,Z950⟩,⟨Z2007,(R Z5754 u102 102),Z2007,Z2007⟩,⟨(R u63 Z2815 63),(R (R Z7535 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4364,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5180 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2146,Z6746,Z2146,Z2146⟩,⟨Z3071,Z7755,Z3071,Z3071⟩⟩,⟨⟨Z472,Z4787,Z472,Z472⟩,⟨(R Z1496 u95 95),(R Z5310 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2366,Z6994,Z2366,Z2366⟩,Z3264⟩,⟨⟨Z702,(R Z4937 u76 76),Z702,Z702⟩,⟨Z1815,(R (R Z5512 u90 90) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2622 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3538⟩⟩,⟨⟨⟨Z163,Z3829,Z163,Z163⟩,⟨(R u92 Z1005 92),Z5090,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2035,Z5784,Z2035,Z2035⟩,⟨(R Z2883 u24 24),(R (R Z7553 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4593 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5218,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2182,Z6840,Z2182,Z2182⟩,⟨(R u63 Z3136 63),(R (R Z7782 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4819 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u126 Z1536 126),(R Z5379 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2476 u44 44) u47 47),(R (R Z7029 u44 44) u108 108),(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,Z3325⟩,⟨⟨Z719,(R (R Z4969 u76 76) u90 90),Z719,Z719⟩,⟨Z1856,(R (R Z5551 u90 90) u102 102),Z1856,Z1856⟩,⟨Z2667,Z7361,Z2667,Z2667⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R Z5022 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1926,(R Z5577 u90 90),Z1926,Z1926⟩,⟨(R u49 Z2719 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u81 81),Z5128,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5814 u102 102) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z2965,(R (R Z7623 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z392,(R Z4724 u120 120),Z392,Z392⟩,⟨(R u92 Z1375 92),Z5273,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2301,(R (R Z6877 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u126 Z3216 126),Z7839,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4879,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1734,(R (R Z5422 u90 90) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2530 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3724,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5054 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z5668,Z1942,Z1942⟩,⟨(R Z2774 u62 62),(R (R Z7521 u24 24) u88 88),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨Z270,(R Z4155 u102 102),Z270,Z270⟩,⟨Z1112,(R (R Z5162 u102 102) u120 120),Z1112,Z1112⟩,⟨Z2128,(R (R Z6717 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u63 Z3031 63),Z7734,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4761,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,Z5293,Z1467,Z1467⟩,⟨(R Z2345 u111 111),(R (R Z6951 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3234 63)⟩,⟨⟨Z681,(R Z4915 u76 76),Z681,Z681⟩,⟨Z1797,(R (R Z5478 u102 102) u120 120),Z1797,Z1797⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7147 u44 44) u108 108),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,Z5075,Z961,Z961⟩,⟨Z2015,(R (R Z5758 u102 102) u120 120),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R (R Z7539 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,(R Z4400 u90 90),Z300,Z300⟩,⟨(R Z1181 u95 95),(R Z5190 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2156,(R (R Z6795 u24 24) u88 88),Z2156,Z2156⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7760 u44 44) u108 108),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z483,Z4794,Z483,Z483⟩,⟨(R u32 Z1501 32),(R (R Z5331 u90 90) u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2378,(R (R Z7004 u44 44) u108 108),Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨Z706,(R Z4946 u76 76),Z706,Z706⟩,⟨Z1821,(R Z5522 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2633 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3563⟩⟩,⟨⟨⟨Z173,Z3842,Z173,Z173⟩,⟨Z1023,Z5096,Z1023,Z1023⟩,⟨Z2040,(R Z5792 u102 102),Z2040,Z2040⟩,⟨(R u49 Z2917 49),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4608 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1295,(R Z5227 u90 90),Z1295,Z1295⟩,⟨(R Z2186 u108 108),Z6844,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7799,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4824 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R Z5386 u102 102),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨Z2494,Z7058,Z2494,Z2494⟩,Z3352⟩,⟨⟨Z723,(R (R Z4974 u76 76) u90 90),Z723,Z723⟩,⟨(R Z1869 u108 108),(R (R Z5555 u90 90) u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2682,Z7387,Z2682,Z2682⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R u15 Z763 15),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,(R Z5582 u90 90),Z1930,Z1930⟩,⟨(R u113 Z2733 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4049 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R Z5135 u120 120),Z1076,Z1076⟩,⟨Z2083,(R Z5832 u120 120),Z2083,Z2083⟩,⟨(R u126 Z2992 126),Z7690,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z401,(R (R Z4742 u76 76) u102 102),Z401,Z401⟩,⟨(R u92 Z1429 92),(R Z5278 u102 102),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2318 u47 47),Z6893,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3220 126),Z7850,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z643,(R Z4898 u120 120),Z643,Z643⟩,⟨Z1752,(R Z5427 u90 90),Z1752,Z1752⟩,⟨(R u113 Z2537 113),Z7121,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3747,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5061,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1950,(R Z5676 u102 102),Z1950,Z1950⟩,⟨(R Z2779 u62 62),(R (R Z7525 u24 24) u88 88),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨Z275,(R Z4180 u120 120),Z275,Z275⟩,⟨Z1122,Z5168,Z1122,Z1122⟩,⟨Z2134,Z6727,Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4775 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z5298,Z1479,Z1479⟩,⟨Z2350,(R (R Z6957 u24 24) u88 88),Z2350,Z2350⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z690,(R (R Z4923 u76 76) u90 90),Z690,Z690⟩,⟨Z1801,Z5488,Z1801,Z1801⟩,⟨(R u113 Z2575 113),Z7156,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3510⟩⟩,⟨⟨⟨Z146,Z3799,Z146,Z146⟩,⟨(R Z969 u81 81),Z5080,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2027 u111 111),(R Z5765 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2860,(R (R Z7544 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z4432,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,Z5198,Z1254,Z1254⟩,⟨Z2168,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2168,Z2168⟩,⟨(R u92 Z3101 92),Z7764,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4801,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1506,(R (R Z5337 u90 90) u120 120),Z1506,Z1506⟩,⟨(R u126 Z2386 126),Z7014,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z711,(R Z4950 u76 76),Z711,Z711⟩,⟨Z1828,(R Z5528 u90 90),Z1828,Z1828⟩,⟨Z2645,(R (R Z7311 u24 24) u88 88),Z2645,Z2645⟩,Z3578⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3858,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1038,(R Z5103 u90 90),Z1038,Z1038⟩,⟨Z2044,(R Z5797 u102 102),Z2044,Z2044⟩,⟨(R u49 Z2929 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z357,Z4644,Z357,Z357⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z5232 u90 90) u120 120),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6849,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4859 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7068 u24 24) u88 88),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3372⟩,⟨⟨(R u15 Z731 15),(R (R Z4982 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,(R Z5561 u90 90),Z1885,Z1885⟩,⟨Z2689,(R (R Z7402 u24 24) u88 88),Z2689,Z2689⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R (R Z4999 u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z5567 u90 90),Z1913,Z1913⟩,⟨(R Z2698 u120 120),(R (R Z7408 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1053,(R Z5110 u90 90),Z1053,Z1053⟩,⟨Z2049,(R Z5803 u102 102),Z2049,Z2049⟩,⟨(R u113 Z2947 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4663 u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,Z5251,Z1356,Z1356⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6864 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u126 Z3209 126),(R (R Z7825 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4869 u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5405 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z5037 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1935,(R Z5619 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2745 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,(R Z4084 u76 76),Z249,Z249⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5154 u120 120),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2108,Z5843,Z2108,Z2108⟩,⟨Z3005,Z7710,Z3005,Z3005⟩⟩,⟨⟨Z406,Z4751,Z406,Z406⟩,⟨(R (R u92 (R Z1445 u76 76) 92) u96 96),(R Z5283 u102 102),(R (R u92 (R Z1445 u76 76) 92) u96 96),(R (R u92 (R Z1445 u76 76) 92) u96 96)⟩,⟨Z2329,(R (R Z6927 u44 44) u108 108),Z2329,Z2329⟩,(R u126 Z3225 126)⟩,⟨⟨(R u79 Z656 79),(R Z4906 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),Z5450,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z7131,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z5067,Z941,Z941⟩,⟨(R Z2002 u47 47),Z5691,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z2808 63),(R (R Z7530 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z287,Z4341,Z287,Z287⟩,⟨Z1168,(R Z5175 u120 120),Z1168,Z1168⟩,⟨Z2143,Z6742,Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z7751,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨Z1492,Z5305,Z1492,Z1492⟩,⟨Z2359,(R (R Z6987 u44 44) u108 108),Z2359,Z2359⟩,(R u127 Z3254 127)⟩,⟨⟨Z695,(R Z4933 u76 76),Z695,Z695⟩,⟨Z1812,(R Z5500 u120 120),Z1812,Z1812⟩,⟨(R u49 Z2609 49),Z7162,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3528⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z5085 u120 120),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z2032,Z5779,Z2032,Z2032⟩,⟨Z2880,(R (R Z7550 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z331 79),Z4568,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R Z5208 u90 90),Z1280,Z1280⟩,⟨Z2179,(R (R Z6813 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u92 Z3115 92),(R (R Z7771 u44 44) u108 108),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z512,(R Z4814 u90 90),Z512,Z512⟩,⟨Z1517,(R Z5373 u102 102),Z1517,Z1517⟩,⟨Z2454,(R (R Z7022 u44 44) u108 108),Z2454,Z2454⟩,Z3320⟩,⟨⟨Z716,(R Z4959 u76 76),Z716,Z716⟩,⟨Z1845,(R Z5547 u90 90),Z1845,Z1845⟩,⟨Z2664,(R (R Z7318 u24 24) u88 88),Z2664,Z2664⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z5017 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R Z5573 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z7439 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,Z5117,Z1064,Z1064⟩,⟨Z2065,(R (R Z5808 u102 102) u120 120),Z2065,Z2065⟩,⟨(R u113 Z2956 113),Z7614,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,Z4704,Z383,Z383⟩,⟨(R u92 Z1369 92),Z5269,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2241 u111 111),Z6873,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3213 126),(R (R Z7835 u44 44) u108 108),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z618,(R (R Z4873 u102 102) u120 120),Z618,Z618⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3716,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5044 u76 76) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1939,(R Z5635 u120 120),Z1939,Z1939⟩,⟨Z2757,(R (R Z7518 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z262,Z4127,Z262,Z262⟩,⟨(R u82 Z1108 82),(R Z5159 u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2115,(R Z5857 u120 120),Z2115,Z2115⟩,⟨(R u63 Z3024 63),(R (R Z7724 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4756,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1455,(R Z5289 u120 120),Z1455,Z1455⟩,⟨(R Z2342 u111 111),(R (R Z6948 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u126 Z3229 126)⟩,⟨⟨(R u79 Z660 79),(R (R Z4912 u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R Z5470 u120 120),Z1788,Z1788⟩,⟨(R u113 Z2568 113),Z7135,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z951,Z5071,Z951,Z951⟩,⟨Z2009,(R Z5755 u102 102),Z2009,Z2009⟩,⟨(R u63 Z2826 63),(R (R Z7536 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4384 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5183,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2153,Z6747,Z2153,Z2153⟩,⟨(R Z3092 u44 44),Z7756,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z475,Z4789,Z475,Z475⟩,⟨(R Z1497 u95 95),Z5320,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2374 u62 62),(R (R Z6996 u44 44) u108 108),(R Z2374 u62 62),(R Z2374 u62 62)⟩,(R u63 Z3269 63)⟩,⟨⟨Z703,(R (R Z4938 u76 76) u90 90),Z703,Z703⟩,⟨Z1817,(R Z5513 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z7168,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3542⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨(R u92 (R u82 Z1010 82) 92),Z5092,(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z2036,(R Z5786 u120 120),Z2036,Z2036⟩,⟨(R Z2884 u24 24),(R (R Z7556 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4595 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5223 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2183 u108 108),Z6841,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3137 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4821 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u126 Z1546 126),(R Z5382 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7030 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3326⟩,⟨⟨Z720,(R (R (R Z4970 u76 76) u90 90) u102 102),Z720,Z720⟩,⟨Z1857,(R (R Z5552 u90 90) u102 102),Z1857,Z1857⟩,⟨Z2670,(R (R Z7365 u44 44) u108 108),Z2670,Z2670⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R Z5023 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1927,(R (R Z5578 u90 90) u120 120),Z1927,Z1927⟩,⟨(R u113 Z2727 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3934,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u81 81),(R Z5129 u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5819,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2981,(R (R Z7624 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨Z394,(R Z4733 u76 76),Z394,Z394⟩,⟨(R u92 Z1376 92),(R Z5274 u120 120),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2312,Z6879,Z2312,Z2312⟩,⟨(R u126 Z3217 126),Z7841,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4880 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1735,(R Z5423 u90 90),Z1735,Z1735⟩,⟨(R u113 Z2531 113),Z7100,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z902 82),Z5057,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1943,(R Z5669 u120 120),Z1943,Z1943⟩,⟨Z2776,(R (R Z7522 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z271,Z4161,Z271,Z271⟩,⟨(R u82 Z1119 82),(R Z5163 u102 102),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2130,Z6721,Z2130,Z2130⟩,⟨(R u63 Z3035 63),(R (R Z7736 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4768,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1470 u31 31),Z5294,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2347 u111 111),(R (R Z6952 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨Z683,(R Z4916 u76 76),Z683,Z683⟩,⟨Z1798,(R Z5479 u102 102),Z1798,Z1798⟩,⟨(R u113 Z2572 113),Z7148,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,Z5076,Z962,Z962⟩,⟨Z2019,(R Z5759 u102 102),Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4405 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,(R Z5194 u90 90),Z1235,Z1235⟩,⟨(R Z2159 u44 44),(R (R Z6796 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7761 u44 44) u108 108),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z484,Z4795,Z484,Z484⟩,⟨(R u32 Z1502 32),(R Z5333 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u126 Z2380 126),Z7009,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z707,(R Z4947 u76 76),Z707,Z707⟩,⟨Z1822,(R (R Z5523 u90 90) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2634 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3564⟩⟩,⟨⟨⟨Z174,Z3847,Z174,Z174⟩,⟨Z1025,Z5098,Z1025,Z1025⟩,⟨Z2041,(R (R Z5793 u102 102) u120 120),Z2041,Z2041⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R (R Z4612 u102 102) u120 120),Z349,Z349⟩,⟨Z1298,(R Z5228 u90 90),Z1298,Z1298⟩,⟨(R Z2188 u108 108),Z6845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7801,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4829 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R (R Z5387 u102 102) u120 120),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨Z2495,Z7062,Z2495,Z2495⟩,Z3353⟩,⟨⟨(R u15 Z726 15),(R (R Z4975 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1870 u108 108),(R (R (R Z5556 u90 90) u102 102) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2683,(R (R Z7398 u24 24) u88 88),Z2683,Z2683⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z5027 u76 76) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1931,(R (R Z5584 u90 90) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4051 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,(R Z5148 u102 102),Z1084,Z1084⟩,⟨Z2084,Z5833,Z2084,Z2084⟩,⟨Z2994,(R (R Z7692 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z402 u88 88),(R Z4743 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u90 90) 92) u96 96),(R Z5279 u102 102),(R (R u92 (R (R Z1441 u76 76) u90 90) 92) u96 96),(R (R u92 (R (R Z1441 u76 76) u90 90) 92) u96 96)⟩,⟨(R Z2319 u47 47),(R (R Z6896 u44 44) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3221 126),Z7852,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4899,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1759 u102 102),(R Z5429 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7123 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3451⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5063,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1977,(R (R Z5677 u102 102) u120 120),Z1977,Z1977⟩,⟨(R u126 Z2788 126),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z276,Z4224,Z276,Z276⟩,⟨(R Z1126 u88 88),(R Z5169 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2135,Z6729,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z7744,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4777,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,Z5299,Z1480,Z1480⟩,⟨Z2352,(R (R Z6958 u24 24) u88 88),Z2352,Z2352⟩,(R u127 Z3248 127)⟩,⟨⟨Z691,(R Z4927 u76 76),Z691,Z691⟩,⟨Z1808,Z5489,Z1808,Z1808⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7157,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3517⟩⟩,⟨⟨⟨Z149,Z3810,Z149,Z149⟩,⟨Z970,Z5081,Z970,Z970⟩,⟨(R Z2028 u111 111),Z5769,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2865,(R (R Z7546 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u15 Z315 15),(R Z4553 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R Z5199 u102 102),Z1260,Z1260⟩,⟨Z2169,(R (R Z6802 u24 24) u88 88),Z2169,Z2169⟩,⟨(R u92 Z3106 92),Z7765,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4804 u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1508,(R Z5338 u90 90),Z1508,Z1508⟩,⟨Z2387,(R (R Z7017 u44 44) u108 108),Z2387,Z2387⟩,(R u127 Z3296 127)⟩,⟨⟨Z712,(R (R Z4952 u76 76) u90 90),Z712,Z712⟩,⟨Z1830,(R (R Z5529 u90 90) u120 120),Z1830,Z1830⟩,⟨Z2647,(R (R Z7312 u24 24) u88 88),Z2647,Z2647⟩,Z3589⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3860,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1046,(R Z5105 u90 90),Z1046,Z1046⟩,⟨Z2045,(R Z5798 u102 102),Z2045,Z2045⟩,⟨(R u49 Z2932 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z360,Z4652,Z360,Z360⟩,⟨(R Z1311 u28 28),(R Z5233 u90 90),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6851 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3164 127),Z7813,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4861,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5394 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u111 111),(R (R Z7082 u24 24) u88 88),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3375⟩,⟨⟨(R u15 Z732 15),(R Z4984 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R Z5562 u90 90),Z1894,Z1894⟩,⟨Z2693,(R (R Z7403 u24 24) u88 88),Z2693,Z2693⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30870 ok30870)
