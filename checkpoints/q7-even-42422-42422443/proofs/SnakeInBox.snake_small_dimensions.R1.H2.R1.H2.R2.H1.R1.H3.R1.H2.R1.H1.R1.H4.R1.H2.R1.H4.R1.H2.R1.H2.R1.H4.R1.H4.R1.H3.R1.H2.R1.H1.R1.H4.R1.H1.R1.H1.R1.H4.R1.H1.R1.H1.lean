import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080966176089964602) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 1062954524547579912) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436383245) (lf 8560199052099731406856) (lf 5436383245) (lf 5436383245)) (node (lf 16846315731) (lf 111063828348996) (lf 16846315731) (lf 16846315731))) (node (node (lf 92918464454789) (lf 927820696129224720) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611226252) (lf 134155384815652) (lf 11611226252) (lf 11611226252)) (node (lf 1794139) (lf 294932) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 9002947957855609290808) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10035389081661512728584) (lf 1134999473396285480) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134152768102578) (lf 107764957872188) (lf 134152768102578) (lf 134152768102578)) (node (lf 7315693637) (lf 120957419438116) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 9003074085033454960744) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 12214796342) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 801715503818244104) (lf 565315) (lf 565315)) (node (lf 8389533805) (lf 8560054953404329705510) (lf 8389533805) (lf 8389533805)) (lf 3195235))) (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 1044940126306500620) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967695) (lf 882782497342259212) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554908754148) (lf 115462680232016) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476770955) (lf 100066027552796) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 860288695306485802) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 11945787412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1098992666072973372) (lf 2056383) (lf 2056383))) (node (node (lf 5570224147) (lf 100067101294636) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 122610312052804) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274535) (lf 16375513124) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 120957017759884) (lf 16912449620) (lf 120957017759884) (lf 120957017759884)) (node (lf 12027736550504384708614) (lf 936823494652755976) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 9002893904764476096550) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178869))) (node (node (node (lf 1105927) (lf 756683907872915472) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 122608834625556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 14765096972) (lf 7584096337) (lf 7584096337)) (node (lf 13872496543863466164280) (lf 7674674294856513683506) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 774711502937882664) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 14966898758) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585337444088922192) (lf 101159096746004) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075))) (node (node (lf 10182981059645083369476) (lf 1135001672419541036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717040857256) (lf 1062960575552520266) (lf 101717040857256) (lf 101717040857256)) (node (lf 66528037642281) (lf 14764441636) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 1826971) (lf 1080977167783559246) (lf 1826971) (lf 1826971)) (node (lf 14027366537) (lf 8560054936911655288840) (lf 14027366537) (lf 14027366537)) (node (lf 16040911023) (lf 7748569353144496685098) (lf 16040911023) (lf 16040911023)) (lf 3506557))) (node (node (node (lf 1122313) (lf 8855247882485865283600) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 14965768228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361344659) (lf 8560172032700990390284) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298289549712696230074) (lf 1044936275599523896) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 837761895305265192) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 891817741525762098) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990887) (lf 1098987168514752532) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 7748569370736682729546) (lf 3457297) (lf 3457297))) (node (node (lf 1319049) (lf 12080300084) (lf 1319049) (lf 1319049)) (node (lf 68723570860085) (lf 134155385667700) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742763) (lf 120959835652132) (lf 7315742763) (lf 7315742763)) (lf 3408215)) (node (node (lf 417827) (lf 14966390792) (lf 417827) (lf 417827)) (node (lf 58829979607051) (lf 7674674271766769500168) (lf 58829979607051) (lf 58829979607051)) (node (lf 1153054011731837160) (lf 114361557975096) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 13087604776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 105012755988492) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495239061718728716) (lf 8560226073697495678984) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 11342520453) (lf 79172891050000) (lf 11342520453) (lf 11342520453)) (node (lf 129753983303820) (lf 1004403883113906214) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510733439179) (lf 111055640756244) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 1044956072177893432) (lf 1056879) (lf 1056879))) (node (node (lf 88520417976457) (lf 1080956277599633448) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 122609505796156) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 936842186350477348) (lf 6778560549) (lf 6778560549)) (lf 3227943)) (node (node (lf 33537319477269) (lf 12483035194) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 120955406024712) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630956) (lf 108862791794726) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342691))) (node (node (node (lf 1409359877) (lf 1080977171206242382) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 14965571604) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 1044912086343516172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135041812513980596) (lf 134154378182736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476885643) (lf 131951865233436) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 945860936517435434) (lf 1466419) (lf 1466419)) (node (lf 14832844956) (lf 13288128532) (lf 14832844956) (lf 14832844956)) (node (lf 1958079) (lf 127558113624124) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 11543412780) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1098986074036666436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040927463) (lf 891810587452260388) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 221199) (lf 14630518874) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 1062924286098178056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 9002956955159259398182) (lf 7584211047) (lf 7584211047)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 6420241635954756255760) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 122609640030228) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16174948559) (lf 8560090967907697573900) (lf 16174948559) (lf 16174948559)) (node (lf 8389615707) (lf 1098976173398392882) (lf 8389615707) (lf 8389615707))) (node (node (lf 6346382602072256233604) (lf 783718699776720936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6863008549520194945170) (lf 14966980688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12987084341976450596896) (lf 945857082320945172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293443) (lf 1062970471492714564) (lf 3293443) (lf 3293443))) (node (node (lf 3691175955) (lf 810743596075876398) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 122610312151120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044840) (lf 909834881834975268) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342667)) (node (node (lf 1564815) (lf 122606687084582) (lf 1564815) (lf 1564815)) (node (lf 1908945) (lf 107761266884616) (lf 1908945) (lf 1908945)) (node (lf 62129722695761) (lf 11945869362) (lf 62129722695761) (lf 62129722695761)) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 9664364560) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124898341) (lf 122608834625572) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 7674755338759085572108) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227619436) (lf 7674728341350577111096) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892722831) (lf 119858042454056) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286629) (lf 1004417078058942514) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925315) (lf 1098992666072973332) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8707809069770579001418) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 12080578612) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 630578715964833800) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726091) (lf 120960238354468) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 29140078370853) (lf 122604673794056) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173398212802) (lf 945830694041911304) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011597586640) (lf 129754720993336) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 1335392) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 860285394758287372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 9002956938666584981512) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 115462009143366) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1384585) (lf 92369446043676) (lf 1384585) (lf 1384585)) (node (lf 61026049810471) (lf 1004413778718703654) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733373595) (lf 127550328438804) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 1098986069003108412) (lf 2105595) (lf 2105595))) (node (node (lf 7674566190327676371080) (lf 783720899605282860) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 129755190755388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443613413) (lf 13153894436) (lf 16443613413) (lf 16443613413)) (lf 3506473)) (node (node (lf 10478020867438799962124) (lf 13825114190) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 747672307484622856) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 127554489745446) (lf 139104396091621) (lf 139104396091621)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 702640712344371216) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 1826836) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8781650092016033906830) (lf 93467883945996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 134154512400466) (lf 7986896951) (lf 7986896951))) (node (node (lf 24740957921293) (lf 6641602578033813061672) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 12819251250) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16913244316) (lf 15570108436) (lf 16913244316) (lf 16913244316)) (node (lf 8658067569) (lf 990900782826569796) (lf 8658067569) (lf 8658067569))) (node (node (lf 945853788618670227) (lf 131952938975276) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813353) (lf 945864786217418822) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040911047) (lf 909828284765110308) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 1319067) (lf 16912449632) (lf 1319067) (lf 1319067)) (node (lf 13356277897) (lf 6789149491433807593480) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 11408998442) (lf 7449731119) (lf 7449731119)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 774698306382430224) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 122606686879780) (lf 96218878664843) (lf 96218878664843)) (node (lf 131955422773392) (lf 7674674273965792755724) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980599019) (lf 990906279176831026) (lf 16980599019) (lf 16980599019))) (node (node (lf 774704907278172292) (lf 7600869298665473605672) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929061901273685835922) (lf 1827036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942187) (lf 14764441620) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 990902981984075846) (lf 3383707) (lf 3383707))) (node (node (lf 1237127) (lf 11677925422) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 120960373481554) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257833) (lf 1044942872669356068) (lf 15638257833) (lf 15638257833)) (lf 3359055)) (node (node (lf 6509830173) (lf 1004379691844468744) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 14765064200) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323209296) (lf 14765408306) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 927831143100301328))) (node (node (node (lf 1188972292932182020) (lf 131951059927056) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 59927477723179) (lf 122609505796132) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 990906276626694156) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245789) (lf 9002893914660080746552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892706439) (lf 138549740404776) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864357) (lf 1062954527366152242) (lf 64325255864357) (lf 64325255864357)) (node (lf 1597603) (lf 134155183489044) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 1044956073788506192) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 927840485727911988) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 6789032397843495747592) (lf 1564735) (lf 1564735)) (node (lf 16846250187) (lf 1044950569250865188) (lf 16846250187) (lf 16846250187)) (lf 3375457)) (node (node (lf 88255274414891845003001860) (lf 1004411577682149384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 7748515291257270468616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 13556596796) (lf 7852679219) (lf 7852679219)) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 983075) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 909832137485139980) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 76968230027276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 14765604938) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033517067) (lf 95667980976156) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 1062972118746890278) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407790235) (lf 891803990382395412) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 120959835652156) (lf 2105535) (lf 2105535))) (node (node (lf 936836693155217544) (lf 810742496564248620) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669491) (lf 936856487451033668) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892455) (lf 14093533220) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 990879889489084556) (lf 704596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357547602052) (lf 74770817515528) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 891803990382575654) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 6641584550441164013584) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 12818284564) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436465169) (lf 107761535320076) (lf 5436465169) (lf 5436465169)) (node (lf 135805928259766) (lf 129757942218856) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3020136461) (lf 774711500521963560) (lf 3020136461) (lf 3020136461)) (node (lf 133602945179827) (lf 13153894463) (lf 133602945179827) (lf 133602945179827)) (node (lf 778327) (lf 891810587452260372) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 8707773037675025088580) (lf 8657969249) (lf 8657969249))) (node (node (lf 46732801187861) (lf 927836087681400876) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974313) (lf 1098987173548294214) (lf 101717107974313) (lf 101717107974313)) (node (lf 15503777959) (lf 1098979471933243428) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 1826977) (lf 113255469711438) (lf 1826977) (lf 1826977)) (node (lf 1630345) (lf 8560036922513145774088) (lf 1630345) (lf 1630345)) (node (lf 16175194287) (lf 14765342762) (lf 16175194287) (lf 16175194287)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 6715425569931664982032) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 105015306240036) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 1044912086343712780) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315707) (lf 909828284765143096) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973575) (lf 8855247895680004816936) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579221) (lf 16376127604) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990885) (lf 1044942872669356052) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1044956073117417542) (lf 3326217) (lf 3326217))) (node (node (lf 12416376969) (lf 102266661453876) (lf 12416376969) (lf 12416376969)) (node (lf 1126004372998013082) (lf 1098993770618060882) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175145129) (lf 120959567183908) (lf 16175145129) (lf 16175145129)) (lf 3162451)) (node (node (lf 1319057) (lf 122604673597448) (lf 1319057) (lf 1319057)) (node (lf 7181393995) (lf 990889783683596296) (lf 7181393995) (lf 7181393995)) (node (lf 141303419347177) (lf 12348522552) (lf 141303419347177) (lf 141303419347177)) (lf 13087506460))) (node (node (node (lf 11342520455) (lf 927820693847523344) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 14967078948) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672326) (lf 1044956069225103372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224653533) (lf 8707773031077955321912) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 44531361882121) (lf 981877083783987240) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299797) (lf 1004410481391730744) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852597349) (lf 828753594659684388) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 9003056057440805912656) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 1080962874132398132) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 8559919828922833928200) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 134155183489060) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 30239724199943) (lf 1004418174752014344) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315480645) (lf 990900778800037896) (lf 7315480645) (lf 7315480645)) (node (lf 16443662547) (lf 15570108476) (lf 16443662547) (lf 16443662547)) (lf 12215148598))))) (node (node (node (node (node (lf 90117) (lf 13825761358) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 1098983321566609416) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315529741) (lf 8707773004689676255240) (lf 7315529741) (lf 7315529741)) (node (lf 16846315699) (lf 114362363281476) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731907717) (lf 79171280338960) (lf 9731907717) (lf 9731907717)) (node (lf 15839109290) (lf 12819152934) (lf 15839109290) (lf 15839109290)) (node (lf 12765570287405265141786) (lf 97859890610196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1139548161054703836) (lf 990907379091128376) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10035389081661512712200) (lf 981877084186689576) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134152768102578) (lf 122608700391484) (lf 134152768102578) (lf 134152768102578)) (node (lf 7315693605) (lf 1044926379994693668) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 8043618171440365453450) (lf 138550679928886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 882780298318872584) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 101166210285606) (lf 68727060930605) (lf 68727060930605)) (lf 3228003))) (node (node (node (lf 7158066364012550996100) (lf 16913031292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1062954524816015372) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 891789696731217932) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980596) (lf 14765654096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624254603) (lf 102265050841116) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 105014769451050) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 12348489748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 120960372588604) (lf 2023663) (lf 2023663))) (node (node (lf 5570256915) (lf 819749696624312364) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 1044942878508122180) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449927751) (lf 828760191729549348) (lf 7449927751) (lf 7449927751)) (lf 3227955)) (node (node (lf 270359) (lf 786518) (lf 270359) (lf 270359)) (node (lf 15503843527) (lf 945830694041714696) (lf 15503843527) (lf 15503843527)) (node (lf 1135039063399366828) (lf 7674737338654227218470) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195253))) (node (node (node (lf 1006706695) (lf 756683908678221840) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237576) (lf 111063492804628) (lf 127555698237576) (lf 127555698237576)) (node (lf 6510223377) (lf 127552744914956) (lf 6510223377) (lf 6510223377)) (node (lf 13872528070710259417144) (lf 9002839868166017318962) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 95117487743109) (lf 6641611585233067819048) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213631667) (lf 13557555274) (lf 133603213631667) (lf 133603213631667)) (node (lf 1585320401457250336) (lf 882806686598234132) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195139) (lf 990907379896434756) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840616371454885892) (lf 1080958476085887020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 1098989372571549770) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 127550328635428) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211591)) (node (node (lf 1237135) (lf 113257751511118) (lf 1237135) (lf 1237135)) (node (lf 1908933) (lf 97865662087176) (lf 1908933) (lf 1908933)) (node (lf 16040714415) (lf 990906278639960106) (lf 16040714415) (lf 16040714415)) (lf 3539325))) (node (node (node (lf 22541129293831) (lf 100065222246416) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 107764957872164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133055538421954) (lf 8707745985290935238668) (lf 133055538421954) (lf 133055538421954)) (node (lf 2072701) (lf 1062950674377441336) (lf 2072701) (lf 2072701))) (node (node (lf 9731956875) (lf 113260972589096) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 1004411580500721714) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892547) (lf 120959835652116) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 990906280787443786) (lf 3490065) (lf 3490065))) (node (node (lf 1515681) (lf 119858847760436) (lf 1515681) (lf 1515681)) (node (lf 33539064438813) (lf 1062977068226936936) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181262891) (lf 1044946171204288548) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 1368227) (lf 860285394489851912) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 990893082218528776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1085498367919587536) (lf 115461069619256) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 92365419511843)))) (node (node (node (node (lf 1106053) (lf 14631067738) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 122604942032908) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254455284219916) (lf 8707800026287440527368) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 66528306159701) (lf 129755526299716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11342585993) (lf 6346436651858344083484) (lf 11342585993) (lf 11342585993)) (node (lf 15839109260) (lf 122606687060006) (lf 15839109260) (lf 15839109260)) (node (lf 138003542139091) (lf 114354578292756) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 936856480001851452) (lf 1007735) (lf 1007735))) (node (node (lf 114908697043081) (lf 1134999473396580392) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 122609640030268) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906709733) (lf 11945787428) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 33537050976269) (lf 131953878499386) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 1044909887320129544) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 114360350015526) (lf 139104396091627) (lf 139104396091627)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 6198808649475800924176) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 122606686879764) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 1098955282677268492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554908639412) (lf 14765670482) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13624369291) (lf 10469965852) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 120959098241066) (lf 32439284441139) (lf 32439284441139)) (node (lf 138553297944732) (lf 13959299092) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445859000902036996286) (lf 129757136912444) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013756563) (lf 11543429164) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1099000917779185732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577798375) (lf 936846584397053988) (lf 16577798375) (lf 16577798375)) (lf 3506487)) (node (node (lf 188431) (lf 14630715482) (lf 188431) (lf 188431)) (node (lf 14027382981) (lf 1098953083654012936) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 1044956070969933862) (lf 7584211023) (lf 7584211023)) (lf 3375481))) (node (node (node (lf 4765048839) (lf 6641602564839673528336) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 127556167467028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448465) (lf 7231952416195958210572) (lf 14027448465) (lf 14027448465)) (node (lf 8389615675) (lf 990899682106966066) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 783718700582027304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273753084066) (lf 14094426194) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 843877) (lf 120958627545108) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 8707908145663846449220) (lf 3326211) (lf 3326211))) (node (node (lf 5838659603) (lf 102266258800686) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 1044949475577888848) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860028456) (lf 936856480001851428) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375437)) (node (node (lf 1826959) (lf 105014769737770) (lf 1826959) (lf 1826959)) (node (lf 1712265) (lf 111059801817096) (lf 1712265) (lf 1712265)) (node (lf 111225898279995991999184976) (lf 107764085456946) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 1597475))) (node (node (node (lf 9740061023700435124228) (lf 9664380944) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 111063492804644) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 990902978091761676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227619388) (lf 7748515317645549535288) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11745222795) (lf 11275075624) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 945860937054306354) (lf 33538930286613) (lf 33538930286613)) (node (lf 1925283) (lf 1044950569250865172) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 1062970471895367754) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 138550545711156) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 630578717038575624) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726059) (lf 1044949469739221028) (lf 15906726059) (lf 15906726059)) (lf 3473755)) (node (node (lf 88253503491431971867082756) (lf 882810539452432392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982089117834) (lf 120955406352392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 134152767569976) (lf 1990771) (lf 1990771)) (lf 927836092177694764)))) (node (node (node (node (lf 1597573) (lf 1597536) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 882810539720867852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 1044956068956667912) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 14765572166) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1138699) (lf 756690505747988508) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1004417077253636134) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139035) (lf 134148203511828) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 936857579513495612) (lf 2105591) (lf 2105591))) (node (node (lf 936828446616682632) (lf 6862999537914772619308) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 134155384815676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906676933) (lf 13288128548) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 121506572230797) (lf 13825212494) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778691653) (lf 9127100424) (lf 6778691653) (lf 6778691653)) (node (lf 132507057823917) (lf 129753513033766) (lf 132507057823917) (lf 132507057823917)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 702640713149677584) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 105015306240020) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 8560054939110678544396) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 15571058792) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946296333) (lf 6862963506918730334248) (lf 1946296333) (lf 1946296333)) (node (lf 92487031319405306755432466) (lf 12819300408) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1826911) (lf 15838576660) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 9002902928456405270596) (lf 8658067553) (lf 8658067553))) (node (node (lf 46731190509587) (lf 11543707692) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136309) (lf 1004418178912763974) (lf 66524279136309) (lf 66524279136309)) (node (lf 16040911015) (lf 936849882931986468) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1319063) (lf 16107110512) (lf 1319063) (lf 1319063)) (node (lf 1712327) (lf 747672308961034248) (lf 1712327) (lf 1712327)) (node (lf 16175194347) (lf 107763548586026) (lf 16175194347) (lf 16175194347)) (lf 3473785))) (node (node (node (lf 13355786375) (lf 774698307187736592) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 105014769303588) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 8560117989505461846028) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 1098999267303784498) (lf 16980599003) (lf 16980599003))) (node (node (lf 774704907479523460) (lf 810740297540993064) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1482805) (lf 15570821224) (lf 1482805) (lf 1482805)) (node (lf 106994141370981130044981282) (lf 134148203708436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 7748569368537659473990) (lf 3178761) (lf 3178761))) (node (node (lf 1499287) (lf 138550143057966) (lf 1499287) (lf 1499287)) (node (lf 855786745484361882) (lf 122610312167506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175145189) (lf 1062957271447273508) (lf 16175145189) (lf 16175145189)) (lf 3408207)) (node (node (lf 6509830161) (lf 105012487421960) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 127552476479496) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132188991568) (lf 127555295051826) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 89619862126608))) (node (node (node (lf 9731907719) (lf 9664659472) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 115461539381284) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 8560226075896518934540) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067180253) (lf 7674737348549831868472) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892968591) (lf 927833887852838952) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 1098983324385181746) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929278100447367282850) (lf 1062977062656868372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1062970472298020944) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 8855364995867386429492) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 7305541231908302716936) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 1098993765584617508) (lf 16846250155) (lf 16846250155)) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 909832137216704520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436432453) (lf 990899679288393736) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 13959299132) (lf 7718199347) (lf 7718199347)) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 1335416) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 1004417075508805644) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 1044912086343385100) (lf 114912858300615) (lf 114912858300615)) (node (lf 112434676543674628493180980) (lf 127556905664586) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 80396297311661228071944203) (lf 6715425576528734748700) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 1099000915765919782) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 945847186716147732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 945870276460675132) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 8043591158634331406380) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1004417079266902084) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449944167) (lf 1802276) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 120957017759898) (lf 786516) (lf 120957017759898) (lf 120957017759898)) (node (lf 1630279) (lf 882780298319003656) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 936839987327369254) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 6862945479326081286160) (lf 13221568645) (lf 13221568645)) (node (lf 127555698237606) (lf 14965768212) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192783) (lf 108861046964236) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306077753) (lf 134155988795496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321394720907) (lf 8043555127638289121320) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816485367955) (lf 13154902084) (lf 102816485367955) (lf 102816485367955)) (node (lf 778319) (lf 120958224842772) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 7748569367438147846212) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931262867980292) (lf 8855364991469339918380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 1099000917913403462) (lf 12416639157) (lf 12416639157)) (node (lf 9076870068535266164902) (lf 108856349261860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 1269911) (lf 981897974504915022) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 8707610875103090622472) (lf 15637995657) (lf 15637995657)) (node (lf 16040943823) (lf 127554758180906) (lf 16040943823) (lf 16040943823)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 122607492284452) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 7453367388276404027404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250203) (lf 936849882932019256) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 9297969753449839362088) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 860288695843356722) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876163) (lf 1098986069003108372) (lf 1876163) (lf 1876163)) (node (lf 3457291) (lf 1062970471626932294) (lf 3457291) (lf 3457291))) (node (node (lf 1237129) (lf 837768492375031860) (lf 1237129) (lf 1237129)) (node (lf 9224227823600260169882) (lf 1099000918718709842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080992019110461608) (lf 1062958370958917668) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293523)) (node (node (lf 303139) (lf 1004393985495842824) (lf 303139) (lf 303139)) (node (lf 6107521035) (lf 9002812823478508863496) (lf 6107521035) (lf 6107521035)) (node (lf 132507057856721) (lf 107764488110136) (lf 132507057856721) (lf 132507057856721)) (lf 11274616867))) (node (node (node (lf 1122439) (lf 8043708236831480463376) (lf 1122439) (lf 1122439)) (node (lf 59927477723149) (lf 127556167467044) (lf 59927477723149) (lf 59927477723149)) (node (lf 12617996332616565440534) (lf 1062970467734618124) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664527069) (lf 990906279579484216) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 82209907356971112272592904) (lf 92365419872296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 1004411580903374904) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047258181) (lf 91263491948580) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 8707908153360427843666) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 12214501430) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 9002641686692668473352) (lf 1564855) (lf 1564855)) (node (lf 7584194667) (lf 1062977062656868388) (lf 7584194667) (lf 7584194667)) (lf 3514795)) (node (node (lf 56628540203047) (lf 120959097962504) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730061) (lf 7674755336560062316552) (lf 5033730061) (lf 5033730061)) (node (lf 16443662515) (lf 15838576700) (lf 16443662515) (lf 16443662515)) (lf 13087719478))))) (node (node (node (node (node (lf 155653) (lf 13826023502) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 1099000913752653832) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315431437) (lf 7748569334452799012872) (lf 7315431437) (lf 7315431437)) (node (lf 16309182643) (lf 115461874925636) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520453) (lf 1080943082922999824) (lf 11342520453) (lf 11342520453)) (node (lf 129753983303820) (lf 14966636582) (lf 129753983303820) (lf 129753983303820)) (node (lf 12765696389844703002650) (lf 107756703219732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1153060609204256988) (lf 8707809059874974351416) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 79724190736521) (lf 1080956277062631464) (lf 79724190736521) (lf 79724190736521)) (node (lf 16376045746) (lf 122608834625596) (lf 16376045746) (lf 16376045746)) (node (lf 7852564549) (lf 1062940778772611108) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 1286173) (lf 927841584434233398) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 891787497707831304) (lf 614467) (lf 614467)) (node (lf 7584194605) (lf 11140562982) (lf 7584194605) (lf 7584194605)) (lf 3260771))) (node (node (node (lf 1089541) (lf 113255335444515) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1062972117002059788) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 909804095509135372) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754100) (lf 127557308317776) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 11476787339) (lf 10469670940) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 882810541734133802) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766813) (lf 491540) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 1044950569250865212) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 102266124582956) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1062957277017636932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986798663) (lf 97860561813540) (lf 7986798663) (lf 7986798663)) (lf 3277107)) (node (node (lf 270351) (lf 16107044950) (lf 270351) (lf 270351)) (node (lf 13893165191) (lf 120955406155784) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 8707755006783841157158) (lf 1957999) (lf 1957999)) (lf 3277173))) (node (node (node (lf 1543577607) (lf 8855193839290336739344) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 114362027737108) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 129751768203276) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710125199416) (lf 936846584397135922) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 95118293082253) (lf 95668786282536) (lf 95118293082253) (lf 95118293082253)) (node (lf 133602945163411) (lf 14966931530) (lf 133602945163411) (lf 133602945163411)) (node (lf 1585337444088922144) (lf 891813885987192852) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 8560235113882099269700) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645553156100) (lf 6862999539014284247086) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064487979) (lf 1099000918181838922) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282160193960349040680) (lf 129749620326436) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293511)) (node (node (lf 1564823) (lf 131948912312404) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 101164197019656) (lf 1613961) (lf 1613961)) (node (lf 8855513644349823500462) (lf 8707800044979138199594) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359103))) (node (node (node (lf 22541129293829) (lf 102264245534736) (lf 22541129293829) (lf 22541129293829)) (node (lf 8633913991695749628042) (lf 122608700391460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119860928987282) (lf 8560181039900245147660) (lf 119860928987282) (lf 119860928987282)) (node (lf 68727732019261) (lf 1098979471933276216) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956871) (lf 11274977320) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 909832140035276850) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892515) (lf 120960238354452) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 8707800062571324244042) (lf 3522833) (lf 3522833))) (node (node (lf 1515657) (lf 12080382004) (lf 1515657) (lf 1515657)) (node (lf 68723570860077) (lf 1099005865245966440) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 1098989367538040868) (lf 16040960235) (lf 16040960235)) (lf 3490135)) (node (node (lf 1400995) (lf 860288693024784392) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 8560117987306438590472) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837136) (lf 14765457464) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 837764099630121004)))) (node (node (node (node (lf 1138821) (lf 14631329882) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 860280996711710732) (lf 127005338427527) (lf 127005338427527)) (node (lf 1495254455284170764) (lf 990907375869902856) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 68727329415253) (lf 134153572876356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187977) (lf 6641584557038233780252) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 1004410480183771174) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 115454224138260) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 945863679390810172) (lf 974959) (lf 974959))) (node (node (lf 114909770817677) (lf 6641611587432091074604) (lf 114909770817677) (lf 114909770817677)) (node (lf 30239992635415) (lf 14765514812) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443580645) (lf 12348489764) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 10477894764999764770828) (lf 12483231802) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663171) (lf 1062924286098046984) (lf 1663171) (lf 1663171)) (node (lf 132507057873069) (lf 115459861659686) (lf 132507057873069) (lf 132507057873069)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 6641530507245635469328) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 105014769303572) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 990883186882166796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 127557442535506) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 1062954526829281322) (lf 63225878470707) (lf 63225878470707)) (node (lf 138553297944732) (lf 14093533204) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 134155183489084) (lf 2105473) (lf 2105473))) (node (node (lf 14161240211) (lf 119858310889516) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 909835989198389318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257863) (lf 1044932977064558628) (lf 15638257863) (lf 15638257863)) (lf 3522871)) (node (node (lf 516111) (lf 16107044960) (lf 516111) (lf 516111)) (node (lf 1630405) (lf 6272640657369000624136) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 8707908129171172032550) (lf 7584210991) (lf 7584210991)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 94567664025616) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 129755190755348) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595473) (lf 7305739392490930634764) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255135803) (lf 9002893911361545863218) (lf 8255135803) (lf 8255135803))) (node (node (lf 774698310208405636) (lf 6862999535715749363752) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 14966997074) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 876647) (lf 1098979471933243412) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9003056050843736145988) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 11677630510) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 1062972121565462608) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175145191) (lf 945863679390810148) (lf 16175145191) (lf 16175145191)) (lf 3391821)) (node (node (lf 8191210140627507527822) (lf 122608834625599) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908873) (lf 114358336749576) (lf 1908873) (lf 1908873)) (node (lf 13577312605488510992464) (lf 114361155321906) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 10939924496))) (node (node (node (lf 1188972292462395396) (lf 119856431841296) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926403964965) (lf 122609103093796) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158341) (lf 8707773006888699510796) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227553852) (lf 990899682509619256) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892706443) (lf 131952670539816) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 120959098306610) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990851) (lf 127558113624084) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 990907380701741136) (lf 3326229) (lf 3326229))) (node (node (lf 6107144219) (lf 927840484922605620) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 6124949611188743929864) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943819) (lf 1098992666072973348) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 88255274414894044227608610) (lf 1004410478170505224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053955576127045770) (lf 1044909887320457224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986913395) (lf 13153894460) (lf 7986913395) (lf 7986913395)) (lf 981879287706239020)))) (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1004410478438940684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 1098999264485212168) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329300565) (lf 129755660517446) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2885787659) (lf 6641602571436743295004) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 1004418176765280294) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410684874907) (lf 11140382740) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 945864778902454332) (lf 2105583) (lf 2105583))) (node (node (lf 936836693155233932) (lf 98967589650476) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 891820491177246788) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547845) (lf 13556596772) (lf 16443547845) (lf 16443547845)) (lf 3244331)) (node (node (lf 121506840682637) (lf 131955220676686) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 801715503818375176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 134151559610406) (lf 139104396091565) (lf 139104396091565)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 8855139796094808195088) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 122607492284436) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223439) (lf 101164465455116) (lf 6510223439) (lf 6510223439)) (node (lf 16577880247) (lf 15839494252) (lf 16577880247) (lf 16577880247))) (node (node (lf 3020038157) (lf 94569274638376) (lf 3020038157) (lf 3020038157)) (node (lf 102816619602099) (lf 14966784056) (lf 102816619602099) (lf 102816619602099)) (node (lf 794719) (lf 16375513108) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 7674755369545411149892) (lf 8658034801) (lf 8658034801))) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279136297) (lf 120959568175174) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781959) (lf 120958627545124) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 1319055) (lf 138554572243056) (lf 1319055) (lf 1319055)) (node (lf 15638077639) (lf 7305658325498614562824) (lf 15638077639) (lf 15638077639)) (node (lf 16175194343) (lf 111062083518506) (lf 16175194343) (lf 16175194343)) (lf 3506553))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 1564708) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 8707691942095406694412) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980598971) (lf 9003056040948131495986) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 810740297675210792) (lf 1171471) (lf 1171471)) (node (lf 33538930286643) (lf 15571083368) (lf 33538930286643) (lf 33538930286643)) (node (lf 1892581) (lf 936856480001851412) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 990906280519008326) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 100067638165556) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 1044950575089516626) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 132506789388457) (lf 1098986069003108388) (lf 132506789388457) (lf 132506789388457)) (lf 3457359)) (node (node (lf 1319069) (lf 122604673466376) (lf 1319069) (lf 1319069)) (node (lf 7181295691) (lf 129751499767816) (lf 7181295691) (lf 7181295691)) (node (lf 132507192107241) (lf 129754318340146) (lf 132507192107241) (lf 132507192107241)) (lf 1080953530431176720))) (node (node (node (lf 92918464454791) (lf 138548129792016) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 122609640030244) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531287650685304900) (lf 8707800028486463782924) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141304224719085) (lf 7748524324844804292664) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7600842263877932630150) (lf 927833888658145320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1099000916571226162) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876069) (lf 1099005860212703252) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1098999269317050448) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 98962489638964) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 7674476113383164837896) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 127558113624100) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 1368103) (lf 936853734980976648) (lf 1368103) (lf 1368103)) (node (lf 7315529803) (lf 8560172030501967134728) (lf 7315529803) (lf 7315529803)) (node (lf 16577896691) (lf 14093533244) (lf 16577896691) (lf 16577896691)) (lf 12080930868)))) (node (node (node (node (lf 1204363) (lf 983107) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 945860934504169484) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 9395535884) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664576181) (lf 129755928952906) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9597722763) (lf 98966515908636) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 12819185706) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 1098969576328445972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 120960238354492) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 810742497369554988) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 1004418178778546244) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986815079) (lf 15570108452) (lf 7986815079) (lf 7986815079)) (lf 3440943)) (node (node (lf 990879889489084556) (lf 16107044948) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504854511682) (lf 891787497707962376) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080994218402152620) (lf 1044926379994873894) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3506545))) (node (node (node (lf 13221601413) (lf 92368640737296) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580040) (lf 122608700391444) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412305) (lf 111060070252556) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259515496) (lf 134156257230956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95117487743115) (lf 774711501327269928) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213615283) (lf 14966882372) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 1044932977064558612) (lf 1827035) (lf 1827035)) (node (lf 17249042672) (lf 990906280384790596) (lf 17249042672) (lf 17249042672))) (node (node (lf 10182981046450943836164) (lf 94564443127852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 120959836610634) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 114354578489380) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 1269903) (lf 113256140800078) (lf 1269903) (lf 1269903)) (node (lf 1712325) (lf 93467615510536) (lf 1712325) (lf 1712325)) (node (lf 16040943791) (lf 129753781469226) (lf 16040943791) (lf 16040943791)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 810727103401459728) (lf 13356032135) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 122607894986788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020455122562727954) (lf 7674728317161321299980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250171) (lf 945857082320977976) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 100066832859176) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 105015306321970) (lf 33538661834789) (lf 33538661834789)) (node (lf 1876131) (lf 936857579513495572) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1098999268645961798) (lf 3375377) (lf 3375377))) (node (node (lf 1515671) (lf 113261777895476) (lf 1515671) (lf 1515671)) (node (lf 33539064504365) (lf 127558114336872) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 1098987168514752548) (lf 1925227) (lf 1925227)) (lf 3342675)) (node (node (lf 319523) (lf 860280996443275272) (lf 319523) (lf 319523)) (node (lf 7181262859) (lf 828737102253850632) (lf 7181262859) (lf 7181262859)) (node (lf 141303419347153) (lf 108863999754296) (lf 141303419347153) (lf 141303419347153)) (lf 11275624488))) (node (node (node (lf 11342520455) (lf 927820694518611984) (lf 11342520455) (lf 11342520455)) (node (lf 11068532865973856059404) (lf 129755190755364) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12618104422856248672278) (lf 8707908114877520871436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975724) (lf 8560226100085774745656) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10035389073414974177288) (lf 1080956277062533160) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025331) (lf 1004418177973239864) (lf 134702591025331) (lf 134702591025331)) (node (lf 7047258149) (lf 891803990382395428) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 9003056058540317540434) (lf 3195173) (lf 3195173))) (node (node (lf 12550627467) (lf 12214599734) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 74769206771720) (lf 1564847) (lf 1564847)) (node (lf 8389501035) (lf 1099005860212703268) (lf 8389501035) (lf 8389501035)) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 122610311561224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 7748542312855034740744) (lf 7315480589) (lf 7315480589)) (node (lf 16577880275) (lf 16375513148) (lf 16577880275) (lf 16577880275)) (lf 12483584058))))) (node (node (node (node (node (lf 155655) (lf 1597524) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 105012755857420) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495254455284219972) (lf 990906276358258696) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 9224480056519836713138) (lf 14765555780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1122437) (lf 1080943082923098128) (lf 1122437) (lf 1122437)) (node (lf 129753983303820) (lf 1004400584578973734) (lf 129753983303820) (lf 129753983303820)) (node (lf 12765696389844702937114) (lf 108856349065236) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056887) (lf 9002956965054864048184) (lf 1056887) (lf 1056887))) (node (node (lf 114908697059469) (lf 92367030583336) (lf 114908697059469) (lf 114908697059469)) (node (lf 16376070325) (lf 122609103093820) (lf 16376070325) (lf 16376070325)) (node (lf 7852564517) (lf 11408850980) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 33537051025429) (lf 12482936890) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 945830694041583624) (lf 680003) (lf 680003)) (node (lf 8389500973) (lf 107763280150566) (lf 8389500973) (lf 8389500973)) (lf 3309923))) (node (node (node (lf 872488965) (lf 113260637192270) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 12818087956) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 120955674591244) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706416615604) (lf 129756331606096) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13624270987) (lf 10469769244) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 909832139498405930) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16913244378) (lf 13153894420) (lf 16913244378) (lf 16913244378)) (node (lf 1958111) (lf 1098993765584617532) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 113261241024556) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1062972120760156228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 882803388063301668) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 221207) (lf 983126) (lf 221207) (lf 221207)) (node (lf 15503777927) (lf 1044909887320260616) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 990906278371524646) (lf 7584211051) (lf 7584211051)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 9297915697060171284496) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 122609505796116) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 134149814779916) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056315) (lf 120958224924722) (lf 2056315) (lf 2056315))) (node (node (lf 95118293049477) (lf 7600842277067709333544) (lf 95118293049477) (lf 95118293049477)) (node (lf 133603213598867) (lf 13960208464) (lf 133603213598867) (lf 133603213598867)) (node (lf 12987084341976450596896) (lf 936849882931986452) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3285391) (lf 1044956072983199812) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 98967723868206) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 1004418179583852624) (lf 33539064422427) (lf 33539064422427)) (node (lf 13282196222757368004648) (lf 891820483057057828) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342663)) (node (node (lf 1826967) (lf 1135039055815114836) (lf 1826967) (lf 1826967)) (node (lf 15637979273) (lf 9127297032) (lf 15637979273) (lf 15637979273)) (node (lf 1974385) (lf 101167015591986) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 113259361976336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 108864469516324) (lf 1417261) (lf 1417261)) (node (lf 133055068520594) (lf 9002902897670079692812) (lf 133055068520594) (lf 133055068520594)) (node (lf 68727329366077) (lf 7453367412465659838520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745239183) (lf 11274993704) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 936853737799548978) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 1044949469739221012) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 8560235117180634153034) (lf 3195157) (lf 3195157))) (node (node (lf 101165808402568) (lf 131953475846196) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570860061) (lf 1099008064269221996) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 945870276460675108) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 1466531) (lf 105012487749640) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 936823494652952584) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731804368) (lf 127555697705016) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 786467) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 12818939916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 8560235080896750436360) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 114362497499206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11342585993) (lf 6862945485923151052828) (lf 11342585993) (lf 11342585993)) (node (lf 25841409253391) (lf 1004411579695415334) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139083) (lf 14764245012) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 120959432949820) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720655664502898824) (lf 95669054717996) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855654) (lf 127556167467068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15638241477) (lf 491556) (lf 15638241477) (lf 15638241477)) (lf 3457321)) (node (node (lf 10478020867438799962132) (lf 138550948364346) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1728707) (lf 1098953083653881864) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 14765309990) (lf 139104127639725) (lf 139104127639725)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 1564692) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092566125265038) (lf 8560036924712169029644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 129756465823826) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 6420241649148895789096) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 1098983323848310826) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138553297944732) (lf 1802260) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 7453376426261984362564) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 11543511084) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 936857586962661446) (lf 1515577) (lf 1515577)) (node (lf 15638257831) (lf 101159096746020) (lf 15638257831) (lf 15638257831)) (lf 3359035)) (node (node (lf 86441664369572614215221262) (lf 983136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637995717) (lf 91268592222216) (lf 15637995717) (lf 15637995717)) (node (lf 7449960527) (lf 101166478721066) (lf 7449960527) (lf 7449960527)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 7600833256674315042832) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 134155384815636) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948497) (lf 7453313345080875483148) (lf 16174948497) (lf 16174948497)) (node (lf 16980599027) (lf 9002902918560800620594) (lf 16980599027) (lf 16980599027))) (node (node (lf 774704907479523466) (lf 98967321215016) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8929061900174174208146) (lf 1802431) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 942183) (lf 114354578489364) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 9003074065242245660740) (lf 3482023) (lf 3482023))) (node (node (lf 1237139) (lf 11677728814) (lf 1237139) (lf 1237139)) (node (lf 138001260109995) (lf 1099000918584492112) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789404841) (lf 120959432949796) (lf 132506789404841) (lf 132506789404841)) (lf 3457357)) (node (node (lf 2214830097) (lf 860264503768612872) (lf 2214830097) (lf 2214830097)) (node (lf 1044949476048404616) (lf 115457848393736) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13577380161132323242064) (lf 115460666966066) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 13087408144))) (node (node (node (lf 1188972292932182022) (lf 9664462864) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 33538124898317) (lf 114362027737124) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 7748569336651822268428) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245805) (lf 8707746009480191049784) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11745222791) (lf 11275272232) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 1044940128856637490) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990819) (lf 129757136912404) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8560235120479169036368) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 8043708256622689763380) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 76974940848136) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943787) (lf 120960372588580) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 891817738707189768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173196812426) (lf 7674728314962298044424) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 13288128572) (lf 7852679251) (lf 7852679251)) (lf 1080958479508570156)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 891817738975625228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 8707908112678497615880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 114362765934666) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033271307) (lf 94568469331996) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 122610311807014) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 882796790993436692) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 120959567183932) (lf 2105567) (lf 2105567))) (node (node (lf 936836693155233928) (lf 7600869300864496861228) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 1004411581708681284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1099008067021611204) (lf 13959299108) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3309867)) (node (node (lf 87971467575436) (lf 13825409102) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369543813) (lf 828737101985251336) (lf 15369543813) (lf 15369543813)) (node (lf 139104127590573) (lf 8560118003799113007142) (lf 139104127590573) (lf 139104127590573)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 6346436645261274316816) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 122607894986772) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 9395732492) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 16376365172) (lf 16577781943) (lf 16577781943))) (node (node (lf 3020005381) (lf 7600833269868454576168) (lf 3020005381) (lf 3020005381)) (node (lf 100617462112403) (lf 1564732) (lf 100617462112403) (lf 100617462112403)) (node (lf 778331) (lf 882803388063301652) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 990902981849858116) (lf 8658034785) (lf 8658034785))) (node (node (lf 46731190509573) (lf 927836086876094508) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279119913) (lf 1062958376529264710) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781927) (lf 1044936275599491108) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 1564833) (lf 16912449656) (lf 1564833) (lf 1564833)) (node (lf 1908935) (lf 990883186613731336) (lf 1908935) (lf 1908935)) (node (lf 16175194319) (lf 114360618450986) (lf 16175194319) (lf 16175194319)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 1826852) (lf 129205167038635) (lf 129205167038635)) (node (lf 63227757764691) (lf 909804095509331980) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315739) (lf 882806686598266936) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973579) (lf 810740298346299432) (lf 1140973579) (lf 1140973579)) (node (lf 31339638579237) (lf 15839256684) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925349) (lf 120959432949780) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9002947965552190685254) (lf 3293449) (lf 3293449))) (node (node (lf 12282159239) (lf 819754093865517108) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 1062964973599031378) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241449) (lf 909835981346619428) (lf 15638241449) (lf 15638241449)) (lf 3490127)) (node (node (lf 10805813393) (lf 105012487553032) (lf 10805813393) (lf 10805813393)) (node (lf 5302214667) (lf 134149546344456) (lf 5302214667) (lf 5302214667)) (node (lf 132507192107217) (lf 134152364916786) (lf 132507192107217) (lf 132507192107217)) (lf 10940022812))) (node (node (node (lf 9731907719) (lf 927820693713305616) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723173) (lf 14765514788) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426781003847) (lf 8560235083095773691916) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224719069) (lf 9002902921859335503928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 8855364989270316662824) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 882810542673657912) (lf 64325524299813) (lf 64325524299813)) (node (lf 7315726437) (lf 11140382756) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8707908152260916215888) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 1080962874132299828) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 990868892962357256) (lf 516143) (lf 516143)) (node (lf 9224444023324234301610) (lf 129757136912420) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761)) (node (node (lf 30239724216359) (lf 945860934235734024) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432397) (lf 9002893888271801679880) (lf 5436432397) (lf 5436432397)) (node (lf 16846332147) (lf 1802300) (lf 16846332147) (lf 16846332147)) (lf 13087703092)))) (node (node (node (node (lf 1335435) (lf 1597560) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 120959097995276) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 828739301008506892) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461493) (lf 134153975529546) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403029131) (lf 810733700471226396) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 860285396771553322) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 936842186350477332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 1044949469739221052) (lf 2056415) (lf 2056415))) (node (node (lf 5570207763) (lf 8855247897879028072492) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 120959433957444) (lf 135802102669463) (lf 135802102669463)) (node (lf 7047274567) (lf 15838576676) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 120956816408716) (lf 983124) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736546106338197510) (lf 909801896485879816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399415980) (lf 7748515307749944885286) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539313))) (node (node (node (lf 107761535877253) (lf 7600815242275805528080) (lf 107761535877253) (lf 107761535877253)) (node (lf 1044936279962468488) (lf 108864469516308) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 114358605185036) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515448) (lf 828760191998033970) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 95118293049483) (lf 8855211866882985787432) (lf 95118293049483) (lf 95118293049483)) (node (lf 133602810945683) (lf 13289119814) (lf 133602810945683) (lf 133602810945683)) (node (lf 1827023) (lf 1098976173398310932) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 10182981059645553156114) (lf 1080958476085788716) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12416622761) (lf 1044946177043005514) (lf 12416622761) (lf 12416622761)) (node (lf 66527500754985) (lf 115454224334884) (lf 66527500754985) (lf 66527500754985)) (lf 3342661)) (node (node (lf 1564827) (lf 1080977167783460942) (lf 1564827) (lf 1564827)) (node (lf 15638077637) (lf 990885385637019656) (lf 15638077637) (lf 15638077637)) (node (lf 16040911055) (lf 990899681570095146) (lf 16040911055) (lf 16040911055)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 810727104206766096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 12818284580) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222074355730) (lf 990899679556829196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846119099) (lf 120958627577912) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154239499) (lf 102265856147496) (lf 3154239499) (lf 3154239499)) (node (lf 33538661834773) (lf 122607492366386) (lf 33538661834773) (lf 33538661834773)) (node (lf 1925351) (lf 1044943972181000212) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 8707908146763358076998) (lf 3440913) (lf 3440913))) (node (node (lf 12416458889) (lf 12080283700) (lf 12416458889) (lf 12416458889)) (node (lf 33539064504349) (lf 129757137592428) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315742795) (lf 945866977925742628) (lf 7315742795) (lf 7315742795)) (lf 3490133)) (node (node (lf 352291) (lf 12818907144) (lf 352291) (lf 352291)) (node (lf 58829174300683) (lf 7453313342881852227592) (lf 58829174300683) (lf 58829174300683)) (node (lf 9445818464107210014928) (lf 111063023042616) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 11274838056))) (node (node (node (lf 9731907717) (lf 8855364976076177129488) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 134153237332004) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248573974) (lf 9003056020057410568204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975708) (lf 8707800052675719594040) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389081661512728588) (lf 92367030485032) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12349513906) (lf 1062954527768805432) (lf 12349513906) (lf 12349513906)) (node (lf 7852630117) (lf 945847186716147748) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 1099005867192123496) (lf 3227941) (lf 3227941))) (node (node (lf 14698111115) (lf 131953610063926) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 9126969352) (lf 1597507) (lf 1597507)) (node (lf 7584194661) (lf 1099008059235991588) (lf 7584194661) (lf 7584194661)) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 1044940126038065160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529797) (lf 990902977823326216) (lf 7315529797) (lf 7315529797)) (node (lf 16577880243) (lf 108864805060676) (lf 16577880243) (lf 16577880243)) (lf 13087752250))))))
set_option maxRecDepth 524288 in
private def p29197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17827f4c0e7089e3f9e0ec81169fcb05d40cb4fe38c320e5438487a6993b04747ce4c97992e32727f0c6e10f4d3f7e02a8fd504250e6628983989fbb162c2c884f29fb705fc790429d8d560a740e64fd980ba14e41d44fd783ce195432782d09fab03bc0758022872b0e041ca4d9f89c6006c1094c9b995e37dc0c58c4088cf0e3c2334c97992e326c2398d9e992f11c42368c969fa70df40738f249d8b11cc2388ec49fa305fc7e7c0e303993f3635b84b91f9611543b387690f8e1efc3b88761098a068c23e46f38e6a1bca7e5c16f0c9a11542424fc9811a3f1e0ec81669f8b19541aa4fc39ade353a264c4b509913f062da85b309e50c961bd815306493efe25a86b7098a18f47dec7750f5f1ec43d74fbb896a07442624fb997d62e240c58b769f6f14bc2ad4f9d870200d40a086cf0729119e30284669d4f3e744554da982e602fc0cb4da18d76165433e4c9d993a36a42378da09657293c5ad846f16553a466698ea708de3a42718ce0d196a11bc7184467825e119a7dac6bb1eb23e84279448382da11542414fb3871a15d42794f9d9f3a24ca7d8c4e3003608521abc37906ad3ebe0d881bb02cd3eb60dc81c702cd3eae7cf8fa983aa06ec0cd4fa785a2008c12c817d06b13e9602882149f4712f42314fa18a6e14cc35542b183c20ac27cfc1d502cd3e761b1898c9f3709ec60e4f998caa0d5a6b7cc8f08de35ba7acc6bb1eb13e5e1c784669f2b147c02485471f2701b47c8c78f0daf1dbc36b4f8f83c614bc1084f8d81b60a521acc37906b13e2e1bc865506b13e260ba819c9f0f15d405682628cd71abc308866a9f0b075c0628114854b0df41524f8389f6151a7c0c2a10b8317042de84f298f731ac62f83f918f53b2627d83948f5310041fb8eb68f072f1407c8c348e7b0de42fb85fb06b51c6e1fd8ec88e2b077c04c824c8e131dbc39e46ed823e00cc17d84711e5e1bae79481408dc31dbc37546cf8e7e18c639986ec831f14e436741398272063a0a4c44703a61ae425a85ad06ee036c1a187710eee1f1c3cd86f50e361f1437087991efe0a5407f81010b9e17441228521008e0254013856109ee093438b87150ede1ea436487830e12002426981ff029218c40d7868f02d2191c1ac4f7f8b5a0ddc06d8292898f12d435c8447098d092e281856103be025479c824b1efb1c4c37d4f7b871612fc1d447218132092a08cc7b70e41044e08c81b502253de67bc85070a063b3a7bccd5309fe35527bbcd11043a361a7bacebd0a0a3bd2235c12f08d50c461ba83109ee71b5439c4f718716015c07983a89edf0c543674f6d81460faa7b5c17702e60faa7b4c7c70e353b9625a84c7031a3b063b986ef8f7e1bba75ac6510c9e13ca6c5c0e7022d31d668b8d8b043a2f32069c56d0b89033e067800d01a5084e0f1821298d3028c1f646cf83c61b3a62ece2707f2385a605cc0b1d82317475a4c0b98160fec1fc8c7498173b942028c6897f72fbc60583f917f53d9e286855a9ecb194c252868098bb0ff41fc8c5c9ec716b42e8442d897e03cc2164f6181460fba7afc4a50d053d7628585690b391de63bd87789eb70de432e8f598b661aaa7abc4bd06f2197c3554f558c0a04bc16641a18bea189a0cfc19f036206827a9c2e708e604740a14f5189fa07c27a7c52700960e827a6c21d1e9707bc7a4c06b0f731bf436ac7b90da93d1e2dc85e49e8b01240364f43830a12ba7a0c1850902198c2574f3f83b61bec39b878b03e20e5430985469e7b19543554f3b845607ba79cc1db006209e40f94f3783b60bdc13481f28f271ea43c946c78d8e1e9430d4f3589da13641cc4f338bb217543554f3188e2047c0a14f2f8a0e0bec0f94f2d870e17bc08f845c9e57050c794c7010dd31e543744f278b6e1792792c5b905493c8e32187270f8e1eaa790c653093d3c7e1c68f1e8bd314bc11a831b00b208522f1c5e30d2a17a278fc575015a0fb278dc4f30b8a17dc35544cd899a1512383cf1b0e0d10b62e1842c9e3b0df41514685897e170c21846838d061a44342474582a60cec0b3470d897e10b2366c6cd0e191c2e38587418ede1d12360c6c10e813c6e3db878a8e9f1e6c3a74f1587123c52389c7b70e253c6628f839e8f1b151c362c6c50f193c5e1c483988e4b1b1c39247438d8a1d0a78ac51507310a7e1be829e9e271ad431f4f118f6e1c1a391c7230f521c52787c1031e1b1ddc2d1c79b0dc1167e2d184d70b3d055e0ab815500453c2e0a8814f00453c263298177093d3c1e2c380b508151b462f2850b0bcd1b3e02e8214835b06b40d4864b069619b439787c70f7518ae2d684410d7212dc06d81d3098e1dc43bb86d10d9e1d9c3708799090e03fc1fe85ce8c4b18ac26c862486633c1c4c0833111dd3c1e199833711b93c1661882791b7939e660e8d1f04e6341a733c35d130d39960b9817707dd39167228e79080a399a722c3fd07f639ba0f7c1db03dd39067208e4505aa0ba46954e459c8a0b5c69e42ed9cca0bb41748d209cb71a64348817506ad390e68782e51b9134e672d8d3905c20bdc6914d399a720b747214e659a1a0bdc6f54e5b9a5e38fc1728e649c83390469982dd1cb53c0e02a80590399306634b86910302127a5b4c03d073100be0178b69004e00ac60c4b69805e2df40188b68805f00a4017803316d509c613882771a0d) (ReplayFast.packedGroup 6 0x160483a50a382ea42860ea8196a13f1aec2ca8f46a13b05c40cb509b8582008a84cc24f1f150d2e0b5834aa12f039c046810ea12b05c40b98022a12705e40e6434b86ce0d2a3a9c7690ea542460ba8f8a84e716b406d87710eee3da42d187891efe09cc07f508f8d261a6c340508d8ab21782845c24f050142261238db0a10f0fec705508587a6420e2d88416a10319641ab85ff8bfe1aaa149c5b1052509ce13985cea0ff151c83ec6c50df941ee70383fb1c3141e607f90778b461ddc263507581b616b43cf5073849e40e4838c1bd1f1541be06d80fea0db1dc4261506b8d661322834c24f0d221a541ac81bd2071419e3bb87890b461dc47b480db0b5a3d8c3ca822502010d2e325834aa0cb3d541ab50638ad6097a830c5b901ce179c08b82371e49417e14f82a50b7a098a82ec1f120b71c1439f50599ed21b7282bc1c302cd415632683d3090d414e1298576810302040618112a0a3055c195504f81c21062826c65f0945412e2dc90498ab2179a810c1d1088e02c426390210eee06a42d180fea08f164c2795045818602f401150438c66053423f504183b2043a81fc153065140762d5901ca07b039408b503b81ce40e61278f1ca04b1604358816d0c920f4c3369025090d1f0e33686f30f8540de2ac85e2a06b05bc2434f8581ce3e12819c153065540c60468fe6a05f0144109502d81d210bc2f383bb8776045a815c6b30b0e3f7e7ef84c8a05314bc109502782ee1282812c7330f8140860e89020a01b074c2d587bba01a173a0d6c64b0cda06b43dd8f690525174e0c0865f094117362e986890b99408e0738f1ca043131c760cec10321407e0739004a03b037420b501b82d6064280cce070802310280bc0390146034280ac3ff1871404e0c88ec10991404632984a0a01f1afc39b500da0121322805c5ab0ba140263bc879ca00f039c12790058b723c72801c5c31e3940062d882949fff02bc2bc82849ffb040437285d09ff719242424fdf8cda3f463c387729f9b089468e4fcb8e121bd27dac3a9079d013e026804f03993e9e285855a9e1f111c78784c68f3f03fc2e786e58dca1e7a7cdc5b7085d3e362858fb69f0316dc2ef4f598b6e179a7a9cd110a0a34827a8c46d194d3d366218e3904e636ea79fc44f0bc53cde2dc82a08e631cc43be4f2f825e1814167414986f2052278cc1e31f693b960f38fa69d93141479f429d86fa0a72151c1e305451f263168fcc8f8f0df47c047c583a23b923dfc02b1e991ef60f18fde890712dc24144c58d6e13123dbc4bd1fa11ec625b8fca8e370ff438d47a5805a3b223cdc6511eb11e6613b8f9a8f2b0ddc7c646ed83b61bb2125c27904951c862b187208ef70e0c78c476f80663cba3b6c5071e6d1cd60ed8f5087c700d47a942af83c20aba0f5c1db03d50a4e1bb82928493077c124424d83be09321d0c38507c50e761c1839c86eb0e0c1d0431386ea0c4a0ffc1dd03fd07f60ee81fc852b0ddc14a430f86ea0c3a0f8c1db03e107b60ed81ec83e7076c0f942b383c20aca22dc38708b50e7e1c1839e88bf0e1c22f4487896e121a20bc4bb082d1cc639a87308e5b1cd439646e58e6a1b923afc77b0ebd1bc63bd86f08eaf1dec3ab47338ef61db2371c77b0dc5002639980088e0b1ccc38246d98e661b62364c76f0d911d6e3b7875a81371e6c04d47898f361e623aac79b0ea91c3e3cd870e8ec71ec43b147878f7e1ef23b4c7bf0ed11d363df874c8e331efc38c47818f8e1e02365c7c70d951d9e3e387668ea31f1c3a8472f8f8e1cba393c7c70e4d1e163ca87a48df31edc37c46bf8f6e1afa3acc7b70eb11a3e3e4868e8f031f1434744d38f0a134a3bfc78109a51be63bf84d28def1e2426946f58f0e134a0d7c6f9035d1b6e37b81ae8d971bd40d7409b8db6026a004c6cb00111b2636480088d871b0c00446bf8d7e00221a4c37306910d2e1b9834a890b12dc2424479897211e223ec4b908f911ee25c847a88ff12e423f44158976105220cc4bb083111761c3845c9fb712d426244c1896a1302261c4b509850e661c483989fb312f47ed4fc586f23f12790c4bd1e413e960f18fa496d30e245b44fb383ca3eca7ccc3791f313dbe29c8f6e898f074c26347158ac61c527b5c38d1ed53db61c68f6c88d718142354f61871a3d8279cc5031e7131a61c68c689e9f0e0c7a74f35807a3cd2792c37d1e493c262528f0885430df415042a786fa0a9a218c4bf086109760f2825c84c30794130425f83ca097a24dc4bd09350fc61c683f087d70e341f543e9871a0fa2215c4bf085510a625f8428885f12fc217432786f60c9a195c37b06550cb61bd832c88c70e3c231435b86f20d6a1aac37906a90d4e1bc8352842b078c10a421183c6084210bc1e3042d098e0f282628593079c16442cd83ce0b32232c38f08c9083e0f1820e86530dec19442d183ce0b42165c1e705950b3e0f382ce84cb079413243a987160ea21f6c38d07d90fbe1c683ee88d30e3c23444a3897a128a24fc4bd093d127625e849c894312f42504e65871a39927d8c38b1fb13e8e1c78fa29f0f07947c344f189e23ec27aac1e71ea917a60f185e89ff314343114ff7877a044a7fac5b90bcd3fce08b805504250a8e10782150a660a8a7f8c03507293fbe36783948e571cac3b2c77b0ec91ca63d887289fdb01540e64feb8b72)) (q (ReplayFast.packedGroup 6 0x97c54e4a0983c245841bc837b06fa29dc10c822b041e08445318a6714fa010400a84df09c214641c0826514a615841fc8a6b07da103c3bd874314121dfa53bca77153f458455f4a77953e298c53e83f914d6147c1c181e1167e294c2b08b110dea17ac504c5f314e60dec1be840514ee282458cc489014611a41f7801709be085a588c02d0abf01242af4aa3805a2d6254fc51f0092458435481c900562a8c5928b11153e1bec38186fd154a1b0436b86c5167e1dec0358545086203dc2e3843f08a22c62588c73505ba2c02575c02b00921cfc36c806c954700ac5758b1116b21cd40f782dd04da2a8a5acc049142d2c460158049142e1cd416e8b10969700ac02486d300d92bae28f838303c20de41bd837d15d62cfc5a083fb14464504050826704ca07bc2ae84df09ce1bec10b86f9002e17cc7cb8b56967f0de41be8b2d8aea02b41324aeb880a0fe457580a1015a2862575c37906fa09942ba8ac2953f01241368a6f942e07ba2afc6d700d90256541916106f20dec1be809509aa13d426b84d90a1e14542898211042e08640208015002e014413282d120fe157c59c8b6515e629fc5b38aaf0706147c0f0802b0ac209b40f786fb0df217cc7cb8b588abf0de41bd82d106fa09942af8ae114b22bbc54f8af10706147c0ed802b0ac209b40f786fb0df217bc575455f8d520724596855f16c60ef42178b4b07da0fd459f455f870617c40f0837906fa099428f8a6f0d821be4597877b155a103c2af83ed154d29be37d878b0a8a458c53e83bd0b9229ba8b1c02b05ca1cd2597c51f0706458a596c6a903922cbc59b83bd085e0fb41fa8b2ca2c71b0437c877b0ac6158420783ed168141fe5018a0113de27fc4eb89dd13c615841c1851f03b609b42f882e50df21bec0f64f29a0fa1512572c00f1e2d291627082d0812b02545414a2189fa41fc39a462b82de19343154a178f7201b24fac7b903dd025e08e82e31e510256510916106f21aa40e4837b06fa3c5c005800d001e009401d803d041e085c10c84df09c21544132809507da0ef4217409586f20dec1688a17012a0e1404b8a4513ea2b94597c3bd165d27d61de89f4948b0ef45224ae595ca0ef45374ae580920de41bd82d103b62b9435f811f023a2bae7cb8aea95cb1b4c37d806b016a446c0f782e309fa2bba510d16106f21aa40e4837b06fa10cc2178f17001600340078025007600f410782170432137c270855104ca0fb41688a1707ee02565218b2d154e27cc5358ae50706077c135809500920b8c08e91632235285e5108a07142e284450c89cf141228341c181e105c6047402480990e6a458e3648702a2c30dec1be915f8a72017410b515d86f60df41f483eb22b7137c8acc015042d455e2b48f60a2ab00540655153850603428a8c41b1e3d453e82d81f2a29b12247b0514b8a2a2da28a4c5f90c41451e1bc837b228b04bc30282d08f2715a42cc45898a1e2da2126c7930b11000e0018005049a1c8c1595143889a045a8a0c37906fa44c289fc37906fa418a89ec1411fc2186289dc5fb059544e62868626a26f19ec312472b8e56441289ac5f90cf618a2899c513225144c6050825c9e5305047948734a25f00cc0a08f2903e13e0e28f8f82a25b1454894512b8f0a1c02894c03b1e2d449e1bd837d224b014410751238b5a173a7cdc44d1f3544861b9864b0f01447e0f281e3054117fe30185fea23b216c22189649d03192c3364cc7998e3a0417d8d32a0cb008c7ea9064a23700cc0f551198ad61662841c0e12105445e34986a30bc143660e980dd21b2132288ac06d22271ee40f851118302197c24f510f81c60394011510d80fe01cc011510b8c6e0cb2884c3d3086a3b8a883c1d3087a42a2882c633029a0c4a881c2271a39440628483948f870d9c3e150ff9a3e08a471c50fd978a379c1158d0ca0171dd43bb87af0f12190c34685ca8e5b1cb43be4f8982ae008c15b83289dd70f241214ec19d823f6a63dc60f1f7d1de6316871b0f6a1de43b284c9034611f24e1c54120151c6e316863e825b31ec38d8eb7080a3baa094c12d025207320cec19d1f1205cc13148898016005406848819386222421a88809387110c21c89c2a1f70de40ba81cc9b8b03c42db8dc4a1f305d41ac46d18d22196432e86d109e542fe13085bb217d43de2e180f3085d43d61358a54a1e7343c61b826b1b6143c61d883af047943360a690cca1df0284876c56b04c140d63269034a1d705d47cc50e98bf6189a852c1cf0d6202cc85250e7a0d6439678680fea1c703bc10482a498331a4460c50e18a22188a86fc04703fd43462e190d0a1bb0a7c0e1832ca1b70ecc21850d9882e435e3aa8776835b091c0d64fdf8d663f7a86acfd50549434e1c7838d0939434607982a4a19f05d40cd50cd8c660c42865c42d1f0e400a864c17b03991f0e0b5864b0f860642832c2511e3930660c090651831431e127900381e6400a38bc6c90e2d1ce63628738a18b05c40cd50c3807a0e62840c37921013f467e88fdaa18306f408b50bf8aea1c3285ec595019d42ee2ca85e4a1730e9421550b781c6045285ac18106ad317662e8e02a167135c2738626a137095484d50b18ec61dd26e2c3a5085d342668482771b8942be786906ea15b07540ce50ab8ed21dca854c0dd01fd416e82d8394a14f389c13b8d16a14b) (ReplayFast.packedGroup 6 0x33253fc00f003a032a53dc047043a4452522ca2f14f62aec8a38a4508de2b2a522c095006e086c1778a4494f72aec5178a7b141d29f61bc837b14f929ee53f82fb14f529fe1bc837b15b22acc53ec5fb05fa0b2a53dc037228e29f40f98a7b159529f61339141153a09a455b4a7b88e2047c3754a7386f20df45044a6b808e01b2533c37906fa15ac5044a638a3e01242a2806b087e0e7a52fc51f14b317242a24a5380d63e442a24003868a000a50cca0d167e286251fc51f0a89275e3dc911a85af17e47cb414b86f20df4314409595060dec1be809502963e3c11b857d15760b5c01b802d13ad0b5e16b8a548edb176c7ae42d78eda0b4c17482d7157e2b723b6c50906f60df4297821700823e3c10c82370ed9289e2738264940707140db816693f73dcc1ca49e7806e416c0f749dd805a0e547b9806a8ef700dc522476d83e21c0c36b806d13bd18a614582810ad609922bec37b06fa3e3c11a8ab28ac71d0437a455f8abe1e3a1ebc4df0b410e761bc837b06fa097c8ad825c829702540a5839d09fa13ec531439d9646142453d414b82962b4a0f0c4df0b31052e541809514aa07841ce814b07ae0e0401b856303e21c0c36b87090afa1e942398f451506458451f457d8c5218244ef857d060d158e01b838103b60de41bd837d043208ac1078211224e273c535801509be278c13285f113ba1db437d86c10df2158c3bd476d86f20df413289dd0eda279a0a5ca83012a29540f0839d13f6052c3c8870503e207b401b8267227e2a941348b0093f70dec1be8219045608448938a0309aa1384310867b13f5052e0a583d68d93144431084e70b310f5e04a8aba82972a0c04a8a5503c20e748b0803703e21c0c384839502962ce451f851108de2cc459a85f913dd052e541809514aa00dc0f0839d03e21c0c38483950df61b041c081db06f60df428f860b0a8a171c517846f144e0cbc2be814b0082012410b8a0313f6135426f867b0b31052e35a839f06ea16ac21b862d0e361ed43b2875708fa06ac0a5841707ae1b22513c5c71506025431481e106f60df451384d509be166418382ff0cf6451c5a84a4b8ad231a2513c211042e01441214a018a2227be33d862093d7061425849d38912118a314ca5503c20e748b0862913a62c5459c9161157e2b844f28a3e93a727ac4e98ad293cb11cc64e49d393ca15f44e9460b806e182c0f849d3806e0dec1a0821903e21c0c36b8709072a3d14501847313a5279601b896913de27944ffc04914012796501863b13c927be048912693d72c8c59489ef13d615f457b89f38c7625a2314cabb03c20e7454f837b144e18a44f982190452449c1a089e48c5314441bd837d13fe014410b84e10c5219ec5ae4a27944e44dc5ae4a398066089c88a4a27809200dc500c22b222927ce5358037070214440ed86a1037e0dec1be81f10df61b0431286270cf613842f584e70bf2085c37c849f00820054028839f07de0f544f949ef845600ac02491148aef139c311439d873a0b4c55f8a59144e0b7c52f439d85a615dc1ce82dd05c628e22bec233224d0e7655f8af30c4a19ec57641e1873a078452a857785a62afc1728ab083c32aec1ce857d153e2b4c2bb8a7d006e078450091270466086457f81f10c76182e37e86c51f05078601b851f0be207841c0804904562d2c57586c10df20e541cf846d081e0f545af8b57168212248ae457795a629542f8837906f60df430582190456083c10891270aee005426f856104ca27722bec39d0afa29ec5778037228e273c5aa8219149515f61c0916113de299c5708b3703b600dc8a389cf166208642f7846d03e21bec38187010e121e143d2861b14d615f437c49ef9562451c4e7821913de29f45ab8037149711b4522d05b03e127be4e78219228e147c1c0837906f60df43058a730bde11b44f7821709be1384168801d04ca289c529803503be15847e5839493df0e041bc837b06fa010400a801700a20b444eb84e70f4a099439b8a5303be2cba4e7c37906f60df41078211002e2912305c03703b6147c1c081f11d921c0c37e87090d8a0e547c185450c1615ec37c439da2c20de41bd837d13de292c58782d315620e7400b805105a213842fd821116522ce45018a7f043200b455181f0873b2c3c5588abb06f60df41078219228e0b4c8b08b11073a299c59889cf147d2c4653e8b57149a273e01b873508de416a1cec37906f60df410b84e105a2007428c84df041e08641698a550702076c01b87350df61c0c37e8aa30d821c2436283f9072a1514561857b07da273c37c840f08ae0e72587cab1157f0de41bd837d15430b2c16484e114ef005c10b4a4b86f20dec5918a7b16ca2d8c5778037228e17ec1658b5505a6292c587846f04ee453a4f7c9ef15a52826050826493df282452a8abb15ae0fe45618b3f13de158454e49f79e5207ca4f7c3f9158615dc2f585f3139f0dec1be89ef13ee10144fd8b19139d27be1bd837d00a2085c26f8acb080a2b3c8a68a0e8aef0fe401b838114d607841bc877f0dee1d0c382877b04321cd40f782d704ce09b42bb8f87154208cc4ee477ba2c20dec1be820f0422449c020801509be27bc4f983ed081e1dea535d16106f60df428c851f042e01444f745778d420de4354837b06fa099c53584df0aee085c00a825c94d70de41be826704da))) (q (q (ReplayFast.packedGroup 6 0x11459b8afa808714fc28f852100862c0452082f715162c12022c4bf1665010e28f852114562b8c587802d1392147426584cf09662aa4598846f023e0e5439b873f0eb218c436c845b08ba04f40b6804304562902021c07100da073c02280430db611fa571ca31075a14fc169851f0a422cbc58085150c4e17ec57182df16092cbe29f851f05f22c1229fc51f0a7e2c3c1d68ac0939b08ac0f8453f8a3e1484518853f08e611bc5808aa9166114fe518851f0a42132c25f853f1f6232745438aaf1662047c7ce453f946200d42658b2f0a3e14844e68b01072a1cfc3828c9d15c60bf44b4853f03e229024e6ca31006a2cec52049c9897e27347d889c89677132c2678fe3072a14fc82e4b39a25607c259bc23300a21baa599cae31f622a1a598c4bf152a3ec45994b2f9f5a2cbc51583c5161e2abc28f83b916662cc408f84cb1f392cd611481f09663147c290846f08e22c3c8968b00965f071c35283290a3e148428c8fad07722a3c0488fa493e312fc4f88fb113b52a2e25f8fb115152bee25f8afb1f622a22594c02b142d2c9610f822b13b52c8e27384d90b41290625f8a40963f0284130496f8db21d1a1ecc4bd097e0f641ea896e9633074c7874b179eda2b1258ac315041d1efe02387be83fb1484023822503f92c4627e8f3a94d315ac1314a418a42147c5288fb114d128ae25f85210a3e28ac7d88a4090f3104407c8878961f12fc290851f151a3ec458b4b01897e2a6c7d88b3a95ff40242e741fb8a1207ea57bc4bd097e3db2579d14b154d2bc60c5889e95df012c293839e955b17bc5568f3090f700f41cc869e90f312f425f887908aa21ea36dc7630db5014e0298f7a8d3f1a7c34b84bd0cfa129a576c4d915c91b1e363873a87af13541eb4aeb8a0a3e72553c1b9038212f45534ae78bf60b3a570c0f91061032600a80c895bb047c7f7813c95b712f425f83eb07d2003426b8f16957f1a242644aaf897a2a92556cfe10c350a4e070829295571ae422384c7201217424fac9f500e12aa62fc8fa2954f065c2544aa5871e11aa551c2fb03e12a7e25e84bf14e715a41f44a6b8cbe06041ac4a67a0f63102521c449085d28ce25a860f098a28b67de863e94471aec79e4a1f82523e5a50cc52f0dd5278e4f182e505ce2df24f1cb8105f62e523d3c27514310c36186803b16fd0c3601d8025001a0c344f187a7143e2e7c1de83f71741287e23885ef023e15a41f7848108ba1d743188b9905f2062c7984a118ca6126a3d3c4710bde0e5c01d802503b60bec2838a11143e3cc437486e10e021e9c3b7861b04ce09ac33185a10ad62efa50fca11007a00ec7dc4a1183b600ec0128a10943b15ac2ce4a1194221dbc13a8bc69423141c17d84710bde047c5084a1985ea062c79581f2942715a41f6430d807600944f1830d1752100c1de8ba0861b0c345ea4a118df61c0c38087590dc21e1422e8f311e82186a506c261140f137c10949ef8aea0fba186c2fb08e2047c18649e380762f5a4e5c16302ba07324c1c4a702ee12c24adc4a70962254e0bb84a2928b198c7a146f78a3e01241cf46eb862a085227ac52121bd134628f854687bb0c5416643718eba18c40a0430d8dd63ce2157c69b0d26092630f867c83f700dc0f94189824a0b74159818903e507e600e80d083bb0074066418982321bea04dc09b156d037e33d90e08137295427a809b1426284450380370a120b7408e818903e61bec381870502321b840fc82ff060a077415985eb01be288c5008a1e81bf046438980df07f228620eec11d068a28640ee814308de287450f85f914020fe451141dd868a2864506811d07020dec1be8367143e0fe4511867b1306254c156809503ba0de41be81fa83f304741c089ef122a07e41a28249141907e61c0809503ba0de41be894503f21afc049814a849302540ee837906fa0ab44a381fb83f607e437b86bf0aba024c13241af823a04ea0c4c26704d209dc506913f1445026e52a84f501362aea06fc11d012a0d142b082af153e092204dc95b05fe0c14558809b01be28ba0c3c5690b41037e01b850905a6037c37d81190e2604740c38269068a0abc15984d1154609220c3c187167e06245338ad683130fe4561418788de2aa455585f9030e188433d8aad07f2274c553418789ae14448a68aad07f22a9a06fc1f304ce09a406f409b85a6142401b8a2f13c6026c0f9826701bf450454e409b823a0b4c1c0809503ba0dc41bd837d0df61c0c37081430312061c516897b129a0c3415681fb03f21be435f855d07ba037c539809b139606ba516c379130d278e1bc8345130d256e1bc89e3148628cc16e895b068a28b2521c2f512bd278e2848037012a0dec5528a3305ea11bc2398aaf15b6290c134834103e6059410c870313c61b5c5354aaf946611cc5798aed05ea142401b8095043607c438186d70c4a19ec57883ff15ce0f2c53589e2954b2a94516846f08e6290a526c7030dc204ea521caaf149a0fe45214aaf94ce2abc5548aab0a2244d2521cb6716ae2ab42fc8a4314e529365268b3f14e642cc5a14a4d955e2aa45558aa70bf24534521c4d70c4d28b65168b3f14ce290c1fc8a4c954b0b741a2837912b12a8e04a8a9f83ee0cfc1bc88de948b135c273862093df0dec4aa44f594aa291427a85090a0e140c5948b250bf627bc58f4a83802a) (ReplayFast.packedGroup 6 0x171257dcd4f07f2358257cc18109452bce7de84c895cb05d41ab4ae381ce0a7a570c2990b892b6e48a8acd924a0d8449a4ac181ce075c08b4ab5956a35241fe8c20956b10141fc8c24955b02840664a9b836206f40874a9986b243e40be80d0952f00e40664a9583ae065a549c41d18d12a46478836511bd2a3e478836f11212a363d5863e951702a41304a8989b2135418a86eb002e0b42543c171026106262f98188950b13ec7ce4a1f9552287a53cd11f20c91b4634e86d094b313dc52c4a338d5e28ca04bc033012d29c621e90d88c1713ec3054a3985de28e252fc4452149221629488848e6f04ac39b469783a61a5a4e6c4fd1399024e019809294470de45114a5181c24212521c16f20a9131625a84c4948300ac588487ba29621ea27ac22509e928ae2db8a428f4b0744835476f87021e92390c1df0e41076e0ed876e943709fc8774a1581d23e6a505c4491b89281625e8f0893ff06c40de811493fb1ff441083670fad0f6623883d893f312241f749f1a0be09724edc4fb006e2cd24e8c5290a561aaa4e4c5fb05fa189a188c62f062126fe1278a6a9377028404e8f1c8833132486b841893730074007810d032a032a4c2c177093d22162b2850b09e5015e02b81cc90f343f4412c22d2205105606e843d08291ede0eb80e503991e9e2398cec8f1f0474029477f8efe0b941718ce08eff32e417d8e4e8ebf1d7c72a82fb19791d7e17282e319e91d1e04a821d13bd1d067d08f0304291cde0e081bf0e5717fc1674725897e03a40e646db83c60e2c29c8eb48d7f3a3c1fc8e988d4b15d405684a507dd1a7e2dd84f28d2f036c22390788abb17ec3104491815612441f7453f8142098a269c1d90f6e4434267c4bd219111d60e8819088d71adc38d445995da11921ecc03305f62ab20e5c2fb05ce296a0e3c27f019906e617e82cc826b04741718f9c822317ec311405380663cac0f8404380a62af40e3813d0d4e1a5c25f853d07b20124518813500520ef4021857909ee177c0888a5f0b921e3c4df89c50dae10f40354111877a2b22021ca31077a0f6401481350a2a44b40e38aa900862d1c5388b4d023e13f48618a1b0f4e2c22021c135027a072c0dc8b690222010c2088adb1589010e02184bf0dee26f443b86c101f2111c3c58a0b09fa15121ecd12d15e627f20e3ca3100a604d40e383d9229629921ecc05304560f648a589ec87b344b455e41c787b213f411580331552071c8968b1d1606285408f87a6838f27e408f81c687b306e40e08197039629945308a0b225a062c4ec83bd02222b8453841c793d21e9c4e8409385de07c2029c05315522b32029c1c71462047c518803509f604d41ca873f0db218c402983f10281014e09e8093062a0bf4029834104320f621f8c3f114b60bd456f43f185c60b7c53041c7838e2ad41148a5687c326fc4e2843d1109071e27d81c7146200d41ca873f0e0a295c0f883df85de2ad21eccf4513c1071e09a8a30812728c409e813507be024c54684fb07b20e5439f86d91f3a29441778a8902ca276c5928f448127071c54a83df026a04f4049912d077a276c549802915b62a441f084f715322a5c8618aa687c301241c18043097a12fc2088825137226ec37b84590e8e1d0c00483e10efd024e0e38a95026a04f41c18043097e2a6c27c85ef077a2a4c56d8a91082220941e289db01261bdc2ae8562812700a409e8049038e2a542f784f907be04d41c18043097a12fc41286f713761d1c3a180090efe024c1f083f11521071e09a813d038e1a9425e84bf071e114c235832d08ea2a341de83c515263e8c2328fad09ce007419783f1152210444dc89850c660534395847c88eb12f41c7846b150e0f7c09a84fb15522a6c1738f9c87bf12f408f811d152a2a9454343d9806e29421bac1db0ede3df439040538466014a09ac13506ea0f641ef82f516062aa42378b0a87bf0f641ba803309fa04d409e83df08ea27fc4f64475955200cc27e846f13fe27e21efc3d915520dd401984fd008612fc1ef846f02ca2bf411481f10dfa1b142a283cb01222d1c22dc441086e23d21efc3d906ea00cc27e81350086071c3528a8d1642059457c822903e21bf4362845b07960ca42a28b1b0bf617241ef445b80a2010c1e580910a8a2c6c10a85c909c20f7e5008b2687b304d455e8375006613f40ed8135027a0e0c02184bd097e11cc5958a9b071e11ac2328fa315ea046c00e801709c217ac27382e307e22d141ec82b1061208541ef809114090f7e27e81db070601244e686fb0d821afc37c83df0ded0f6639284d3060a0f621bac13506ea29942398a8086eb0dd45548a7486eb04d42378a64826b04d426c8fa30a2a133c289869e826b44a409e84bd08b62da409a8ae508c904d609a89f908e22bcc5024135805e2b6c1c881cb037204d45058a6d14ea0ef4088887914e104d602483830086076c27e822b1e8a3e5436986d90daa1b043c886fd0dee0dd42a289cd0c5a1ad417d82f505de04d431f86bf0f6a1d7c23a84570df20f7c583445b877a010c53c89fd169213f4115845b0da61b6436087910dee10dc2a244cf96c211c45a944b38dee1d04381445b93fa05b60148f44827b12fc5608fb11509014e18a8340808b3ca40f840438a32148428f804313e2014c51885210a3e010c4f8853f0a322a3c52082e305de)) (q (ReplayFast.packedGroup 6 0xbf433e51e180662e0a8efc50303e147760158070a3b714047bc4da38092011c6d14bab935a22a40e88baaa3af022c19f81d923ae0f248ecd05d02cd475e0458f228f7707443dd51d184e2474228bc61f0a2d47561fa83ff1c01474e6d9826d1a2109c61388dbd04d2347a8e8cdb11bf609b468751cd8d3a1a5433e82492399473e6f98df107e637b28e6c61d0d3d472e80d844b22f92eae5d589b2a3931a7434a8a6b09521a023ddc6b90f752eae8bb8baaa38f1aa435391c582521192008c011003e03423ddc4410b0a1eea187c62f061d3d468618fb4995b3d44656500996ce40242e64bab926222a45d5898aa3871ae43dd50659f8a41947cc4e999d320fcc74751c1849e0af47e251bf815e0a025afcb5f05a146f61688304a377093c14151b98046467430e91b7857e0c12398c69d0d2a19f4124861d0b810d2e3d28731069546d612790f8a2eb05ec8ba51b3a2b6467a8c4c0850485435e35b8af308d50d2635486a70ade09948c480a503990c4618881a70691404e0e990129fb7294486b8fdaa02702cc80951b183ca0a02025c04b03fd46be26c919ea35b18741824e6386be0d844564e599cae398c1fc8e58a3570d844c651a9894e066a8d3c039019546960508282938310e44e051a385ea33a28d0c7ab164d467e2b28598997b074c65e4e3f812208f2660ccc11c7e0b8c697519d8aca466e2cb84f2a3331e1c3345197888221c28b5cb5f00453fb635486a722d63fb410b40fb81f613228cac69d22ca16541248fc09e371aa434e86a70d2a1a8c141867d03ca187434f856f1e35464e008801f019546461d2805ea2ab002c8aa518f8d5e26c28c6c35f1319462e33d86c8a2d314442cc4b5f8d521a9c0938b5e9f9f1aa435391691f9e46260549168a30f139427585c4a2fb0e2c8be4b1b8d521a743538283163645a28c2c5310751460e2c08fdea30325844ac89630f62257a8bfc5fb059945f61c6901b22f703a4215517992ce262c1af88a8a2ef1adc4d64da7980e35a43df8da6a2eb12c4250517381ca017a8b8c69d06ae45a28b7c02b1e9545b62818a38a2d7016489351698ade09928b3c1d7018a043a584c1b31611456e26a915aa2cb18746d0516383ce13cc1629044a0bb06cc82e51618a0627d24cac99522bb110421b8992a2b7135c2e2501b89c6406a893c6a90d3a1a9c34a9126a29f15b41f65135813e02740e6483f888610d441f512b8ade0982894c0a90399449e7d08216a237075419f8fab0336021403c817102e6008c88ac1e705fd444e2279036a18306c48604329856a3e640dd8328a20715b463450ef902610d44024fdb886a130a582c0e9011e2c125d5cbab1fb5437e0e98b2ea1bb15bc12f4ae5857a2b9286cc61d0cfd28b63178a2ca19307940f181e721b942d60f3832ca14b1f9c7e04f3d86763cf2842c559048541fe27084e70b8941ee48b83d3123541e634e86950cfd41ae15e90b495170d545458356a0ab113c82a506582fa098282ec1c3022d41562d09036a05f10d448b501b89d2171209cc16b06be04e27f9c5650b353f8e29883ce9fc305d415a8356864f078c0f383269fa315bc58f468f8ed21a3a294c5290ab53f2e04782429e9300ac7a48a409f7315942ce469f8b7e1a7a7d6c2f908d53e8e15e83568c7f1abc307863e9f37004c01080d09f070db444b4f7d8406017a7bdc69d0d2a19f27a1c1e7071e18142794f41879208f279ec2b9207d3cee14c832c8d0f19340b784848c8b07940f18ae28c83191434386409e7318b43214f2b867a085a794c6b309813c8e19f82429e1f03d40e64a2d8d6e184c5164f0989aa154c694844f011a144c764cfe7079e03941d44e55889e393e04681129203184c30889009c8b02941304dc59f2e128a3a9ca430ea629425d5c77301721bbc5d54d778c22183c4694d5d801600540eb80d0883310d420c4d499fa23a02696c6fd03d928b651684c09a53113c2a985e299db40bc7f94ce1894a409a65ec6b7099132e600b80f4993b0f2c1214c87a05e2ccc1e74b37811a2d824f1c14d08f91d7e3af8b37190e35f24b7c96f00d5221e4f18886990f0b9c17d8d2c989f1acc7ed4b1b82f22c6c1ab4c259f3230860dd832c97b71b543614bab83a20d8c80d4b958942126c0bd8f9697031ae42644b678d72130259bc75f19211dfe3bf8b3694433ec41e743138e520c4a033d11300cd147e28f8a20960f01245838a3e96cb1aa435386a3065a2d8e1a681cc96c303a42258fe693eb00ac4fa4b5f825607325aece4518aa312c1fc8c4e96af06040bc846896ab00dc0f846ff8d3a1a54340424d849a1bfa07dcf0d01f52d4e791910493c7278c5c782e317b52d463b38a42969b00cc0f742498d3a1a541244b4b9f623dc414f4b49866a25fa5a2c845107e2d0e21d8842968323dc21a89049677016410a4b379aba321c1738d28966b028c0664995935a10d44ca4afb95f635da599c05d04252c9602c8b24966300f406847078a4207f43838544910f278c5d5487f90fe10d44434b2f8c5e28ca595ccd90f4e33d2593c6af0c2218fa064c00b01912c7658e8932964b0c6c10a4b2180522e6a58ec33312412c6e09381cc9623070c78580a1053d2c3e290854495fb2bf4584c1c3021d2c1e7c8806a960b112c08b4b018122090a20ec41d1e3d2bf626b84d50d522a6c087872501ce) (ReplayFast.packedGroup 6 0x37846ed84011869332608585e2849739e41258f0504d63112656c56d07d1318e63183f708023ae2631cc6307e631b200cc08d0031324e8e085c0991b345c58d8e02990f142c2ce4bcb80a23a1a5e0cefd08de33d25decbbd1ae6324a5dec46d08e632325a0ce05195a38c222dc44115fd034e22d8b408033034c00c8bbb889e044a57fc6b915fe2d9a5dbc0e7021d2ebe5db8baf045608746d54b6d8a660842069c0d300320a040898b6d23622c245d691cb03b2043c7e782bb221e0ef401f4bad81ce41025b6c01916122a6c7cc81d9021e039c7e74ae18a662b82592cb2517892bf627e804900cd2ad65e08223175909b65bc822316d9034e00c8b0901a63f22125ce7904da3c12069cbcb077a0f24225801915fa092c64380d316de10145e440d39f9a14cc0698ab5045638241fc8e1a8497475c125829924062eea125c28d00320b4c643824b183a1014688424b99922dbc1258bbc999308ac621824b1b75321e8eb8bbb916a16144764afd97960f2457e869d0d2a2eec6648c870ade43748f1906499932bf4661cc111c71321e57e801923ae311445a8d1f04d636f2608cbd50456347a5ddc0e700324102588cb111b5a35ec10e8c1696232c445d4821f17752c461158b10980726bc19a897c97ef07444484be59fb2284a5dbcbb7174a087c6094afd9f7200640ec8afc979700640894bb98a263ee25d7cd75044a34025b0cf0b1f8d2d7e01591dd0f7207aa58dc1fb0a1200dc82d46818a0a35f200cc69d003216e422786810b2a3684860905d017a3f2417e917105052c4668282251af52be60238c9693eb330c666846d19911c8619a89208d4f089c5d7468180321a0469485b91fa23dec30e91d10fd2429204cc099201d1a0600c90c3089e17542db85b51d910a7608f846f1f39006639080190d4e475c588829d0a52187434092030fc11a06141856f03ca1a5434e868101863c5c06280bd0b8247342798265229e14c41e78107021a2c6c2548f9715f11c8600c86a723ae2c4429982830532367c78d46a7a3ae2c4414e85290032030c78b861d04ce03dc354867b0d4e1c84083810d0766287c6c4472183b22fda353d1d70c3a078c299919d23e613c214ec019053a1a7434a867d21860c1c34e86950cfa09fc571867f018a076419d8b3717ee12a483f8305020e29ac5af429d8d3a1a5433e90c300321a7434a867d17e214cc13f856504ce2c448eb852916c2112c2e2829d0d4e13c238bc307062a0c12353c0f706761c843538d211a1a1c5c68e472197ae2f4c5e287178c76207a353c9f5044e43f214ec28d0d3a1a5433e85651526043429981e304fe19fc06280bd01860b4c07b86a70d4646748dc91c10082005c02c829d030612345f8826717722e4c6888d151a0e320468c8381005a026439081df023e1c5a5dccbb117ae2ef45e5837516fd2ec601580690f7207ca5cbd14b0cf92e465c78bab174e2e441118b9697572eac114821b17712eae5d88be4971f2c941168221044e340a5b0c533079e2e3c6434b258e6233e41128d368e6308ac10e8d9680332c445b48c111622475c35486a71ce214a47a98b251756075c06080bb032600642258107039a1cc480d91871e151cc68eb82d301ee191482f873121d60bf48f287e11f9a2ebc10d8b92803302ec06091d7162214a430e86a90d4e0f3c1c58c0300322d82601c69f230a3c2c3db4bab9622475c6088f53164a14a47cd80110e623f448e891c9116a33ec7e68ea7175615045e94bfb97f60fcc1ff8c02a3d3140427d8d7a9fc713f428185091d952c968eb86a90d4e14cc7f181d7032647a408381cd164a2cec19082fea3d3045c8bec0e719d93f8e0f18f9b11121cc47434f5398221bfa743c533042539c66088f7a9cd738f42398cb296c30f3c2988b611f6930465888fb89763087c5d84bf78d52430482e81170e4a039c8be856520fe17148c388851fc52e3e2e18b8e97e33d4c28385091c192e3e2998b4a96232c44124c59704912e1e5c3847308de3a1a5c3ce7108e239aa5c1cbf117062e1c2368b8e97e32fc4239846f18212fc65fb847117e135ce2378d72a2b708748f44b118492187c26e84db0d521a74353869522b6039c900810d23ea030433f91f903260a6458881cca4073f345e9920317253f369038fcd19ed481e115821d1b2147d68fa915aa40b2f4c1148b92a3eb222426b85c318d2475c30f84d909aa1a7434a91f3042a2b8c29f867f23ea0d34182520181ce3f9a702ce3108e211cc702515b8a16144c8ad80e90896045c86083cf03ae108c90041f9801e07e2901c22b043e2eba900c69d0c3e136434a867f23eb47d46e284a8a3ff17bc30d4cfb99f62fb45cc821f176533ee8ff8d43044a33ea8ffc21d045636726a6cd4d190a11c46aa51e59bd2360c5e28d0d043a47928fece2704da36da8fdcdbb1bf209a468e51f98d3a1a5430f867f09ba136c26c86a90d4e424406080bb03260c140e6812702ae0b428fbc4fd0f7d47d633d84a9094604bc18251f38676054c7e34d899c662f446c491f31eee3d2468851f3805a13ec03486d90daa1cfc37e839514823f0a8f8c3f31a2947b630f91eca3df1a7434a867d049247b630e8fc0a3d716ec7b0917aa3d3011c03351e5808e47928f3c4fd00cd44ae14c912aa3cb140c033c02b00cd45ae0f3916a9b1301240238d88a3c7)))) (q (q (q (ReplayFast.packedGroup 6 0x114435c8c630af23172740c3671d0149160598b18a47f170c91f52438ffe1924920d04d101948fe1c5838d01e610c291ec5b7085148ee2378eeca1a705dc869505987120e340964eaba20e4164149468581e61a1235fc6bf1d5548e60ea819aa46f063c868523583aa43ea919c6790ce61aaa918c51116c548be2fe8468a45b065c0ba8628a4571aec1eb4ec182d60d8c05c8ec0822b03a4226811499b707447ef46618916198259ec3fb167932de65b8cdaa45315942b386aa883303842d884189e1f44d478741e189aa07824f3c50913cd486e2dc921aa1270a5c8498a6896c71704279856b1e390c861908b62a44f42540eb81cd022a02ec0ab52258aca15ac8114905a1a2453c91248f791ee10f448252259e3e0a826bec5f908d1354e7f18d7d1aa613dc6a84ebf92f2110c4304c7da1a23c7a639c36d131d318675f8c7d1d7e31cc75f83ff18c1488e8ba84aca44310e44c9470b89ce1c2a2aec55d05fd487e21c88f4a43b03a407183eca4371aec2f352198a2215728d2d1a50515485e34986a30bcd48562ca82828ef714243bd51858b6e4612909c0e90b6e1134386521183a21322907c56b04fe14fa891c33512a92cee35d8fea8be3111489142db82a62cea08cc5f105b604627f7cfef00091e663cc8d1f04ea311266dccdb1aa91c2e12987c683fb1bdc38581fc940f0fbc9068a06891f15c424783eea41b27bc80183eaa417029c20f83eaa41308547c780551e39481e520822b16b1480636086f69c9312242344cbf997e0b8c17a8e48997f334c16e8cbe8c2f0b4c30b513d84020a92756cead08e63a3a83ac1cf016641d20c8c16b06ce06422bbc4d70aed324e8a581968ed7227473188a28eab17fc168448789b21662124c24919250696288859c82df0f4c326816f1486121c3b581a50eaa105a855c5ef023e44f26d7cdaf1b8e0d146ec410383ae066a07ec0fd034a040a243c4c92156121a8fcc3f91c0d47d686d842c8e731ce43b751f3844208943214fa38cb23e8a809c443202547a61738d20a3cb2db47c785e686230d84188512984ba0294894421b843608745e246a78d4e360a5c3c5ad155509ce35c84c7088e09ca4facb8713e9478e6bb88da9def3bdc8f18e0307f6385a8f1c3f70802380277bcc3f18720fcc61e4ebf9d7e10042028ef69d7f3b2c2018ebea3bb1a8c5e5832a98cf18ec63351db8ad20fba726c4eb09ba168266dccb71c9a0b8c66d45018a0213ec2828f008d0313ec34051d78a1647342cc49c78b0a161c4e351cd89be135c2ad51cb89ca13742ad4e7989d613742cc473789d2136c2cc454783ca39e2185d095032d0ac67e085e083ff054c1bd86ab20660cb419d83510e6d0466290830b0446151c3c58f11023207fc00382b0a393110449c4b398a0e2ce48ff51c188822e028dcc11f08e217bc22e51a18a261e4a3b4c17b02611cbe27e822b148241f4268431186660aac317864b23421c9c39783108ec31da43b051659f82179a760c1d11d8105fe0bf9164a33b1aec31045f78bee17e44c2518f83024134233918e897312d425c89a2a33706048c7c65f06ad06ce0d98196a30f13742778620a2ef210c2228904a2e31434310500f871a1444807516582f6008a86ec1bd084a128a858c3a30b7e10ba852c653094541360c0904ca0d706f4215465b8cae196c279505b8b6e1c32827c0e9085d411e05583eea05b1aec33e501b891227e42738462a01f15a4279500d89be1672800c09d01461c32049c22901253d2e01580d10196099c07b8f4a9f9f2e04858847e852b038414a4fcd8b1a411a781c56b0b4127be05689ee83bb003c0ee4d279e06085a65bcd2705f60b9465b4895912a212c05c882c912b02cc05a88949a4f32141738d269efb16e47928f7d05413e762ff82ca8bfb18042fe86aa80a70bec0294f9b94263c7c075c0eb1e393df607582629ea714bc10a4f3d8bee17d43554f1b839e0dbc05881909e0b0d5c098865f0cb2118a77ec0e1200101fe0ec807f01862eda764c58f2335173e2d5843f0b9d3ae635a84471d721dd43bb87af0f1218f434685d09d73074c22384c89d4f16dc22686bb03ae40b273fc19918b702bc04d407188c2128a037c071000201ba628cc5118b608a41118cf6965714d435546179202185a485d11f00463f5402882a491ff2f047628b2a8c2f25a447f8617121539e60f182a69ce301e47be454f86c2261a14ac5b12106153c14a4e6f82a6059a734c033149a07c2733c9291cce257a5e0cbc11d9938c67038e3708e632ba702c4d509be166a628cde718a234326dece2d1c1211bc6584dbb9c0e38ac2378cae87d315c41f44dad8ace166a6d5c69d0d2217823abc54d0aa63ad238fc69d0d2217922aac2932106153e3ab871e828b153c2aa8eb48087010c56a413f8a1211bc08f912e800b0514002813e9b3f142c26f855a9b2f2244478836711bd36462398b1a9b13310c1358dba87b3141c1ec4ae18ade2b826bec50923d135ce2bc91da9a6f1adc8c74d058d6a45da681c64f22c9340632f906a99f316c482749cd8056273267ac6351e792b9632c8ae499c3194c6704b338a722cca549c56d1525318e21f900c98b7364410d8d1c98ab19ec1834c51843e360a605cc0b18c60ffc20183f518b5312e62a8c5107fe100c6254c5198a210147344c559cfe39bc2008c54999b) (ReplayFast.packedGroup 6 0x132440b87710ea204841a34123803604b43ec80c50b0e1fa200dc407102e006c21981ad21dd006e4098407102e04b43ec816f0fe6006c869880d068e048c0c84347871a06b488488048037198c00d8481094d06b61c5838d24790646794881282471dc43a8812194a21124402401b90261acc0c888070036048426487730f0e19a4307881e8243204c203881703a6113c3e7401b825a1f644068807071a0e3c4a9869d1026101c40b819102de1fcc3e5838b0852201400d812103a639543e7412181c216c435984b506ee0dfc1c4838f099210643b887730ea21e043c384170a4a19a41ea85ed0c2a1bd43ad81211d760fec637412188ee117c09081230d95006e0b787f3025a1f641c6838f12a61a741c58429100a03842d888070d4241343ff802109d209940bb84bd10261acc25a819106ee006c0578195035a03143e78f0f03a6051c2648fdf0ee21dcc365874d068e10346e0846f193d06b63ff816f10261acc3f987e906ca06b2203c813080e136c0b787f30b5a2bfa26dc38b071a10cc21d917b1009101e0b787f30b5a1f3c0e98447238506461c6838f0c96490a096c663025a1cdc1c5838d032216dc1a5c449085104b61c5812d03220d2c50a88168323204c0e886b302de1fcc1c6838f100a43bc26487710ee61d44377878714a2420c406904d0ffe06441fe8e80825b204c0e886b3030a198c010838900260e341c787cf0196110c09684c9095a1dcc82686ef0a461ffa1a5c16f0fe60e2c1c68a5f0f9e09ee225917a82df48fc203816f100a1f64411834b102e09ec26d87ff0c96160421b8cdb1025136e13d816f080e208c1a58817247e20143ec838d071e4134812880c84f70d2c13d840702de208c3ec84db06ce0dbc3ff87e92076467c8dd434b82de09ec20388230fb20d2c1b3836f0ffe401c3f4434b880e09ec0b787d91026074480f824510460e341c784e306961ffc8269007101a1fa4324902a89c748fc877416f84f60084274838d071e138c0b7880d209a13c440b901f0b2a098a278c16f101a194c1c6838f094606c440384e3209a1ffc20387d91026074413d84db09d2171c8e0859d0ee61bbc09c87f70032408c13f909682df48fc402827b071a43bc1e9816f102e113c70b416fa47e20141e990ef09c6101c3ec881303a215e426d84e90b8e16ac35c91c10b3a05bc3b987ff0e9a093c8df840a89c7101c3ec923f100a09ec010838900260e3440981d109c61fa406890ef1816113c40b85ab0b0a470a271c813247e201421a827b23761ffc1c6838f09c6427c40b85ab0d7205bc40686530946023486044e3a47e201421a84070fb209ec8dd87ff03a2039c00d84e3071a0e3c22788170b561ae48e087730dde05bc40686530946201c0d881bb02721fdc00c82a509e2085484b810b0e8913c6047833f02cd101e13d81d7080e03145db83cb1f09101e91f880509b613a43f48407104616842c3874a880f136c27486890b3a09ec0738407071a338440684f10fd248fc40281d706fa008427485b91fa6407c89e82630fc23f8487583d30e9d1a2613d80e7080e0e34670880d09e21fa491f880503ae0df401084e907a61a242dc8fd3203e44f413187e11fc243ac3a7c7f7064207a45364689a47e20143f4874f102d13c613d84db09d21a247e984f120aa09ec3448fd309e2075c35d844f20c11a263f4923f100a136c27488170d1216743a7c585071a338440683d31c391a2691f8805102e1fa426d84e9071a0e3c411859b0b0637ec70e83650d121ffa3a5c7e9004213a41c6838f23a238741318689a09a0f4c40646478a8225a2306c0dd087e16ac2a08ffc8b5f0c7410a45438d6e1302276cd7905c6394a25dcf0d220d10560e991c288273bcc75e83f91dc5101e01084e90d3a19541318f1c84f7204c3e7923f100a10e427684db07120e2c1c6838f03a609ec406904d0ffe101c20a88230d66192c26487730f0e12ec209881f100e1884307866907f23aca291c0b3032112ee3e7923f100a10e40e9841510461acc2648771071e0e3413d880d209a1ffc25d9121103e18b44044415871e0e3413d880d209a1ffc63186bb140a1f6440f86b71d821fa42ca91b5213d101e3e781d3247e201421c80dd080e1a2420b875120d9101e3e7923f100a10e406e81d30e96101c205857904f6203463184c90ee21dcc3a886ef082e1a3420a88230d76492a20ac38f071a41343ff81910fb2254c40386911fd614f463d881e880f48fc40287cf01ba10e40e9874b04f6203463187cb07120e341c780b30fb233844a98823100e191c35984c90ee21dcc3a88787082a105c29185af080e101470044078b8e0dfc1c6838f080e19a41c9846d0c1e183437c8ee91dc21e2c2ed85431dcd09ee92487cf03a648fc402843918c6037424083d304f615e43a5840b016a1fa42ca84a68e971d2c3a787510eee2afc20b427ba47e20141e987cf03a610e41c68b51249a13243b887771486168c3f480b518da09ec62b524d8d6e207a521d23f100a1d9c52187ff049e0a1a5a8c7cf03a648fc402843918c6008400980cd01962d44925d1b51e8d492691f88050042004c1c692490196434c40683d31c3146d61e48fea96a348fc40286ad0d2213248da877116a21ffa924c389071a299a923c2b5060109ee13d910698c71f3c91f8805102e10fc1c4838d1026)) (q (ReplayFast.packedGroup 6 0x64439b84dd09d6091a144c1e505120a0c2bc82810f9a0a3c0e98810851f078c00f8d8503ca36c4057828f102a1ae4408428f85560a3c1488815088a1e7a144c7e706fe007c15581e52111007e14481910312007c27788111d4e10d4401401f8aaa1f9c00f85c70aaa137427581e5048f16748e8401f8aaa0a240c881e703ca06247e2801f09d61bcc1bb82471d4e0fb4670866d0ff9091e15584dd09d60794400859d048e3422379c289089e2052336c2ab10061d4c40543778aaa0a240c881e703ca06247e282ab003e13ac3f287ef1d4e1fac1f68ce10ea60dda2aac2890e6e0642277c815088220421bbc4ef0fd90a263e682890556204427787e706ee206a291c3d30aa911d6618826918390dfe0c481e703ca3f143fe428988ea20540f381e503123f143fe87f506ba1f9c3e6881103a60aac2d680db03ca111c26391c30eee15e42d1837f051111d629184750fba078c308cc5102ca480a291d1cb08eb079c29141918c2211d440881e5050615e40c8461189de11d20c8c2ab03221f5a277c723031111d63f3847503ce07940c48fc50556091c3fe447588ea1f9c0c482ab03ca0a0c2bc85950fae20440c8c81503a2064223ac1e703ca06247e287fd03ca1f5c1b18db08313062413381e51c9a47420c4c18908ea184419f84ee8c2344542774523867e0bfa277c7f5104213bc26e881b0c4618446fe44758fce06240f28283236211d43e680c51cf227f429191571016484c40183d3095a386223ac8210cda1ff41b084748cdb03dc8d88749232511d63fa833f08e917ce2ac823c88eb079c8c3830083131f9c0c487d71022208435981e505020aac05780c50f9a036c0e9844321ca13220c4c18908ea05ac3fe4475831206144fe88210fce17cc3e088110de607943fe88110c961acc23a8fff0cd917ce3788189030a27f43f381e5102246fc23a41898556079c0f2835302ea1f743a587f903ee148c0f184ad1b1d000e2f9800303111d2e0f381e303ca0d541a9869b1841191610e8bc685571fc40f181e515c60aaa306c5410ba1151e0f183cb1e810aae15587f10a8e1d6c22842ab8fe2204415586450e961d8421e875b0fa90aae30687dd0fe2447c35190c90ff21fc40f3911f0d3a07940f1829f037a0d6c3fe8787067e1fd41558dcc8f0f078c3bec09104711d862a381e303ca3cdc414475b83c6079479b460d8fe2078c0f28f370fe2151c32288110c1a1d2c3ea843d1051183640a81e30fe2191463a80610c191d3e0b590128c1b1fc42a387cd1006204435c81d30c1a206a3a5c7f10a8e1d3c3a587d28e9f1fc42a38447087e209a3a5c43b0fa1151e07985c30a8d1bd63b087b08de71bcc37a474983ce07940704737818a46c2391c1e524291bd60e8877d189d148e0c085228ddb079c0f28fc480e7004c0ec86ed00e6443482290b68ddb004c0898fe701ca4112124c01304911b2e284915a846f14bc11b8fa48d4f0d5c1a98573163d1a8607491428d1f175c2ee8f3c8d1311bc74146698a1213ec68e464992ea111c42e462b9c4238a465586ed1a2d185601a8adc8c1706d40de819a8bdb388c70c83f31c0d149e1b3896a8a4b07440e7886e8a47079c0f2865f06b51276251849d0ca612c2278cc3d1c02101470e44e98a161662271c20322e50e5628283948273074409c434b8c660d2a26dcd170c16380a10dc21b0d4d12d631783330c7d11de316845508fa069c7fd445f84ee062220cc3cb1f3d101e0a98f9e874338dc715846d1c0d0e3e71a91f91c310e3600c85e487172f6c03643898c5a1a3c3d843778886074c65e80b5215d0d2e22a89e2868f10d43a942b38d6e3eea13dc1d7018a2eda139c1d304e5070619f8306836346643b941218be604820d6c44520e906462d68441238505be0598696825b070435541258a122d52090c125068a0acc391871481c305d41a9400980121d241d0404b8a1207ba010c5270095006e34d867c8027004c00d838b071a09ea00dc813096a004c00d882302de1fcc1bb838d071e201487780e1024220348268a0500421ffc3ec880702d206c40e884c30ee21dcc36586ef02721fdc404814d0ff602343a24121a1de2014409801302de1fcc1e98a510ea21dc44038121089e2d9c40b4121871a0e3c77084551011004e09080af0026205c3e7816f0fe61a5c40941219026004c40b87cf02de1fcc09086970f9e006c411838f03222034502812c832312040b787f30026205c3e784c70ee23da47bf82450036208c254862b21221ffa096c0b30fb104863e7812103a605bc3f98013102e16b482c85792385004e009812c80430e341c790a480271f3c409812103a6004c0b787f3032200847ed880c8043006c411859502de0084274838d071e41341a341918f9e04840e9816f0fe60e341c787e9016a41bc75586dd048e1d443ff8a512481004e3e780210026032c1c6801b10463384406816f0fe6204c0e981211fb604b60c888048247074c07f401b8036204c1c5838d086604843e7917b21dd04862198447087a205c0d688048037006c2bc88130d6604b43ec816f0fe6048440986b302de1fcc09187cf01b6074c26487770b460d2c1bfc0af01fd048e091834b803615e4331816f004213a41c6838f094e161c82687e9068f099414341918b6e0e341c5834a8243434c82c880d015e048c3e781d30d2e) (ReplayFast.packedGroup 6 0x121601c805109092c760ad81610399121658f80a109be121412e46d18da20d6258bc825042d2b7e51280cc8d4f2094279468b985218ec6154485803e008c10b817905821a9a23cc7ed0399069e3ba87710ec61d9c23c847b0d16069c242474795be1d1a589c2ef05e63482585c2ef1a2d2c0e1bc82bb144a008a199c33312f92bf658e891494e316c45384af79a2e30fc13a8df295eb1a4c35185e495d30bbc1798d6c95bf0bec65f4aa38a0e00cc551438787060e1c7084aaf8c5e2aba135cc3f1a2e09ac6db4add85f6333a56ac5ff0599125e24b812c95a30bd417b8cb495931edc4444ac598ba2afe8ea8e1d07e6382a55ec44d1e4d05560aa8130955f07dc19a8b52955306d482b4aa786f6054c0e64a9f94d62a92541c1d901ce0732540c33b1f3d29ee5a488ec94f3016402a81cc8b7706f47b58e650b7610ba53ac12f0c0a0f72536c22b0ef504d6284813494cb10dc8e446cf8a0a3fc21f1c47307c61b3c1ca4a6181e628aa52ec0a90399296e17d8d9094af3484528ce3b04562f5a24fc3ed07d615c424f41ed8a0607b202bc331119d010e02180568ff7010c3fd468f80861a3a527c0431f3929260219092948f010c7874a3d808648a251dc043245d28de0219234946b010c919432180860c823fcc0430ff1272e02189ca9463010c894475580861d520ffc04303fd28a602191c48e57010c3954a25808644d22fec0430bf9288e0218f3c942f010c693474180861d023dbc0430f6d274602189d093d3010c51145ff808617fa4f0c04321f504a6021812890f7010c840404f8086013a3cdc0430f351de60218778904b010c7d0478d80863cca39fc0431eb51aae02186aa839b010c0e64619904a481225fc177094a42b209ec4f90f1a1862021c4bf00860fcc56284bf008610041ff8a9f15ee2892021c4bf00860f3456a84fb079604f225fcabd078a010a1efc44711e904f65148a4680871cfc4f084bf13d22b4443d8ad5027a010c1ef8a31146a08ac50b89cc946b010c53284fb053a29d45548aaf150212f452d4a2980860a745a38aa9155e2d3c25e8ae893d30f2456444bf897e2b4443d83f31579276637e86c5147d275626c855a937b03e414847a3805629ea3c6c78d0f451cfe5538ad0897b141425e43f189c2189a1a2c02b22023dcc51d41cb8f7228ea021c34502ca010c4f489d905ea2752021ca351452010c56a8a57146228a40e583f105a60bd458589bd0a2a28ec58186d908de1cfc3b74a3594520d141f8850d146a272452d4a35945214341a283f105a626f44e482f5146928a65148a8116260bd45274a29945228da51dc02b008e08740364a3794c20bec51d4a2985ee0be45144a19846a28620e5c4531552072a4f6c01d04c50fc61f882dd14ad0fc615483f1147527960058212937b189c2fd8ade897b0b9c4f243df87be00d401689d487bf28f401489ec868b0d141ef8a3705d228ea1a2ca5d14520bac5304003868a000a172c0351fdd072e25e81cb154a0b945244885910a26f24c8c43d1321290e3bb85a3024512fe25e84bf162d0b965ad82fb14e9072e0e58a4f14520b9451a41cb83962bd41718a80943f139c26c859c93fb144c2ce413d808e012409e49e380162a0a1ddc0e908960eec21749c586560cb419d82ce92171aec85d46338c66278a442c43d087e271243ccced1aba084a3ecc6bb0b2a1f642f2482985e642aa413ca6b05a1208e28681109043060432f8a6b06ae098440fcf55209902c605890e69037054c19648178b6e112482448158d6216042f8481396522902408ccb519420b94640480d8dde3c6a02dc1bf036e39fa02bc05b00ad202e0c0865f2222119c1ab4261815a15d4130480987a2201e07985c323e920160ea8faf032d200e0788022900305dc25292388fff1fd412b82af09e51ff60ea81bb032e158e05d80c10e91152e21f8b42838f02840e340018002001c0a0439f8ac60e7a22ec11f08b91396272852f0a5a017c01145498ca619f2265c54b099615223fdc53116551bd637a834a8027004c5b147f98026489a3fbc01324611fd60098ec88fe7004c86a470b80261c2a32dc0130cb50ac600982b082ff004c0bf430b80260c2a3f8c01322c91fbe009890a8fdb004c84a4145802605123f5c01320a11d5e00987568fd3004c7e647e780262d823f2c01322d51f8600991ec8fbb004c8f747d9802646523ebc01321351f5600991628fa7004c88d469f80261a7a269c01309a51f4600988848f9f004c53c47cd8026443a3e5c0131f11170600985c08da3004c36847c7802641123dec0130f791e7e0098fdc8f0f004c7e0477980263c623b0c0131dc91d6e00987c68e97004c75a41578026055a3a4c0131e15008e009802289e7004c27940eb9e3e483465680ea8e8f47a468546f38d3a179a096c1bf0259138e0e886f280eb01d4271473781de39c21bbc37717551cc60308878809700dc02546818e8e29520bdc5090d01024e27e809280e305ec038472380260a341558fd481f7074c07d46f38d663522336c39117f515568f5904e89df08ac7a444dd8bf2287a1bfc6b70ef10dde1138730852308ac57e428f8a663fb2144c0f12321091e59b8f088437400c5a54191843633dc6868221172506268fe8d16803f0aac0f2801f06fe42243f381890e46091c14481910e6e1f9a123c1e50512))) (q (q (ReplayFast.packedGroup 6 0x142c5d9878d147a3c2400f874a97671a0479e8f56962702347f48b1304322ccc046844f1caa3cfc5ccd0c3079d2c4e046920295930cdc49943eb81560faa54cca790425294e2fc8304942b154c279493d817603040114923a05e2472176c2ed1bb22c4c65249118916129a1f9c3f3127907de49181f7122124de1b3892490f3288c89c482596660f3a3fcc65520591ede3db87f91a86089c5f647f9845208b45cc47b79cc234bc1158bdc8f3f1e7c5f682211b391e7e116822317651c8623984711d191b2e33785a0890b1c8449943f3886a24da1e3d125077214ea1ddc1f5042208de04a882483af3af43d48c5e8027023467681d70b16395422782370776004c50d8db72062430c90e83f28777099c046844f20ba395467681d718c6430456486bb0bce16d42db8f50846f02342278c6319da075c35d8e55003e2d8413380f71a1e2f1c11b85d50a9a004c1dd879f10f2288c2ff8d851b3237f410e85071c86019a11bc44f011a075c35d8b610b8e03dc7fa86cb1bf1004e2ec850b0bb63f4c297801283af33b40eb85db046e17642858e5504ce15340098a1b078e36dc2d0856907860fce6d9826923e234421e3cced1caa075c28582370bb617642a6801316c203dc6f983bb142a292c6f883f3078637b21ddcbc71a1e0ebc5998485043a361211bc1d7046e395467683c7020a042401c85d50bb2142c2ed80770a9a0eec52591cf153a007c1338b230b42159c51e8a9906de1fe431c41d7811a3954676844f2182417463181d71506286a0ebc08d089e318c82e90c10de639546768b6104ce171c07b901f23f60d64365836f03ae03043db83d70d42294c1cc83ce94a70eb47da46cb9a1e2f1c36584fd00562ccc5298d84846f3954085810919da099c50d82371fa510462088df09fe335045f5822b1d513fbe799889c9fdb0d8c44e435186a204ac1684dc586b205e456a83548cbf197c6e24fe186f6055c01181cd02560cb27efc023142601c2744c17f208d2f8e00e8a1295f32f8c744822b1a6923fe47288ff15f22e0a7eec2b51c3123fe4728b831f86479c47f4fdb879e1fec7da46198c3243f27eaca230c413f3600a90ec9f8311847904bcb8b722f2a7ddc37903993dde7bb8bc886630adc0aa40578662015a676c44f19da178a5cbc6bb0bbe1a745cb4fa18c1e23927cec74922e5294e1128a529f1313542708620905300a44144ced876e28541e1844f158a3c7c8e848ad950633b21b7c36f11460d944564d998092011c6cc4f858ae61aaa770c379069a3b8213cca0f15ae09e452a405780ae448c4b44f73a3a6382a365cd0f1bf22f1c11586ca9eb7343c6fc822b178d3d5e29586389b6b38cc6f2863b1c6d0dbe1b78363131d081e1038f1a96c32d8488990c3166e113c0478559079e3ec411e4db39b6a0fcc6d949dd994a0bec6fe46cb9a1e37e45e38def09fa00ac58344859be6343c6c28bc71bda011c28486cb13ba0b4c1f98df71be244dc051856913f22d0211bc23709093d261b7896a953b2a741348a549e7b288c2ff83049b6f345c1348db69e670da41b588ac88eb43cc23a827504de341a787c267227e3c3a794cdd9186a09d46864f1b8b1616443a58e528f331e646878c3704f237ea1c6c6bb07193c6635d85910fe13c3e54e90f5141d33a627d84f71c152d860478bba95d32d8457482f119d13c2e693903e9e13142c2d045e9838617a41524ef3879a2aa2772cee504713ba605482629aff27447b34d7380ee40f232ec6b50c85196628285091ae635fa1adc35b0cb21972773c50d1446188a772c52f142d364651e859c8e7f1cfc6c84c6b87e631aa770c1cd1d93049c56a4ec18d76178275dc53b09e5034651280d09d6b17f47cb4a7787ba0c5453b4eb3836e072408746f38d221bca755c4d5142d3a66511862709aa18e2741ca79041d3a064128a169cf329dc166439d873a06d473c4e7f821a041c0e64e799c8a137c50b4e7189fa39a2729cd270d550a861be82a11e3a01547084e4d80aa085270cc33b207d384641282149c0307440e788429b831aac4128d27042936c62b38d918cb213ca199c333135d32fe27382629107432c7d8465d8cba13ca43bc4df197d10ee43b843b110535762fe8d4982523e5a693c6370c6a13ca684c749039912860bf84a099ef098c27382d099b7110466d45718ae21aaa66dc44310fd32fe2738638995b18e43554c9f8ad613ca63dca4f026131be220885e98db02a45344c63836e072408b4c5d814a03d262bc5a10c9e13ca08cc63b09f20462627ca3d146a1682618c63914692a5654d8a9498430f240894bfb803e1aec3ab867c8b5f14dc2d74bdb803e1aec3ee85e0975707d404a85ff06462d8e51e84f2968f08543f6815703992b060da819a949300f42dc89bb168e292243dc19503260732009c01f01ce21ec0094a49819a2b0406849e993d23d5c253487b8b72407c860887b241d19263248976846f16e44dd80390fde0df400f920f149205e40ab8127046e0d5c34885e696c32ba46454b47889e2d1a029c11f00a52d6e28886a70b412d5674c8e9c8d4f164435d868f0cde1a9a5a9c2c709e52b7656e8ea096a31d2451b4b4f8cea288a5a5c6a5169310c4228455f8abe28fa5a3c03d01991b4600f86d0968700f45564b2b89aa085a594c66f0cea1aaa529c0470a42294a3e8d07f0fa1) (ReplayFast.packedGroup 6 0x27bc8cd8b2c9b6737f465284731bd9367e130824a93ab13844ea4d9d9bd6328c2398dda9b1b32546c3846f1b1936666ed8ca308de378a6c8c2810ad613a2663cd9f190d166e26c859a968b331c6f948f7860e152e90c82fe87bf2d1447b8b450a960f7a6b0c69f085d350e2e082a49a53310c68e82751bf1331e61f8cab0316331a676d225204600642cc4cc98a2219d46c84cc79c06373471483e3195531ae1f18d0a977713548064bb3841613ca243c4e7090d2e66599853904352d8650e847495d332c468e82e31ba52b5e18a85ff09a52af67068e1f07f6311a557cd611a9e0fec6134a839bbe30d41fd8dda905311c441449c582a6271230ac46f0c291fde00f87f68617007c1854a819e662eca29ac5350c7128860e28ec8873b0a5c1ce47d18baa1f421f1c03507c51ff600f87fc84931bb412447f3a23e1fca385c4d70e151d6e00f875a837317ec0dc4a0f86fa2a0a4ffc1531501208e17e8822938700dc8804737887e407232bc1510e6d0d46301835080e3195c03848f98912135c1f7801d09b211a2479c5910b16238600f84f2846f07d411b4009870a00223f5c6b520151f5e0bc8f048e0f1ad44e1432186f60c82112c2250e0d1f2e0f387d6864f0c9c3e547dd803e1f723eacca31bb6343452d8dea8c8b10b459944eb94263bda269c593003e1fa43c3853a889f453c77b444d81ea0732208c0a11412008c12bc1790c8904c64bd8335133d022e5748cc680ef17ec0984013889e004c0a9808b1caa01dc5b0801f00e6005c12b858d0b2609fc693901f065a2ccc814808d1731095e009815300ee2d842f18af5207e0cb429781650da107fe6f784111be5075e0eb8c6a80ef113c03b85e30116079c0398013003a04ac72a815303b20f0c1bd8725018a04bc16285530f0e242c258849f158904260848c45202a30fa084c1091c061014713410988061004705410584ae0a0a03bc1e700260dec0458e55018602f40ab8077089a484c074915709a63f9a03bc0130116395405e81e70186055c2c9858d1a4e0dec082903300ee3f1a082c08b0026395452580bd03ce030c0ab85930b1a349c18a810900e6041400b854d0fa904261bd85dd0bae07fc73f410580260c540ec808b1caa02f40f380c316c203142c9858d1a4e165403986f3002e0b1416092230faa3f843c3853b020a480c6cb83ad16a901de0f38109020a014403b81cc86db26841b688a4871b18a40719166848f0c9c3f5407782561f1a009c0770ab201dc0098fca80ef01dc0458595048e0e3402b424781162384123807711e60f0c7c780c3017a03142ca86bb157a004c227854d1a520f341db890b0e3e41742d9914f22e613ac279802300e212a46f248f38116113c84f48e197760f34123c08b048e01de2278013155e01da322c01f0c8a0d62275c4eb119331a456243c79d1207321a3c12b03990b1e75e8ce508e63bd2085cad7080a283a041c8e111f223cc464834711f501de79f8ced010601dc045827f089e1bcc510407781163324085827f0de6007c1aa8359025601dc3e340839776022c145844f19da022c1408255003e1bcc4ff8357242e022c2c9900700ee020c01182c70fd21e1c1e348a191560cd44504ced811a022c72a80c5002618646cb84b11bed31ce78f828096a7229c4b2835f13110e36227838c944343041ac46a181363cf2047d18d12d1004e009808f2225191612b8b5306ad023e3228013011e113c0ec86a10116164c0618559047a3c5c51045278a4e2562635cee31d7a0fec6384bdd9cc631ca5afc4e70ae62cf67ab86aa91ff2cb47d18fb28c8b2eec047c08f0027022c009801f0682113c3ec42478b2a3cfa103c0a904c9004e47f808b002603dc2278e55011a091c59b854d18c603143228341078612c41698a3b167a0a0c78f8afb16be081a59ec58d0bb217545ee4a3b97a2363c10e8d1a91ff007c0ec81650d42022c07b844f1caa40c41238d731e7e1bcc03980c52186292c0739175095a3ed4107834109c22ebc16984630c4223fa456c12914751ea662d8eb287e72aec59e809a83631acc0d884c883af075c3d48c6a840f19b45f9408b889e022c0468aa92061022e227808a822b1aec0fa809503c6081a045c08b03ea02540ec83f3022a08cc11a833d1fce43042f186f301ce2c5c9158a16822b022c456808b0bc6191408a83d687e707d404a8051218229e208ac08d18c607646b98e55022a1aec2f186f321863f6a08ad213022a1a8475390168117022c2ac83f281170fcc045823c87e70fcc00988b497db06042544bb39f0624d2271c36709c52c4e16d81d914f22a0c10943f387e62c4c2278aaf9de640c21f9cb1304320fcc456c52f0c891b460fa809503b24304456464583b2113c8be903087e72abc1bd815303b23954512808d089e4304589854d1ae6091c35083f30d461a742d9914f065a3d0c25181e70f0e0b141e1893d095217b21f9caaf02a60764046844f16260cec35080130c8a2bd42f2832d0d76208c1e1846718ea2d041f94645811a113c8608b1303b239545578fd30d42004c50d85d90a9a0cec1bd8c751246007c3688f1b159a343c3228d84955f2ecc7e9844f162614f410c801306820e3455741318bf204c2557c9331a6e24844878933155e24aa5d9c21917660d025eec01f1e7a13ca5d9cb130a9a023434085d90baa)) (q (ReplayFast.packedGroup 6 0x17865548a710396004c5928f251bd2376c22483f90d6508964508890826304c44724221803e08946c185910b1614242f081cb18be2fdc009801f044a360c2c8858b0a1216542f08a2b039609042428a6718e210cc22485d71e3e3e6c11088c698e31aec00f86f321b23c625fbc01f044a360c2c8858b0a1217840e58bf718bf090402b4bf78396090411286bb03962fdc2248f5897ef08946c1859509521784009801f0b22162c28484851456072c5ae8f7d20c608846674b5d94d6340478f818123360aec32f45e1839609042f04af3808e14845fb45e1844a28ac57985e10b2a004c61a879fa07622d22f0ca2b199a0ecc2f08b5d050d17860e582250d7617842db8a2b0f3d30b644880b310792bce0e58b24844b31c474d81cb048228ac00985c7107a224405984b118be30b463c8b7715e613ec146822498e33a6c0e582411456004c41e88eb1122110c05984b118e1312e45a8c4b0962310274dc1cb172130be2248f808163074c0584a2b8026360c85e81cb1b062e440578013048230bc13f8f3711e22244475883d039e110c51587a49b072aa40e582411722178c7928af294571ddc2d18a2a95e7004c2198449118d29c60e585e294572314837883c83970f240e5433386662592510c6b715e623de35b863c8fbb3a6c402461b8b0e186a3ecc74b0cf91b2e35d87dd0bc909b661b8df301f22f1a0e5c2390d9609b43ec805703951f6600f90330c6a14ac3f48af4839709b413381ca8a13349c81941cb832234346ed8bc51b06072c025426d8a121b2c11c801f0212142c66680571dee09b481945098026033c0ea86cb04723e7c73780571a1a376c5e28d83145614243d185d50bb228847d946cb803e1b2c3ec88f714551b2e50186cb021217642a68a71060d1b2e5018013019e27fc51585d50a1617641838a231eae28f4365878c945708e40c88aa900260edc515883f1bc2383c7138d1719562f34024916ca09b410c4734f8586f23ad48264f07801e0b3a74dc0c7017e36063a48f9e999f20fc4634a5d814a297255acccf1a7a3a2c09f8e9a905318ec27c882894e3175451188f3210529b63c385e49183107c0e64847a12622d241dcf0707a21a12415cbcd1a2e38945368e028f3f2c9412080130b8e376c5e28d831bce30d46ee84fb004e2c1c112828d07f602d446044e3908620ac42384e3107509be8a08f850a7d09b62b48d26844309b43cf826f04411ace47888eb0d6620f44628a7111c5088655a822d04423602849d09511e1312e05a80b9105d2d766258b5d08923c7a460c8c1115e22f441b9093116d0fa687c8a6b07d142561b588ce86c3233c46f836111e1424e35b8a709f2706f402f4bf79f261512463c8eb112220f45fb80b301b7130c7868123220e036c4635089944a032a843c5fd08c5420e5119170a10316e43f9483f907e487c4215075887a25d2126c24d03dd121624288b4906302e405a8830a0db08dc54c5061824e0b32481c9e71cad148e46588f50a46240a82cd05916e12b265648914a0b3314c1158c1ea0af2e4c58d8bc8a0ab10bc0789028a0a3345c5e682271bc11e0e3c18de0a08b2744279503d8b56238a81dc0b9016a20aa617c013019d09b6136822d044230ba817c52f241140ae35587fb0c7101a601680689cfb049c1684183869a060a441c883166519163228fb097c339f45f0822b1a65409653c9028a03f16b48e1501d824e0b3a637c44518dd405e17a82df1a55405634f8428a00f401c7474ebb8eaa46bc168436d86da257a2cdc4e70b350d9e45289a106ce261a33fcfd70cfd209e8ed88270f2535364c483611361096600f82590046055c3eb4bbd85ee468a56ecadd1a79270622289c090cf2ef4221843510cd2ef6910886e843f2ef46a6404589fa087c2908044854f170415382531a4e3aea274ca3d09d12646434899113350fae0bf83eaa02725f44d489a30dea2622806c441086e25c2805c5071e012bbe3608aee9ca33bb46e18ee3024239423b0c1270ec1401e62f818b19ad3ffe15c91ac9ffb19d43378e529ff745a435e8a3c836706ec0d9482789b2209a7fac17f09453fa66f982f51a2d25e64bc8c80927710d449d43478046049e09383469c9332946f68dfd07c63722456c9f909ce392224bc49711593eee8bf85fb0ae304ac0938fbb05950fbe2b883ee98730bd461c4fd39c0e38d42028c409f973c7c2784c3985c63722278cc3909e13f1e6878ec793ce37b23d3c7a71d8d3ece6868ca305c6371a7c3d07f144515c62b685709f0720e446c844711ad23ee7c18e30908323ec47e84471081367e1338d9e9f0712245a04f518912119279fd177088611044224f3399560b8c6e6497985f234824b9c979086a25ca585cb0b195520464088d1c9e0b2d0423387468aef15dc8b44ec99c06345c7148a5b1955387688c828093bb27746874c45885610a487b81b503860d2261eccab05f638a2408ccb105f638ea3a3c74710210ff61fe8c3d1c3a311261ec40307ea30f21fecc3f1c2e0ff47134e1d87ee38723d3c7a71dfd394e1bd8e529d4f3a74638818b19c93a3660e8d1107f63452731c57504ca466c4f74c399872421c6224c3987f230e2730d23721ed06b635a81ac9cab0f2c0844c3987fa30e2513c34d144e0b425d9c2531765390e8018f870d09387e59690f71e3d377e0ba82069b6f) (ReplayFast.packedGroup 6 0x204e66a88e48fcb0a0400f816914ee1f9405f80c7060a204c1e7853900ba1fd415f80229027424400f8a7708a2400c4094a778cde19d430e8cd890270c1438b9145140a455c19f89c08fcb05a4140801f04ce45543f283cf0a72122c3fa90030c3a3afa3f2c45120061696791833b041d122e7628b3282d30a040b480c504ce15e424585a503c215dc901823d0fca239464b84148fcb400c14f909b01de3ed22d2c48b04ce165c2c7801f047a480c1a08d271026206a245c28102d203143f281e1090e15dc35e848b0b4a0f3a245c451200629dc228900303aa07d404a874712ae257c0c984a7168229e4245903b04251f961408169018a099c2cb87e495430c5455049579c62257a3f2c7e5079e14e42d2c05d0b491f9684883b308a2400c3f2867b0c4e27242fc9095195e22646dd895e91330b7c61c8d0a8fcb07540fa80950fca0cf4550874712be38c40c986730cf23a023f2c1f5012a0d0418a874712be38c40c986730cf241b20b4c1690fca08f490184b10aee23947ac8bf68fcb099c140816902c615dc2588f59096207d404a848703c21f9459b8fb1079e041c6a48b568fcb45548418217067a084a2d2cb9904363caa0b4c58f0b2e05a411e920302ba007c1a08d27065a2e444e48533968223920b4c1f5050202bc04d816302ba425c2cb801f04ce0cbc29985a5067a457c1e784330fca03dc59b81071cfe05a432788990552294c093906105923f5c3e3907f1b8a01043568ceb133613043ba87290f5e22943e28cbb12d20c3c4ab4cbb93323eb44cf48999f8a15e43a385ac8fcb02bc04d915514fe449c10b84e10a6e0f743138f97146a1d1c1d08a468b4b34041a08433062a3f145a985a522f1193e33a8f870c4d16b65a9889903a222722d2c5790b5914ce057809b144a165c00f90031f620f3c21984510186408c0738a0f0d3a14cc2e085a50cae1f1c3f2864f02fe095c094867b16a645e45b387710ece46044c38fc315ff0b7417a8cba8b4b165c00f90230b8216942bc83411b062d4c57f9178a137400c5718450a12f0a0400f9097017a030c3a4858f0b2e099c84d823d24060d04693832d102727245c8881311c9426e84b8b3704ce3ec484a4ceb89f62e0c277821e96af33ac5ab50959a1e2f1c0159094a12f425c14044b39a1e37e45e38def0966290284bca7f22aa165c00f80af04ce026c0ae8163144a008c01290972135427e11e833d22bd426e6878df31bda329452d8dfd13ea272461c5097876642566878df9178e481c6f75083a006114443e8df28b5b2bfc80485ad2105424e31988e6a10725442a088c4930f257c4c3835f1149411e5f28a66a07708f419e8b16a033349c40d4fd993ce381a7c0c42b085203c47434f7d867a285a7b1d15f079d113653c831b0899336e5cc8f628c9f193c83c8fdf095121f666d887c9ec71d6c270821a9eb30db429383530741181e3fa874b0c0d3c86264889111521fac4554ec58672457a761c20104793afe22889951d913ade86d84509c97392c5a94eada032388a751c1bd036a065a74dcd171c4a08ac5e64e8f8e463c7266acd1b1c6608ac5e84bdd8f9a41025b6c0a714251dae16f8c8a8a4f149c5ee876a93832ccc1078b6d00aa10c2293c5270ed521fe66a89e7191521f64e0887d086e21fa401c443232d03b607688029d173f147c581790371392e22091789b7f3af44f38d689b070b0c7e24d019f6e20924a5c1270ea922668bc8b53238616b44a3894b06be226240dc81b068133ae7518cd108de3a3a5f2cbe514e52f8e2318f9717c62e5266cc2370fe9230624888c0999f12c44c190a0992f204c5c887469027325c27d8b83043e011c4094c71992e13ec5c191f7043d198633986010cc114ee3fa869f0a7531be3d18c96929327447d3489f955e2d5c17a89e719ad06b64b4889f10ba25240d6897698bf3a2c4f38d3c97ff194c7ec8f210936055c0bf828914252f660bd850709fa3b321b3c36716ad2efe00b86ea96af3fc46a089e71d1d04866068bd917d62efc0908bfe9343392c6df8ec302423ada2a7c54f13410d4e5358aa506aa0d4c3008b5697ef3ab46684bdb8a8217325e0c5411ec51fae2a087ea977b294c1d04b91954a29ac7974b2584223a0c1a88236882b3e0c46c88d71072230c2d6841495bb02cc07e4ac9954a26fc7974a9f8ff61fd2538c569208d15c62b882cc94a72a7c8a243c78ad2107c1e34a479292227c4bb897502de2172515caa514a611a217cc2f915b927d66378ebe85f32ef46b682f9191527b65b5822d1851231e56488b491430ad47ee869b06a9185e0fa8095032a064c53c8615832a064c52345e1844e08b46ba44fb97823b14675846d19b112162b9834f13da1d52110c65b0945072e00f82210fba072a120c61723c625a20e5c1cb003e090424284fb0b22162c2848c5f0442090427d81d51552280c0e58b91047e3eac252867b145227d447244fb8442075473784850396317c0e5822104821aec11f8b91140607545548f6511ca28a46cc4485848208847d58c550482072c5ed424184423eac24284fb0442280c0ea8aa91cde072c5918a011a9209045a0813089f7280c11081d5155212140c281cb1646379c6ed8ca309f618546a48de2890b072c1208485100a0882242c22103aa2aa473785e1090a015c2538a7108922d74792913123a1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec6938f8d0a523ff451a83c91d9228ec79f4121872601d409080af14fe142c7d3852913aa14ac168830501362ca21efc3c900e904861c9807504ce0a0409083c79f1a3e9c1d3852d188a21f4764867b03ad048622883b50502142c7c68529074e43440908430874f31f45964393867a01d41e382d3003e15443fa821904ce0e9c53f82c90e8e19ec2fc83c90726392c6fb43a780ea08d414083a7086621f48688b2d076e31121d3c075078e0e9c00f85510fea0864285826707920be44e485f907270e4c7998fc2874f0a0416982350b1e19ec25483df10fa43441d38f550e8d0f7e14082d3046a0be43a384511eaa43441d343c780ea0cfc4fa801f0aa21fd411a821904ce0f7c13f83c70cf617e420e909b1b7e339491d8ebc883b36ec52343c793ea0f1a1efc33f00ea27d411a828107be388c22890d1165a299a1efc075067e27d4133867b078f0f2476443a7965a081c24e43a5a4060c543a34361907221843f58360872721fc80b8c5e86c320b4908885e86a7236c6bb8e3686930af4314434794861302152cf7105490aee1158b7f05c62f0a15acc371bda0fec6f8408384fe00fc0414249849241ca086d00313de1a12052c02d006a2df203ac26700ea09fc2b5810d01ee3acc54d8b09056a410450780a501d218a415d916903c246cc5899203199e239435e880b210e31c215dc07504fe043454d8b09141e4104052862901ca0ad40f28f99007e2f743e582bb06810bde78f8a66856b0ad403a823d04fe04345848a9b1d6607840ec8a0f1ef90ad603a810d047a09fc089844b15c20ad478f859704322a6c7598267067e193c8208163067a42840528a170c5214dc7cc8a3514ea0e84452900713ce2aba15ac27f175905a6216887c821b0bdc1e78347021a01d42b585310b8a108c0b4410d856a01d41a38299240608f42e183df021a15ac13391691d910d1e086807504fe0d241a38b2d13de333c405434985ee043403a8251068e0df41e7848713de3c7c48283a501e60d4c2d786bd06921aaa1a9c90506fa080435e834920550bde03a8347167e11444f7841f05ee0ad603a834722a204342b59169015a1e4c13f8267049e241415a8a8908a2103c1828ccf096633541b042b580ea0d1c228841f0ad609fc15a43498932272a1a3c10d00ea09fc6678a6683933444704822b1791043608683cf00ea15ac13f81e5068e2cfc78f8425074a07221a3c10d00ea05a613f8ef6821b01d42b5827f03ca11440868169167e27bc1f3841f056a0d040ae8163139600fc460849503020f1c5ff82090c510ad64f78b3f03ca08f415a82f7965a06044e542b5840607264e5803f1d1105a6086807504fe05a489b8a6682d311441d9810d02d21084342840f00ea09fc1338579056a12cc0e49203082a2af417b8e8c839316fc4e0831503910ad603a8451076604340b4859703ca1a7c21085bf0d0a08f4354869d0d2a072455082c3069a058c74041c98d521a8c2cb81e50c0e05740b189cb069206048e341698d0a165c03a827f04ce10c40de81c9014a03c4314865506ae27240b48341007e1f2a0b4c65506ae086411e8a75207619e44ab83a1113d0436228859700ea09fc0f2810d14ee1874868869f02423adc15a83e713dd043622880750ad609fc2bc810d13de0f9c20f8169056b2cfc5968e63069a272a0b4c41d08a227bc20f833f167e10cc1979039067605740b18801060a2304233894b07421ab464d88691336074c790410d876611442cb856b04fe1a1419f810d240623940908eb70b7e0c147a18b40824307940de80a50c523e6415d803f01d904361d984510d0a0cec4e0408383ea02540f28297040609441a340758502020c15a80c500ea08f490184b111ca1b241d08bf706a6365a03ac08305020ad406280c302d20e9c0f083b3020e043403a8121067e084203ac1f5012a121c0f090230fee1a7418287170ec2016403a84b1177a204a15ac08304ce0e4c15a9203047a3cfc3648ec8856b0a041c99203047a020c0b482670766114420784b30d92007c18282b50a772c9447242b5856a0c5c15b8d970512122e05f80c700450e4e041816905020e4c1d3c3cf0a72086c245439383ea02540f0845120061af409086c9042e0c1400a801700aa45544138ebb1d6e1a7487c412183ea025418e8ffb0e2d020e0b48281003e02bc2cb858f0fca08f4901853b15c6006404d8083079e048433786750c3a3ff48154121850205a43f2823d240614ec5718083079e03dc13383050242294c63888e48243007c7ff82b70fea0e9c3e34083815e026c07b82d3003e099c1d9844b020e04345258a9f060a3f148d6867b0cde2f8c5ca8b570242268403780830daa3f0c1c98d2c953f030c05e81271f3a1f1a29dc2810fca480c11e8169003e02bc1338f3f192e14ec1e7809b1d9219bc33a861d153d14ee06380bf240608f400f83b308a214ec4728b250cf61d2414487ed2471325e14087e5047a480c79f8169003e02bc1339155192e0f3c04d8cbb1d9219bc33a8fda9977099c1d187f50c3a3b2264bc28114fe1f9411e920302d20ecc228853b11ca2c9433d861d1f2e36ea592c30514a62d0229dc58f0b2e007c7ff8d270a751f962cb81690502007c13381f5012a29dc3f280f719da122c1e78107021a0c1438b81270f8e01045298ceb067e07d404a8b250cf2) (ReplayFast.packedGroup 6 0x16664ac8fed12290c5e18c831706f612a433c8a350b3221845c88a6b059e407400e812b093a109c1f6487f98fa0982430c37b05362d9480e429b8536391242cc41f10c2077450f859f21862294663885910fd240e0ac808715bd21fe87581851c9221fc7334859815e167c0ea90c30136278c0ee8a1f059a0b3c0a990910caa05d451b8adf1436066c07980870cf22162460c1d50e8e0bb416682cf062e0c648488175146e286c0cd829b146922960ea80911136227c16690eb1f2e2814298c53112bd227e19e8e6e91371d1c176833d059921fe7188b41094a11a242ac87f0882110c42a487f90a611144a14861883e075450f8ea30366428484e8a3702e60b3c534874708ea245242fc4df0c71107e0d68307083d1fae87182090d46091a185c07b0615107e0d6841f05da27d43f5485988a23f6a3f5c01f0fba0f143f5482d877a3782413cda924591fb60e9885a8fd7099c3f643b5876a10c220fc1ad05da107c3f591d7035a0c1c4b4881f896236d23f5c1ad060e107c1768597035a099c4fa88cf0fd60f143f6c3cb1d911fae30c8fb703211f964818d2e8f9f0f0c1e282428ec30bbc17482f119a5107e04881ad0ec2099c12183c907860bb420f479388a221f46f04761835a0c1a2e5c6b50b951c2e6ec8deb186a328c6ed847315e1181e1e58eea8c0b049c1644249878209222e2cb75061a30122dfc00f237916661bd8319147912f669e8be71d4212f46cd4555a026266a1ecc3d91c4113b62768cf0890f21f417c41ad80ea0f0c0d6440d831e1a144e0436d86da09b44344249877e08f2119c23504660cf4216909f04910d262168b331f010926214842b00aa449a0f0cc411c66346c5e889bd1c2506b603a85131e2e00ec0d6824906760d240f092031e7e01d446783bd05f1078603a85131e2e0cec1bd800f001a002c86185af04260c5474384e103c21d1c51a8f97081a14ac523434980ea144c78b803b04920cec0d6801f04ce0d24901870b21a23cfc2128451159218aa1a4c0750a263c5c19d837b0016430c2d783150e8e0a042b582990b3228d40cf8c9b1139092603a8513218638740d6834100ea144c78b803b001e003400590c304ce0c1412485a50692480c7cb83bd1e7e18aa124c51304ce092478b800b001e0c1416884e1042a434401d9203228a0ef441f862a835b01d42898f170076003c005823d03ea06b419f833d0aaa46848cf859903c2121c2b3856b042e3e5c78e8953094e182a2aac5131e2e003c86181d51fca0b2404a8267097e3a8c3a38a2913ea0ef4315440da1d618a20d6c0750a26430c197833f067a38742898f17007608f40fa8095001e002c2bc840d224e085c2708537059a3e5c51a87470a5606b2206c5131e2e00ec206823c86eb3b8c6b48dc31dea0dd4672440d877a07d42898f170076003c86183910af20a0412782c90e8e25a41d689f51a0a103474f826d1d2634f41488be6881b2d4c4b084c10eea1dcc394874d220a103444d80b310b114c64ac896312aa1bd44b0452d97a203e4620452b9c5632bc2388e3689d30a5c10744bd8a0e1e8a259c2030f9d0eae1d58b4883ff07fc2594499986e10046f64425a0320d02211c3dd09c21baa0bdcbd902f6355427c8d5080eb059403a442181da10ba20fc9f51d910f7e2378d18878f32ac71083a788de380a1c9cc811132343a1c6c379059108860bf822084f738246588e3b097a374a0bec3790d02365a090cd211b2a08745eb407582fa01d409080af0d7a475c19e809b04f50b1e7ec8d1a853f207c1654289965a311213dc4871eae13a20bec07502423642097c66f1afd0486097812101ee01d4285826702fa3e347d385290a5a0f24631904f04f619bc33a8d7e84f728ec0698f751b4d05f633c8673024204bc03a83c918c62522097c12100ea08d40be812f0dda09fc7c581bb218205e43e383b522e505f6090817d04f603141c6417d80ea08d4090858f04ce1544097827f15c6007c3fa817d07920edc860905d18c645cc3e38fc10aaa17145a78219067e0a244ca8dbe85132fdc1d091790c0a1d1c80682c682fb01d42a8812f003e1fd4285874b046a048406180bd07920edc82e917309522cdc7ef412f80ea3084090c12f0242195487c827f214504be03a812f1f4e14ac4ea850b0a520edc1e48121003e05f4144829f149617b214fd015085e16ec5604289815e026c51a417d80ea04bc1e48267078e0a02097c12100ea142c1338235079204bc05780c702fa0cfc0b1815d01360a2443e864f1d910a2600f82890fda066c33d8ec913ea1d1c7978b411006266a0bec121025e09fc03a83c9046a099c801829f10fa06f40da819b0cf63b22097c075079208d414083a71ded0486097812100ea142c29483790caa3e9c4e886750a5628d4296826707be3ab475f827f20e210ba097c3df00ea08d410c81210caa007c2c7850b04ce15443fa812f072609fc7458f8b06aa29ac0de817d1e86476c1db842b095221f41d08dbe872701d4285801f024208d42a8865504ae0f7c133828104aa0edc0ae8ead007e19ec0118ebf01e2017a097cd2705863092090c39300ea0484097441d95761a044f38a54825f007c2c7850b1f1a3e9c29489d5068214ac7fe837b138a206c51a801d14fe04bc31483a121a22394228887d18e904861c9801f0b1e01d428582670242)) (q (ReplayFast.packedGroup 6 0x324c05786a084db12c4567415582ca09b40aa86f301060bf4169858d0a22099c00f914906a6067c4c2827f017e430c8ed83cf1732480c91c81bd20b620fc7288ab486a71bcc253898312a608842db85e721421a644e5815d018e1da4076426d82aa020c28885dd0bae0ef43108fd50d4206fc0bec0af2141055604182fd02fa466c256826d0de60d5413f815519aa20f2136c08302fa0de400f868f1f121fa20bec0830a22099c0be833b096245247c483532406365c41e826d21862d5a1a9c18f042a0f3c0058f1682fb020c28885dd0bae12c47ea817d161908866348c728107020c2ca812a810708840418165060d0af65398a6684ab365c6fb422181060c140958579003e08842ac854d0bb617641e185d50fd23cf415e86a10d0202bc58184e28443020c18383050256164c13383530676119c12a84b104420af41b390c31e2e0eb41de908b0016485c2d284d286cf0e844094221860a0c1c2bc822121863c5c1de800b0b7e138c27086eb24050956041830502560d4c233830702ba0cec2c981d51606430c13f825508920d9c5ae84a7219d0956057809b0de60f3c42c8cdb04a90d9e0958083060e007c1a98b03218602bc04d81d5060a119c19d82d30b8e099c21985dd0bae17fc4a587e901aa14641b382b510d2266c0e990e509850d9e0bd88e51706087c27d802b13ed0d4e7918082844312c41d0836683ff149c5aa41558a5a388a041c0830256164c0aa90c31e2e0f141d683bd0786003c667819f03fe0d041b682210e8e0d4c2958ff108ca202c2934221a42e15e418a920309a60b0c27141ff85da18641a94155810604ac2c6859302aa0594133801f159a119c78580570fa9055600f812b0b26163404181ff0682349c1bd81550a9a1e343f486030cb618043a384a70435055600f812b0b26163404181ff02c60d04693815d02aa1bcc1e783f304fe08821f9c34106f60a045cc8cdb1036480c233825509620fca12ac25507e70e8447242559306129c43d804321ba185210dc3a112bd07fe09581cb03ea02540aa80830b1a164c00f81ff0a9a17641db85d50fd217fc785805723ca40bc5308f9b04fe2a0a0ffc1cb0af20f3c53b8619031e2e6429c85b91ee240e4203827f09c50556041812b0b1a164c00f85dd0bae176c22483b303fe0d041bd8d271ca62b5c212837b02ba058c23087471606031c13f80e112be05540cd83a1037a125a0aac37b130621ec30b866102aa1c8a0ffc12b0bb6020c1768619119d020e0418091025615642c982670436430c78b83ad04860a04006800f067a333c0ff85b704aa205a0ffcb0306da333c78f852b08ca174c29381fe84ab0a0453084290c5230644f7421b810602440958559079e090c19e825504fe223410d888484ab02440418221999e2c0c718836c810704ac22485d70bba02442ac83bd15e20cf40b18221010602bc53f809b15aa1182041c4b1047a0a0478f83f308c2020c5508ad504aa32e4770446189621d1c4af8bf70742149c8cd9086844305740b1833d0b1a36a41f68b03015e026c11e8221033606f40ba81771452293c1d0874712bd0886063827f0b26007c4c184a70c2e29e41028e8f0fd211841104b03999e067a578c12b15c70244842435386a625a2271c4e31b2e09b21f1c3e31c6d2b365a082ed12bd2b2614b8c5c958339ec75382248abb15741834abd97c22af4604822917412af611682271ad52abe2f08c1304522e9254fc3a31ac129de1e78b330395294e6688d4105c6391a466c6d7000e01b2397ced5180e35a43978ef08d4f0dec46642698b161a9a001c2690005291e0f18a7687d33c7c1f44a278152289a521c01f1a85107e20f8acc938b03c485c44e980aa13a2330c5670cc109e67878278873b06f41ce429b8ade0a6a4e0c1e5193d10460f28410937b078c5a349a18d263a624cac1e316b50e7e1c1839e8da30b6c368498f8ade2d7a466c6bb1e351a9e0f186a683cf079c58147ff83ce2eaa376c6ed0ffd000e16e8002905b300c475465f8302197a2cdcf190bc510ee2cd8dad0d7a32b21f0c3e1105a10ea463c50b114b154427948a39b6243e2446c551079e14e411e43e39c0e32bc1f18dd0910b3d8c11e4859879e063c901485185222faa416c44711091c2e1af88b2890b0da41ae88a2883f0d741b5898e8383229c1b4892e8257121420f812b0382331c183830502ca119c38585132186287423a88550c551c2e1e78b411ede16b690188e4890b11441d983cb077a107c09581c1198e2eec18383050676058c2338b4111ca1a049018211042a400c721834d14f107060e0812a86c711d445a43618166214218bc1dd019e42441684275890a1aaa135c88d11620d8c466412b883e04ac66388590af209ac13a42b589f6087c1158b8284eb27d44b480cf1a0a09d44678361122a0ad405a8d2902ca30741158b6e856b20b43854275918e34a431d8d211bfa09d4623426b8e8e0bb4233816302ca331c50f859f06820c5490183170a562392095c41f10b204ac4fa8915019e0ad428983bd143a09aa15ac41f143e216409589f5019e15e44af8b411c62119c23189d3168a466c15a84510766390c2d64487843e31bc5c1412b85da058c19e8a1f0b3e1d1c243889b10c204ac89f88a5120b03cc4e548a58ad6418c722906120c9218616682cb02563e2a243c451090d) (ReplayFast.packedGroup 6 0x8f21c6c38d15a90ea635d8673226e07d411b809511e617f42ff83878e8e0d121c0c917121a246c3a9891284b3033c533423380fa0f5c01f855904b21a642ee83cf070e08f402e83a90702427c11990cb14e212548884387807e01f41e7869907ae260c1c0c23d00ba0ea4482909e83bf077c7034259807e156412c83cf0bce16e484f42598766175c03e803f102e2c8c1eb85590b8e08641c190e1047a07d404a833d070218e4355825914ce033c0ee818507ba0f8a12cc4a712220a7c5a0825912bd0e0e19f803e87033e6c2b4915907d90d561aa8d11194e1e3c6e543558ef60d5469041df8ef6346a04cc3870ef62e4c68e8c811a26345468c8d07005a1dbc024811f03be026212cc17b0ebe1dfc65b88870e7228fa0afcf05119d04364b6907510b900fe1c183810cf600fc12c815e807f096403e8cc7021a0f3c1c1851104b227240ae838100fa007c1f98627068200fc2fa832c87e719ec30e8bbb201e17b21ddca1f0c4d0e0e12c812a8703092412cc10d003e096428883810d4616e42ea87870bf605941e783831666206a1c1c259070201f42b28511003e1f842d0438184b2043403e801f07060e042888b230c450e0e12c810d07061aec30e85e70a9a23ca1c1c25900fa0c7e28882a59646188212cc16500fa043412c85b70baa0f3c152918484b30c7c12c810d003e0e0635d85e70a9a1a9c1a0431f82ca0c7c2a685d504b2007c35385910d7601f41f9431f84b21aec0868382854b00544f1844e84b3059412c83b70a9a0a94086807d003e0d041c0831f07750e061bd85d50bb2142c18a83810e8e13cc2fe83459682257a12cc2a5021a01f41e79217068200fc901881b108e119c6c28d0f178e37b45a08344807f0c54599805d0c8a2e6444182592336455c01f42a580fa0a94285854d0bb2175419d83f3803e0c1423383f3227e2d0455b8a9d08390fce79e863916c50a96086833b079e063c03e83d707061a5415283bb06762c0c50d88590a750eee06784b11d590e0e1e7807d0bce16dc8c2801513c613aa18fc37b0baa176403e8f090ad615a451e8f3708520c7c77b85ed13c618521c0c1f5012a15ac51e831d205d0d7604e80f4857b31e45bb822b184d057e03e8a1f00fa007c5dd838102be02bc04d8902849301f42cf421b86d20d74447410d87660f2c1e4807d049202bc06781dd13c6086c2cf8bbb143e11447cb809b140a0434109920311ca2d042888cc90c4e0cec31c421b8492112452585d70bba01f40ee80cf015e0f2c1e4801f02c6026c75a8383043619ec13492031b76239210dc5910b1602bc04d8eb5057a0d043538d2709c228d4460821a857b05ec75a82d306763cf418282bd1fae08dc901848711c90e0e59183d707760e0c2888fd487070af41c143bb82ea3e148d443839d6a1cac3a3895f056a233a15ec33b060a18e43aa89e9219d092615e824900fa287c5dd801f025619ec1c0d00f14cd0af612483cb079211242eb807d07020af41a0438180fa0af41c0867b0cde18745f1904687030c142338b4111ca24a4340920308ea0e741c042bd8b22162c35d801f06f6349c7298c4f0ca60af21c0c6bb060a3cf44798537046e09d47eb801705450df645788b3116e1d4c45d424980fa09242cf43558ef631ac640424987960f2403e84490bae333c1248f9b14cd092612486b307a2299a124c3d72406084c00a8a1314cd05561c083831d5d052e7128d1704523782041c439088625c203ec267003e020c28881550cf6165403e837d029609241f986270bf217ec5a785c317ca0244228887d0472390414c8e511d39092600f808302aa052c288807d04920df42ca83550c4e015c5a785c30f250d5600f808302aa052c288807d0492165433d8a470c3a4344521875b08a221f40de827f24722b020a5c07d06fa020c0aa85950cf614441aa833f0c4e2d3c2e1814a86ab007c041815500fa0eec1aa83408777163c2ca80750a223ff4693815313923cec1bc4355810605542ca807d0cf6291c868814b88a204be43e8e2280fb007c0418155025e092433a866f0b1e165433d85110296024403e823907e6231c2a881f5042e02543278355079227121aac0150bf636dc8ed82810bee4552124c6750cde163c2888f0b0a1217ec66c414b82aa165409780830cea19bc33d85110af20eec12482d30296430c1e183bd078a0eb40f0424980ae189c6868dd90bf627546e38c5105ba10520a5c155010619d4337867b003e18743fa814b159e27420a5c155010619d433783bb0b2a04bc33d826718a23cfc0a582d307960bfc233835482970b4c68d8e071b1e2f4433487a2825f05542ca807501061444097833f067a272431390c31e2e0de4270800b001a36dc10b814b0c520924878864f20d63e62097c1550b2a01d4041858f0a22007c097833b1392189c78b842509c22792097c59500ea19d4337867b0a220d04169861d21863c5c3fa800d0076052c09787fb077a078203ec243047601f4203c237042d0fce2c78a470c3a231c11d43c1877a0eb421543bf9a2e37cc17a8caa82ab0554364808286f3430c140436d877e0f0412141e183c2388a1b3c3cd0395055604186250106152c0418155067e18921aac3c719190d4e3f6896482ab0554312808284db394c1a041558106007c0aa854d0bb217543f48a2306fa06fc0db826d104e))) (q (q (ReplayFast.packedGroup 6 0x1a20bcc15d050e39fc08380110186004c1de83c900ea0234791854703b22c1400b8179099e04a41f584a90d7e36ec4c342878022004c1de807503b22c1414342bb998a39dc2388e748547240430788da8533124c254406782f60ad4033821e85232cac11e422585320b1a0afcbd11c6613bc68d4011811a0042068cb4108ce0c0a04ccca51bea11bc6f640979dca090a008c09703b2476404b80110792186445a8363077a025c00980110792186408381d901ee2cdc1d9809905a6057c06881531f91057e6f38bc51a1a0a446ee40d1905a23b4112903d0f7502667378057119e02a47dd8fb2812f02640ec8097022e03a40728d8b18c6057400883630026034401e815f205207e645a849718e9057e41281c08133076404b8c6302ba0d8c068803d0132076408b80e901c6004400991cd198e0fb4562409986c6076404b8c6302ba034401e811701d203948608d8b0022004c04c833b1d06480c7da80d309be2eec722818881330d8c0ec809718c60574068803d013102a60af88e4813300441a081d9012e045c07480e502ba0f3c7da8fb122160fc490184670a65025e00883c906c6041c0ae80af03b20ef4444809b144a39fc04b81c101320cec151821509be098c0c084a919aa22d204cc88903f20f2445a8423122a2ba415d8392812f0d8c0ae80af077a026c73f81d9144a222400980110792041c04c833b059a0a8c10a80a909be098c0c084a9195e38cc68d8dd119aa0a6404b42cd85a60f2420e920311ca0a64254848d0302121c4f8918b23a10a6671884dd1b7502661b1815d015e0ef404d8e7f03b228941d9801300220f2408380f706820a6418a8099095212340c08485040a15846528ded08de13aa04cc341013213746dd881285330f2490188e5119e3c1426e8dbb231612a48e8818113e1070690188b48133070471883150b5900460ec801105324762008c3630132162405781d900260cf419f809b0532045c6c590c101d2155c0088497059a045489c86251392139c7c38e45243a19dc39e901115f63ccc29842cd81d2004c24b8ec8802302641b18589067a0cfc14c81d9022e362c2a8855721820574057809b144a004c00881152272139c72291d0802300440fc80e906b6391478f913109ce197c16684a903810d6e0748013070e0d6c25582c886b71d1c1ad84ad0b3237ca1c3c1c108ce127c2f64299879202620e0c74712ad0266121815d03b20d8c11e81f5012a289419f833d065e2c147d8809901ce362c50783bd03820a641c3439d95f62bfc35f4387812a02a41ce8747070e255c5f68a68873b02a426e8625134204b46578dbb1ba2381c09a8d1a870f1d1c295895f095212345a041c183b2362c21980e7070e24544909095038224cc5168928870f076400991d1022a287c2b88d49070d026611e81d9160a3ec40ae836303ea0254512833f067a0864009839d110a041c444821709be13841f88bbb163e31a42b88d490b063dcc5a0874701310e76598836383b22c240b38113073a0f240ec810f01d2039c07280e306c643b45069203116a0ef4227436382260e741e481d9021e039c07283a50e8a083c9018362874b044c1e4839d08ea076408780e701ca22d41d2920307e2084a1d2c341116a0e9448a439d82260f2412181d9021e163408983c9067a0e7411e458d8226181c08983c9077a0cfc19e81d9021e039c0728a9b002608f410b84df09c20fc45dd921d0496160c16588610956096435f45838e8e2452096c6770ce204b2033c067170515de32c8f7886e30dc479645658b0626b2135ce971d5221446a0421b84d6086c385888a8ac33a545f48d3f05223a92293d1730a4d152e7368689199514ee0fa80951cde3ebc50b4539955e2be21f8c4d507e102a60548127069a33da255c8211f1612aa296c0a9069a32fc80e452b8d061d1c12c8bf712bd149e85a8fe080d314ac82b80690a4d14ae65b8069110d149e82b8bb11a21140628085271d9a13fc765452789ee13e4767450985ea44ba12cca8104b113ae6528d0f1bda04d46e4406980d200b44fd425984b22452271c2f313e5136e87f8de889a7141436341158aee287c08a4485890a16621bdc37b154e049c0c144ada01a25ca001c5610005060e0548182894707c48ef900a892f299449d8942892b07340938a2688cb3ccc695876b1a7910ee7f98e05087511360b98e6510ee0fba1c0c4a31f263fd2196c9230701055e00f8157089a0cb20fbc1f7117911860678108889f3f2c12540db83a6036a143cfcb050d10961fc8ce2883b19a468884fd1c1110566c48d1c87e734743bd8e08877738343bd8d208753389426d8e0e80b719ec095403f807e024402d438d819e065456f42dd85ba32821c1c51107750d5610090d086731d1c1aa42599e923fba08acbbb0c72332202dc38d0a22016c08a807d0775016e00f803f071a0e0c30e805b111a403c33d85ec80b70e0c1c68115007e0ce430e867b0cde19d4288807d003e0ea42b5856908a2400c12c805b033e278c58b8f408753231c279823704790e3608a812a8707045412442339256248449686f5124908166528c391a1d045601f8559022a175c1e7823d00ba461208ac03f0ab208f41d4803f0ab208cc35d85e7070607d408a809504d2255c3a3838d0bfe293c00b88f30caa081458b43a9807e156411983830752) (ReplayFast.packedGroup 6 0x154c02185b309ce1aec0268b3d003e1d5c2ac854d0aa6010c6d0833b2165010e2ca86bb003e13cc6818179008609b20bfc71f205905f631c84630661011e023821d01d1055e0de817109c901360df817d0135010e0bc86bb1eca004c35186a90b721bfc7bd85b70682054c0ea828b015e064c06380bf10f6185430b8157009a005c02185fb15ce44e47c583cf048a10cc90180f501b6148a0bcc01f02f21aa42dc86ff0b6e16d40bf828b002606540c980c7017e2a640e5804d1a1105fe7bd85b30dfe16dc2dc801305060a2c8d28265032a064c87585fb2272090c11d804d06420a3a0bcc6bb211a3b042a98ec10d76007c2a6874b02fe394c0bc417f8d76007c760854d21661f620bcc6bb003e1f6443c80570afa0d9a0afc503049904b6677842519ad049e7188338806300c40158b6e822f136426a8bbf07b9045635d850d0cde162c2ea8b4f2089044e0a58de116160ea2087c3d30e6d041e2b481a4820717b45258eac81ef3c3407e40f5802620f2074c02b14dd039e33f8304809b013407a40e5877a00fa071cc0d061a2dda069c31d0421030e60e8b6f0456310a060c1cf0166063205ed04d11b901d62c3807480d701ac7c884d081771aac18e8b1681530ffc6884081814242fa03fc4d509b239e203ac585136901c60d98a310366278200cc937126900460468019002206fc85080af18c60ef404d4019803202340088075003e158c7cf40198026006403891cd002201d40628cc7079202340ec81171b1635cc59b8e45205247440fc407182ba00641e4808d002201d406280bb03b2004c2ab833f067a362c8608d73160a007c081893d003e1624038843b0d7a129c56288210912453c63d4071894a3db456287d100e101d672783c9003302340ec801900221ff40b3401980ea006403f8fe700220314060801301ce03a405490c31e2e135426b86d1010102a607480e701ca004c1e78fb51f62137c5dd8081a40639140698189038101fe0898075877a01d40838011018a02ec00c81d900260ecc0ae89cb146e21ec0b88177003e24f48b9807f05a628a466a8dbb03bd01fe0c2834104120c5418e825d07c632bc6fb8625199209c444c891480e3287c5dd8c308033090c19e8071002207640898d8b2182030444280191e2d01c622583bd00e2057419e833f00220764009807f022a2a540838e7f10f628dc7dd81771ed60e74298407f80220cf419f81d900ea041c73f8a3702ee18143a3853080eb2a5400840718022031454a404b8f3231b423a40199d5608f2008c08d0022318c00883bd011a1ea2008c01100960064038404b80960ef4727404b8032004402580718186023400f80bd0fcd012e72780110032007c046804b017a030c3f340679a0a242435c89068097012c22582f705020042025c4b10952004404681d9176e112c14582811536043c5b6858f01c6127413284671f31006600c83bd02ba012c046801100e2030c8618f1709ae019a038c08d1fee0062033d0c1018602f400f81d9141e073407287cd050609943eb87cb03ce0d0200cc019011a43040334069a1ae23ba033c01102ba076400c801300ea012c0e68067239a01fa033c15d03b207340728725002200640098075011a05e200cc0670026004403a815d051639fc034810703b2137404683b3003e030c22582831e3e0cec00c80110516041c1e4808d04ce076466a8224803312a425882990cee0e0400c861d046e18e4096406780d20cec169815d0022004c03a828b1cfe112c1418f1f020e030c00f83b3079210cc197808d03b203dc18282a908ce049c0c183510f8e126c1c08041096207d403385490d5a267c4cd84c10eea1ca4187897a80d3112c009801100ea0a0c78f815d051639fc08380c3234a007c1d983c908660cbc025808d04ce076407b834100d2182431283f109ba01c48478a110a4e0dec04080a9049e2d4c8bc8b670eea1ebc1ce896908d62582054c0f7042601040af408194a609aa034c0130792023403440719e3e12a414c838115c20c740964069868202a490183150e8e25a413d854112cd012e046806920622aa4046801100d2044c009804b00ea09fc1bc404b83b200440348b0502fe01c402580739e3e0a0a025c011011a086413380f7072219b457d806f0f72012a038c17f067e0cf41978011011a01a486081d91b16044c6b98081160a004c25484b10ca6007c03982910a7a08d42ab85510506095c78f8411093a01c44c784670c4e1ab43a384ad12d212f44b08b5322f218b4260829f9f7a1972148c391011a07646b99031160a3ed426f921d050f0e44562417f867e004403481d9160a004c0bf83c3050e0a0c78f8ebd16aa335c6a782f509590a1e034817f0aae0edc11a83c3067e0cf4008903101c602340ec811301022c1410c80130952007c14180731e3e01c414f8627196e15dc2568bef1a96368c7a5417f867a004404681d91b1635cc040817f05223c5a0bfc08d03b235cc8188b0502f33ed426f807fa43a2b12034c6070022151c1de83b303b20864133815d00d2039c03f8657141e05fc254822480d3004400983bd079201d4046815d0a8e0a1c0bc87c71aa6010473f8107018602f419e8f2303b22c1410c826701ee454c78f849500d209940c08a2909522bec1ce916f17e6303409f8b8880d3076407b84d709ce3524313889b00ce)) (q (ReplayFast.packedGroup 6 0x19e04a8dc080ab01541a78011014218947c4855d05a61434065827f0016462401c84b10c32019c127825480cf084c6c78e351a36026c5e84055812a0d3c05081e503aa031c3a48d810c4a0bfc2fd8a4522e201545048ddf03cd01560f280c701423604030874904fe0044057841900f602441dc85e3070a43dc06a805510fa314403388eb01f620f21a7c62501420d3c5228262869f025400880a1019e278c17f834f03aa433c06680391cde3e2424a8243042a2aa426e887f12b512568b8862509ce2b9429f40e9990232a46588b7f038a03a21cec09514ba09921b7cca51bb2343c177839c80330dbc00c439d9bea32946f6839d027e343a00cc019112d124e73d8ef50e5e18ec77844198e921062170c2df05c232d2247cd1d04ee38e2246c69b0e7d11e62b5801100fa168200ec00d003a04d21c4c61d0c3e13ca1c2c09503aa11e209ac4b30fe50446009855900fa445a056c67717a1028e05183f51c720ef401f83cb0c31028e05183bd1c11028e30880a31c7204d403e8389022238ec7198cb11022347401b8473070a02b420a8a5a870b15a48ed89f909020dc47164135814638e41c8803f0c31044604a8569132a041a051c0951a3a19a41c88611043210146218e3300b2028c549848f140e32c424084891c5a36f41c28e3b079618642d786ab0cee04d414e8dd305a6045c08841e7809e079a211c46716810b0616083408663025456f4261a1ee098419844018b6e43dc82a43b1811a0ec401f42d585d20b541758c8287f716540ef436190620d8444b43a987ea35ea179d1a5234e0a2a13cce251bc238a42718caa844700f456241c58a0613f471c41b784322834901413d875a385208cc21917963142085c2fb0845026e28187a2812b06dc56c809b225a295408c8ad309fa28bc0858ab3036e2b6453e8ab105c604f404a41b7812a295451782fb0a0e042c5598165027b1e8c4ef410b82162b4c08cc3c30135042e197809b038a06dc085912d02cd042e0858ab1145e451c56580950446148456c863b05e617bc238813c8217025413c810b02322b6213cc32f1405042e896809b81362aec0578a5504f2100456383cb021602541c389de8217316c1fd8abb02160ea403e43fb891a2b4c04d8abb07f61004561876d158d123662d810b157510ae076842a81eb03d442244879ea2007480d4371823e0dc2242c7211d2111ae00880e488bf134c1ca426da34209b40c3406b809201aa225c011007d0c6e18d8e8280e33a8c038431386261c7221dc6b50c1910d62708cf504290d9618a81b883b730a41fa8c7903b631dc1a1c8f91e2e003400788ac83b7306c1de83f503b631fc78a803b16f2145422980330a060eb463280491472314c62c89c918920d9400183431c3e30ca0edcc1b006631e428183f50af20bec1c28471090227bc7a681db0e061c0437087851e6225148ff40038a06000a212c49700260ce2053c0a701da0fb21face1b07f2382470d83f5077a3892211c033154644bc4668702883f12945524411832a35221c2c2fb09fe17bc23891b90eba1d6438287a10c36076a02ac0551591071e00881c682ab0e140aa42a7803e0a9a1f5c1e517650f8e2888ffc87bb0bcc57543d384be098c2f48a5c876b155c45243a9811a3aca1d2c23b198d0e766ec8df90452343a0c3c513030d04a68a6848909ce482c23489b902510e4e01581ef0f7e1bec21f8aee871300e459a438789fa011a02cc1f5012a455402a805910f50e061e181ca86f7114456240c58b7a03121bcc011019d0dce861803e86cb30a46248c5908be31da1b1c53f1dd2065a1adc41f12d6198c56d836512b10d4601e8b3486730ce44298435109d0ce621c84431271020e041885a866310a414d842a864333742388ed6863b15a44fe42f786e60bda157c2af1a4d034e34d8693046e034a185c83911ae236434b88c285ef193425b8388859b19ec5918a00858f159c62b42a1800e39a214cc4730d9d0a4611382ef027d0a3e11580930f7201ba140c02905f608ac59c427b89fa27645a6427189fa03a6115804901d109b6009807c84d71a4c40d425d93ba2b444bc424d94f23d4a11dc013078600fa0d0c1a10d5506361e58ac4818b1944829404d809a01f40628ea32266459a026c18d05161454026406983a601a211ac5fb21d506360c6828a844b1aec2ef41f983aa28a20efcf7b1d8106fe3428b3b08a106361de8f5f009a135c7b08f351ef6010c5cb815708c6031443e82670c55055e1d6842880870634021850f0099010e0ab8043037e1a0a0ecc3b50e1907061e48c0a80870634286801f008615440ab81c10dfe02fc06381d501221f4c3a48627216617e42fd90eb150e008c0ec8235040614ea0ecc0bf003e031c3a48a870fe6282414141c1a296055c0dfc2830d4a06fa0c6c28b02af01f4062808d1841010e0c680c500fa010c1e1818d018e070462d850d017e007c1e491cd0a52156c0bc83cd076e3ea40ab819b036a10bc464401b8d26006a0e0c18d00863d7c8e68f61078606fe1e48ac4834b0754043830a831b0a2c0c4c01100f9060e33b867113a2156a0bcc6770ce2288c822404d818e3c5a021c01f0b2a1d5c6d0804322960a2a021c6bb003e1d5c6d085530a9a156402184e70b6642cc1e6804d05fe072c4e7877906463e3c12982a0809b156400f87570a9a) (ReplayFast.packedGroup 6 0x10c03c830b070901e610180790479013e01f83f10086013420e8011003e07546d480c70e9206240278b3b01ce005c07784eb0dfe1fbc87183410fb9039e00f874903aa06141c2802301ce03cc08d8611107e11446558d171be601a617a8e68809f00fc1f88043009a1074122801f03aa36a43a48ddf073a066c29390eb0c22107c02780230f96046c16080571a1a328c6cc850906dd013e0ea819b008600fc1f885270c221294008801f1b521d2407d8609009e03c43ee883f065e148c4738069107900fe01f81df0332129409a8145007e00443318185033a097c0e18a1f05da27d40e3846316820db41ec41c792ee253448c885d04e625d20e1c25f002206740a2803f05da27d40e1860704f1070e008803f028a04d40cc819d04be0bb429e81c323a21e640ca8aad163e00e426f853b0471070e48e890d10962e1c48f419d828a2b8c01f41998d060df40a2803f0ab241e435d8c9d209104d60cc81d5038e051401f8043231241e486281348333071c0ce81990d0506760ea81c7219d06660ce8199038e41e20ccc1d5038e051401f80111e3a06f40e18f9f03320214198419d83aa071c2b5920f0339071e0e3825f828a0c1a0e3c03f038e097c140c6bb2095097e0e38281085a097c25281450022198c0c2887d0116385c6f98d1720f62bdc13b81dd1c4e0f6450f84688503129435280eba00603aa12fc03f03bf051400f80910fb9071e01f8607028b077c0a281c705161e6414041c7802204ac0a2819f0cf212fc01f80110b2a15640e380e50bce486c2db825d1d4606cc0ea8a3704be0cb20e3c03f0ab2162c2ca8145002203940e34145828a077e19f803e828b077c341814502ba13aa185c2971c7d051606a8145015e004412e896913ea341442d834712c9077e008812b028b05140dbc01106e5051635d803f003e077c0a2867c835b40fc02b40e7852e12ca038c747062a0bb201fc03f035a039c140403f807e0cbc0d680e700e200440ea825f036e015c131ce6f02a600e41c6403f835a01c40ea803f04bf06cc23a8fe50ad614b4131403f80e2430c00880e704ba00fc6f58ca31bb611cc4af41b7835a00444f18071003e182c7d48385007200f401f8f9e80e307547bd8071036e3a8c78e81ad01ce065c29587990b0506de0388683094a3dec0d680e7002226ec14080cd007a077412f825d12d2233c4b3895f0a822d046d9848f13aa11a2038c01b035a039c0088071015e278c12e891523a22ab40508b1f007207948e681b7061501c607381ad00e2092c140c25d122901c60ea8070835b00440c4868300860fec02680e705061a9412e8967119e2b1432380a281cf0c1c0d680e704bf2fec0ef40e7835a039c00880e50b2a162c11d81c78d760c140cf841f0022007c33181850bce166c90d85b715ca097c1ec8475067106b618280e7033e107c0088663030a071c07281ad198e0f6443e8f3f10aa184423a83150d4a10320e3c30501ce067c20f80110cc60614145879910aa0f6449483bd1681039e0088663030a159c0738039007a031c1828307038e00fc3418193032a107c5a08281049a27548e68317163e434422883e107b10a060088b410cc60614140892923a21a9455f83d908a21614206861111f9071e2b380e7001e0c147eb8307007a004401f902c81cf159c0088307060a039c0ca81c706e61aec0088f7b00361fe40ef81e703ca010c1e98316838f159c183830501ce00440e385710506013402180bf083e007c3a484eb09d218442994571860a2ab48e883171e6a2c9449440e7860a0c1c2b380110d06039c0e3c1ad038e287c18b40e78b2a1aec0ee80e687b3345c65583d91c51159e19d83068a6301f4166410780fa041a232cc871e12153435d88f30baa125a1e0c5d71f710df6008812a86270c4c3ca42c9833e159c0ea83c3077a0eb422c8ea3032e16ec1e082c903aa3f940cb804b084a18aa164c2c903aa065c0b98fe51d460f140088f150a2a0b343388677001611944ff84bd0d961e6482f920310fa0df2232c805139207547f290b306c6092c212846512290b261e2880503aa3f9419f889f059214c43a3846521660b34212836304950b261648aed0595116622c84628acf129c0cf454f8a9e257a2b1c53b039509c660a8d7904e23b722b0c033149a07ca2aec01f010a01e41c24367876e0f0c20083668ab733d445086ed1fb9154629e86108a931ac43e140498dee01244b744a38e6a128a140ce3917aa32cc7178d1f050238f218dc9cd00562d6204ac09506350f4e04a83d2825302540944411812a10422a3c0951cf914b604a8a5c834302540d041f9812a07e20bcc09502f1045604a8114830702540c1424d812a0932038c09500e102ee04a80ba8a5702542964097812a025a294c0950c090e3604a838c8a4f025454c444d812a113213ac09504e9143e04a908889ff02544a444ef812a1852275c09510f5139604a902489c7025481544dd812a3ad21f7c09507dd134e04a8fda89a3025477344cf812a2c72260c0951d0112f604a8e10896f02547414269812a09a2259c095137912b604a87fa8957025451e449f812a28d224ec0951395126e04a8a24892f02542fe4495812a288a20cc095142d09fe04a874084ab02544e841e7812a17fa027c095009d079604a879a839b025435540fb812a073204dc0951ab9)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec10186790cc6179c24b81e7079600b2101c6790ce619ec331825503b60f0c6d085d50b1623cc1e684650bd6079c016cbc51bb637ac6f18d39005a11b422f41db8cf60df203bc1bd0e4601dc8db4145828a2a320c9cd0d1bb636643bd41718d7a1342097c3f519e5029601b80a481df00d40198b2081cf00cc4eb806c819b01f40c340cb8806076a053c0e70c21027603e831d177210a204dc3c50022027401e8f1507860ef486185e3014e004404d809d1e6a098c5548410814f090c30c8f3f014d026e1e183bd0136430c2f1409b813a0f0c121801101360d4413383ad077a027401e8f150786186479f84928137004400f803d0136032c06684590942409c8aa40cd875a0ef4008809d0786186413a803d1e2a09e2065c09d0f9d029e6558de11c4a2f3471488291c41026e348869d00220eb41de842910fa0ef4008809d007a3c541e18aa916d2136413c809b1f2e075453f409d802200f404e80cd00fa032c1e1805f014e2da426b823d003e0a0c3058fa9070a28dc1018a08814f017c01e83c316d2430c26a80a7013b027c04e849c814f08f402c80cb032a029c44f8216814f032c0668283032608f414b849c80bf0cbc01e8f1507860eb41de815d04c6000c5b490c309aa135c26c85e303aa0cc41338283025e13ac253805f002e029c0778610814f178c79f82f90c56114c233830512d2234c46b88d505460dfa02fc01f0f7a017c053865e825f075400f819b0b7605c4215812e81df0a5c109405f803e126c19880230506017c0778a0884f3339473d8eed180e3bc44148ef484eb20fc91e8f3e8257167422885690d0902ee05d8675025509ce001824880b7016c124426f8a16090a131c03d019e032c03e91a484bf43dc144425b952222d212cc2271bd508e616282bf068108de0cc859e846b19d40e6423384ba44ec042420d89f23e52103c52f0a161ffa102c44904760d9a085c4f90456042a08acff90a1a1aec08a8a6c83bf398410741c79bc22f346558e03052238820e1cd9317aa087468f41bf8d2a1a8c2558c8681ef03dc65e419f8a9e1afa0cecd370c85066600180ce831b3c7c1418b3482fb00ac8f0417584b243e41ad41359c4232ac85383a7191903c6467889106be237a073c237042502b62ae8f9e80f3430c0cf404d803e1e1a01fc28d05561702001c0ad0006013401f801100f2039c84881dd15cd039e05681d50006013401f8011216614fc32a8175033619dc0ee917f154e098c14d8319039901e60568003009a00fc87580e700f2000c02680f081cf42cc29f40ad83aa000c01f81b31d4628dc07d817115ce01e4001804d0f32039a03cc003009a00fc33d8079218607547d4860b033628dc0bb81711afa36ec7338df680f3063401f404b8cde19d408a84fe8007012c01f861f0c3a01e4026801103aa000c17f80ad02fa19dc338914b0326098c13f8317026a1a9413a8aad00722aa40e5853516962b120bec1d5211e3ea430590cf1f56126c2a38039064e014419540ad80060754025803f009a004433d8fa91f56025e01c83308007012c0088373007e0bf4875833b1002075402582d300f201340c280970d7619dc7d4860b218a126c51580030a7e27c426f91cd031e3e940568e2b1a3605f40ce8277091e32cc6088198833b37e4652822b0333047c738417d838a03a408f85608007346c7158e351b7237dc0018dd0812f012c026833b03aa00fc17e90eb1002187c30e809723a214fc09a885f04dd025e1198928809700fc30f861d009a004400f81d5100242847f2819f02e6012c33d86770ce205f419d80970d461a7c3f083ef08a20ff204bc1d5213a35f475190a1039a007c7ab84e31252113415884310592025a0bec805225a395203cc17d007e01e40c6c67b033d05f601f80790cf605f47d58fa90c1615720bec1b700f105666ea8d1f05c632ca0a2c4b90f0104d6026803f003e3f442b78363046a170204bc87d08a20f1a03cc0790fa600fc02681d5033605d40b88ae7216604d203cc079007e01343cc81d503663a8c84e855d100a227c19f81b901cd01e6008804d03aa0514131803f0cee19c403c82550a1a064c0ee801f02b217ec18b82d109e62ab412d8039012d056601f81d5009a43ac17f808521660d8c8e8891315fa36ba0a2c011009a077401f81d5067e0cf4859917f21d604d61b180f1a3a2039e48a8085840a226416e8c8080f300fc008804d03ba064c8a589e30ce219dc0ea8b01067e0cf4859917f21d60d8c03c808502b20cc203cc23d09822cec801845109a5013e71a8e0707fe388a026c189051606241418011003e07546d480c70e920624021804d007e013c26f84e70ae615bc12985751d82338403c8677032613ac85981cd01ce05f401140e781e20dea03ccce10312137c021804d083a007c0ea8da90e92099c01f81850c16066c1c28171216635f416987d31b7632bc00286e90e0201e43088b4d15f501e602887450421013e027801f03aa36a40638749031200fc30e861f09e601e437f860b033643148678385040e08343f940798022007c01f861d0c3e13cc0c4880113de010c0ea8da9018e1d2402686770ce212b403c82fd21d62b140df839c80f3007c0c481d51b52031c40089ef009a06346c0404f83aa031c021803f07e2013c03c8ddf0122227c20c823c80f3007c0ea8da90e92) (ReplayFast.packedGroup 6 0x24bc00185e31c7215944d8412983d208744b29105025106960b28bd302ca26bc4d1862d133602b449783c3034a07a44b2833b12fa06cc11781f51eee000c5bf819d08de1ed43b28632836718b4388870f0eca1ecc1a58633033a26a42298a04834b2df41188b9b0e1e11cc3d98640814702b40088003136224bc1e483cb0c3203942c38c11014505ce19d832682530cec4be40ad815a004400f807b017e031c094843310ce01f4505871f0bc6008c2a9854d04ae0edc12f82828253044c00189b1003e01ec05f80c70e9226bc0ea81290aa207d44d1862d0796059c197899b0c1e18fc3d58727220a25f419d831512ca18940ef8dd682530f2c008807d135e000c69b89b1003e01ec05f80c70e9207540b3809b0792268c197899b0c223ce430781f50f561c9c882897d0676189478084fb0f4e04a41fa40ad935e004443789ad0a82111400181131362160403e83c91c7101ee1508965015a05cc17e807a82e706cc0d28f9e815b0a844b2830721420a844b281d51fca0cec043c1770aa901ee0d98ea30542259405690a102e605dc0ea8fe50aaa0cec4ff8e19064a021c03d853709650a8600190a102ee07547f28d4d135226244cd89b10c9a26bc33587c10e661ec44d14271800626c20d1c7650dc611f40d581a301fd08d64b491ab136d086e38d8fbd09890816042882304b9077e1708dfd05c20b9c65241d793c214a20dfc09b039506ee1388efe835b074c43941a198ce31920ccc0130331041e26c810683270b047ee40ad867e02b20bec00b0fd505ee2ac840082f31ad45e041318d22123204ac1bb0129012e26a804a824f01f40674037806e05f208ec5d5037d04662ac8204818b163c062410d97e2049a071c0630541034601d80e28157007c157408d8a1a05e2028c01f1145012e2708a9e807f014401f83cd011a0f141dc83cb02ca047490b808700f602ac08c804b1682367423383030359012e30882ed00960c0c81f81df0219012e17684670096007c4af8991056e1082055c2ed11de02ac81f84671682064c1f9863b077502ae176804b08ce0c0c02b8d9d11a501461e6808d078a0ee41e58165007e04740b0815b05da0144628884101a23e0a028c2ed00f6021c046805100b638c2028c01f07c2192487b81df06060adc8ee80aa809705ec1768b410262328c6ed829d1bc500fe1e6804b079600fc00886111e7e0472025c013007e144403e804b054900fe01f851100a205940d08626807f01442888165034200fc16886750cde08d417f8323097906860f184e1042a041e27385fb1e15012e00f804b0cde000c33a867b078a0f2c046807d019e18443cf8c370342187410d810703ad086e00f859a83431444859862703420e0c10d85fb0b722a2a168c625086a1882164c47106e102c605887a5035220343b942c586520b0631b855a857f11c423e42b986d24082158c1f50be50aae1de8112807f00fc743428784260a1a151c3cd07010a6e28a89c8853316042a442918796044a04fc09f099d0a2617782e9194905260a484c681db153450a40ab81da008c055870c809b14542fd804c815702ac07d42878c2220fa13fce311321062e28a862682871a342e54135994a330417782d91a49044e65581351c46050c1a181131c5217e4500914b07f9044e68b82fb07860eb408941439956345c08e82191c063fa409287030e12050c14c8e288287380c09a8e230bf2280471383f913a6385a08ec14b0786380c08e81351956388c2398e290bf214340a1414b823a32ac0a5818b1c5211cc1d68e02831704d42fc83ad1c06388c500828682970efc089414185e218ec28f411382262f347128d17139a1c0c36b802b1d360a2208eccab026a044c5e6802902961ba468b827f187a050408e818a84ff044c13f85150a1a0efc415427f826a052c3748113179a00a41518141038f046c16b418b88ce37320a5c73b0e02044c5e68d17031638a40e38515054627340a541c79386380a0c5cd170e761c040898bcd00522a8c74d83c3072a380a0a1d1390c4228043658182826b38840898bcd026a38a42f78d170056141c6558c3d023e11c40c586fb0e061c043ac86e10f0a11740a191ff0902061433184af1c45062e6558d17026a38a40898aa31d360f0c14841359956044c5e68d17005604d48288de1038e0f0c71280930e061b5c7a2827e826b04d47108113195611bc08f8e030a2a0f0c5b489c91c4a37cc0c588991a2e3a6c738413582260a6c1558cab1d360f0c09a42ab8536044c828429b99563fa414d42a39a2e2c2c1718de11392373214dce21023e044c5e6802902821b9c36a829b1c4a2a147a2827f1c050a6e08983b705122f320a5c3c31c49044e0b283c5079a052c6f08cab1616044a143c287090e013a0c5cc3f031637ca09ac3cd052214347018e2108de345c7f4877b043231d47db823b026a37ca148ce291c42380c2828d1705f60a72089cd171c06044c71482911c4611bc71085f91402274c56242918ef6380a089ce251bc2380c31d847302260ee441542899e8a383a13fc3ad1c1d08d6337823484ab02cc05a889683b70ae4182402d83b6004c33d86731b42000c0678203005a0ef489987830f9e3ca430c8836805b1644101801f005a1e1c479859b093e14dc1e581ca805b004c33d86731b42000c0678591005a0f04666402d8bd6)) (q (ReplayFast.packedGroup 6 0x31c028800706ca0b5c043400780a2031c04680350c6204ec08d8007000a11bc38286d9019214345d78082819318c40468705000a11bc06380511392119c043c391181a35bc2a582270249014604680350c6204ec08d82d7018e023404380350c6204ec08d800508de1c14366805103720322041c125010501462fd83910612033c02880ed024a07ec1bb82fd01be33ec13b8b1081db2e8c67f84f51ae10146028850d1392072a067c315019334640928bcf044e378a063c467010e18c4002846f0e0a3464063803f079a059474289db1df5031e0fd8277079a059472e89db1d4902360438631000a11cc3828391011a00fc71e8467043e07ec13b8e90811b1c14318800508e602340fd8d20811b18c400284731a421c143188005010e11cc092808d08e6049412c8bd6811b099c52881210a5e03246fe8fa704ee38f2043c0350c62001423981af0722021c2118dd6810f1c1410c8125010e18c41ef8004810f00d431881c70275020e01a806d05ae2e8a040c8390886235a03dc24f114101de00580150412091a038c4d709ce15a480a405780e2013a028c50d030604a2027c3c300a2040c027405180220f0c1e6801f00ee142c225853100fa047402d85590a9a17640e582c7039a014459181e70c6a080c180805680a301f408e850b003e15342ec8559089603b447989c10ad240bc77b8207019e0c0c028818506b6392203bc11310fa044c1e18abf0212440c63484e709ae3db42f28991233a23ea038c1130022007c1e1807b01062afc038854d0aa63c9c03b84f30d760f94253407182260f0c008807b01062afc08483b721ee023404380711de602048e88854811b0f0c008807b010604240898abf076e43dc1e6808d02c6031c21781bd01f6155c19f862704ba27d207dcf3f09ca3ddc1ff81c2818f15b42138491093902361db90f70022007c1e68ef31ac210bc2ab8f3f032201647434071876e43dc089801f079a27540438ef3085e1f74008801f22aa1df4893810719ea01c44fa408789ce12444ea8011003e0cfc24e89f5084e021c046825c810f05c435e81e70e8d01de27384910022020c1db90f709b213842ac8367019201dc47f82828107046402d407b809e17b403e81191eb901de11d80c9051601dc041855900260f241e183b70c4a044c03d902902f6016413f407b810618941e1855906820f2457a80c9003e206c03d80871e5d01de1e4801f019208ec141825301da0f342dc85e9010615641e183b714c201dc063816304423d1c83480fb001610d425881fe81f70a2c009850e818f0a0c06382530441031e00984b1147620fc2094077876e29841e18013003e032411d828304a603b41458f470e3e16e42f48559018e088407d8f25210201dc11c826a81f70a5c275902703f2044c6dd899081930f0c11d83c90192004c2304083879208ec29e808302fd032607d85590026000c1e48113047615341e180c9040a245419d8211009e042456281dd1ea224a44268d8d088607da07dc3c9022608ec1db80c914c21092064c01304ce1e648e88131163e14fc2dc85e90792066c1a68115052e286407d81d5019104568e8879904ce04c400f811501d9066e8e8879904ce04c429f8b1f0b72004c2f28e5b019d04c61e482670f3247442ba801304462ab208ac01f0ab2138427384d9163e14fc7928131037a0d5c7d182c30681020e35d8013003e066c0ce83c902263c9c08a85fb010a020a0cec19b07921b2a0cdc44b03360044298419b878638ca0a6c307059504a67c48f66820b27b4114822716f103de008885480c3018407b40fda19a1cb426240bf877a0272056c9c7127e271c2c089408147073c0598298814301f434140978886110441b8013117d021e161810501d901ee12e83448097025c4758091012e23ac4d7807b002221bc0ea801f113e25f4317804b048a0284043892f018e3604001832f067e26c44b28311164e26243d5824f1ed21c9c4a786251efe1d1c4d682a90be607d418740878006099c025824503aa025c475889f00f602bc051808712c9028e19f834f060d021e4d789b1133625f416984b50f5a1c644b2836b0b0e09f2025c087009606f484881d5033629ac2534087812e23ac0258aa9067e25940ea889f12fa26bc4c4831104e1012e0ea809711d6227c03d801f0096031c05f8b511b02021c24e404b8096028c4b289af1336184c03d81d5012e23ac44f833312fa268c0a6862f015e0044437892f022602b48028449129e264c2d882b1062502b60a6862f10de26b468284510b0a3c4c20787b50f561ecc3b286e30e4e1e2423f80fd220a17c40fe85cc8097028c4b289af1336184c03d809b03aa025c475889f002221bc00f843310ce111402589ad0ab240142db856302ba0dcc27581d7044a189427640a383aa025c475807b002221bc00f833f0136181c0898867088a400c02585631359025e10c80ad135e01ec0ea801101460cdc416896502a6025c4ff40a38432075409480a31bce0f347d78e6f049a0642051c129014608644d7807b0a7a15044d6819d0bc600fc5e2419d843207540308b8f1cde063c04d83ce8253028c4d7807b00220dcc094853d0a82178c4d6412983660f0c05681a5135e268c316899b125e000c4d8819d0c1e1eac39381291a223204690846f22e217e468c41b380f600441b980a3015a) (ReplayFast.packedGroup 6 0x1d4477e829319f2105c0fa8b0f0a420f540e5878b0df20cbc38986c11e221c547a78021055a433204bc0130b8e036c07a408d80161bfc02b8ec08103054c0268f9e80e313f427b8d4480cf002c008809680bb032c1a883f4809f002c0088236809b0f341e58034807f015c01ac00b0bc5009e00590368047000c4b540198016167a007c0b3004d003631681d301662b7407f822d01aa06a40d58a210862030423e83d1023e11c41ee84088017002c01e800d079a0a8c0388f9e801b00d400681890016000c59180350866007c2898025078646743f8400b803216cc0078189006a008c289800b0b41008e00c85d5006a00362198023079e02440064019806a10cc00c90490d76004c00788810ab2062401e831f103d00660078035002600f401f80190c3220fa00cc035001e10cc027400f831200d42198023002616dc91e842f04c204642f381bd036a1bcc35d80cd079e0d6400781970032126201ac03505220aac089804d007a176c121404d831200f408981cb009a09a418f404d809a00f4183404d8226176c01e86190312004c02682ed116220e446888d7016a074c25d84c2809b00f408985dd0bae072c24a826921c1008e01e802307720eb47d881ca80470ee40c4802316460e8c1d683b7076600f402e8a77009a03cc3fb405d807a0edc121404d807a0eb40e583b7076606240098a77031e052c8658619248e0bb40404023803e00f42c886bb0b160eb401185b70772072c02e86db102e019a011c3ad007a3ec41dc81ca801f400454b400d807e0f3a005c3c50022007c04b83c3031210cc289803d0d76162c78b8025059a002c006800f0a720234337804d107e394c1408022812f10cc43e83ad01390236012808d0786062489683ad077a430c16681e0811b00f409a82d519460bd416f8d2281171214652407980ae08f2035c0570485014e00188aa8077165c28b402f8b0226da016c4f7099a057a013c4392151009601e809b075a0f14013802d07320f0c1de800d004a014c03c85c5005e003404583f70075014e01e808d157a022c1fb8bdf173e08a4600403b861a2ff2017cb7b16d62dc45bc814116e500b601e809b078a0f0c29c85131e2e009c03c80d0804f0f0c01d809b077a00b40178d751af21784013402f807a026c1d683c500760f0c1de802d005e01ac55e807900a500be017808d1852308c615868b041901ae04d803b077a00b42898f17001a0f0c1fb808b1ac608b403c806a81170624008803d068603348ed8c55140a0bb444a402d807a307c69983f71a6a34c4016826c80a735ac6b68d671a6620a4645403b878600f4398803b078601e201dc03b078a0f0c1de818900a602ec45c808b012e22f205dc03b07860ef42898f17001a026c20a81890a2611e450e921b21d9022e77c8eef08e2339a029c03d048500ee29e822b00f200ac1d6809b007a0ef4008818900a6171c05f803b0116111421b8048811714f403c83c5007a016c13c403b8022171c1248663007a45740458ed71da600ec59c405389fa08ac01580bb012a031c6518e771cea0aec6268053030a0d82063c22b0a7a00ac3b087350dfa1b1426581a10c7603e41478cb4817713f404587350dfa1b1451f84cb1ce618ec76b4095947e2c1c3c58439240101e61e283ad007a0ef4008818900f2061c1218275029501e604a80110a263c5c007800b078a00f435d84dd0b6a01e42dc85b704860a1a04ac1890a263c5c0078a1f1f2d01ae6b28d5f10523222013c09b184e009c1d68d5909f218ec03580f9077a35a2046c10520b100ee1908ed28047101c011803b047d022607981d8810703bc64240578792015a021c5570792010c182850b1ef6242c02180110e8e27d4089405980220162021c50b010613640218a89029a0a2c38b82cf010f004453f40838022142c8dd81e309ae13641da90290516016434140718a5e156416d403d831200f4001807101063c0a038c1b70896144c01e80030312007c23584750b42044c21283ad00e101f62128112807b062403e801301ca112c03e803d010e0f142f94087807a0cf404383d70896144c2d08f0300fa061c00981271e2e12c4522800b042e0a342168475084a0dd2043c44b00fa004c0938513007a1aec78b8817001a02242f9846b209201e48958475084901f623581130896004403e831d0a2611ac00f803d10fa167c5dd8bb9058e02744e2842d075e0ec405d823c8107144c2254051990208ac658403d807a014203cc5d702250146155844a807b004403e83a5007a0234043844b002210cc41f85b7000603340ab403d889610cc028808700f200f400880030c22020c0668348807b112c008807d007a06541c680950c2101e6043807908950236043801104e5021e008844b024e0144289807d011a031c01f8086818f16dc2da8425050e3f3423a4087802201f42258513024e023421980870bce184435d8c4a811b2d8442a40878022112c093805100fa144c00f80d31e2e002c109820f09be0f5c1f18717093e097444a82bd0101014601f8051002201f4225843324362924066842d01070044225807d0a261094781847480a3004403e844b08660c740b440358892044a003c38f18d23f4a002c631000a00d40d7800708de373c01a8631035e001409d811b000e11cc16b8dd6800f00d4318813b023600142378705011a))) (q (q (ReplayFast.packedGroup 6 0x2c2e38bc71bf232940388029007e3d6c08281130766008c2af8d3a80473d6c008801d007e041408983b3178e37e4169805f1bdd0076011837904ce004401a801d00260ecc25881bb19aa0902011c09b000e057400e8013001600fc0118027093a13ac7b5817703f20e840cf40278026001c0ae803f004600740268c6909ce3c7c05f8f07004d013600380130c16129c0ae803f0046061404d801d01a6254c2338e490a9e08d4077861305c2375a013c00b05061d1c8e88914804728dc1f4860b231e129a00ec0130c49001e008801d0136072c7d780230026002c07a821309be12c401f80068047004404081d5096e06fa00ec013003a189417680ee803b004c554900500aa0c1a008cae3001600740098027002208642e3803f0766008c1bc812b0962099c1418f1f0259008e013801d0026008c7d4860b030a086419f833d03aa18940eb83bd0219008e0ae833d067e00742ac804d047a016401f800b01a613ac083829700b643e48e880bb122900762ac804d210a0cbc0908ec30046037c005803f003a113c499892f01b6248449a81d3165e24a200ec03f004604842dc800b003a0a1412983ed09e1048601383bd007e03b478f83d1009a009c2198559001608f46cf828503ea243c14a892681db002c27840739ed64282030c04b114d016e0058282809f1224253401180221564005803f1c7201cc1fa4011807e156400580111e3e013a008c0110ab22b8c0698df900260cfc0ba404f87ea38e2008c5591886156402784050016004408983bd0ab23822008c43300223182027c559001638e2011c3bd004d0036011889d01da02cc00680ef12ce10fc06e804f12c90036077896701da1114030895d12c225a4011889d001a048c4b2400d81da008c44e81cf01de259c35a85c312ca131c3ba87730eee1d8c377874d0b46048446780b3001a0e6c02d412180462274077896701da0d544aa863320860e6c34283d10166102c20485850afe245414e90c70f8a05ac4ac406192ba25a44b28023113a048c86881f5004622744b282b30eea1ca4090820100c22552090c12112ca03bc4b380ed119e150407e412381de259c076816f128d03f65558b810d1a0a7a077c96501de1adc4b440ef8046227407680ef007e257405980dd068d0186882896080472594077812112d225844af86b70c5a13243ba87af00c20cbc31f802280c32594077806105222012077c0ed087a111c07e4061815e25a44b280ed01de01844b289690d6e048407784c90eee168c3b9874d0eea1d8c4af80af12c218b40ea80ed02ce39bc0a38151029e255423e847f024a0d2c229839b122a258c8379107140a251c4ae883b12d5016e223862d1f9e06ac02d40fd92ce00fc4ae40f78d6e086a007c1cf001d02262e18088808714340214015802a05f206fc00b1675034e0058daa817f292c09340bb85a608ca05cc21d072502de220918280bf08ac18d405180060c14233833f0676015c197805f009602dc02882b4816f23bc46e80e521be23c2028c051015b015c1de803480bf0c14154833b065e012c067899f12f626640e980fc80a30cfc1698057030a0c14233805f04ce04d400c85011682239482b81c905ca014202fc0b700060c14233833f00ae006402f8b4111ca02b466140b780062c0a02dc447009f41dc091404988ce0c1200cc1890032013c001818906f2016c05c80bb00b6000c0c48379009e002c01e85791bca310412a80b7017e110422d8113201216ac1e583b317a2384c11680488177016c001818906f2034c0a580ba81a7016c001818906f2013c05cc0b91881016e005805a809f000c0c4800b007a15e44988897009e037c0e880f70226407c1e483cb0766034c094826f0c3222d2027c0030312002c027805b0297095462041418f8a06a41a3413b8e2e3e3a01fc449007d04d601e809b051502962a0865c805b08ac520907d0059020e04180a51a6a0bac6a040a585ea0bbc72f4083991e0a246514037814a00dc041413180060de2096cafb025a09ec7588ed107f23b6a02ecb7f192a0e1c658401180220172097c0110359007e00f838881430044050405f8022017a095c01104c504a6008812a80b7004402d412780220632092c01f091504860088352823b0044401411980220eaa08ac0110a1d04460088c2c820f00442774105802220fa081c011168503ee008852481f3004479f40f580224552077c011223903b6008885a81cb004441e40df8022214a06dc01110990356008886481a7004442440d18022215a067c01110d1033600888708193004443140c7802220ba05fc011106902ee0088832816b004443540a7802221ba04fc01110e502760088450812f004443a408d802221b2010c5c90195004e02b809703320084005811103ca000c0098a7f0d763fac04684a90016004c17991a5050617cc842826506ca466a04bc3fb0331008604d86bb001630bc7f58003002600848aa91a706ba027a010c00b0d763fac001801322aa00840058dab014d00860cc82670016354c04e8097006a00dc0f787030dae1aec7f58c2f0866000c1d98155015e002c010812f07ea305c0b68ede813b00d40058a931d81025e0058d53015e1aec0cc8feb185e00d42198003076605541d4802184ce004c2e3809711ea224c42188cb0fc603742d88e0101fe1b7c36e87291ed2) (ReplayFast.packedGroup 6 0x29a007c8eb001e2244001801f11e2016c07284c70eee1e2440a802900be231200fc8f1005223a402d80e5098e1ddc3c487710ea2043c40a801f11c500a6478805b01ca131c3bb8789088e074c03e88ef0b02205446289bf11be192c7d081b0803f201c462400f80b6039426387770b46007c00788e2803f01d446f816b00b6039426387730dde03040b788c5030a044401488e900e60d7c0788d970e9a1dd43b18447003e0f441f2840b081215fc1c8805111ba0a74849405181e601f47ff80512162238401d804321a101467ff80f300fa106c1e4803b11c2082c153401f8b8603cc03e80c5085a1a14044805107360e8c01d80bd003e076c47040298fb6016c07287df00ea237c26387710ece40d4343816b0ee61bbc22388ef0d6a491401c80c107b600a406c811f071501d600c807d01020a0a039c07d0032016c07281d30506020446f807500fa00641418073010301f413387db0fbe039402d824f0292231203ec04f116901d600188f10c9602da039c8df00b6039435c874f112101c610f8ad1011501be1768307001901b60c0909880c7003c372870680a718b431f400580c60012025c62f066a029201cc0b3068d00be1cf847e801300244db809f006200bc455803914be254201cc009136e027c01889af088e00bc45580b11266028c4df898c805f05dc8508031013e00244db89af025e47043bb8789102a254401c89970ee61d340178447015e202420540398062027c00489af025e47043bb8789005e1ae42e74009935e027c0188009001a000c455816f12a200e40c09099057224ca01cc0310d72027c4c6808f0e9d00260298031135e267c169809f02de254402589bf131a26bc04f80b3006204bc8e0877302d61ae422387c5026e04cc3bb87890b461d343ba87630902207440c80ff1632003c0d580d701b21b0c3a180390afe15ec0048409053a01b42e886f708f6269a036c7750ec61a3423e89a6807347043b9874d0072470a025c09f016600c44d7812f23821ddc2d187730e9a1ae42238481103224cc07f8b19001e05043dd858501ae036401481330073169c004840a801700e41e5800a80730f2c089803902b6058408a8055009501a60b28010809f00643cc82670262006402780068017006400540138dee103c009406794ae0eea005c00b021100b600383ff0225004601e80070226002c054803d000e044c1ff803d000e002c01b806700d2004401e8007022617246a9832f03e61bf436283ff17922ae40e4802d09962964357851d0a3637b43328667028901a601e800b000e044c1ff8ca705ea37b2033c00b007a001c08983ff1c11017e4f780ea800300044ce405b800223b202cc00112610156000811c80a3000408c404f800201d2026c0011a0901160008a7a808300047db403f8002033201ac001115100ce000897e806300044d9402b800226b2013c0011315009600089a4804700044da4021807a354c30889e71792011c6c3400b80160064003400b80160f0c04d802309ee0ef41d683c5183a030c0898c3b16de00c4010809480470f0c06582aa803b0f1400e8023004a001a011c00b0136310a00ec0010c32090c47682ab00ce1724003401380020272005c3bd0015004613b8dec8017100c08940078016008c7058cb3003a2f5467480111a3e30440038013030a046c0348dfa8047007468f83c31986071471c8cb317aa00a40118735077a1bec38186fd02261b0436b86c514c604f2011cd1f004632cc17d8159053638f2011ccb3003a2f546f48d1f05de015c71c81c501260a3c02f8a3901c638540c283ad000f00745ea8e0b000e021c009401d8002024400e83cb01f2044a00ec165079a136a003c0010df61b0408483b3000e0272009c7030e1232cc3b78e6b08de0b5c71740119966347c00589cd05ea37ea005c0571c71001e20786f71c29000600380010016004405681c0802300d41de8007000203b2003c03f0002002c78f8285000e00040088433125e249c06d893301ba1adc1a3807304a9004603e8007800e002c000824a800f00fc78f400581b20402000c001079600d41e6800180ae001c00e833b002600440008005130612c424e80511f123934308400599aa000601f8023000e007419d82d30026004400585c7020a044c1d98001004e00ac5d48b9d16fa13dc51f879101362e6c5d289eb000900ae008803f020a044c1d985c709fa00ac01980450e6a1bf43628a3f0a8a2fe45da851900b20852015c4fd0016171c5c28b8d147e09dc83e81ec804f000400e82d300262e2c5d3809b0016305c5fa813f07ea304c0278c0e8003004401f810502260ecc0118007003a0b4c009800b000200ac6bd8c91004e026c6a8829d07ea35c40278d7480570b4c0098011001600ac0208f450daa1bf425181eb03e20bf41338a8f1fc6040c070825a8083337c76f82770a06039c8b080e3030a12c476c4001802200fc08281130766001c00e88ef00460cec169832f0016171c026802b09fa017c39a80450e061bf437086d70d8a01b403785450082146428e82151b4a326413b800101c600b407d8a3311d50136026809b006d0136008803f020a044c1d98007003a0cec00585c7009a356c27b8af319fa015426a84df18d2355c1fc8b691a8d015610a80591ab1013600585c71e8a1b643c88a3f004f026c6a940238022)) (q (ReplayFast.packedGroup 5 0x22d2002c057000a003400f803d000e140c0048023002f013c005801705ea017200bc04f00162f1c0238d848013015c0278009000a003400f800b04ba008458a801706c90026002801f0012008c00580788047003453a831500fe43a40384009809e0864002800d13ce008c17a8ca6800b0024005801f007a0bf42bb804f004a04ec1e483b7022600b47bb8bc91bfe00146c34025803e0bf41698423009e002c58d905700ce329c0858e088047013c763401f8002006e005806a802b002c006828919460bd472b87b70fca11bc00c8e5d0106121c72c400f800200260488001067e01aa002c0b900b5000e00882428003000c0538001039e0182000c00300c2000c000800f135e266c027892f101e029c00f89a30c5a0024207801508762f6c2d385a900361ed43b286e3000a15fc05981a301fe115c0d5802e8037000c0078001135e007c027892f1336268c00a8179129e2f6c3168185009a150400c804b1e7218f44be832f066e1824307800d136233d4050801b009212a481980770046082c1fa83e707ca05cc470839709f50056316804d0a82029c3cb879d0f5e1bc4371873300963ce431e897d065e0cdc307800d13620b144c4816b0f6202cc56e80c1034601941644009814e018c4c9400380021ae400f800f0006002404f812f133e26ac263877120ce1d9c4a8801502a6269c3d88455131a069c1cd8025132e03cc3428a3707a2120c4554025898e1dc43a8810e802b0004001899f013e00244d584c70eea1d8c4c0834b134d000e00086b9003e003c0278541004a036c06785430eea1dc43bb87630f5e1d9c3c4804b02f203240688015012e000c0468027009603242a086b90d1a190c19b800d016a01ec01440158c1e16040a188f6800700940078001003e033c2a187770f1205e406887750f5e012c06487730dde013c06d8019000601b406380d50272003419d8cf5050600541288253015640cc193802307d60e5c01d4027816a0bdc79c847701aa0cbc19b8097058a0032012c00f000215040e9801f01fa000400785411d720cbc304806e8047010c0204001804e00d40018031004a18b40138035000200ac01f81d3004628cc0ea832f008a002c7374027801e007c015804f00b200c40268033008a0154019832f004a18b40008051001a00fc65e87730dde1dd43b181d3045a3efc3078023058a009a019c0250c5a0004028800d007e32f43b986ef0eea1ebc394876303a603dc029802300aa47cc88280330326009e013816b007203040d582be80ab00fc65e87770b462b72028c03f03a60cdc30990d70049007e00f80550055007e02a801e80531f2406a401f888a) (q (ReplayFast.packedGroup 3 0x1c0008069012208641d983bd006e000c00480051e8a1b4c36080128007000c68e400980062e4a003c0031a19001668980038002006c19f800d010a001404d80090006013c00283c30016003c17e86190032001a007c00507860074002800b07860ef40084009800a002400a4003800a0f0c00583bd000500262fd818a800b002c027800f001a002401e8057000a08643088f5b1ede0bd40744005801200f400f80571aa617ec007800d000a005c08b8626800b0014004803d001e015c0058ec31eaa0034005804f0006008417a83b301d1008602780991f8d007e007801584ba0032004c057001e013c00a40078516) (ReplayFast.packedGroup 0 0x5700060cbc58080008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29197 : (runProg 6 (evenMask 217) (s29197,get4 s29197 0) p29197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h46 h74 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4502,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,Z6022,Z948,Z948⟩,⟨(R u38 Z1937 38),Z6860,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2955 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z179,(R Z4881 u124 124),Z179,Z179⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z6232 u82 82),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2295,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2295,Z2295⟩,⟨(R Z3227 u94 94),Z7672,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z378 u24 24),(R Z5297 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6494 u94 94),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z7184 u46 46) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7852,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6735 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2767 38),Z7304,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4550 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,Z6090,Z978,Z978⟩,⟨Z2013,(R Z6907 u82 82),Z2013,Z2013⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7546 u24 24) u88 88),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5116 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z6302,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z7717 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5341 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1381,(R Z6556 u46 46),Z1381,Z1381⟩,⟨(R u49 Z2598 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R (R Z5737 u32 32) u96 96) u106 106),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1789 u36 36),(R Z6757 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2804 u102 102),Z7361,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3842⟩⟩,⟨⟨⟨Z88,(R Z4777 u106 106),Z88,Z88⟩,⟨(R Z1021 u88 88),(R Z6136 u74 74),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2044 38),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3095 u44 44),Z7571,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z284,(R Z5206 u124 124),Z284,Z284⟩,⟨Z1273,(R (R Z6368 u24 24) u88 88),Z1273,Z1273⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R Z7107 u74 74) u94 94),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3318,Z7752,Z3318,Z3318⟩⟩,⟨⟨(R Z483 u12 12),(R Z5402 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6622,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2665,(R (R (R Z7244 u46 46) u82 82) u94 94),Z2665,Z2665⟩,Z3642⟩,⟨⟨(R u79 Z750 79),(R Z5832 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1857 100),Z6790,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2850 127),Z7468,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4823,Z141,Z141⟩,⟨Z1072,(R (R Z6192 u82 82) u94 94),Z1072,Z1072⟩,⟨Z2128,Z6998,Z2128,Z2128⟩,⟨Z3175,(R Z7640 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),(R Z5251 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,Z6414,Z1295,Z1295⟩,⟨(R u113 Z2531 113),(R Z7144 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7797,Z3395,Z3395⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z5536 u32 32) u96 96) u107 107),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1507,(R Z6700 u46 46),Z1507,Z1507⟩,⟨(R u49 Z2707 49),(R (R Z7268 u46 46) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5976 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1891,Z6822,Z1891,Z1891⟩,⟨(R Z2907 u88 88),(R (R Z7505 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R (R Z4212 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4532 u32 32) u96 96) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z6034 u82 82),Z960,Z960⟩,⟨(R (R u38 Z1946 38) u46 46),Z6866,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2965,(R (R Z7528 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4899 u112 112) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1127 u82 82) u94 94),Z6248,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2326,(R (R Z7045 u74 74) u82 82),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z7682 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z390,(R Z5310 u124 124),Z390,Z390⟩,⟨Z1341,(R Z6508 u94 94),Z1341,Z1341⟩,⟨(R u49 Z2551 49),(R Z7195 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3501⟩,⟨⟨Z683,(R (R (R Z5659 u32 32) u96 96) u112 112),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6744 u46 46) u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2775,(R (R Z7311 u24 24) u88 88),Z2775,Z2775⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4638,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R (R Z6104 u74 74) u82 82),Z985,Z985⟩,⟨Z2024,(R Z6914 u82 82),Z2024,Z2024⟩,⟨(R Z3016 u106 106),(R (R Z7551 u24 24) u88 88),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5145 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z6326,Z1235,Z1235⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z7086 u24 24) u74 74) u88 88),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z7727 u46 46) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5366 u32 32) u96 96) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z6566,Z1390,Z1390⟩,⟨(R u113 Z2621 113),(R Z7218 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1817 u107 107),(R Z6762 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2811 63),Z7387,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4784,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1045,(R Z6148 u74 74),Z1045,Z1045⟩,⟨(R u100 Z2062 100),Z6968,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z3127 63),(R Z7587 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z294,(R Z5215 u106 106),Z294,Z294⟩,⟨Z1282,(R (R Z6376 u24 24) u88 88),Z1282,Z1282⟩,⟨(R Z2479 u44 44),(R Z7112 u74 74),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3325,(R Z7764 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z524 15),(R Z5424 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R Z6640 u46 46),Z1470,Z1470⟩,⟨(R Z2672 u36 36),(R Z7249 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3670⟩,⟨⟨(R u79 Z754 79),Z5890,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z6796 u24 24) u88 88),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2871,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2871,Z2871⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4852 u32 32) u96 96) u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1081,(R Z6200 u82 82),Z1081,Z1081⟩,⟨(R Z2134 u106 106),Z7009,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3198 u46 46),Z7645,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5263 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1299,Z6424,Z1299,Z1299⟩,⟨(R u113 Z2535 113),(R Z7157 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7806,Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R (R Z5540 u32 32) u96 96) u124 124),Z618,Z618⟩,⟨Z1517,(R Z6713 u74 74),Z1517,Z1517⟩,⟨(R u113 Z2732 113),(R (R Z7274 u46 46) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨Z875,(R Z5988 u94 94),Z875,Z875⟩,⟨(R Z1918 u102 102),(R Z6833 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2911 u88 88),(R (R Z7510 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R (R Z4272 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4538 u32 32) u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z965,Z6050,Z965,Z965⟩,⟨Z1978,Z6873,Z1978,Z1978⟩,⟨Z2978,(R (R Z7533 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z5062 u32 32) u96 96),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1142,Z6264,Z1142,Z1142⟩,⟨Z2330,(R (R Z7050 u74 74) u82 82),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z7696 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z401,(R Z5323 u112 112),Z401,Z401⟩,⟨Z1364,(R Z6526 u94 94),Z1364,Z1364⟩,⟨(R u113 Z2572 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3514⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5725 u32 32) u96 96) u106 106),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1712,(R Z6748 u82 82),Z1712,Z1712⟩,⟨Z2790,(R (R Z7317 u24 24) u88 88),Z2790,Z2790⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4761 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z996 u24 24),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2029,(R (R Z6932 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u63 Z3031 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z261,Z5194,Z261,Z261⟩,⟨Z1259,(R (R Z6350 u24 24) u88 88),Z1259,Z1259⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z7092 u24 24) u74 74) u88 88),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7737 u46 46),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z5370 u32 32) u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1396,Z6578,Z1396,Z1396⟩,⟨(R u113 Z2632 113),(R Z7230 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1848 100),Z6767,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4792 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1052,(R Z6172 u82 82),Z1052,Z1052⟩,⟨(R (R Z2080 u102 102) u112 112),Z6975,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3152 127),(R Z7614 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z298 u102 102),Z5227,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1287,(R (R (R Z6388 u24 24) u46 46) u88 88),Z1287,Z1287⟩,⟨(R u49 Z2518 49),(R (R (R Z7124 u46 46) u74 74) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3341,(R Z7772 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5462 u32 32) u96 96) u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R Z6658 u46 46),Z1492,Z1492⟩,⟨(R u100 Z2683 100),(R Z7254 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3680⟩,⟨⟨(R u15 Z762 15),Z5956,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R (R Z6802 u24 24) u46 46) u88 88),Z1871,Z1871⟩,⟨(R Z2884 u24 24),(R (R (R Z7497 u24 24) u46 46) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4018⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4856 u32 32) u96 96),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1085,(R Z6208 u82 82),Z1085,Z1085⟩,⟨Z2146,(R Z7018 u46 46),Z2146,Z2146⟩,⟨Z3209,Z7651,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5267 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1303,Z6442,Z1303,Z1303⟩,⟨(R u113 Z2539 113),(R (R Z7169 u46 46) u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,(R Z7827 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),(R Z5562 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z6719,Z1553,Z1553⟩,⟨(R u113 Z2743 113),(R Z7280 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩,⟨⟨Z888,Z5996,Z888,Z888⟩,⟨Z1923,Z6842,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4326 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4545 u32 32) u96 96) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z6070,Z970,Z970⟩,⟨Z2002,(R (R Z6884 u74 74) u82 82),Z2002,Z2002⟩,⟨Z2989,(R (R (R Z7542 u24 24) u46 46) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z5091 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z6288,Z1168,Z1168⟩,⟨Z2341,(R Z7059 u74 74),Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R (R Z7708 u46 46) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z5333 u106 106),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,Z6542,Z1371,Z1371⟩,⟨Z2594,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2594,Z2594⟩,Z3528⟩,⟨⟨(R Z719 u74 74),(R (R (R (R Z5732 u32 32) u96 96) u106 106) u107 107),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6753 u82 82) u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),(R Z7344 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4770,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z6126 u74 74) u94 94),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2034 38),(R (R Z6949 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7564 u24 24) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u38 Z267 38),(R Z5201 u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1265,(R (R Z6361 u24 24) u88 88),Z1265,Z1265⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7098 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7746,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z478,(R Z5393 u112 112),Z478,Z478⟩,⟨Z1422,Z6598,Z1422,Z1422⟩,⟨(R u113 Z2636 113),(R Z7237 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u79 Z746 79),(R (R Z5817 u106 106) u107 107),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6776,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2841 127),(R (R (R Z7407 u24 24) u46 46) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R Z6182 u82 82),Z1063,Z1063⟩,⟨Z2095,(R Z6989 u94 94),Z2095,Z2095⟩,⟨(R u127 Z3163 127),(R Z7635 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z305 15),Z5232,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1291,(R (R Z6398 u24 24) u88 88),Z1291,Z1291⟩,⟨(R u113 Z2527 113),(R Z7134 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7791 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5521 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1497 u94 94),Z6670,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2692 100),(R (R Z7261 u46 46) u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3697⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5964 u82 82),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1879 38),(R Z6814 u46 46),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2896,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2896,Z2896⟩,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4877 u107 107),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1095,(R (R Z6220 u46 46) u82 82),Z1095,Z1095⟩,⟨(R Z2210 u44 44),(R Z7031 u46 46),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3217,Z7665,Z3217,Z3217⟩⟩,⟨⟨Z366,(R Z5293 u106 106),Z366,Z366⟩,⟨Z1307,Z6456,Z1307,Z1307⟩,⟨(R u49 Z2543 49),(R Z7176 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,Z7831,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),(R Z5581 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6728,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R (R Z7289 u46 46) u82 82),Z2753,Z2753⟩,Z3762⟩,⟨⟨Z934,Z6008,Z934,Z934⟩,⟨(R u38 Z1930 38),(R Z6852 u46 46),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2946 113),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4522 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,Z6026,Z949,Z949⟩,⟨(R u38 Z1940 38),Z6861,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2956 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4885 u106 106) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z6238 u24 24) u88 88),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R Z2317 u46 46),(R (R Z7040 u74 74) u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3228 u94 94),(R Z7674 u46 46),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z379 u24 24),(R Z5303 u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z6496 u94 94),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u49 Z2548 49),(R Z7185 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3495⟩,⟨⟨Z669,(R (R Z5607 u32 32) u96 96),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6738 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R (R Z7308 u24 24) u88 88),Z2768,Z2768⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4552 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z6094,Z979,Z979⟩,⟨Z2015,(R Z6908 u82 82),Z2015,Z2015⟩,⟨(R Z3013 u124 124),(R (R (R Z7548 u24 24) u46 46) u88 88),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5127 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R Z6306 u94 94),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R (R Z7719 u46 46) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5348 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,Z6558,Z1382,Z1382⟩,⟨(R u49 Z2606 49),(R Z7215 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3557⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5739 u32 32) u96 96) u107 107) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1797 100),(R Z6758 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2805 u102 102),Z7363,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4780 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z6138 u74 74),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),(R (R Z6956 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3096 u44 44),Z7577,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z285,Z5208,Z285,Z285⟩,⟨Z1274,(R (R Z6370 u24 24) u88 88),Z1274,Z1274⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z7108 u74 74),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3319,(R Z7755 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z5412 u112 112),Z484,Z484⟩,⟨Z1447,Z6626,Z1447,Z1447⟩,⟨(R Z2668 u36 36),(R (R Z7245 u82 82) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3644⟩,⟨⟨(R u79 Z751 79),(R (R Z5833 u112 112) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6793 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2852 127),(R Z7470 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3879⟩⟩,⟨⟨⟨Z147,(R (R Z4827 u32 32) u96 96),Z147,Z147⟩,⟨Z1074,(R Z6194 u82 82),Z1074,Z1074⟩,⟨(R (R Z2130 u106 106) u107 107),Z6999,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3177,(R Z7641 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5260 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,Z6416,Z1296,Z1296⟩,⟨(R u113 Z2532 113),(R (R Z7148 u46 46) u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7799 u46 46),Z3397,Z3397⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5537 u32 32) u96 96),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1508,Z6702,Z1508,Z1508⟩,⟨(R u49 Z2719 49),(R Z7269 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5978,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z6825 u46 46),Z1897,Z1897⟩,⟨(R Z2908 u88 88),(R (R Z7506 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4237 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4534 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z6036 u82 82),Z961,Z961⟩,⟨(R (R u38 Z1948 38) u46 46),Z6867,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2968,(R (R Z7529 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z184 76),Z5057,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z6252 u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2327,(R (R Z7046 u74 74) u82 82),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z7690 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z392,(R Z5312 u124 124),Z392,Z392⟩,⟨Z1343,(R Z6512 u94 94),Z1343,Z1343⟩,⟨(R u113 Z2568 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3505⟩,⟨⟨Z688,(R (R Z5660 u32 32) u96 96),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6745 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,(R (R Z7313 u24 24) u88 88),Z2781,Z2781⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4751,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R Z6108 u74 74),Z986,Z986⟩,⟨Z2025,(R Z6916 u82 82),Z2025,Z2025⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R (R Z7553 u24 24) u46 46) u88 88),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5146 u32 32) u96 96) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,(R Z6334 u46 46),Z1236,Z1236⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z7088 u24 24) u74 74) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R (R Z7728 u46 46) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5367 u32 32) u96 96) u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,Z6568,Z1392,Z1392⟩,⟨(R u113 Z2622 113),(R Z7220 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3578⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5745 u32 32) u96 96) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1845 100),(R Z6763 u82 82),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),(R Z7392 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4785,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,(R Z6158 u74 74),Z1046,Z1046⟩,⟨(R u100 Z2063 100),Z6972,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3128 63),(R Z7593 u46 46),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z5218 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1283,(R (R Z6378 u24 24) u88 88),Z1283,Z1283⟩,⟨(R u49 Z2509 49),(R (R Z7114 u46 46) u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7766,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5443 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,Z6642,Z1471,Z1471⟩,⟨(R Z2673 u36 36),(R Z7250 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3671⟩,⟨⟨(R u79 Z755 79),Z5895,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z6798 u24 24) u88 88),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2880,(R (R Z7491 u24 24) u88 88),Z2880,Z2880⟩,(R (R Z3930 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4853 u32 32) u96 96) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1082,(R Z6202 u82 82),Z1082,Z1082⟩,⟨(R Z2135 u107 107),(R Z7012 u46 46),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3200 u46 46),Z7646,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,Z6426,Z1300,Z1300⟩,⟨(R u113 Z2536 113),(R Z7160 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7813 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5541 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R Z6714 u82 82),Z1518,Z1518⟩,⟨(R u113 Z2733 113),(R Z7275 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3738⟩,⟨⟨Z885,Z5990,Z885,Z885⟩,⟨(R Z1919 u102 102),(R (R Z6835 u46 46) u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R (R Z7511 u24 24) u88 88),Z2912,Z2912⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4540 u32 32) u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,Z6062,Z966,Z966⟩,⟨Z1989,(R Z6878 u46 46),Z1989,Z1989⟩,⟨Z2981,(R (R (R Z7535 u24 24) u46 46) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z194,(R Z5069 u112 112),Z194,Z194⟩,⟨(R Z1153 u24 24),Z6268,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2331,(R (R Z7052 u74 74) u82 82),Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R Z7698 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z402 u88 88),Z5328,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1366,(R Z6532 u94 94),Z1366,Z1366⟩,⟨(R u113 Z2573 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3517⟩,⟨⟨Z706,(R (R (R Z5728 u32 32) u96 96) u112 112),Z706,Z706⟩,⟨(R u38 Z1729 38),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2792,(R (R Z7318 u24 24) u88 88),Z2792,Z2792⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4764 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R Z6118 u74 74),Z1004,Z1004⟩,⟨Z2030,Z6943,Z2030,Z2030⟩,⟨(R u63 Z3037 63),(R (R (R Z7561 u24 24) u46 46) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u38 Z262 38),Z5196,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1260,(R (R Z6354 u24 24) u88 88),Z1260,Z1260⟩,⟨Z2401,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z7740,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z466,(R (R (R Z5371 u32 32) u96 96) u124 124),Z466,Z466⟩,⟨Z1398,Z6580,Z1398,Z1398⟩,⟨(R u113 Z2633 113),(R Z7231 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5750 u32 32) u96 96) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6768 u94 94),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2834 127),(R (R Z7401 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4795 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1053,(R Z6174 u82 82),Z1053,Z1053⟩,⟨Z2083,Z6979,Z2083,Z2083⟩,⟨(R u127 Z3153 127),(R Z7629 u46 46),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z5228 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1288,(R (R Z6390 u24 24) u88 88),Z1288,Z1288⟩,⟨(R u49 Z2524 49),(R (R Z7127 u74 74) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7776,Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5463 u32 32) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1494 u94 94),(R Z6660 u46 46),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u100 Z2685 100),(R Z7255 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3682⟩,⟨⟨(R u15 Z767 15),(R Z5958 u74 74),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R (R Z6803 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2885 u24 24),(R (R Z7498 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4857 u32 32) u96 96) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1086,(R Z6210 u82 82),Z1086,Z1086⟩,⟨Z2156,Z7019,Z2156,Z2156⟩,⟨Z3211,Z7653,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z346 79),(R Z5285 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,Z6446,Z1304,Z1304⟩,⟨(R u113 Z2540 113),(R Z7170 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7828 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),Z5563,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6722,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),(R Z7282 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩,⟨⟨Z889,Z5998,Z889,Z889⟩,⟨(R u38 Z1925 38),(R Z6844 u46 46),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4328 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4546 u32 32) u96 96) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z6076,Z972,Z972⟩,⟨Z2004,(R Z6898 u74 74),Z2004,Z2004⟩,⟨Z2990,(R (R Z7543 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z218,Z5102,Z218,Z218⟩,⟨Z1171,Z6292,Z1171,Z1171⟩,⟨Z2342,(R Z7062 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z7712 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,Z5335,Z406,Z406⟩,⟨Z1375,Z6544,Z1375,Z1375⟩,⟨(R u49 Z2595 49),(R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R (R Z5734 u32 32) u96 96) u106 106) u112 112),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1765,(R Z6754 u82 82),Z1765,Z1765⟩,⟨Z2801,(R Z7346 u94 94),Z2801,Z2801⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4772,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z6128 u74 74) u94 94),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2038,(R (R Z6950 u24 24) u88 88),Z2038,Z2038⟩,⟨Z3086,(R (R Z7565 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z275,Z5203,Z275,Z275⟩,⟨Z1267,(R (R Z6362 u24 24) u88 88),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7103 u46 46) u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7748,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z480 u12 12),Z5394,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1423 76),Z6600,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2645,(R (R Z7239 u82 82) u94 94),Z2645,Z2645⟩,Z3637⟩,⟨⟨(R u79 Z747 79),(R Z5818 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),Z6777,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2846 127),(R (R Z7408 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4815 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R Z6184 u82 82),Z1064,Z1064⟩,⟨Z2107,Z6993,Z2107,Z2107⟩,⟨(R u127 Z3164 127),(R Z7636 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5234,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,Z6402,Z1292,Z1292⟩,⟨(R u113 Z2528 113),(R Z7136 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3366,(R Z7792 u46 46),Z3366,Z3366⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5525 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1499,Z6672,Z1499,Z1499⟩,⟨(R Z2695 u124 124),(R Z7263 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5968,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1880 38),Z6817,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2897,(R (R Z7502 u24 24) u88 88),Z2897,Z2897⟩,(R (R Z4209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4878,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1096,(R Z6222 u82 82),Z1096,Z1096⟩,⟨(R Z2211 u44 44),(R Z7032 u46 46),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3220,(R Z7669 u46 46),Z3220,Z3220⟩⟩,⟨⟨Z375,(R (R Z5294 u106 106) u112 112),Z375,Z375⟩,⟨Z1308,Z6460,Z1308,Z1308⟩,⟨(R u49 Z2544 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z7840,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6730,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2756 38),(R Z7290 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3763⟩,⟨⟨Z935,(R Z6014 u46 46),Z935,Z935⟩,⟨(R u38 Z1931 38),Z6856,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2947 113),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4428 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4524 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,Z6028,Z950,Z950⟩,⟨(R u38 Z1943 38),Z6863,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2958 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4886 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z6240 u24 24) u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2318 u46 46),(R (R Z7043 u74 74) u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3229 u94 94),Z7676,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z380,(R Z5307 u112 112),Z380,Z380⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z6500 u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2549 49),(R Z7186 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3496⟩,⟨⟨Z671,(R Z5625 u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6739 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2769 38),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3771⟩⟩,⟨⟨⟨Z35,(R Z4621 u106 106),Z35,Z35⟩,⟨Z980,Z6096,Z980,Z980⟩,⟨Z2016,(R Z6909 u82 82),Z2016,Z2016⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7549 u24 24) u88 88),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z6310,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2384,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7720 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5352 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z6562,Z1388,Z1388⟩,⟨(R u49 Z2608 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3559⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5740 u32 32) u96 96) u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1798 100),(R (R Z6760 u46 46) u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,Z7368,Z2806,Z2806⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4781,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R Z6142 u74 74),Z1023,Z1023⟩,⟨(R u38 Z2046 38),(R (R Z6957 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3097 u44 44),(R Z7581 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z287,(R (R Z5211 u32 32) u96 96),Z287,Z287⟩,⟨Z1277,(R (R Z6372 u24 24) u88 88),Z1277,Z1277⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z7109 u74 74),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3320,Z7756,Z3320,Z3320⟩⟩,⟨⟨(R Z485 u12 12),Z5419,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1452,Z6628,Z1452,Z1452⟩,⟨(R Z2670 u36 36),(R (R Z7246 u82 82) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3649⟩,⟨⟨(R u79 Z752 79),(R (R Z5847 u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6794 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2855,Z7472,Z2855,Z2855⟩,Z3880⟩⟩,⟨⟨⟨Z153,(R (R Z4838 u32 32) u96 96),Z153,Z153⟩,⟨Z1075,(R Z6196 u82 82),Z1075,Z1075⟩,⟨(R (R Z2131 u106 106) u107 107),Z7006,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3186,(R Z7642 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,Z6418,Z1297,Z1297⟩,⟨(R u113 Z2533 113),(R (R Z7154 u46 46) u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,Z7801,Z3399,Z3399⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z5538 u32 32) u96 96) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1509,Z6706,Z1509,Z1509⟩,⟨(R u113 Z2727 113),(R Z7271 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5982,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6826,Z1911,Z1911⟩,⟨(R Z2909 u88 88),(R (R (R Z7508 u24 24) u46 46) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4536 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z6042,Z962,Z962⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6870 u46 46),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2971,(R (R Z7530 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z5059,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1129,Z6256,Z1129,Z1129⟩,⟨Z2328,(R (R Z7047 u74 74) u82 82),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R Z7691 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z394,Z5313,Z394,Z394⟩,⟨Z1355,(R (R Z6518 u46 46) u94 94),Z1355,Z1355⟩,⟨(R u113 Z2569 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3506⟩,⟨⟨(R Z693 u46 46),(R (R (R Z5661 u32 32) u96 96) u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6746 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2783,(R (R Z7314 u24 24) u88 88),Z2783,Z2783⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R Z6110 u74 74),Z990,Z990⟩,⟨Z2027,(R Z6928 u46 46),Z2027,Z2027⟩,⟨(R u63 Z3024 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5147 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,Z6342,Z1248,Z1248⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z7089 u24 24) u74 74) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3264,(R (R Z7729 u46 46) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5368 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,Z6570,Z1393,Z1393⟩,⟨(R u113 Z2623 113),(R Z7224 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3579⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6764,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2815 63),Z7395,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4788 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,(R Z6162 u74 74),Z1048,Z1048⟩,⟨Z2066,Z6973,Z2066,Z2066⟩,⟨(R u63 Z3140 63),Z7596,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z296 u102 102),Z5223,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1285,(R (R Z6380 u24 24) u88 88),Z1285,Z1285⟩,⟨(R u49 Z2514 49),(R Z7117 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z7767,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5457 u32 32) u96 96) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z6648,Z1490,Z1490⟩,⟨(R u100 Z2679 100),(R Z7251 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3672⟩,⟨⟨(R u79 Z757 79),Z5918,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6799 u24 24) u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2882 u24 24),(R (R Z7494 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,(R (R Z4006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4854 u32 32) u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1083,(R Z6204 u82 82),Z1083,Z1083⟩,⟨Z2144,Z7014,Z2144,Z2144⟩,⟨(R Z3201 u46 46),(R Z7648 u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5265 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R Z6434 u46 46),Z1301,Z1301⟩,⟨(R u113 Z2537 113),(R (R Z7167 u46 46) u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7819 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z622 15),(R Z5559 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z6715,Z1519,Z1519⟩,⟨(R u113 Z2738 113),(R Z7277 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨Z886,Z5992,Z886,Z886⟩,⟨(R Z1920 u102 102),(R Z6836 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2914 49),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4542 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z6064,Z967,Z967⟩,⟨Z1999,(R Z6880 u46 46),Z1999,Z1999⟩,⟨Z2982,(R (R Z7537 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z200 1),Z5074,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),Z6272,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2339,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z7699 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z5329 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,Z6534,Z1369,Z1369⟩,⟨(R u113 Z2575 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3521⟩,⟨⟨Z712,(R (R Z5729 u32 32) u96 96),Z712,Z712⟩,⟨(R Z1736 u36 36),(R Z6751 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2794,(R (R Z7319 u24 24) u88 88),Z2794,Z2794⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R Z6120 u74 74),Z1005,Z1005⟩,⟨(R u38 Z2032 38),(R (R Z6947 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3057 127),(R (R (R Z7562 u24 24) u46 46) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z5197 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1262,(R (R Z6356 u24 24) u88 88),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7741,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z469,(R (R Z5372 u32 32) u96 96),Z469,Z469⟩,⟨Z1403,(R Z6586 u46 46),Z1403,Z1403⟩,⟨(R u113 Z2634 113),(R (R Z7234 u46 46) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u79 Z744 79),(R (R Z5751 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1850 100),Z6770,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2837 127),(R (R Z7403 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4796,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1057,Z1057⟩,⟨Z2084,Z6980,Z2084,Z2084⟩,⟨(R u127 Z3154 127),Z7631,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R Z5229 u107 107),Z300,Z300⟩,⟨Z1289,(R (R Z6392 u24 24) u88 88),Z1289,Z1289⟩,⟨(R u113 Z2525 113),(R Z7130 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7778 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5510 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),Z6662,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2686,(R Z7256 u82 82),Z2686,Z2686⟩,Z3684⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5960 u74 74),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1874 38),(R (R Z6804 u24 24) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2886,(R (R Z7499 u24 24) u88 88),Z2886,Z2886⟩,Z4038⟩⟩,⟨⟨⟨Z173,(R (R Z4858 u32 32) u96 96),Z173,Z173⟩,⟨Z1093,(R Z6212 u82 82),Z1093,Z1093⟩,⟨(R (R Z2157 u44 44) u46 46),Z7020,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3214,Z7654,Z3214,Z3214⟩⟩,⟨⟨Z349,(R Z5288 u112 112),Z349,Z349⟩,⟨Z1305,Z6448,Z1305,Z1305⟩,⟨Z2541,(R Z7171 u74 74),Z2541,Z2541⟩,⟨Z3460,(R Z7829 u46 46),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5568 u106 106) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6724,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z7287 u46 46) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩,⟨⟨Z917,Z6002,Z917,Z917⟩,⟨(R u38 Z1927 38),Z6845,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4378 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4547 u32 32) u96 96) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,Z6078,Z973,Z973⟩,⟨Z2006,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2006,Z2006⟩,⟨Z2998,(R (R Z7544 u24 24) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5104 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R (R Z6294 u24 24) u88 88),Z1174,Z1174⟩,⟨Z2343,(R Z7067 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R Z7714 u46 46) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5336 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z6548,Z1376,Z1376⟩,⟨(R u49 Z2596 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3539⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5735 u32 32) u96 96) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1786 u36 36),(R Z6755 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2802 u102 102),(R Z7350 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4773 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6132 u74 74),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2039,(R (R Z6951 u24 24) u88 88),Z2039,Z2039⟩,⟨(R Z3092 u44 44),(R (R Z7566 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z276,(R Z5204 u112 112),Z276,Z276⟩,⟨Z1268,(R (R Z6364 u24 24) u88 88),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7104 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7750 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z5399 u106 106) u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1428 76),(R Z6614 u46 46),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2647,(R (R Z7241 u82 82) u94 94),Z2647,Z2647⟩,Z3639⟩,⟨⟨(R u79 Z748 79),(R (R Z5819 u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z6779 u24 24) u88 88),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2847 127),(R (R Z7409 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4819 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,(R Z6188 u82 82),Z1070,Z1070⟩,⟨Z2108,Z6994,Z2108,Z2108⟩,⟨(R u127 Z3165 127),(R Z7637 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5236 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1293,(R Z6406 u94 94),Z1293,Z1293⟩,⟨(R u113 Z2529 113),(R Z7138 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7793 u46 46),Z3392,Z3392⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5534 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1505,(R Z6690 u46 46),Z1505,Z1505⟩,⟨Z2700,(R Z7264 u82 82),Z2700,Z2700⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5970,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1881 38),(R Z6818 u94 94),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2899,(R (R Z7503 u24 24) u88 88),Z2899,Z2899⟩,(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4879 u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1100 u24 24),(R Z6226 u82 82),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2212 u44 44),Z7034,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3225 u94 94),Z7670,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z376 u24 24),(R Z5295 u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1318,Z6472,Z1318,Z1318⟩,⟨(R u49 Z2545 49),(R Z7179 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5604 u32 32) u96 96) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6731 u74 74) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u38 Z2761 38),(R Z7291 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3764⟩,⟨⟨Z940,(R Z6016 u46 46),Z940,Z940⟩,⟨(R u38 Z1934 38),Z6857,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2952 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4470 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R Z6030 u74 74),Z952,Z952⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6865 u46 46),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2961,(R (R (R Z7527 u24 24) u46 46) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4898 u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6244,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2319 u46 46),(R (R Z7044 u74 74) u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3233 63),Z7677,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z383,(R (R Z5308 u112 112) u124 124),Z383,Z383⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z6504 u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩,⟨⟨Z677,(R (R (R Z5656 u32 32) u96 96) u106 106),Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6742 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2773 38),(R (R Z7310 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4634 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R (R Z6102 u74 74) u82 82),Z984,Z984⟩,⟨Z2019,(R (R Z6913 u46 46) u82 82),Z2019,Z2019⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7550 u24 24) u88 88),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5144 u32 32) u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,Z6318,Z1181,Z1181⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z7085 u24 24) u74 74) u88 88),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7722 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5365 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6564,Z1389,Z1389⟩,⟨(R u49 Z2610 49),(R Z7217 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5741 u32 32) u96 96) u107 107) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1801 100),(R Z6761 u82 82),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2808 63),(R Z7379 u46 46),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4783,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z6144 u74 74),Z1025,Z1025⟩,⟨Z2050,(R (R Z6958 u24 24) u88 88),Z2050,Z2050⟩,⟨Z3124,(R (R Z7584 u46 46) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z290,Z5214,Z290,Z290⟩,⟨Z1280,(R (R Z6374 u24 24) u88 88),Z1280,Z1280⟩,⟨(R Z2478 u46 46),(R Z7111 u74 74),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3324,(R Z7763 u46 46),Z3324,Z3324⟩⟩,⟨⟨Z512,(R (R Z5420 u32 32) u96 96),Z512,Z512⟩,⟨Z1455,Z6632,Z1455,Z1455⟩,⟨(R Z2671 u36 36),(R Z7248 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3651⟩,⟨⟨(R u79 Z753 79),(R Z5851 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1860 100),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2859,(R (R Z7489 u24 24) u88 88),Z2859,Z2859⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4851 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R Z6198 u82 82),Z1076,Z1076⟩,⟨(R (R Z2133 u106 106) u107 107),Z7008,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3195,Z7644,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5262 u32 32) u96 96) u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,Z6422,Z1298,Z1298⟩,⟨(R u113 Z2534 113),(R Z7155 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7805,Z3413,Z3413⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z5539 u32 32) u96 96),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1510,Z6710,Z1510,Z1510⟩,⟨(R u113 Z2731 113),(R Z7272 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5986 u94 94),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z6832 u94 94),Z1912,Z1912⟩,⟨(R Z2910 u88 88),(R (R Z7509 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R (R Z4270 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4537 u32 32) u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R (R Z6046 u24 24) u88 88),Z964,Z964⟩,⟨Z1977,Z6871,Z1977,Z1977⟩,⟨Z2977,(R (R Z7532 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u100 Z186 100),Z5061,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1141,Z6260,Z1141,Z1141⟩,⟨Z2329,(R (R (R Z7049 u46 46) u74 74) u82 82),Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R (R Z7693 u46 46) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5316 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1363,(R Z6522 u94 94),Z1363,Z1363⟩,⟨(R u113 Z2570 113),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3512⟩,⟨⟨(R Z694 u46 46),(R (R Z5662 u32 32) u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6747 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2788,(R (R (R Z7316 u24 24) u46 46) u88 88),Z2788,Z2788⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4757 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2028,Z6929,Z2028,Z2028⟩,⟨(R u63 Z3025 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,Z5193,Z247,Z247⟩,⟨Z1256,Z6346,Z1256,Z1256⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R (R (R Z7091 u24 24) u46 46) u74 74) u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z7733,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5369 u32 32) u96 96) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z6574,Z1394,Z1394⟩,⟨(R u113 Z2624 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5748 u32 32) u96 96) u112 112) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1847 100),(R (R Z6765 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2820 63),(R (R Z7399 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4791,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,(R Z6168 u74 74),Z1051,Z1051⟩,⟨(R u100 Z2075 100),Z6974,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z3151 127),Z7604,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5224 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1286,(R (R (R Z6386 u24 24) u46 46) u88 88),Z1286,Z1286⟩,⟨(R u49 Z2515 49),(R (R Z7121 u74 74) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,Z7768,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5460 u32 32) u96 96) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,Z6652,Z1491,Z1491⟩,⟨Z2680,(R (R Z7253 u46 46) u82 82),Z2680,Z2680⟩,Z3675⟩,⟨⟨(R u15 Z760 15),Z5954,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1867 100),(R (R Z6800 u24 24) u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2883 u24 24),(R (R Z7495 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4855 u32 32) u96 96) u112 112),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1084,(R Z6206 u82 82),Z1084,Z1084⟩,⟨Z2145,Z7016,Z2145,Z2145⟩,⟨Z3208,Z7650,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5266 u32 32) u96 96) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1302,Z6438,Z1302,Z1302⟩,⟨(R u113 Z2538 113),(R (R Z7168 u46 46) u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7820,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z5561,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R (R Z6717 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2739 113),(R (R Z7279 u46 46) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨Z887,Z5994,Z887,Z887⟩,⟨(R Z1922 u102 102),Z6841,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4544 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z6066,Z969,Z969⟩,⟨Z2001,Z6881,Z2001,Z2001⟩,⟨Z2984,(R (R Z7539 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z5077 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R Z6280 u46 46),Z1167,Z1167⟩,⟨Z2340,(R Z7058 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3251 127),(R (R Z7701 u46 46) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z404 u88 88),Z5332,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,Z6536,Z1370,Z1370⟩,⟨(R Z2593 u82 82),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3524⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R (R Z5730 u32 32) u96 96) u124 124),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u100 Z1754 100),(R Z6752 u82 82),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2797,Z7340,Z2797,Z2797⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4768,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R Z6124 u74 74),Z1006,Z1006⟩,⟨(R u38 Z2033 38),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3062 127),(R (R (R Z7563 u24 24) u46 46) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z266 38),Z5200,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1264,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7097 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7744 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z477,(R Z5390 u106 106),Z477,Z477⟩,⟨Z1409,Z6594,Z1409,Z1409⟩,⟨(R u113 Z2635 113),(R Z7235 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5752 u32 32) u96 96) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6775 u46 46),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2840 127),(R (R Z7404 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4802 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1058,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1058,Z1058⟩,⟨Z2086,(R Z6984 u94 94),Z2086,Z2086⟩,⟨(R u127 Z3162 127),(R Z7633 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z5231 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1290,(R (R Z6394 u24 24) u88 88),Z1290,Z1290⟩,⟨(R u113 Z2526 113),(R (R Z7133 u46 46) u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7781,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z555 79),(R Z5514 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1496 u94 94),Z6666,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2689 100),(R Z7257 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3686⟩,⟨⟨(R u79 Z786 79),(R Z5962 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1875 38),(R (R Z6805 u24 24) u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2888,(R (R Z7500 u24 24) u88 88),Z2888,Z2888⟩,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4876 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1094,(R (R Z6218 u46 46) u82 82),Z1094,Z1094⟩,⟨Z2203,Z7024,Z2203,Z2203⟩,⟨Z3215,Z7659,Z3215,Z3215⟩⟩,⟨⟨Z353,Z5289,Z353,Z353⟩,⟨Z1306,Z6454,Z1306,Z1306⟩,⟨(R u49 Z2542 49),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z7830,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),(R Z5569 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6727 u46 46),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2750,(R (R Z7288 u46 46) u82 82),Z2750,Z2750⟩,Z3761⟩,⟨⟨Z922,Z6006,Z922,Z922⟩,⟨(R u38 Z1928 38),Z6847,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2943 113),(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4380 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4548 u32 32) u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R Z6086 u46 46),Z974,Z974⟩,⟨Z2007,(R Z6905 u82 82),Z2007,Z2007⟩,⟨Z3009,(R (R Z7545 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z225 65),(R Z5108 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z6298,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R Z7075 u74 74),Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z7715 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5337,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1377,(R Z6554 u46 46),Z1377,Z1377⟩,⟨(R u49 Z2597 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R (R (R Z5736 u32 32) u96 96) u106 106) u124 124),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1788 u36 36),(R Z6756 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2803 u102 102),Z7356,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4776,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1020 u82 82),(R Z6134 u74 74),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2040,(R (R Z6952 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z3094 u44 44),(R Z7567 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z281,Z5205,Z281,Z281⟩,⟨Z1271,(R (R Z6366 u24 24) u88 88),Z1271,Z1271⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7106 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7751,Z3317,Z3317⟩⟩,⟨⟨(R Z482 u12 12),(R Z5400 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1434 76),Z6618,(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨Z2656,(R (R Z7242 u82 82) u94 94),Z2656,Z2656⟩,Z3641⟩,⟨⟨(R u79 Z749 79),(R Z5820 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1856 100),(R Z6789 u46 46),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2849 127),(R Z7449 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3875⟩⟩,⟨⟨⟨Z139,(R Z4822 u112 112),Z139,Z139⟩,⟨Z1071,(R (R Z6190 u82 82) u94 94),Z1071,Z1071⟩,⟨Z2109,(R Z6997 u46 46),Z2109,Z2109⟩,⟨(R u127 Z3166 127),(R (R Z7639 u46 46) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z5247 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1294,(R Z6408 u94 94),Z1294,Z1294⟩,⟨(R u113 Z2530 113),(R Z7142 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,Z7794,Z3394,Z3394⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1506,(R Z6694 u46 46),Z1506,Z1506⟩,⟨(R u49 Z2706 49),(R Z7266 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3713⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1887,Z6821,Z1887,Z1887⟩,⟨Z2906,(R (R Z7504 u24 24) u88 88),Z2906,Z2906⟩,(R (R Z4211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4880,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1112,(R Z6230 u82 82),Z1112,Z1112⟩,⟨(R Z2214 u44 44),Z7035,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3226 u94 94),Z7671,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z5296 u106 106) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z6486,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2546 49),(R Z7182 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7850 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5605 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,(R (R (R Z6734 u24 24) u74 74) u88 88),Z1659,Z1659⟩,⟨(R u38 Z2765 38),(R Z7292 u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3765⟩,⟨⟨Z941,Z6018,Z941,Z941⟩,⟨(R u38 Z1936 38),(R Z6859 u46 46),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2953 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4472 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29197 ok29197)
