import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s22247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877534855512118) (lf 57349) (lf 57349)) (node (lf 127005338427527) (lf 9298239987019668127816) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713566560397) (lf 7748542345840383574084) (lf 112713566560397) (lf 112713566560397)) (lf 16510681272)) (node (node (lf 109961364447364) (lf 810743593928343568) (lf 109961364447364) (lf 109961364447364)) (node (lf 64325255864341) (lf 122609103208522) (lf 64325255864341) (lf 64325255864341)) (lf 999917328870719638) (lf 3178773)) (node (node (lf 99516071190675) (lf 8855355973274968883224) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126003273486450842) (lf 882782498684698636) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1892515) (lf 3162467)) (node (node (lf 14698373275) (lf 927853678659469352) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 111063023042616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194343) (lf 981891931351760920))) (node (node (node (lf 1597579) (lf 981896882039767116) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 14966489108) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8781650092016033906830) (lf 2072701)) (node (node (lf 24740957921293) (lf 927853678659469328) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925844) (lf 93467615510536) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 138003542139083) (lf 3490079)) (node (node (lf 1237015) (lf 900805692213264412) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 111060607123476) (lf 16980091067) (lf 16980091067)) (lf 134155989721284) (lf 3219847)) (node (node (lf 103914654638229) (lf 963870381587218476) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933166948361) (lf 108864805060676) (lf 48933166948361) (lf 48933166948361)) (lf 7718199347) (lf 10939105320))) (node (node (node (lf 13221666949) (lf 900803493189845008) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 14966931530) (lf 11745452199) (lf 11745452199)) (lf 12470512451469747699730) (lf 139104597278908)) (node (node (lf 5301739535) (lf 918817891967893528) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685179542) (lf 801715507710803976) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 8389369933) (lf 3440955)) (node (node (lf 48929945346057) (lf 100059182366760) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 111061815083046) (lf 1597507) (lf 1597507)) (lf 13282160193960349040712) (lf 98966985670672)) (node (node (lf 10551816850932691550222) (lf 7379517383576880857140) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663051) (lf 120959835799626) (lf 1663051) (lf 1663051)) (lf 1675407238955302964) (lf 100066497314860))) (node (node (node (lf 7305658333200028598407) (lf 109955994943504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 122607492759602) (lf 133603213615283) (lf 133603213615283)) (lf 16443482261) (lf 3187075)) (node (node (lf 10403094675) (lf 9297969744653746339864) (lf 10403094675) (lf 10403094675)) (node (lf 1515673) (lf 108861046964236) (lf 1515673) (lf 1515673)) (lf 1827023) (lf 3260747)) (node (node (lf 828750302635278484) (lf 1080962874132037672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369576645) (lf 11409391658) (lf 15369576645) (lf 15369576645)) (lf 16040943787) (lf 89620398538776)) (node (node (lf 10805813401) (lf 9298239976024551850036) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688581) (lf 6936777505910978658346) (lf 51132458688581) (lf 51132458688581)) (lf 2023667) (lf 963877534318641198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827140340645946) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 8855401037858544992332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 107759388000324) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389615675)) (node (node (lf 5033517067) (lf 927840484519739408) (lf 5033517067) (lf 5033517067)) (node (lf 134702591025331) (lf 122609640243282) (lf 134702591025331) (lf 134702591025331)) (lf 5973401673) (lf 3326229)) (node (node (lf 12147925139) (lf 8855401009271242670104) (lf 12147925139) (lf 12147925139)) (node (lf 33539064504365) (lf 7748542315054057996300) (lf 33539064504365) (lf 33539064504365)) (lf 1990851) (lf 3211625)) (node (node (lf 51129237020685) (lf 1135020364117164072) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899528773) (lf 127555697705016) (lf 4899528773) (lf 4899528773)) (lf 16040943791) (lf 107212853018652))) (node (node (node (lf 1089541) (lf 1080977173353726030) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 1004413777510744084) (lf 129204361715851) (lf 129204361715851)) (lf 925775) (lf 114852675792889672658419804)) (node (node (lf 81000833945388945089052676) (lf 1135019264605519888) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407757334) (lf 107761266884616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 138003407855771) (lf 3162411)) (node (node (lf 10268893331) (lf 8855247889082935050268) (lf 10268893331) (lf 10268893331)) (node (lf 12685058205) (lf 127553281785876) (lf 12685058205) (lf 12685058205)) (lf 16040927463) (lf 3441021)) (node (node (lf 121508719763613) (lf 927851479636181036) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047028745) (lf 120959433146436) (lf 7047028745) (lf 7047028745)) (lf 16443662515) (lf 102265520603176))) (node (node (node (lf 4764803079) (lf 981868287690473488) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 15571083368) (lf 16040452263) (lf 16040452263)) (lf 14430134419) (lf 14093889000144529899582)) (node (node (lf 11745222791) (lf 810731499300421656) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813337) (lf 828737105475076104) (lf 31339772813337) (lf 31339772813337)) (lf 16980353243) (lf 3178821)) (node (node (lf 48932092846089) (lf 113254932512808) (lf 48932092846089) (lf 48932092846089)) (node (lf 680003) (lf 127554489745446) (lf 680003) (lf 680003)) (lf 132506789404873) (lf 109964249595920)) (node (node (lf 1826977) (lf 7379535397975390371892) (lf 1826977) (lf 1826977)) (node (lf 129206509478091) (lf 14093746258) (lf 129206509478091) (lf 129206509478091)) (lf 16980549875) (lf 112163272884268))) (node (node (node (lf 40133852274697) (lf 119852807553040) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929043885775664726162) (lf 1004411581171810364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134155184259220) (lf 3285391)) (node (node (lf 14161207443) (lf 9297978751853001097240) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 120955675049996) (lf 103916399648939) (lf 103916399648939)) (lf 942181) (lf 3277139)) (node (node (lf 1269787) (lf 918834384642424872) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 107764085456946) (lf 15369543813) (lf 15369543813)) (lf 1126030764498567338) (lf 878297595049787416)) (node (node (lf 352291) (lf 7600977402648716738632) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 7453367412465659838520) (lf 51132458688525) (lf 51132458688525)) (lf 16577880279) (lf 837768497676632116)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 9298239990318203011150) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960037978252) (lf 1044943972181147718) (lf 120960037978252) (lf 120960037978252)) (lf 16980599003)) (node (node (lf 13624254603) (lf 1135006070465789968) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 122610311331932) (lf 103916265447573) (lf 103916265447573)) (lf 1549287205854838808) (lf 3391773)) (node (node (lf 99516071190661) (lf 85764860084252) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860077) (lf 76973062422540) (lf 68723570860077) (lf 68723570860077)) (lf 7852597349) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1135026961187029032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047028807) (lf 108864268189756) (lf 7047028807) (lf 7047028807)) (lf 8855513644349823500462) (lf 810737553593761820))) (node (node (node (lf 1409392645) (lf 1135026965952036954) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 122605479493652) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 630801) (lf 114852675792886373586534460)) (node (node (lf 112710479093893) (lf 1135020364117164048) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 127552476479496) (lf 101717107859607) (lf 101717107859607)) (lf 9224371956933029675162) (lf 3424565)) (node (node (lf 12282159251) (lf 8855337961075482624028) (lf 12282159251) (lf 12282159251)) (node (lf 1135011022429913244) (lf 828743702544842772) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16040911047) (lf 3383707)) (node (node (lf 121508719730829) (lf 963882476215304236) (lf 121508719730829) (lf 121508719730829)) (node (lf 128106595147913) (lf 111063962566726) (lf 128106595147913) (lf 128106595147913)) (lf 16846315699) (lf 117658683621416))) (node (node (node (lf 10134560903) (lf 85764859985936) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 1004418176765280294) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14832787653) (lf 2023663)) (node (node (lf 1140973577) (lf 963853888912719896) (lf 1140973577) (lf 1140973577)) (node (lf 1405154423310975000) (lf 1044909887320686600) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 139103053766813) (lf 3293509)) (node (node (lf 101715094462613) (lf 1080959575597105192) (lf 101715094462613) (lf 101715094462613)) (node (lf 1728707) (lf 101166478721066) (lf 1728707) (lf 1728707)) (lf 15638241481) (lf 117653515821072)) (node (node (lf 1237135) (lf 8043681235024925491252) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 16375513176) (lf 129206509461643) (lf 129206509461643)) (lf 2007269) (lf 138549404860460))) (node (node (node (lf 79791760605864921497911300) (lf 100059182366736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538930286643) (lf 1004423676336767044) (lf 33538930286643) (lf 33538930286643)) (lf 1761367) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 7600959361861928157208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 9002758782482003574796) (lf 138001394393259) (lf 138001394393259)) (lf 1892581) (lf 3359067)) (node (node (lf 6107389979) (lf 1080966172666970152) (lf 6107389979) (lf 6107389979)) (node (lf 98531217785703672605851654) (lf 11946098738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68726792233005) (lf 837759151089598488)) (node (node (lf 1466531) (lf 7896134315027861192776) (lf 1466531) (lf 1466531)) (node (lf 5167947789) (lf 945857084065988664) (lf 5167947789) (lf 5167947789)) (lf 16577650871) (lf 963877534721294388)))) (node (node (node (node (lf 1335431) (lf 981894683016511560) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1004411577950584844) (lf 1400875) (lf 1400875)) (lf 1071978770998051014) (lf 16846250203)) (node (node (lf 13624369291) (lf 963880277192015888) (lf 13624369291) (lf 13624369291)) (node (lf 846777897163571348) (lf 8117197971152999383048) (lf 846777897163571348) (lf 846777897163571348)) (lf 12765696388745191309338) (lf 3522845)) (node (node (lf 10537312389) (lf 900805692213231644) (lf 10537312389) (lf 10537312389)) (node (lf 68723570810909) (lf 101165002326036) (lf 68723570810909) (lf 68723570810909)) (lf 7852564549) (lf 3309941)) (node (node (lf 103914386186381) (lf 900818886352863276) (lf 103914386186381) (lf 103914386186381)) (node (lf 5973286981) (lf 120958896275516) (lf 5973286981) (lf 5973286981)) (lf 16175186152) (lf 837759151358033948))) (node (node (node (lf 10000343173) (lf 83565836697616) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 14966784056) (lf 59926403964941) (lf 59926403964941)) (lf 12396716463577138528272) (lf 139105000128732)) (node (node (lf 918820095354028164) (lf 8855139800492854706200) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968320663) (lf 6567788562548890320904) (lf 135801968320663) (lf 135801968320663)) (lf 6241869901) (lf 3522871)) (node (node (lf 14429905047) (lf 9298077833243826683932) (lf 14429905047) (lf 14429905047)) (node (lf 1548473) (lf 101166210285606) (lf 1548473) (lf 1548473)) (lf 15503777959) (lf 89620666875920)) (node (node (lf 8117414157133615939724) (lf 1080981565829988396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1044945627757707400) (lf 13288439878) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1675407238955417700) (lf 138549404860456))) (node (node (node (lf 13355835527) (lf 1080949679992307728) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 1099000916034355242) (lf 32439284441139) (lf 32439284441139)) (lf 14161584277) (lf 8658067569)) (node (node (lf 3422724115) (lf 7379508360984463310872) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 97865930522636) (lf 12416639129) (lf 12416639129)) (lf 139103053652125) (lf 3227975)) (node (node (lf 101715094446217) (lf 918833285130780712) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 115460130095146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742795) (lf 131954482479120)) (node (node (lf 2214830097) (lf 8855355988668131672116) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 15570141288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104664461493) (lf 837765199141748782))) (node (node (node (lf 83572078723204) (lf 117653515894800) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325524299827) (lf 122608834773062) (lf 64325524299827) (lf 64325524299827)) (lf 12618104419557713690646) (lf 3326217)) (node (node (lf 10182836929063844724740) (lf 9298059816646293913624) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109979) (lf 828739304498331660) (lf 138001260109979) (lf 138001260109979)) (lf 1876131) (lf 3375457)) (node (node (lf 14698127515) (lf 963880277192015912) (lf 14698127515) (lf 14698127515)) (node (lf 113812943986823) (lf 134152364916786) (lf 113812943986823) (lf 113812943986823)) (lf 1957999) (lf 918823944382414872)) (node (node (lf 88858040197222780681601030) (lf 8855401035659521736776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 990895279363031100) (lf 51132458639373) (lf 51132458639373)) (lf 16443580601) (lf 1135014320561684532))))) (node (node (node (node (node (lf 155653) (lf 981884785264377910) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 7896134317226884448332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 909834882774548548) (lf 121509793849485) (lf 121509793849485)) (lf 16376463544)) (node (node (lf 1138699) (lf 819754091852234768) (lf 1138699) (lf 1138699)) (node (lf 64325524299797) (lf 122609103372362) (lf 64325524299797) (lf 64325524299797)) (lf 1108007568553951382) (lf 3195157)) (node (node (lf 10268876947) (lf 9298077831044803428376) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486385306) (lf 882782500026875916) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1990891) (lf 3195235)) (node (node (lf 8043618171440365453450) (lf 1080976068271767592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 115461069619256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194319) (lf 1134996726496591896))) (node (node (node (lf 1335443) (lf 1080976073842098252) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1004393986301149204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 647245) (lf 68727329366109)) (node (node (lf 42333143965709) (lf 963882476215304208) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 97865662087176) (lf 1499191) (lf 1499191)) (lf 121510733373595) (lf 3162407)) (node (node (lf 3691192343) (lf 918820090991181852) (lf 3691192343) (lf 3691192343)) (node (lf 103916399665309) (lf 115458653700116) (lf 103916399665309) (lf 103916399665309)) (lf 7047274567) (lf 3375485)) (node (node (lf 121506840682645) (lf 1080963973643681836) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 111063828348996) (lf 57729259970569) (lf 57729259970569)) (lf 16577896691) (lf 95668450738216))) (node (node (node (lf 882786900221427845) (lf 918817891967762448) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745452175) (lf 14966997074) (lf 11745452175) (lf 11745452175)) (lf 12470512453668770955282) (lf 1056891)) (node (node (lf 3154239495) (lf 963853888912687128) (lf 3154239495) (lf 3154239495)) (node (lf 1107986125593821334) (lf 7231952413996934955016) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6241755165) (lf 3506491)) (node (node (lf 31337759285257) (lf 102258474057768) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 115459861659686) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 107214463729680)) (node (node (lf 1319067) (lf 7896026217641687826484) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 13556875338) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980549875) (lf 102265520603180))) (node (node (node (lf 1122313) (lf 112155286634512) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 1099000916571226162) (lf 133603213598867) (lf 133603213598867)) (lf 16443285653) (lf 3219847)) (node (node (lf 12013707411) (lf 7379517368183718068248) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 111060070252556) (lf 1531963) (lf 1531963)) (lf 761945) (lf 3211601)) (node (node (lf 828746454143238280) (lf 1135006070465789992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490495621) (lf 134151828045866) (lf 13490495621) (lf 13490495621)) (lf 16846250187) (lf 89620398571544)) (node (node (lf 1319069) (lf 7896107283534492270646) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 828760195219259442) (lf 59928551710789) (lf 59928551710789)) (lf 2023655) (lf 981880387217866798)))) (node (node (node (node (lf 1106053) (lf 918841538850160698) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 9298122895628379537484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713499443340) (lf 990899677409542212) (lf 112713499443340) (lf 112713499443340)) (lf 8255135803)) (node (node (lf 9597722763) (lf 963869282075574288) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995733) (lf 1099000918718709842) (lf 103915996995733) (lf 103915996995733)) (lf 5973401625) (lf 3424537)) (node (node (lf 86321931657349) (lf 9298122867041077215256) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064504349) (lf 909804096448970764) (lf 33539064504349) (lf 33539064504349)) (lf 1990819) (lf 3309929)) (node (node (lf 51131384569869) (lf 1080981565829988392) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166964805) (lf 12348915768) (lf 48933166964805) (lf 48933166964805)) (lf 16040911055) (lf 89620667007004))) (node (node (node (lf 872488965) (lf 981902379597906006) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 1004418175557320724) (lf 837765199679471754) (lf 837765199679471754)) (lf 647185) (lf 114852675792889672658288700)) (node (node (lf 81000834017446539126980612) (lf 963883575726948368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 108860778528776) (lf 101717107957927) (lf 101717107957927)) (lf 138003407790235) (lf 3244331)) (node (node (lf 10268893319) (lf 8855256896282189807644) (lf 10268893319) (lf 10268893319)) (node (lf 16980091061) (lf 9932996628) (lf 16980091061) (lf 16980091061)) (lf 16577798375) (lf 3506557)) (node (node (lf 103914386137229) (lf 963880277192015916) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745161) (lf 127556503011396) (lf 57730333745161) (lf 57730333745161)) (lf 16577880275) (lf 109962102112296))) (node (node (node (lf 4765048839) (lf 1080947480969019408) (lf 4765048839) (lf 4765048839)) (node (lf 16040452239) (lf 1826924) (lf 16040452239) (lf 16040452239)) (lf 16309248211) (lf 2056439)) (node (node (lf 13892706439) (lf 819738698689380376) (lf 13892706439) (lf 13892706439)) (node (lf 31339772715033) (lf 882780299661443080) (lf 31339772715033) (lf 31339772715033)) (lf 14832853149) (lf 3195205)) (node (node (lf 84628054252200188107210772) (lf 117653515894824) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 11140956198) (lf 1614019) (lf 1614019)) (lf 15638257865) (lf 112163272884240)) (node (node (lf 1269911) (lf 8855274923874838855732) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 14764703832) (lf 113813212455051) (lf 113813212455051)) (lf 16980549861) (lf 113260637044780))) (node (node (node (lf 40134926016521) (lf 131948911853584) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929061900174174208146) (lf 1004413780731969604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 134154513055892) (lf 3293443)) (node (node (lf 12013756563) (lf 7379535382582227583000) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 127552744914956) (lf 103916399648923) (lf 103916399648923)) (lf 942183) (lf 3342675)) (node (node (lf 3959660571) (lf 963870381587218472) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 108863597101106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727060930637) (lf 810737553325326360)) (node (node (lf 417827) (lf 7896125307828606435400) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 8117450199120411656248) (lf 59928551710733) (lf 59928551710733)) (lf 16577880247) (lf 900827139937992756)))) (node (node (node (node (lf 1597573) (lf 918844288233209928) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 1004384089891045384) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 945866979670638666) (lf 1695823) (lf 1695823)) (lf 16980598971)) (node (node (lf 11476787339) (lf 963870381587218448) (lf 11476787339) (lf 11476787339)) (node (lf 134702859493557) (lf 134155384815724) (lf 134702859493557) (lf 134702859493557)) (lf 1794139) (lf 3440925)) (node (node (lf 10268876933) (lf 810733698323644444) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860061) (lf 91269397528596) (lf 68723570860061) (lf 68723570860061)) (lf 7047258181) (lf 3482023)) (node (node (lf 86322065875085) (lf 1135039055815114792) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528713) (lf 111063291478076) (lf 4899528713) (lf 4899528713)) (lf 1974385) (lf 878300893853155356))) (node (node (node (lf 4630618117) (lf 1135039060579942512) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 14966636582) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 925769) (lf 139105067245789)) (node (node (lf 85771370446980) (lf 1135026961187029008) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 9127690248) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956933029609626) (lf 3424567)) (node (node (lf 14429642899) (lf 9298059818845317169180) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 909808495837659156) (lf 516155) (lf 516155)) (lf 16040911015) (lf 3506559)) (node (node (lf 6936696433977169445004) (lf 1080976068271767596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 115462009143366) (lf 128106595131529) (lf 128106595131529)) (lf 16309182643) (lf 117660831105064))) (node (node (node (lf 11208302727) (lf 810733698323546128) (lf 11208302727) (lf 11208302727)) (node (lf 1974447) (lf 122606687289382) (lf 1974447) (lf 1974447)) (lf 16443482323) (lf 2023647)) (node (node (lf 1140957193) (lf 1080947480969183256) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 81373255860236) (lf 12416639157) (lf 12416639157)) (lf 16980353229) (lf 3342661)) (node (node (lf 101715094462601) (lf 819754091852234792) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 103365502009386) (lf 1613893) (lf 1613893)) (lf 16175145161) (lf 117653516083216)) (node (node (lf 1826967) (lf 8855337974269622157364) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 127558113624156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16443547829) (lf 810743601377476654))) (node (node (node (lf 79791760605869319544422404) (lf 109955994976272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638579221) (lf 122608700719172) (lf 31339638579221) (lf 31339638579221)) (lf 48934106587207) (lf 3211529)) (node (node (lf 1220629) (lf 7896107267041817853976) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 7231952416195958210572) (lf 138001394393243) (lf 138001394393243)) (lf 1925349) (lf 3490139)) (node (node (lf 10537361555) (lf 1135009369000722472) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 120958225186866) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 110016824881924623630630988) (lf 878304192119652376)) (node (node (lf 1368103) (lf 8043708267617806041160) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 101162318233656) (lf 7315628109) (lf 7315628109)) (lf 16577896681) (lf 981891933230809140)))) (node (node (node (node (lf 1597575) (lf 1135017070347386952) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 990868890009985036) (lf 32438747504683) (lf 32438747504683)) (lf 999912930287337614) (lf 16846250171)) (node (node (lf 13624500363) (lf 981894675969933328) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520925874) (lf 81372987424776) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 121510733439179) (lf 3359007)) (node (node (lf 12147990677) (lf 918820090991149084) (lf 12147990677) (lf 12147990677)) (node (lf 68723570745373) (lf 103364025614356) (lf 68723570745373) (lf 68723570745373)) (lf 16443580645) (lf 3252619)) (node (node (lf 121506572230797) (lf 918833285130780716) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028805) (lf 127555966140476) (lf 7047028805) (lf 7047028805)) (lf 1990771) (lf 918841536836894748))) (node (node (node (lf 13221568645) (lf 810731499300257808) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 14966816828) (lf 59927477723149) (lf 59927477723149)) (lf 1728595) (lf 139105000128700)) (node (node (lf 112160656171140) (lf 83565836828696) (lf 112160656171140) (lf 112160656171140)) (node (lf 828762948696850582) (lf 6789149491433807593480) (lf 828762948696850582) (lf 828762948696850582)) (lf 8389369947) (lf 3309881)) (node (node (lf 7896026202252887867526) (lf 8855364982673246896156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548449) (lf 103365233573926) (lf 1548449) (lf 1548449)) (lf 9076870068535266164902) (lf 10939072528)) (node (node (lf 8117414155484147122316) (lf 1080983764853276716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044945627757707400) (lf 134153707094086) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1675407238955417652) (lf 138551552344104))) (node (node (node (lf 11208417415) (lf 2953117712) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1004410480989077554) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16443400341) (lf 1056893)) (node (node (lf 5570207763) (lf 7600869289869380583448) (lf 5570207763) (lf 5570207763)) (node (lf 12416622745) (lf 101164465455116) (lf 12416622745) (lf 12416622745)) (lf 1135028616763637916) (lf 3260743)) (node (node (lf 101715631349897) (lf 927840484519739432) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953940559313576148996) (lf 11409227818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315742763) (lf 138549404860432)) (node (node (lf 270365) (lf 8855364995867386429492) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 134155988795496) (lf 1679437) (lf 1679437)) (lf 16980549813) (lf 918841538044854318))) (node (node (node (lf 900803497552822404) (lf 119852807585808) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412501) (lf 122608834936902) (lf 64324987412501) (lf 64324987412501)) (lf 118211661586583) (lf 3178765)) (node (node (lf 10182836931262867980292) (lf 7600977376260437671960) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260044443) (lf 8117414146134136815628) (lf 138001260044443) (lf 138001260044443)) (lf 1925351) (lf 3408225)) (node (node (lf 12550627475) (lf 981894675969933352) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 103366441533496) (lf 118210990497927) (lf 118210990497927)) (lf 7584211023) (lf 918841536568459288)) (node (node (lf 88859811084653856798556166) (lf 9298122893429356281928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 7453376426261984362564) (lf 59928551661581) (lf 59928551661581)) (lf 16510779624) (lf 837769597188259894))))) (node (node (node (node (node (lf 90119) (lf 1135007172595253302) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 8855365009061525962828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 909834884116725828) (lf 121509793800333) (lf 121509793800333)) (lf 2056315)) (node (node (lf 2885787659) (lf 900818886352863248) (lf 2885787659) (lf 2885787659)) (node (lf 93091568025198314593337364) (lf 1099000918181838922) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108007568553853078) (lf 3277077)) (node (node (lf 99516339626131) (lf 7896134288639582126104) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 7453376395475658784780) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925315) (lf 3309923)) (node (node (lf 1286173) (lf 1135019264605519912) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 12348751928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194287) (lf 1135014318682636312))) (node (node (node (lf 1597587) (lf 1135019269370642508) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 1004410478975811604) (lf 102816082649227) (lf 102816082649227)) (lf 647241) (lf 68727329366077)) (node (node (lf 42334217707533) (lf 981896874993221648) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 101164197019656) (lf 31339772796967) (lf 31339772796967)) (lf 138003542139035) (lf 3424553)) (node (node (lf 5838675991) (lf 927827290380140572) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021045) (lf 9932832788) (lf 139100906021045) (lf 139100906021045)) (lf 7047274535) (lf 3391869)) (node (node (lf 103914654638221) (lf 1080966172666970156) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047159881) (lf 115461874925636) (lf 7047159881) (lf 7047159881)) (lf 16846332147) (lf 98966985670696))) (node (node (node (lf 1105927) (lf 927825091356721168) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 1826904) (lf 16040452267) (lf 16040452267)) (lf 14698602707) (lf 1007735)) (node (node (lf 11745222795) (lf 1080947480969150488) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 828737104132898824) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3350935)) (node (node (lf 48929945329673) (lf 109955994976296) (lf 48929945329673) (lf 48929945329673)) (node (lf 581699) (lf 11140792358) (lf 581699) (lf 581699)) (lf 13282128667113555558440) (lf 100066497314832)) (node (node (lf 1319063) (lf 8855256909476329340980) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 134153975529546) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2007283) (lf 109962102112300))) (node (node (node (lf 22541129293831) (lf 113254932480016) (lf 22541129293831) (lf 22541129293831)) (node (lf 6863008549520194945170) (lf 1004413779926663224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 134155184259268) (lf 3227907)) (node (node (lf 14161191059) (lf 7896026202248525037592) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 115458116829196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1585337443753328672) (lf 3162451)) (node (node (lf 828750302635278472) (lf 837769590141796392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15369609413) (lf 101167015591986) (lf 15369609413) (lf 15369609413)) (lf 16846250155) (lf 107212584615960)) (node (node (lf 1319065) (lf 8855337975369133785142) (lf 1319065) (lf 1319065)) (node (lf 42336231399437) (lf 8117414167024857743410) (lf 42336231399437) (lf 42336231399437)) (lf 2023639) (lf 1135002774548742190)))) (node (node (node (node (lf 1138821) (lf 963877535123947578) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 9298140910026889052236) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027404) (lf 909835983628353606) (lf 120960038027404) (lf 120960038027404)) (lf 16980599027)) (node (node (lf 10403029131) (lf 981883680853491728) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460787) (lf 14966161496) (lf 134702859460787) (lf 134702859460787)) (lf 48934106505241) (lf 3490073)) (node (node (lf 99516339658901) (lf 8855419023669752184856) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723570860085) (lf 909804097791148044) (lf 68723570860085) (lf 68723570860085)) (lf 8929278100447367282850) (lf 3244397)) (node (node (lf 85835946946058649289785356) (lf 1135024762163740712) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259987013) (lf 134152767569976) (lf 57729259987013) (lf 57729259987013)) (lf 16040911023) (lf 783715955829489692))) (node (node (node (lf 1409359877) (lf 1135024766928781398) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 122605479329812) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 630857) (lf 114852675792889672121417788)) (node (node (lf 81000834017453136196747268) (lf 981897974504865808) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101717107957911) (lf 9127526408) (lf 101717107957911) (lf 101717107957911)) (lf 9224371956933029675210) (lf 3457327)) (node (node (lf 12282175639) (lf 7600959364060951412764) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 134150351650836) (lf 16980091037) (lf 16980091037)) (lf 15638257863) (lf 3539325)) (node (node (lf 121506572181645) (lf 1080973869248479276) (lf 121506572181645) (lf 121506572181645)) (node (lf 128106595147973) (lf 13154222148) (lf 128106595147973) (lf 128106595147973)) (lf 16577880243) (lf 109964249595944))) (node (node (node (lf 79187223900077411688054791) (lf 1134990677302771728) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 96218744414351) (lf 16376389748) (lf 96218744414351) (lf 96218744414351)) (lf 14698569875) (lf 2056431)) (node (node (lf 13892968591) (lf 900803493190008856) (lf 13892968591) (lf 13892968591)) (node (lf 31339638497305) (lf 891787498916200456) (lf 31339638497305) (lf 31339638497305)) (lf 139103053766861) (lf 3227973)) (node (node (lf 84628054252200188107210760) (lf 131948911886376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 134151559610406) (lf 1630403) (lf 1630403)) (lf 16175145189) (lf 113260637044752)) (node (node (lf 1269903) (lf 7600959377255090946100) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 15570108504) (lf 129207314784459) (lf 129207314784459)) (lf 2072821) (lf 117658683621420))) (node (node (node (lf 40134926082057) (lf 138546786926608) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061901273685835922) (lf 1004418178778546244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1098999269451923604) (lf 3350935)) (node (node (lf 14161240211) (lf 8855274908481676066840) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 9396125708) (lf 138001394393267) (lf 138001394393267)) (lf 942187) (lf 3424599)) (node (node (lf 6107144219) (lf 1080963973643681832) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 111062620389426) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 878300893584719896)) (node (node (lf 1368227) (lf 8855355999663247949896) (lf 1368227) (lf 1368227)) (node (lf 6241755205) (lf 882806689282687032) (lf 6241755205) (lf 6241755205)) (lf 16577781975) (lf 918841538447507508)))) (node (node (node (node (lf 1138823) (lf 927851487487967304) (lf 1138823) (lf 1138823)) (node (lf 1333122668064743462) (lf 14966390792) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 5302214727) (lf 111057922883658) (lf 5302214727) (lf 5302214727)) (lf 16846315739)) (node (node (lf 13624270987) (lf 918844280247222288) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 76974940848136) (lf 134702591025301) (lf 134702591025301)) (lf 51133398278219) (lf 3473693)) (node (node (lf 12147957909) (lf 819740897712603164) (lf 12147957909) (lf 12147957909)) (node (lf 33538661785629) (lf 93468420816916) (lf 33538661785629) (lf 33538661785629)) (lf 7852630117) (lf 3178869)) (node (node (lf 103914386186389) (lf 900815587817930796) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166964745) (lf 115461338054716) (lf 48933166964745) (lf 48933166964745)) (lf 7584194665) (lf 819744752848519196))) (node (node (node (lf 4630683653) (lf 702645106632753168) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 14966669354) (lf 33538124898317) (lf 33538124898317)) (lf 598033) (lf 139105067245757)) (node (node (lf 112159649513604) (lf 1135039055815114768) (lf 112159649513604) (lf 112159649513604)) (node (lf 100617327796375) (lf 134149546344456) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956382669815962) (lf 3473719)) (node (node (lf 12282159239) (lf 7600977378459460927516) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 93469628776486) (lf 516151) (lf 516151)) (lf 16577781959) (lf 3539327)) (node (node (lf 8117288054694580748428) (lf 1135019264605519916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127556839325892) (lf 13288276038) (lf 127556839325892) (lf 127556839325892)) (lf 9224480056519836713138) (lf 119857706909736))) (node (node (node (lf 13355786375) (lf 900805692213133328) (lf 13355786375) (lf 13355786375)) (node (lf 1966254) (lf 1099000915765919782) (lf 1966254) (lf 1966254)) (lf 14832787605) (lf 1958111)) (node (node (lf 10035172900632860393480) (lf 7379481339386699038744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416639129) (lf 91268860657676) (lf 12416639129) (lf 12416639129)) (lf 14832738461) (lf 3162439)) (node (node (lf 88520954912905) (lf 837768490630152232) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940561512800755778) (lf 107763548586026) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1080992019110461640) (lf 119859854393360)) (node (node (lf 999887088542466190) (lf 9298059832039456702516) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634004080183119200394) (lf 14764834908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007221) (lf 878300895061114926))) (node (node (node (lf 110511187370119) (lf 112155286667280) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864371) (lf 1004413780866187334) (lf 64325255864371) (lf 64325255864371)) (lf 48934106587159) (lf 3260681)) (node (node (lf 29139004497941) (lf 8043681219631762702360) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 7453313345080875483148) (lf 102816351084699) (lf 102816351084699)) (lf 1990885) (lf 3539291)) (node (node (lf 10537361547) (lf 918844280247222312) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 127555295051826) (lf 118211393167559) (lf 118211393167559)) (lf 110016382146554406048989228) (lf 900803493189935128)) (node (node (lf 30239724216359) (lf 8855365006862502707272) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315496973) (lf 990893080339775544) (lf 7315496973) (lf 7315496973)) (lf 16577896633) (lf 1080971125033140276)))) (node (node (node (node (lf 1204363) (lf 927853686511222860) (lf 1204363) (lf 1204363)) (node (lf 32438613270539) (lf 122604942622732) (lf 32438613270539) (lf 32438613270539)) (lf 1071978770998050958) (lf 16846119099)) (node (node (lf 7453250302387237781643) (lf 1080973869248479248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296319124) (lf 8117233999950018412552) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 138003542139091) (lf 3408159)) (node (node (lf 12147925125) (lf 1080949679992406044) (lf 12147925125) (lf 12147925125)) (node (lf 12685107381) (lf 107762072190996) (lf 12685107381) (lf 12685107381)) (lf 15638241477) (lf 3449251)) (node (node (lf 121508719730843) (lf 1080962874132037676) (lf 121508719730843) (lf 121508719730843)) (node (lf 4899512329) (lf 12617351228) (lf 4899512329) (lf 4899512329)) (lf 7852679251) (lf 963877533110681628))) (node (node (node (lf 10000375941) (lf 819738698689216528) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 14966882372) (lf 1433647) (lf 1433647)) (lf 50033618214931) (lf 1139548161054572732)) (node (node (lf 1171471) (lf 810731499300388888) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277862) (lf 747672312182259720) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 6241869853) (lf 3326265)) (node (node (lf 1253401) (lf 9298140883638609985564) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 107763280150566) (lf 1515681) (lf 1515681)) (lf 1908841) (lf 10939105296)) (node (node (lf 8117414157133615890572) (lf 1135039055815114796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127556839325832) (lf 115462277578826) (lf 127556839325832) (lf 127556839325832)) (lf 1675403390463279156) (lf 95668450738220))) (node (node (node (lf 13355901063) (lf 98959536488464) (lf 13355901063) (lf 13355901063)) (node (lf 102816619602099) (lf 1004413779524010034) (lf 102816619602099) (lf 102816619602099)) (lf 16443482309) (lf 1056881)) (node (node (lf 5570453523) (lf 7896017195049270280216) (lf 5570453523) (lf 5570453523)) (node (lf 1515701) (lf 103363488743436) (lf 1515701) (lf 1515701)) (lf 1827035) (lf 3162443)) (node (node (lf 6789122479188201341064) (lf 963869282075574312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11953940561512599404548) (lf 120957688315946) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7181262891) (lf 138551552344080)) (node (node (lf 270361) (lf 8855401024664405458996) (lf 270361) (lf 270361)) (node (lf 5167996997) (lf 16375513196) (lf 5167996997) (lf 5167996997)) (lf 2023543) (lf 927837191689322542))) (node (node (node (lf 109960357789828) (lf 131948911886352) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538930286613) (lf 1099000917913403462) (lf 33538930286613) (lf 33538930286613)) (lf 135804116066455) (lf 3326221)) (node (node (lf 10182836931263069331460) (lf 7896125281440327368728) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846779546229620890) (lf 7305793435686459179020) (lf 846779546229620890) (lf 846779546229620890)) (lf 1990887) (lf 3440993)) (node (node (lf 14698111123) (lf 1080973869248479272) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 107764488110136) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7584210991) (lf 963859940656201752)) (node (node (lf 100617059360903) (lf 8855419050058031251528) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468941) (lf 891820484265033796) (lf 59929625468941) (lf 59929625468941)) (lf 135256306679992) (lf 900827140072210486))))) (node (node (node (node (node (lf 155659) (lf 1135014320695902262) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 8043744298613848326220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 945863681135755332) (lf 120960038027460) (lf 120960038027460)) (lf 8389615707)) (node (node (lf 5033271307) (lf 918833285130780688) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740181) (lf 122609640079442) (lf 101716973740181) (lf 101716973740181)) (lf 9076798001593970114710) (lf 3293461)) (node (node (lf 10537312403) (lf 8855364980474223640600) (lf 10537312403) (lf 10537312403)) (node (lf 1548349) (lf 891789699281633292) (lf 1548349) (lf 1548349)) (lf 1925283) (lf 3178857)) (node (node (lf 33537050976269) (lf 1080977167783411752) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 120958627840056) (lf 1646665) (lf 1646665)) (lf 16040943823) (lf 89620666974236))) (node (node (node (lf 7158066364012550996100) (lf 1080977171206242382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1004411578487455764) (lf 129205167055019) (lf 129205167055019)) (lf 5302198289) (lf 68726792364093)) (node (node (lf 42334217805837) (lf 1080976068271767568) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 103363220307976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 120410684874907) (lf 3457321)) (node (node (lf 5838921751) (lf 1080949679992438812) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 120956211920916) (lf 139100906021021) (lf 139100906021021)) (lf 6912794663) (lf 3416479)) (node (node (lf 121506840682637) (lf 918844280247222316) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973286921) (lf 13154058308) (lf 5973286921) (lf 5973286921)) (lf 16443662547) (lf 100066497314856))) (node (node (node (lf 2617319431) (lf 963853888912556048) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 14967079004) (lf 11745419407) (lf 11745419407)) (lf 16309215443) (lf 1007679)) (node (node (lf 13892706443) (lf 1134990677302902808) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 8117396129536604045320) (lf 31339772813353) (lf 31339772813353)) (lf 14832853197) (lf 3547567)) (node (node (lf 48932092846101) (lf 112155286667304) (lf 48932092846101) (lf 48932092846101)) (node (lf 614467) (lf 120957419880486) (lf 614467) (lf 614467)) (lf 16175145191) (lf 102265520603152)) (node (node (lf 1319055) (lf 9297978767246163886132) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 14093582418) (lf 120410416455883) (lf 120410416455883)) (lf 16443662517) (lf 109964249595948))) (node (node (node (lf 22541666230281) (lf 117653515862032) (lf 22541666230281) (lf 22541666230281)) (node (lf 8929061901273753084066) (lf 1004418177973239864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 120960373522580) (lf 3260675)) (node (node (lf 12013723795) (lf 8855256894083166552088) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 9395961868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 843877) (lf 3195219)) (node (node (lf 828750302635262088) (lf 900819985864507432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13758931077) (lf 103366038880306) (lf 13758931077) (lf 13758931077)) (lf 15772246187) (lf 783715955561054232)) (node (node (lf 319523) (lf 8855337977568157040698) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 846777892263657528) (lf 59929625469003) (lf 59929625469003)) (lf 2023607) (lf 819754099167117364)))) (node (node (node (node (lf 1204357) (lf 1135009371618508858) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 8855401038958056620110) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 945864780647383110) (lf 990904631520952460) (lf 990904631520952460)) (lf 16980599019)) (node (node (lf 11476770955) (lf 1080962874132037648) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 134155384815704) (lf 134702322573461) (lf 134702322573461)) (lf 5973286937) (lf 3375389)) (node (node (lf 10537345173) (lf 9298239960631389061144) (lf 10537345173) (lf 10537345173)) (node (lf 33539064438813) (lf 945832894810177548) (lf 33539064438813) (lf 33539064438813)) (lf 7315726437) (lf 3260781)) (node (node (lf 85837127663781805736280084) (lf 1080983764853276712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973286983) (lf 107764756545596) (lf 5973286983) (lf 5973286983)) (lf 16040714415) (lf 878297595318222876))) (node (node (node (lf 4630585349) (lf 1080983770423492698) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 990873288056496148) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 925773) (lf 114852565098911132447113276)) (node (node (lf 112710479093899) (lf 1080977167783411728) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669491) (lf 120955406614536) (lf 135802102669491) (lf 135802102669491)) (lf 8191345281055680184474) (lf 3162419)) (node (node (lf 14429659287) (lf 8043681221830785957916) (lf 14429659287) (lf 14429659287)) (node (lf 139100905971869) (lf 6789203541226405904404) (lf 139100905971869) (lf 139100905971869)) (lf 15638257831) (lf 3359103)) (node (node (lf 121508719730837) (lf 927853678659469356) (lf 121508719730837) (lf 121508719730837)) (node (lf 110514274869385) (lf 134153572876356) (lf 110514274869385) (lf 110514274869385)) (lf 16846315731) (lf 113260637044776))) (node (node (node (lf 9597689991) (lf 85764591550480) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 1004413778718703654) (lf 131403384971407) (lf 131403384971407)) (lf 8929206034056095482002) (lf 2056415)) (node (node (lf 927837190347636870) (lf 918817891967926296) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11511025036863824265240) (lf 990866690986934280) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 121510733389981) (lf 3260741)) (node (node (lf 84122774184073) (lf 138546786959400) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 97867943788586) (lf 1663171) (lf 1663171)) (lf 132506789388489) (lf 113262784528400)) (node (node (lf 1826971) (lf 7896107282434980642868) (lf 1826971) (lf 1826971)) (node (lf 129206375243915) (lf 884824) (lf 129206375243915) (lf 129206375243915)) (lf 16980549813) (lf 117660831105068))) (node (node (node (lf 79791760533807327459983364) (lf 98959536521232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482805) (lf 122608700555332) (lf 1482805) (lf 1482805)) (lf 134155184144532) (lf 3490055)) (node (node (lf 14161436819) (lf 7527172385566955733016) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 134149814779916) (lf 103916399583387) (lf 103916399583387)) (lf 106994141370981130044981282) (lf 3277145)) (node (node (lf 6107127827) (lf 1135007169977434152) (lf 6107127827) (lf 6107127827)) (node (lf 98530627489893313900199942) (lf 115460666966066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129722466349) (lf 819744752580083736)) (node (node (lf 1400995) (lf 9298077857433082495048) (lf 1400995) (lf 1400995)) (node (lf 7315497029) (lf 909828287046959160) (lf 7315497029) (lf 7315497029)) (lf 16577781943) (lf 927848737702264884)))) (node (node (node (node (lf 1204359) (lf 963880284506996808) (lf 1204359) (lf 1204359)) (node (lf 1333122667058085896) (lf 14966423564) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449731147) (lf 1098989367538319434) (lf 7449731147) (lf 7449731147)) (lf 16846315707)) (node (node (lf 11476885643) (lf 927851479636181008) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460757) (lf 6789032397843495747592) (lf 134702859460757) (lf 134702859460757)) (lf 12765696388745191374874) (lf 3490077)) (node (node (lf 99516339626117) (lf 837755296490520604) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570810925) (lf 97866467393556) (lf 68723570810925) (lf 68723570810925)) (lf 7315693637) (lf 3277173)) (node (node (lf 121506572230805) (lf 819754091852234796) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 12617187388) (lf 57729259986953) (lf 57729259986953)) (lf 16175194345) (lf 878301993364799516))) (node (node (node (lf 9463472261) (lf 83565568262160) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723179) (lf 14966734898) (lf 59927477723179) (lf 59927477723179)) (lf 925713) (lf 139104664395965)) (node (node (lf 112160656171146) (lf 702645107438092312) (lf 112160656171146) (lf 112160656171146)) (node (lf 135801968418983) (lf 6272640657369000624136) (lf 135801968418983) (lf 135801968418983)) (lf 1810525) (lf 3506487)) (node (node (lf 14429642887) (lf 8043699236229295472668) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 97867675353126) (lf 516143) (lf 516143)) (lf 16577781927) (lf 107214463729699)) (node (node (lf 8117414157133615939732) (lf 1080977167783411756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514207752328) (lf 127556637229126) (lf 110514207752328) (lf 110514207752328)) (lf 2007157) (lf 131952334995496))) (node (node (node (lf 11208351879) (lf 927827290380009488) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 122606955724842) (lf 1466419) (lf 1466419)) (lf 16443400389) (lf 137455464202462)) (node (node (lf 1204243) (lf 8855220865286147522584) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 93467883945996) (lf 1515703) (lf 1515703)) (lf 16980353181) (lf 3211591)) (node (node (lf 101715631349909) (lf 900818886352863272) (lf 101715631349909) (lf 101715631349909)) (node (lf 11953832472922519257092) (lf 108863060230186) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1925227) (lf 131952334995472)) (node (node (lf 2214830105) (lf 7600977391653600460852) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 134155183489116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980549861) (lf 819750800632234030))) (node (node (node (lf 110511187370117) (lf 113254932512784) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538661834773) (lf 1004418178912763974) (lf 33538661834773) (lf 33538661834773)) (lf 48934106488855) (lf 3293449)) (node (node (lf 10182836931263069331474) (lf 8855337958876459368472) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001260109995) (lf 8117396131735627300876) (lf 138001260109995) (lf 138001260109995)) (lf 1876163) (lf 3318163)) (node (node (lf 12550643867) (lf 927851479636181032) (lf 12550643867) (lf 12550643867)) (node (lf 127007486189767) (lf 11946262578) (lf 127007486189767) (lf 127007486189767)) (lf 110016824868412175078228012) (lf 900827138058944536)) (node (node (lf 56628540153895) (lf 9298086864632337252424) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468997) (lf 1044936275868319800) (lf 59929625468997) (lf 59929625468997)) (lf 16577798329) (lf 1135006073083625524)))) (node (node (node (node (lf 1335435) (lf 963882483530252364) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1099000914021089292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1071978770998018190) (lf 9298289549712696230074)) (node (node (lf 1155085) (lf 1135017065582231568) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574676) (lf 91268592222216) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 121510733439131) (lf 3473695)) (node (node (lf 6641530511650192507012) (lf 1134992876326158364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685107357) (lf 108861583835156) (lf 12685107357) (lf 12685107357)) (lf 16443547845) (lf 3187075)) (node (node (lf 88521223348365) (lf 900819985864507436) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745221) (lf 134153036005436) (lf 57730333745221) (lf 57730333745221)) (lf 7852679219) (lf 1134996726765027356))) (node (node (node (lf 13221601413) (lf 837753097467133968) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 14966898758) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 63228026183699) (lf 139104999932092)) (node (node (lf 3154255887) (lf 900803493189976088) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277846) (lf 6936741458422261956616) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 68725718605853) (lf 3359035)) (node (node (lf 31337759301641) (lf 98959536521256) (lf 31337759301641) (lf 31337759301641)) (node (lf 12617973920) (lf 108862791794726) (lf 12617973920) (lf 12617973920)) (lf 62129454227497) (lf 95668450738192)) (node (node (lf 221207) (lf 8855337970971087274030) (lf 221207) (lf 221207)) (node (lf 127556839309448) (lf 13556711498) (lf 127556839309448) (lf 127556839309448)) (lf 13724936101522781798452) (lf 98966985670700))) (node (node (node (lf 13356032135) (lf 100059182333968) (lf 13356032135) (lf 13356032135)) (node (lf 100617462112403) (lf 1004418177570586674) (lf 100617462112403) (lf 100617462112403)) (lf 14832672917) (lf 3162371)) (node (node (lf 10134659219) (lf 8855247886883911794712) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 107761535320076) (lf 12416622745) (lf 12416622745)) (lf 1827031) (lf 3244363)) (node (node (lf 720660063086346376) (lf 981883680853491752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13758963909) (lf 127554758180906) (lf 13758963909) (lf 13758963909)) (lf 16040943819) (lf 734172511369134104)) (node (node (lf 270353) (lf 8855419039062914973748) (lf 270353) (lf 270353)) (node (lf 5167996941) (lf 909818391442309158) (lf 5167996941) (lf 5167996941)) (lf 7986667575) (lf 963865988708352046))) (node (node (node (lf 109961364447366) (lf 138546786959376) (lf 109961364447366) (lf 109961364447366)) (node (lf 64325524332597) (lf 1004418179181199434) (lf 64325524332597) (lf 64325524332597)) (lf 1108007568553951430) (lf 3457297)) (node (node (lf 86321931657363) (lf 8043699234030272217112) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126003273486450858) (lf 7748515293456293724172) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1892547) (lf 3514795)) (node (node (lf 12550627467) (lf 1135017065582231592) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 108863999754296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175194347) (lf 963877532842246168)) (node (node (lf 127005875364007) (lf 9298140907827865796680) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 891820485607211076) (lf 121509793849541) (lf 121509793849541)) (lf 16510779576) (lf 918841538581725238))))))
set_option maxRecDepth 524288 in
private def p22247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5e37f86968d8b1bfc379468d8dfe1a3233ec6c50cf919e6362867880131bdc00446ad8e261ab2353c7130d4d1ac638e86b08ddb1c7437647058e4e1c92350c7310d4119ae398866a8de31cc437846bf8e621afa381c7110e2d1bbe38886ee8dbf1c6c36f46e38e421b8a34fc71f0d3d197e38f865e8dcb1c7c37246498e6a1922380c7330c911a86397864889df1c0c277469f8e0213ba34dc70509dd070635081c08cdf1a7c0e0466b8d360702026c66f0099002633580088ccf199c00446658cca002232fc65f00110b9619982e485cf0ccc17343c5868e0f12221c349088533ce0f78cf299a3193431f4cc583da3312658c4df196132fe0f78cd0991b0b6c65f42018a723232064c0c9040132261a78c8899170d3c6454c958b66325262ac34318a9314e0f88c5298ff0ccc63f4c75868a31d263cc34b18f131261a58c48985f1344617442189c21082115c1ef045508be0f7822e845b07bc116436b86960daa256c4dd09590f661a783d887a70d3c1e94c2983e230a220dc4e1083510662708418883f138420f420983da0822102c1ed0409082e0f6820a846307bc118424d81260932132c1f104c909a60f88268889f0d44227420383da080a1c1c34d0705121e26f8486890b137c242448389be120a136c1f104d9099e0f8826684d707c4135423383de08ca1c2c34d07090e061a6838086fb0d341be437f869a0dfa1eac34f07a90f5e1a783d688ff137c23f448189be1202687c583185512d626e84b48963137425844af89ba12ba259c4dd0965308e1a78c2299d70d346754ce585b2339265dc1ef1975313e26f8c4e837b07c40de4d0d8072332408f4d0b8296342637e868b8e3a1a2a683cc2d041214bc1dd4d05970e138c5c24d03821e057a103c539040d1a7634e81c09a0303ec652835a99ff036c66a46878dee1a1c07c46a58e3a1a92359c71d0d6533f602b81d499f716f467cc35b19ef1b4438c4cf581b23352679c243012608ba678cca90e3133be29b852f0bf933b6029805f077533ae02f8539070933a606480c5004d0d6e1a1835a99cf13fc00d8c8499cb179c09682be990f10bc6434ce399ba1662670c61109a218f234cc6c70d31337e30982fe99bb16042bf850c857704b415d4cdb80a6336601c807899af192c31c4cd5868600d407c8ca506b5334e1a8834b08d533461a785670a19333e01e8c4682bb070c0e5815c999b004c00d80789997330c6624cc9802e01e2663c26d004e08940bf8302998b014c1044cc38a6e14cc32b425b83d6096a385c6130601151629180490a8a01cc33bc70b0dee19da660c1ed0a5e081265fc1e506560cfa11fc0bf047d32f60bb81b89977159c04d8230997316342c4850c996f11cc248422183d2021411046618472198265ac3a30a260d6a659c64b0c01196632c862a996304bc2414c0b87d20f946054caf80660d72656c1c30396057a1aec51706b919861fd85170ab60d0c0f4808500661982368c6f70da132ae0e181cb02c932a637b8686994f165c32b4ca58da61a263628688994713ec27e861e985b14e461642018c9a08041284ca186860fbc28b8358993f14543128576993b02ec32b4c9b8bee195a64cc14501f11abe38f86ae992f2df41068b3c82cf2eb428a8bae82c7058c0e28166992b03bc22742a7866a0a9a649c6730d9532460178358991f0d3402c80cd0709081e0f6805f0492081a646c2ab1859322e04883d2991305e40ba83d2990f10dc21488a08d231bec307c7270d2118360f2812f02c902ee307860d0a1902de05b800d017532160f68206985b07b46164c8382da126220ec4e1019a1072640c12d03ca0b540b24c7f8c1605c41724c7d8c3615fc32b4c7b89ba187432b4c7980820daa63bc5cd0c7906f62d980ef04d106ee0dd81c3037931d6293804b06e519ce390867298e708f412a4c718c460ff42bb4c6f80560fd406980aa98db1b54364435586860d52635c34306b931a62ad82390ae9319e0f0816098cb02cc0c9819f03a9318e1ac857718c31b34386c71b0e19317e2c9825498bb06940594c5b8c4a16fa354c1e502c119a633487170b7d198611086a90cc21b241ae4c598be204e415f46dd8dba1c7c3644c5782aa053c0ea4c558a3200d41ae4c538b6218741354c5181b603ea627c5f10272120a626c1db0382139434d87310df11a1638886848cf71b7438f867a989717cc32b4c49807e0daa623c08f016502060f78aa080ff0204005807e988b0d3c2b3809b07a9310e0478241045d038608f801d0165037e07080df03a910762c7841c988313842c78420987f08dc5ae4c2783e20a3c6134c3d89c2107261dc24104a930e638f86dc8dab198436a47098e3e1aa235ec12f03a919b633686bc8dd319a437446638cc61c2236bc6630dad1a8e38f86a28d571c6c3554c378a4a151233fc7130cfd30d60998137004d30ce09a8131004d30c60958129004d30be3088179096130b602f8208985713741e3841c98530a1c0718268849b07b4126822a984f038c2d48268984b07140e581b8984705d40bc83d697d3308c5f783fb17d1308e1f583e517d930860f6801b09fe082a60fcc1f1842308c5cf4c1f983e09fc1388b78984709d45b34c2196f6307e5c6827916c9307621b8894983710c444e435786860d5a60ccc19183600ac5694c1b9536306601680311529) (q (ReplayFast.packedGroup 6 0x309c52d4a73948e0d0c38886c9187229042ac83e91485298604f840f1492137c32984dd15062a445468a8914e60f9424a85130066281c635848b0d9223fc372860105b2110c6138a609993003c6644c8b8806322a71fc04b0a4e0dc236fc6df18a1378e11c8de29c7b167c28c827b0b79342e09281dd0916196c68584e49c77137c2708e3a8cd319a43674e3b80aa0ebc1bf471784721c5a71cc503089d38de70486d29c6b13742708e338136159c1ec4e318b5209aa717c015016538b62118429120138ae47d842f120d38a638185b89b9f137c26e8c9494070ca40db48ab89c2137c6e78899085627c2451c4df09c2280c45184231155280e26f84e1085610c45014c9586a23252713c05506fd18c632d86309c4b18740c083029a4b017c6924e238a2216f2710c52f1c2137ee1208c8487d3021c1f48dfa9c3f14b41c04e1d84d6140c1184e1b8bf6386632885989c2f0ba41184e15845e384e27d8c849c1b159c1eb4ca987ea16542ba40ab810e0fac0554c5b85d209aa628c0870ab2383238cc28318b6061c38c8ca918a108862ad82390441384615582089c1f184c31d4543875216542a14e0d87d60f0a705c2ab04d1382634480f8890f17c42434e0786fa0e1402a83be888703742d084429c0b0f8c2ac85769c070514039470f8e061c3a700c6a303f537fe007801d016937f600a80b498b7167462d47178ab61c5a6fdc495078937e606d80f89bef06ac05c420b845a082c1154df581c609b26f8c085015533c62ae83c28e37036413d8df119e21c6a6f8c51104f637c26f9c3490dd21b6a6f8c59f0b7937be2a985fa841713ec00a820a9bdb05240394deb80aa0e0a6f4c0ef0b6609b26f3c3b300760daa6f2c0f919e216f26f1c085015937861d0835a9bbf023c1154397872e148c6eec04906e5376e29683829bb3168406e83489baf051c07c4dd585be04540b04dd380a6080a199c3330c121a826e8cdd1086e10a444b4dd1913a10ac4fa4dcf886a109445545ad8b6216b26e6c6090c59372e2e485d71971372604a808b0815371e0c0861d096137162e685fe8da3196c3684dc382d618241724dc1898a06426dfc6b30d8136f618884bb17f136ee463856d118936e60ed816d097a344e68984e49afb076c6be4db78912230a243c139090d36d60ee814c9343048c09289a09b6705cc0d94db181da03a40ea4c15982a2c441f28c08927b130426184b91279357e06585831abd36be0bb8302896705e41e684b29b5b13540588367082136ae32e856d0c0e12ec3164d6b845e161c6b54da98b1e033420f4d83824e360a6d3c0af07961022173c1710d7e0b9a24cc60b093136962118431085a225a6d1c1770e1535f60b5860b097a0b9c6be81909b43040c08980269b3f00dc0594d939b2605f41324d93837a364c1334d9d8aca08c26cdc0f503ae063a6ccc6070c59365e140827b054d36566be818e9b2716c42584d91807201ea6c7c25918fd363612c82e49b17038c1324d89827212126c3c12f09091b4627286d10c552f96132825917c936161a8834f095d34760bb81b698c713540e5812b025234746a08c629b07177c1534d81802e047a0e0c1270bbe07026bfcd39032135f634b86c29af700f40594d7986661afc33582e50242095c15f4d77839a12ca6bac67d0da535ce33186ca9ae300e438080269adf1c0403c4d6d8da213926b5c567187935a629a83829acf0de420d4d659982358e61683bc9ac304b40b04d5f86f2107a6aec4d3082135260b58d489ab705cc0ba80269a930c4c6a44d5982f206e26abc1d5056a09426aac1e1021e05826a9c173020e06da6a8c64b0c7d3386670845b036d353e2f486568b5b16b432b4cbd83c632f26a6c61b0605352e32882509a93182417346bd89be1af26a3c10b01fe009a6a2c35f077d343e68783c70196031c257844d004d350e08781629a3f05e468f4d41816204640da4d3f98660b0269ec61d096911e62ef812708f1098e30b817b04c60c1269dc6f10d1d1a76307869c9a731a643964d378b9218e224cc171093134d626a8d149a670d7c2054d31838e07440af4d2f825a0b02696c52f1a5134ae1e384069a53014c6424d278a5e321233fc1250299035633f80d49a4b14e41c14d2382da12fc690c6070931347e1e384b29a3b078408781b49a370f1c20e4d19830218742594d1786ea106a68ac35f0821344e34881909a2305ac0c84d07812202e2681c70100f91a562978cc48cff19fc34a4cfb8dd21b3a333c7030ccd332e0e88164998f139431686d18e0a1bea34dc6d10d351c06027805103a90026004869a838307043804cb5806e02cc657c01500f132662b68b8a9923146467d4c7183ea2ce2632c1e11a05318e057802698bb160c2cc4c4386ea1212605c60719051cd632d84c509c91cce07785b304d51cc631585150c591cbe0f88cc68e4f00f40704725807a3192390c34318c51c7e0f68d068a8b0e5c2a2471d83da332a38dc02d19311c5e28a8c708e270fac605471187f632ba37fc02f196908fe19b823e86bb0d0c1ae46f786863242379c03718b91b1e0f78c42844707a4111421f83d2087a1b9c34506e50aa619a82a883f7079c0fd41f983ce07e21e1c34707850d661a18358888300d41ab4349869211021b7c34506dd0dc61a283708d731b1c35c41c18dfe0702026c6ff0099) (ReplayFast.packedGroup 6 0x3bae12c8d829dd3025c0ea4ee786a20d2c2324ee59d9211aa626c4bd02da3132418c3511b8e20c2752c4c51d4a3702771c5610459381e70383b48f8f1f1c3e2850c9dc314a42aa4edf886a3aea76ec2bf057a04d46424e5785fe395c18041bf8cb603d426281be9db70d7c2374ed988960f1c2564ed7807a047a76ac4d503753b4e0f681f105793b46326863a837f075c27286fd0df61a2c30781bf02950cce199860906261c8c3154ecf899e0c4c0b58d94888f0dd42234e538b16394a766c48308fe04dc1c04ecb86a20d3423f4ec983e20d442d9850c8ecb1d8c3b2850c9d8f066c05c4ec585062f42761c27b16e13b062d9846a9d7f05145894ebd986a1212223c44708fd3aee43b842510e53ae6049822e97fb048c5fe4dcd8c0e05b43158d399a72063a6b6cd6d1b993ade35982a69d6b13040ee86309d67136431f4eb185d208b2757c01d002e033a10fc431043d18c66b686309d5b05641df4eab8ca217ea753c4371d4d3aa616b85fc9d4f10a443b4ea58d2213925f4cb2917d22f6a688c05508352fa613d8b7495f30e245d54af5861e3442579cbe915f22bcc1f18af49d47036c1a4413982720b02750c01700f536660b68d7f1b313a7e174829c9d3b114c62741bf837e063a6b9cd7306a93a6e4ed842b111d3a66435842910c93a5e02d820898b70a3462d4e9585c201fa749cbbb163e09ec5b54e85811a3a12748ce77175a0fc457649ef8ada15bc4f744cd899a18e2746ce8d1d1f0e9c1cc8aa89d1b2ab41ce8ba69787122c4fc4ba383020c121f0cba317862eb41f08bd4930b017c64248af8ada15bc4c248a7915e108c4534e8b830205e41984e8988a611fa743c00b1c5d3a160cc80b281c300f40704e8395963a0c554838b15553a0e1ca83a1174139ce0068e729d030bbc1184e7f836211ba73ec0e304d139ee0d880b69b63037c08f4bc189a6135c05b40e1835603825d4cdb1089d252e45d848b12952e8e5e08ba907ce2e8a5e0c3e307ee2f02649c02f192539e61d880551c3d26de21589b6992701c464986f695c72b8c5d183eb15bd2b8e1fd83e315c539de1f783f515bd39d604780b49ce7005403d4e7181ce09a2737c94d130615c44c94e6d8b3e3242735ccbb081539a600a822e9caf025c1174bfd891e2ff238cc5150e3132a62878ca89b83076c6e04c63838a318a722c4351cad381625e8e449b87145c7024d4189aa3502042c2390109133e1898dc28967133c2594d1f899e347a388c3430e211bfe1a186fe985f13746174e6787220e6c5d04e65807e1004683421f88562602042c0850ab6087a6f0c5191bc1398e24d83d69b1317c46c44dfb8a5214ac32b4de78a5e37ea4f9c51d1bcd22b628e8c48913722b444d842b13e5374672f8dd0896305e425848ad886a10944564bfd80da0b2c6da4acb95960e741c98bfc95972b341c48aca9cc3157c1ec4e5f886a10cc21288ae9cbb14c41c04e5b80b20752450c42d086a10944504e59886a10cc21688a69caf10c421b89ec9cab2c9413b8b7099fb330c104812b19f91dfe2d6826a8efb1df43bf850c850b09641424e538b0e1432728c08f0461393e32686389c9b078c19f4e4b8baa180a724c2df02c139160b68e449c8f076c0c74e4583b6064252cca851c6a2962721c27b146d390637283489baf11cc6ec4d758ca61802548c461148d2a3614482688c8f125c323866a8b4f169c2274a73885601ba07dcca501f529c601b805300f124d60478241045524b649a835f125929be00e8a6d801e02ca535c241060529a61af80b4887f137c270843e94c30c9c31e4a5b835635ea516c0db1bad28a601b807c8e43113c2354717867229a2383c6a30ce1150e26f84e10a85110e0ac8cda87fb1c1c2a040ad8daa31d2054ca21149602a471a8a49146a296c52380ad147a116452183fd08c629321fec50f0b3a1c5c3878a2c815b29145148a4d00660ff42ad8239010a143c1cf872106b2198436486d305c61b9433e828f015a28dc25f844308b6290a52dce35146a156c11c850f08be28f401983fb148a0e7c1ac86cd0e1a32a2516c6230b7128ae6b9835894530d0c38b8c610e2128962ce85bc9447007408f4a1381c6047a503c4151c7d1a7e6358d75015907ee2928047042207ea1f4c5130d3d02a65258a4107d60fa4054809f1492195427085950b32117c2058a05940a10ac453471382b201e234fc39b06b1150e2928523087f28cc6758a3e81530fa45248a29015210fc512851300660f941c683590d9230e420a8c51146110fe3298a2c815328a41f48a49144e281c0548a251462138426f8ceb144638ec5098047042200ac2288a2b03ce021c1a387130a1e156421f87070a8510fe32f843f0d3d02a65248a2907ca00cc2898c6b0152188451886cd0e1a0f9428985590b2a15ca47fc40b09b502a651488ff07d228a452483e50066144c63586c91872021c1e186d30cfa0d4c04f84dd081602a426d4a078ca6281c5128a2d88ba17ea503ca49145a021c289803307ca0e7c1ac86c918720f1447fc55914611c4e26f84e10a4a148c5118ceb144d1ba632985fa8153061421580a887d3194c1f485fa8dc3038c13543e987d22882147c5a901c60a3c13543e988b6118c04f84df0ca613742078a6114e629bc5368a6b14e212543898559140e0fa424586e111fe1ba430082d90886))) (q (ReplayFast.packedGroup 6 0x3fc62c184189e4705e46c24c41819a310209ac2d70bce0afc15e81d3026a3c8c32b410582e604140db4a0383c6280a6b0c2d91ac13fbe74f82a09c9304bc724419d801e00340ce81829fdb3fb45968279162d3fb613b828316f13fae45e848f12ad3fa6464848f1331344e16a82ba898705ac261830f014e344a29ac5350bca37aa72ec5831cb93f9e2f38dc4936f26dc43e49878856261a7f2c0ef189d11262f284489fc7194430043d1818e0f42793cf27175a143c5d545cb8b86172c2864fe18862223a085c1e1021605827efc3f100660d621fccb2904ee2dd21e8c3d1187903ee01a83f901f60d62483c42b120d3f762c18ef89fb717943004fd98bca120a7ebcfad1ed53f567ea8fd710b601b441c4fd780d601a445d4fd5928a21cc03388cc9b7f0c346c1c2591b1e36fc6c14ded808e08346f64fd3847a02127e8c56309420f5a7e7c54d1edd3f3604d8567045d34be2f38d2e832305ac18981909b3312fc6cc4487890e3162759c32d1d653f2e22e81b69a9f137c6a74fc98b5a09b2731c46f1cc611aa6f2c59d01b637920bec17d089a12ba7e3c3e506ad38b61238c849c270bac13646c78482384c3634e2b9c5a38aa322c64505c93e1e309863e9cd3081410184fb1cd13ba626c8f868d6b08ac0498ee88d4f1a9c35a4fc585ae179c300477b89f6140c1358edc8ef31dec3bc80269b4b03746d24fc387ea0fbc58045a783de169a7e0cd89130a04e27dfc5e7057d3ef66ad81b2980b30145d64fbb8ab615da004c1e700113ee6297835f0aa93ede20a838f08e627c21cbc473072d18c632d86309f6b00d458b4fb386722d9a142c2850d813ec626281db0da13ebe2f2847e9f5b17442e2850c8b1b163432b4d1383b6344a1bec52d06f93eae0f0815e9f5311142574d7f9afe18aa7d3c2d71c993e661ba8f989f4b060430e83009f470b847d0c1e5067d3e7e2968dea988717946214f9d85be058a7cdc5831dc13e66240847f03a2194420f4d778832106c3268d769a7b060469e4d958436365230ac6150c3214327cbc58318793e560d88e6487fb1b541fe4f9380760ebc7a94f91812202d27c7c0531bcd3e360468c5700f51b6e37786da9e0b022c0488c3c996317946584da58b42096a1e2c559078927a67828da5085627a27c5c5c30b96394a7c4c5e70cad383604d8e0c9efb017c7be4f87865e19027c2c54d0a8e14327c1c5e50bf93e0642e806911793dfe46c806711093df629c83809ef701b4035883a890b17b42424d9d85e236727bcc5ad04cd36560b58d951a9116ae2d785ab0cad3dde2978208912b23bc44a806712e9168e2d285a30cad3dd60ec831b0142064276cc6151db13dce2a985989ee3041c08c8ce89edf178c2f0850c9edb0b747b24d2f85b234ba7b5c5e50bf53da62f283751886074420f467b8aa61802055c0ab0cf631427b3c37507793d961948e4c9ec7152c2a880ba9ec30dd46d44f5f8bca121208bc117016206ea6a3c5350cad042e08580ff19d207540ba8d468b4f07b4128437f88de169c233405980b20dfa7aecf5508313d6e03e804f00aa107a7acc23717353d5e1be8f558706016461e4f5380aa01f27a8c32905b639327a7c4d70c81153e32685988a9315242a780ba9e9b176c32040fd8a9a151c05d40f781fa000c07b4de18a5a0ec42aa471980621c622f8c02f1bc104e62f88138930b14e44c244b38c3212ca6d1c3271b45343e6c28d0e9e9704542374f4993fa12f449843df95c60f7a750c00f1d413d1e5818b9c9e8b14a428e85549a0f100c6834c0595be08e45aa4b0d935e10a44d94b039e8e3d121efcb0307be0fc46024b0396060f745864f47847608dc56b4f459e622b727a1c09705ea03ac0c14e5d80aa39727a0c5290b213cfe0298f24815b02b43644f3d95be061c58e4f3b95aa08d459a4cf98a3200d467c85c09e5f3cbc5e74f359e6a2e2a5e9cbd3155d3ce629982049e6f167c0198c909e6b2d4411c8ada9e672e2c559820d16953cc611c823b16a53ca67948a949e5f2d6c11c8ae69e5308e45504cf19e522aca0a6c977085225f2044c06d0299012e0448cf08013012c0044f2d95d6084456a4bd397a608445a34f2b8916283a3d8c76109161ec2794cb4b04222f62736c02f1cd92d265a48ab1153e083c5524b499e52084c1068b489e532ce41088b889e4f145c2898bd89e4b14cc6424f238a6609246424f21805e324234dc59d0d353c7e5538b9b04222cea78ecb2502862e1278dcc3102c93c6601a8c909e2f145c0b34f1582da12f47234815882a2052789c5cf0bfd3c461e3841a9e1f0d341a583b69e1b03bc2354d398c1205ac31646b18c0e05b425f84968c5b34e431642858d620a12785c1cb03a202746184f09899218e2783c889084a2212243c733090d3c166d288a1112901ee01b807a9e0710944584721898e1c82223c651088e394a1c9caad07262ed2780c0e508c93bfe1bc80609a6f193469b4efd84b23b3a6b6c4c51ad93bee718873308d53be6298838498232cac13d8b7695a316a413444498892120a566cad107520e445664ad195a20e4c60849d193aa12ec4e844b589b6114425a4ef78a620df275ececb1d793b962d48ee49c9f175c7274ef18abe0f52432c08d0116075210fc21f1de2219277ac03f01653bce2718aae9de3108c4314eef884a2192776c561045d) (q (ReplayFast.packedGroup 6 0xa3c0b48605098a33943fc8811100e096409385df0f760b941638eb70d810b9e111848910320d2c1a683b50aa620bc21b8754852703cc2db834f06a234f46c284ad051e05a43028ce51c8e1a3c34b86bf0e5618ac3fc88111b1a201a111c04d0042000c1a5834f06a21e7423284670b6e03cc08a87f103b6173441684c50cb60c646e6882b1a7a20341478ecf19ca0964400404d8042000c1a58351021e119a010c00306960d44232822300420ccc2458fff0b9a3c8c3c2804d0976196c30385b70a1213dc28284ff03c61d3c1498769060e0c7c315876505ce1dca199c2230042000c1a8834b08ca16dc7ff85cd1e4620b441584bb0cb6181c3a787e103c60a4c183831f0c561f3c40682e78e46086c173429386960d3421e42238a1213dc28284ff0912123c3be4021902e122c3bb40038006008400980b50042004c26a80b283530d2c1a6900a82df072c0b0400382de06a400141d786960d441494025860e3e8a001c7ad02de000c12b8025003600841a5801306a2122c2448779102633943ff85df03ae173423582230aa6208c21b874a84470d2c1a68ff30775075e1a5834d03ae402c41141d7904a196c12b8ce50ffe0cd425b857b03ae208426d8607021e1a8466987230b6e1f2431441d7896e0d2c1a783511a7a132c405879b04b20ccc3f685b70fdd06a61a5834d06a2088c0eb81a907d60f8c57f4223869a0d44111834107ca2c3c2398b0687c711cc57e41a986960d341a783510351075e1fd83e303ad088e1a5834d06a2301c2398bfe83af0d341a78351160a11cc584416f9d96000c0b78223105a0c1c25b850909ee14141a584ff069e125c3be81dd0aba075c3f88cd30b6e18bc3ce84d507be207a317c1dd0cb612dc1a7835101ea37344158d3d098e203440f816b0c1234e41fa8d7e8abb1d3c3f0830706960d4418e8f6d0baa20343ce846b0f9e03cc6ca449784460d2c1a8849705261fc224bc25719ca20041a7835104b2203469e831f11fd11de08a82db0531088e2698223103d10f619f85f907690d061a6834f06a2304c2398c0c852717543f7422386960d3c1ef41a9980211cc5fd40039d96000c0b7848b09123e8c666877682df142427b850509fe3e8c3be848f199a205a001cecb000503062f385fe80070ce4001404d89161e02001c00304de1424012834f06a20304026826904d634f47f388fe809b05bc0608ad90f3a0d2c1a787cf014e0132060c0c1000609bc18384b70a1213dc28284ff035e06a426584d719a616dc111816f105a1df4415865b1ac2181c400862b0e461afc6c7831f1019088e2848025063e09aa060c00304de04f40eb8cd30b6e122c06041d7804a004c40e40c1800609bc18384b70a1200941a78351018209a41358fe71a7a20b4415831f0f3a03d40eb80c38cb63732060c34b16d2000c060879d09aa207c1f88ad8818304f413780250026061407a811f165e0b343d9404d8816207a001c4b7009a030c0d780c104460a2c5bc80c3035e12dc06082231d96141427f811509ee14243be828b06962da42478519160216742de8c910e2a000c7204223804a004c08f8ffb0fe103061838509004a0d3c1a8816f05161e4c1358d3d0fe60d040b680f30e860764060818f0d1e088c335847505250d0619b874f0fa90a4e1a683511765088e378847308ee191a0b7c34d160211cc5b540c399a6013628480250b6e18dc2308293161609a413582e905ae1fe41a8834f1a7a1fcc30382e31d961fc439b8307096e0d041a6816f08e611d421e849716fe2b8458f8bb116ae00cc0a380870cc21574516876d0c5e1a040b18d2f0e561c2432f806303e601340618222892f0d2c1a68ba082df0d441a78d3d0fe60c1c1a58ba50ff2181c2f384b7069e0d441cc87eb0cf61fd432c872b17062b945de8b230d8a051c0198fc7092e1b4c0b78e0896172c2c5b6429385260a345b64b0b86a20a4c76587f1161611cc5b74b6d86962da45808b0b1f6a2c5c1c5834f16ca2b645b68a2d194a3f1a585c34d16d52c061a88b6e9597073c32b481d835e047a404c5e705791b761c484151fbe1b7462847ef822a11aa210c17705f9030606088090fde10843ea47db982a1f6c60183eb1601205632d8c4c901302fc3a147db87c61f6a3fec65b1d491f6e1fd8b0a8e930d2c1a68acb0e911eb61a5834f08151d263ed8f0f155a1eb43fe82df0eee019c3a447fd9e1e2e143d684f709fe0d341a78213177e2ed45e68555201220523edcf0f0fd61424012834f06a22efc5e3881d0ffa09a45b88259101212545e58c21170a1f6c5b882791caa11845e84c21854a1d3c6108b44903b3c3c3f5881d1e1e32043bb82cd0f59207616b8b848fb70ce45cb457d88c2103a2bdc57d0af61f6c210881ca01b192c2ff500b8aa60ed2804c34d069e3fc2803c4d3080d1f262b6856b0f91401618b8aa506722a9a801c56d156520261a78351101234f440c48ff86960d3c47f482981422a523a7c2530e9e1084414475983860cfa3a7c2530eb21084214874e8c4f33c45e986271e3d33366668f0ea003078c196833e9fff00941a5801306a2119c23285d5023d20a6215843710513ff65eb8b7304ea2e1a7fdc34d06a204bc2404ecb8bca3b2a7fcc5cd1dcd10862c7834d069e03342104ff7839607140db4ff5838e09427f9c1590c0530fe5cc8c3f17a9) (ReplayFast.packedGroup 6 0x10f439c874b03ea1ae43dc474b900a0c443fd473983da2a7a396c01f002202cc3968a9506221ce2359c02303e2007c0f681ef0022075c17f82fd0166192c0e58f3b05861acc3dc81f510091ace01186b9063607d43ca462d83e207bc316873d0eb61d2c18d83110d651d2e39e802303e2007c0f780110e96086c7a3874703ae02ca316c6290c591d0e01181ef0d4118b63a187a10f721ae47d187610cb6077c01181ef0f4a18b435087a88c5b1ae43d081f1003e07bc008801303ae0bfc17e87b501661e1c3028169097e2c0c07a862c8e8707c40f780670e7e1d343a1878308ee1fdc324831503ae1e7a3a6c02303e2007c0f780111e8e02cc0eb8e4d0e96086c3b882d50e911d2e0f78b528e93008c0f687fb03ea2cea3a1c31b062e0c443a1879108ee1d7a3a1c1f103de075c3248f510ee11cfe28584f90a0e14047d187648e731e6405087468e6f008c0f7831104362afa396c7d10eb6007c00880b310521e7a38ac1ef1e8d1b0e3a387c30ee2019c29346b983e207bc3d0831b06221ea40eb87868d671d1c0eb87388d43086c5a9469d847a317a335c20d168911de0f884768c5307c416e86288cb3196433587c3062a1e62335c30906161e2a32cc7bf0fd20c3c3c846498c921efc3f483110fed1926324830d062e1f0a324c7d10612203a323c12f1ebd19162e686028b4f2cac1398b768047008c12985a68c53175414d45a78c52008c20b84370b4d18be1af83b48c53008c20b87570856209a2d3c4290e99157626c8d148a4f07bc11145059e5a2a5220bc0cd0b1e169a153c55318b9008e3d185270ece18a43eb84170fb20b2c15385050fa6008c2ea8b8c854f157416e82a70fa518a62bd82d30fa61574153457b83e207b4404452783e207b42938d130fad149e0f28023082e1f6400f81ed00220b8429387d3191a177c3f2878d0f7a18a4267873f016602843d1857b054a17545784629882e1f6417085270fa6177c3c6816b191a1f943de855d0d861a5c39f80a11b81149e17084170a4e1f622efc1f1021a0ca414c457b882e1f6400f8011067e1ef439f85050fa60ca43c680b301422b6a282c2590a09157620b87d90aba0b7418384170fb207c42bd87d305360a642ed87e50626177a2bdc4170fb20c2c186878d20021f922aec55d0fa5008e01183070b6e105c3ec81f10af61f4c14f87bd061e177e08d878c8af7008c20b87d90abb0c243de402380461f4c15380230fa6105c3ec81f103da20243eb852784b21e8c282c1f1058e2d92153c4170fb207c416b87d704b23eca0c7c0790247019c553402380461e342db81f10652046c14f40238a0a1f942db81f10a4e1f4c011827b01ea0a045b282e10ecd008e2db85050fca149c20b87d9030a008c0088123096e12f43f1861118ee063c3b3811f067215720c7c5050fca16dc29387d3082e1f640f881ed05c234bc3eb825916ca0b1c3d141238a0a1f940ed85b70a4e1f4c20b87d902d607c40f6818f0d1e1afc09182e11a5e1f5c6c787e309923ff2091c68f0d7e1a4c35987d3082e1f640b58185004600443b3811f0aba0b1416b87d70246096432282a68a4f07c416e832b053514160c281f10046006400f81ed0022149c3b38505023e0b7440487d70f7a1e8c39f80b300f20b2c0508067152d14160c285b7082e1f642ae82dd067214122aec1f103da202414e87d70fa60b2412c80f5165d149e31085b705c23e8c20b8185066207c4284c1150539105e0f881ef082e0c7417e81c305ba0cfa20bc1f103de075c3c687d3082e0bf40e1833f0a120b8407a87668a1307c40f781d7082e337c17e81c3039a073c28487e50f1a1f4c18c8b1a8a1300447d18db08a0b1e343e98319004600441708767023e13fe07a8b1a882f1f4c0f881ef03ae1e3400987e302da0c1c19087e5097e13fc3b38d9b0d320ce420b44ff86421f9418381f103de075c3c680130fc614142db82e109fe105a282c3210fca196c0f881ef03ae1e340ed80130fc6181c25f87bd060e05b46bf80a10e7d13fe35c869903e207b40f7900d101217fc17f87d70bba17941f283070fbe1f4c78a81271b2d105e00987e30c0e196c25e872d0dea18ac60585b7078207c40f681ef201a20242ff83050fae177432881cd066a192461e84170fb9004e0c0801289ef162412844978bca361c09781e505c218340b080391ea510f61698f6487cb192c18e875906010f8e196863e86a3000c2e6864b1ec617ea1a7c0030aa6338a1a6c8df0ada23821a5c437085e21d21a0c5e30a7506a601d807c8037000c30b861b1f0900262938008802707c40f7861d0609000e001801b002606a403e8748835306a43a782548667193431e43238bce0b020c6c66b0d1e0632173c65b09c90a4e05f869d1ee90a3e18f8e4c84473ca455941d7863e1082061c0b31e8d01361918d1c80073b2c0014021858a4002001c04d0042000c0eb87890f261d3c3c78ce705c234bc3cb8025858e31c2001c021004a088c244800306960d44147829308ca119c2db80f30186206c147800306a20d2c23285b708ce03cc0618293069a0b9c805883285cf10dc3ae40c3897a076c061429380063fe2147c04d0042000c1738293051e196c7d185cd10620cc2173c0031dcd0a3e14985cd051d0a4e0eb8020851f088c010800306960d3c1a8846705ce34f46c284ad0526)))) (q (q (ReplayFast.packedGroup 6 0x1f263cf8a908f8f09ec67a47c3948637e451047bd89be13843de47c1828e110601a8e3708811efe0a38cd48f7b14b41c247bb8072047a3dac52f0aa903ee0c480fa8f6738e41ec47af88e631d2056ca33149628fc51e8a1714862914388847301591eb60ac807e8f27137426f8793192a290a3d3c59d0b3e1e9c521455b8ab2156c5208e3514690fde2cf83f68f5316fc2768c9e8f4f373c51b47a38a2600d463547a18916123c4fd479f89c629123cec11b14051e6e45484bb11491e6600a807c8f2f0b846e247958f2a24e425d89368f2b12f42628a0c8f2728847218a4c8f23002c6fe46b989a6173466b46598ba617fa085c1790cb20d9c08543e585a60f9435c82be8f1f1ae47df478d806e35ba2e9c5d30b8e0202334c0c70196149a1fbc51907ee188c334835c8a03140409984808f17100c73d4445888a0e0a266c61109991e262f285fe8f0f2d3c11c8b768f0b08e45ee473b88ba0efa39cc7390f0a004462e85530e7610d43d547858f0e10ac3c2478780221eba3c2c0110e751e0e091815e8f03017472d477d8aa2152c0404779893a06d23bbc3d70ac618fa142c2851b1d1dce5cf827b16cd13460f1832d02f230bc2688ce08ee3032c013476f89a619023b6c4bb12f517a64c2841d1ef9140623f8d890bd209a2030c5010a5e14b403080268ed7153400d861503051da632885fc8ecf00b470145318a62351a085c4d502f219641e380b10811000e001810a8b97000c2e5476580063f3a3afc0031fad1d6e0018fac8c2b000c30a475980063ef23abc0031ee11d1e0018d5a8e8b000c7b140fd800603f23a0c0031edd1cf60018d3e8e5f000c7c5454980061522359c0031f091ab60018f1a8cdf000c78544478006111a2efc0031ca516be0018dca8a4f000c6d0450d800632e2285c00318c512760018d708577000c66e423f80061cba0fac003193902ee00180ba824f000c6194123800630c206ac0031869009e00180268103000c28640258b5e127422740138006312c2b28fac8023035400980c3003207b400880810e7a0ce4012876300f20b2c091402580261cf401280c3004608f4194878b03b20c743e1816b017e0cec19c82550102035419b81f50f9a049c33786ad047e15e421a8f730f8907d62f28e49052e17fa0ebc5e5031f17542ff40258102004c3df80c306720092091c0671575035601181f50103142c009c013031e008c061801f03de004418e85df0d6602cc04081f50e8a1fec3ca821b01422b5a040c01f0022004c0c785df016607b40f786c28027063c011823d03e2007c0f681ef00221d5c15d8255002607d409181d7016600943a0879101422b52009c023003207bc00880130ff6086c5a8875b0102154c03e401380461d1405f80c303e2007c0f780110026075c190880301661e54402852703b202840b684bf00c603547ba4025804607b401246c395aa1d7c5a54123804607d40f681ef16722cd41638122831f1b0c3ab80230186006400f801100f2149c059818f063e020410d81230e8e1dc44078067059a4012040c1ed03de020459a452783da3ccc0f785270eb208343b0cad50ebf08e459a408183de2d4410680808d870064008807901860ca419c831d0046007c0f681ef002202cc36185270eb2086c1068b348ebb1d743b782cd0fcd1d7616582c70ed51d6e0f681ef166a083c5af475983de3cd23abc33901851d565758b5f04722f62396c1db0e591c5627a87148e9f076c3fe46dd8a2e1b723a6c6111e111d2e45089e88bbf0b6c2ef474981d6384a3a1c4c71db11cfe0478d9c87a3161c1e84737800608f40118ce88e431c84237472d8cb635b238ac4fd1dc91a8632d8eb48cb3131c6874629870e3b7a0dfc319037d10f60658efe831f0cb4061412380461fa410d87be8187008c0f7843d01861a8421e818e818707c40f780c319be1d1c21e801900221ea4314807902461dc2314c1f103de030c66f87a9087a1acc3a4443d8e5a196401181ed03de18a439d873d04360c243a0843d0e8a07d459a46298e5a1c543d083090c521e9238ac6590e5a00640088fa30c523e9c03c87150f820c243f34715804607c40f681f50e2a1efc3b1825900ce2ae238ac02304360c2438a876a8e5b19640f881ef0186337c011801903da00443a3872d1f4e1ea43b880790ff6019c324472d818607c40f78cdf004607b435987c30f521fec0fa8b35046e2d2a38ac02303da07bc0fa8067156d196638a81f103de030c66f86290cb11c5638a818f83da2cec00c80110e5a1f04359873d0f42063c3b1472d8e5a008a38ac7370e7e007c00880b30e291cfe00f8011046a08dc0598aec8e6f1cdc283c5070e71142e23b87c08a0f1cf428584f90a0e140421584350f960a9c3e3473998e6008a39bc1ef003e00440598b0303de2d82396c1f50f411ae60e2833e8c5b078c6ac40c3804600640f680110c5a030c3d0873f027a01e423b87c10c9307d454f447783e207b416b8808818718b40f88019003e07bc008864908ee2a9c03c86b30e861d240eb80c28d6707c40f68d1288ef07c400c81ed00221cec3dc81df0cb61acc3d4873708ee01e468987a68d671cec0f8801f03de004400981d70f6a02cc3c38b030142366223bc02303e200640f7801104361cdc5f0807904b211dc3d246498c5a008c00c80110d66192423b80790e5a) (q (ReplayFast.packedGroup 6 0x12c0ea43c3809616ac5d4435780721c4a160c7410bfd096e01b807883a72dc41528b44839f012c0c98db0839310746b540ad8096158400940a9927a1e52025c4e10f3e291c0e4855b06a6096c025809f006602a473c8a4b144228fc22a83890dba328452080ad0d9238d469687091fa628d2025ca170ab6012c28b8a4a8097156c0258a490736096c32a83550d9e1c0c0e98a21039e1e7c5238461144a2932025c55b0392138473c804b071228fa025c4e1039239e426e855b0582014c32a8a3f14820d5420a86c91872012c3638a34858313840e48e79146628fc26e855b0caa29041aa8c6d140d096e2ad825b006a137c160868306ae1b2438484dd1c6a10ec27081c907d239e41a98a35015a292c50b8085047a34b2160c55b05820fbc1ee8a828583156c12d84e103920fa473c84df006a073c1ab86c90da61b54372868907862a0453a8a2d0f5e375c5328a4f058229721e1c4e103920fa473c83c3147e156c12d803509be0d5c36486e518721b5423984150d0a3a8a1e1c55b006a137c1ab86c918721b541f484e1039239e453c8415140e012c5298f8f14ad096e32984e103920fa473c84df0ab600d40e7879f148e1b7c374851719421b2436a8c390f4e096c2298a7714fe105450385590d0a0f0c5288717000e1a5452f82ab0ce61efc533425b8f4e156c01a84df0dd2328436486530dbe2a14545825b0fb11e9e2ad803509be1ba465086cd0e1a1b2438485170ca61b7c1e084dd0f4e296450f869d98d21a7404247a78f3e291c2298a428dd3194c3cf8a471526114c544425b81b2194c27081c907d239e453e841509be073c36a86af1872281c3428a550dd2096a342c4ed09d61a1238bc0d909c207241f48e7914ee137c0e786d50d5e281c12d8a510dd30a8c34a46df8ab61e7c52383ef07ba1a0c549845314fd1a161e1800506e1150e2ca8c6887d3156c01a8a490caa0fa436586630a26150c26f85411492165452546838ab60fc41f784dd14391a06289835a8ce71e7c5238a8f08a62a1a32ac55b07de292a329c1cf09be156c3d38f1889bf156c0e484df09c20e1c1c483991c4e29e2327c5a918b5156e52281c90c9e28f4339879f148e117c1d986550d0210142ad86530bfe22ac0e48e3b08e629ec50c8a270e321c5a32ac681147a1e7c523867307fe072471d855b0caa137c2708a7d15262a141c78473082a27c41d98a490b3216545074681947a1e7c5238451148519ce51e81c913e6193e2ad86e88ae713f427a85548ab7156c51e443f940e105436f86d883931e7c52381c9144211840e48a21142a29141d381cf0f3e291c52687a708be3c8451e41c9942a29141d3879f148e03cc21f81c908a6373c3de8a4c839328540e48a45029210fc51e802d01e60e9c0e78a430f86036c67f85730d0213a43e68e40887f28540168a45074e07240a481cf0c9e290c51686810d061b543398ded087d13763cf8a4709ba138464541c9948a285434281c914711ef651b8a21147a05142ba41c985ba07220e9c79f148e290c22a8a2083931ef42fc8553074e073c52687a70392288479087c9147907260e781d303921384079814502be236c21488de8f7b0e9c32985fb0f9605143cf8a4708a629240e7845d147a290c3e5851319fd1e4e20288ac8d0b0e9c51c82e10d0a0b740e784df0db7122c4e74685839e0b7446c4675880a3122327c79f08a2291a2bac5190f8d15ce0e78ded0cea19e434286d3145a0d6c28b8a30839f1b6c0e7455b8f3e117452341cf9496073c522864f14921e7c523845d147a0e7c28987cb006a0d6c366870d1476156c2ca83ef0ae60c5c2ba464f839e17e43ea41cf949a073c51d42c180a638820e7c7dd0b3a1f543e9826f0f3e291c1418a371442038c3ef8a3d0a32073c0548a17035a3b5c5228159142a17c452586cf0c4a38a20e7c7df147a0a0c51087d3146e1f54522864f0d921b541608a330a5e0aac7108cc50016073a327c5190fa628dc3ea826f0f3e291c27085f1142a00e473c8159142628fc0d6838b1fbe285a160c283148a1f743ef8a3d1442138416081cf1cf228fc1c587ae8583002c01c87bd147e3a0c3d741cf942a1f743ef8a3d050628843e98a370f261f54160826f0f3e291c32781cf148a17c436986790fc2284c26b81ad09aa1f3c51982ab198229ac6c547cf942e28541d0802f0f3e1f3c06983f11146342c45447e1942a17c436986790d921b541d0802f03a604f4632843f0f5e1f3c51f8a171c5e1ef221fc43f0f9a01241b7ca7306dd1f7e14187c914411f7652187938f3e291c21d845308aa1e4a3eccdcf14c51f5e00e82308fab0b0451c47d38fa609e413b87cb14991f4e36d8a3a8fa3002c6c047cf808e034c03747c98f3e117c52346db85820ce451c42c1948a1e7c52386db08a61f2416087cd09c2083c1068a49148628542398e79147d1f2616082cd058a074c26f81c909c21f240b089050856211a3e6ca4308e610fa160c2c10db70b1432985fe85830b043cf8a4708a60b140e984df03921f2c0798161148a290c21f81470db51f2e3cf8a4708c2288236dc47311850b06162865303a607cc16087c90f3e291c3e5845304de29145218a21028e09cc51b85a904d2005c22e8a3d0f9a1ef436d8a3e8f9b0b146ba47cb949a0a0451047c9858a194c3e485fe8db70e2c3d786db196d) (ReplayFast.packedGroup 6 0xe12236c4a908d9290678289ee947f0be4075826c945b14945164a3d8cb6331a515c513145615024c6c98d0916231a409c657102528ee00a8384945b144c5164a39806a2b4a51bc20f167928d62e6863894672a8411b8aa694633d645af42359e8e2bb411a8b60945b35cc2a044a387b2128c208439187221fa24f7c9ef0d5922b620088ac944f2d4411b8b7a93d7122c4f543938246009c06f8160871f0e4c1d3838f1555288663c845f0819287e2b2822c87130e241c7839917411d8679a8223041a1d847994a1d8aca0fa24a4cadb04762dea17ac2f512912866109875492f322fc2458978942f0ba426f84e10539285678f8cf104761412012c02508d5284e2d185ad053d283e3748a5a941b074461e4a0783a2071c0b04a03812e3a024fbc169118527ce2b4808093e3025c11846178c36185c3be49ef807a058a4f4c5191e2e2f724d4c5a30b5611aa3fdc7fb07d125ee32885fe92ef3f9462c489b87d2137626e889a904f042401342ef8c960bba1c4cba707122ed2179c8270d69067617984a5033924162b2890485df15a4177494983aa24f607388008c3b18745d149399cce2be45db4937806e3a143bf492f914e1b7a496c6e90171217e42f82c9106d20ae00a882a920b0bc411648ff879630f2470c0a11251236e02583829157002c74287ca84071f2c10148a98c960bb416148a78c960bb415f48a5971a2d9413d8b189147194c10448a185660fa2280c1bd0a01226e30b80808bdb353c2f680808e0f2c947618bd08bdf1c1c03945eb8a62323a1c0c53107010bbe2f785eb0101089611e8023044a0bbc09181d4912f00fc5344847990e211a432c75b1d5521562b183e8908f10c4453483388ba180a418c227066120be2b38cbb0ba63a7a416c5f507d120ae00e813a905316b4614482785de0752412c6150b4a187a23ec05d08f9208e0f081b290430234059481f8186152431d481d811a3b1a40dc5cf0c7520661048747024e075240bc957062e25fa338c1cd038e06da1cec64b0bf90e6e1cd8aa907522eaa1cdc39b073a2ac2273c1a703360752038c02f008e01c4649867109ce3802409c13b03a920463a081f4882b2e4c20a8b90901f056c0a986e8901b054c0ea480b85022e7a403c6e9016920160718026900705b43038d7e8fef013c68841319c62099c09883228feb18541e147f38246319a314c6291d751fc604c81d48e330a045e846298c5210ac4d44425928a10944a446d98e1a1b62355c0d5090119962f28ecc84431d6c16041e78132025436e41698912122c45f404590c212244334009876639e43f8804500a605a422e845108be27cc20283ff00a23d7c40184c7002e005426a8183100a00240f3822116662f7c60b87f5181908867db8bb883cf39e44f983db0766304c6078b0f071e105449689a90142225a004c7f30fee00245a18ae517660e3c21f4009868e0b8c06d800917762cfc570871903ce00c40438b910cca0bbc355822116ad20165e78b25176a2efc0048bc690071fc41d9865703ca01fa400c5ad04d11dae00b8019002a151c3b5452b8b2e3b821e1c56307b105a63f88051009e39e41d9807f0a56165c0b487ad02b63d7c40084690bee201440183c2900b0ecc03f816902b600ec372480389522b2a400c5f902d11f7e3ef886e8d530bec1184169876601fc3f8805102d21aa23ffc6b903e91bd64308699885625da0b4c3b300fe1fc400b8019002a27cc1ed851d01e6118c08781550bfe335c3a0849d02d21ffc1838d9f081a0f041e6889b1002200c25d8d210dea1a6478a892d08562152401c607086a109425d8857190634ec7234801900210d47814801913e10ac4fb47ff87661ff67d1807e8a570ecc03f87f100a214742aa852b1d2a07943f7846302c108ce17d82328ff718541e147f980360fa22acc7331a323252004cfb70ab2036c1a38b4515ce2f4404380310b3a145400447f7977e2ef45e28b4117621fd61c7847301b616746f987ae8fe72c845928b231f6e2c7a3f8c3b303511fbe17085fe8fdb2b6c5c3818916311fae5b8827316491fa65708bb904722d5a3f3cb5d15d208e45ea417f898a12ec497417b82fe05ec01347e58bfe178413447e38a3a0ecc7cd803b1eb51f8621a8eee88fb11f46b447df886a26623eec10102221cda3b9c77316350f96435843310c1097612e831d07c91f6665f840a8fab0ba439947d3825e05823e7c73704a11f361208fcc8f97016c02b81d48f9307346448c230b0e107a077c0ef0b66382a288c511186d1f1e02887c3809e195231ec613064218f23dfc09703a91ef62f38ea88f4f18241898fb08f3f078c0bb831f036515c64f789ed0ae2280238ec1d50e8e1c723c0c7810f2b1e540a4814516311e56552814715351e0678e8aac8097012c3c0478d809635ba3bfc04b0f1914c602585308ef3012c3bc40138096004a392c04b1ef11c760258db08007012c00146b580961ad238bc04b1f911636025858c8e27012c7c6470180961dfa374c04b10c916ae02585aa8b47012c2d146e58096340a36fc04b1f111b760258c568d8f012c67e4685809637ea341c04b194d16b602585ac893b012c24e46738096355a32bc04b0e01195602587248ca7012c661455b80961c72270c04b193507d602581f489bf012c62544dd809631f206fc04b01bd0fa6025865683ab))) (q (ReplayFast.packedGroup 6 0x18042d186df1556194c2f288e3040a30b400b88f304822dfc568847316ca2e0c12c844f0c3a23aa1f2c3e51a091e865c2851b0aaa226c40b87a111ee15b42e688f88f431e543d0852d08b63eba3d0c48b13f215b42e687a0913725f42e68c9912fd19ae5b68b8487cb2d041f2889b16de17a446a866b119a0b344cc48d5969232cc7e28253149119ae5a083e5113617a45b787390a36151c46a88d9110a27040338a4f159e185407e89d08bd317a45a48fe319661b7c6168acc8bd32dbc39c851b0be6151c5d185a50102215455685e90cd5226e1f28ba116ba226c7f482cd11992d767e28ba91381226e5d08b4107ca1ce428d85f311aa270444d86da91ab146c16382cd11c604c42a38a4f0b4a006c30a80fd010223ac47a88f9015a094c25d88d504362d72098c51b1dc215cc2aa881711ee137c297856d101223e4309813097533f143008ba58bca2cba5d1c5f30d0517a62f4838e97430e9c7794b6f955a084c1068bcd168a146c3da48178a3615542978f3287cb2d042db8b6f0e720f94430894512ae22fc0ef82c912ce3f1428d8b570a8e293c07e876d92fe205c3b64a4f8a36137c52781348edb181430a876d0da12d5e21b897c87cb2dbc42e8b6f07ca2dac7e28b5710bd0f965b783e516ef3f5455643e596822dbc5b5851b0e7217141f282bb1dc10f962e285f30e720f942a386b3002621547978b7701c21e025bbc33f038e30f43f043e5886a0f925b9c5cd12c52dbe5a08feb0e722dbc4bc88bf0bca0b2430089670a36226a5b7c48f16d5226e2e281331f82316409c81ff0a1a38c444d855496db0e9c5524b5f886a20ea42ecb5f10b92dae21a883696c315b45e74b4196822d845c246858d0a15525b4c48f09121e2446148dd89121e2446e4b61968224ea5a1c52d0aa92d065a0900d0c722d0c5b08bcf155a3dec5e88bcb0c4627525b0c85d12ae2d7e45e8b5780d22ab25a1d00d0c722d045e78b43059a2ab45e88bcb0c46213403588f8968740344bd86df16862d4e45f82c912cd2d0e21a885e968325ec8068b411fd617fc36f85e513822d0c24488dc9687123416589c2968325ec80685ff0dbe179459789791b6e1234164896a965f0b3416388e3091223924a0c6df165e232e4a082cd058e232a4a0c8bb0592250259ec06d15592cd63358aac96672ccc1648dba966725b42b6896e965f232449f8b118596265a4e0c9c111b20b2c4ab4b0f972e09fc5e84b0b81ce09aa584ce4d016d22be4578e6e8ab315647e68e24960f3cf45c74b058bbe1062581caed030e2caa17fc61705fd22d665d841c89371c8424d44a18822102c25083c291632f3c5818ae6834722d421484371161065e01c81a3032e1e32581c23b172d2c062fd85ab0ef908d6581823495ff13ec66284f695fb2ba42718ae695f32ebc13c8b688ee73fb43b9408596a62b740428b9c935709442c78ef886ef0ddc1e48080893f11bc24f846a920f211421b8906817302e44d58e7e925b02e4415892c95272a4c5024a11834a06640ea42ef8ca20bba45ac8b508562842578c0351a0114ee2c0853a8e3b07b4158871c953f2a7c3ad4ac5891626e2561c83b0916222a55fc8df0916277236dc6db11b1126e235846f1cc6126c71c40eb95a2039e07580e703a9127e24f844e957720ec21b88de90ab157c42a4ab98abe162c4324a05990e281255bc431085e21aa4ebc9d708522762444ce9b086e10a44444ab18eb61da24adc95b085225824edc42313b52aae36f88a29543038c7864845909610a44224a9f8aca15844164a97908610dc480488793b210dc4434a8995123f32549c3db1c5610bc2118f2a87ab1d0478943d39de20f541e9861910592a4627d84f30a061f62547ca771d792a3627d84f30aa92a2e7608720951336a46224a39806628e2543c64b0bf50d2e1a589b2950b107c2dac6510c9a16d42ef4025804a1382541c7410b6924ee2718b8690b324ec2158858930f3a644c384371d312a062ef841e9307260c21b886294ff2da458e8277171d29f6592803115cd1f1e00a87c68a87143c2a1471381161c4a3acc0c30eb11c5628187148e6b076c39a47e38fc6002253dc5a915191e3e16b878e947f16c451f444987623e7a099c13308910a4e0ec82928e2700543894a7998b207fc7644a77801a32ba4d7c875085626ba533cfc318120fc458843dd87de0f745f743ed87da299a4f9c73913e529d614e8de908d5128e251840a87b3102c1ec8a73898e10423ccc00d0f3129ae0b58d9a87e709e45b943ed87da0fcc5f64a6989f60054642473d9da61cf2533cbf507de2faa532c48f00da2b1232cc5470eca1962080c10102c1298e72a8b9694bf175c15d4a5d81aa120a4f9c2bb13e527ae07e863a804b009423748fd93d6122424788fc93d727ac47746478c8e04bc73c81648bdb17b41f44a5981fa1382396c3130e5926ae01e8df68f8b1f2c64247638ec6123c3e249a19342052a468c9ab0912123c4684a578a9e18ea52acfdd0b31294e553820d167504460888101004d207601f8405103926ae466848b135529462cc857f0b021d6a527c5a9057529367f185989497325c5614a479c9e291a524c6530409291e69b82ba948b14c446d49ff8b2e17dc3fc49b19cba1662467c8cf091626c20bfc17f126612f44ff491992fe131448c4a438396027409344a99e0a) (q (ReplayFast.packedGroup 6 0x2cc423084e317e902b63d8898d0eb60c5c2b680ad17ce2b2479a814501c22cc213dc01b0aa6019413d82a9918a10dc41b427b803617fc03285e50aa6122c4c5843710cd05c6032801b0283154c4a6843710b5019600d806502823f8c6598b85169225047e28c2d07762354451827b04a90506032801b0aa2154c2a58171170a2cd40f682a91eee330474b8015002e015c1248241100205042f981f506862f3c797834d0caa1faa0a0c06500362e1459a82a919820924806855306862aec2a9814086870b341658883086e2712154c06502e2006c5c28b3503da152c2a985510bce17fc12a81fd049209041238aab03ea168c30b8bcf1e5e2ab45ad8237172e0cec0708b0b164a3c745b88273069907a65ad8237172d05c600d8065170a154c0f482cd133a10dc4374065803601945a48d631f8a019603281710686232c58888c882e305c42e680650036152c1a18171055207dc283855304aa15442a9854b0b8a04cc3ad80ad0a1a13dc26f81cd038e074439b8617067e3f641b1833108a635041f6834a8553154c154434382e2006c2a9806506220aa60f4855309162b1421b887882e3006c032900d12f617fc4a085e5154a154c0b881e991a610dc41c41718916019c43c4065803607a4032801b02e232cc7e286010bc62d2461688a3040a0eec13dc0150482225c10aca19044505c613d85cd02e2019400d854b04f60d0c15488df069a3ccc0fb821485530b2c15489c503ee17344e3856d1e650d0e0b8801b04f60c4455f8311042905c613d85f30036152c2a88065058e0b340b8875d0b9a239c47483170ada3ccc5ce8c2d198207dc123833b1772092447287fb08e62f220b8c065059a09ec00d855108ee05c42e1874503e61b7a0b8c477003615440b882178c9a04d42d481f38a1a09520b8c5f30036154423b85b70a9614f426f86050c2e18541a1890f11da243418b865b02e212ec31587290e461a9435f8c7f04ae20240f9884b042e077c0688d788687006c2a884770a9608841a1856d086e21321a1c8551e660d0c21b841d10890d0e69380170ef509ee032900d12f617fc2f2814104f50aa6165848b1385050616386df059a239c21b883c80cb006c0f482a90b9a0504032834d1715019603282a8862315442bd81391f8231644bb8c4f14f238c42c4861709bd0aa60a0801b0c06154c2ff85e504f72afc10ac437158507de6168e971ebd050600d814103d319ec2a985e71ac62d220a0c01b028207dc552801104aa08547f18cb316922e247e28fdb0c02168c1208aab185a2d4400b8ced16fe07a422b82690a3e0d142918b8316ca1d041cb84730b42155c36b89090a7e13ba10ac54b0aa200442e285cd0442143405684df17163cd45a88617046e2dec19881b1127507de0a0801b201a25ec3018551154a2e3400882550dbe0fa42f2874103ee2c64141827b16f62d9419d88011542039c1af80cd152507de5c6897b201a0fa42f286df070e24ec22f845516fa2e0c28c85f10b3a1b3c38186ef0b7232dc310831716fe2dec2f58c2d035e20c4128414180360194806897b0c0614f42a88aa50f2a2e340a0806700221b7c1f485dd0bca1d042ab848b0ea2224c3a9821503ee24ec22f845516fa0c445c14215842a1a9c15443118a321a6c2f842bb98ea2ce210ec463077d01963ca84e308c22e1a00dc01b00ca22ec4a2848f16ed019600d80651fd223244cc8a650bd20b2c806897b0dbe265a032c065003608745c285e90182232a10ec065003623341668b8480cb006c1f288d10ec6179403286010bfe146c2a385c508a61d6c76682bb1fb221545064065803623442f283e50bfe174422984811f5e2d0c5a4401b803608740328feb10b90966269895880cb087400d8b6b04b2019400d821d16d22ab44bd900d00d21b7c42f421d84b2006c10e8311167a2d7a188c48f11b9087612c897b201a006c03283e506221c645568b25041a115422f8b45043a3a0a188c3e90dbe2e9212cc01b07ca1174746421d8902349200dc065043a3f142f3801b0bfd08764e08b53058e0b34471401b843a01941f285b70a36006c3d58957117e0b240ee89670262151c52786330ed904c65ab8860803716dc10e806507ca12dc5b781310e7223644e08a4f03ba1814319801b13aa272418886d0843b019410e900d12f617fc36f85e513822cbc4bc421d80ca0f9410e813112f222fc1648e9d12cd04c6032813107c908764e08e9d0db504c639c851b0be616dc25b82c7059a238c420813103be151c52786050c9a1694319801b0c2a020447c88eb11ea215418b865b02e218ac3918d79085602f461e88f080cb01945c241378bca0fa2032c66b00ca25e42f285ff00ca25e42f28dc512fe1eac1f284531f5e3f640e88137043a187464c897c843b1744296852b1c3e088442a8c3c80cb0194301900d07ca2a94008821d04b2151c2a68683108217842f28765086210ac06988ef11e22b6c26a83c9160a3a1c1c1425991ee2e2c64c856f11f2134c477421d80ca2a94033848b0bfe179444c406587ca01945a484610f020962032c3e50f421ce42a385f30a362a9429587f90b462e2c359845d08a61184009885516fa2e0c3c08b1916a20f741a1802f06ba1dd442088eb01b6087436480650cbd12066278c2d08fe120429b8e968c3b18042f288d512f1096646c8cb31fc6) (ReplayFast.packedGroup 6 0x82e0b4851d1f721d82021c1690036010c4bd85290a360a342e3820b03de1584040420b8a5219443b082491dba3302021c0b902d2006c1a3820b151a097c0f780430b9e205c2e985710a5a3a0a021c01b02d202e41a3820b04be2a342b9900d069e0a2c1748eb1008608c400e873706890d3e0b480b900363a3c164425f980a088c1d081491d2223ba105c01b02d202e41a383870a96097c0f7820b09be15942e9420b83de0b24145882f04163ccc3c08ae3120215b41958902859309bc10582c9041a325c59b8e6d1699097e2a8854b04461d840a480110baa088c602838704de0d342f88f210d9e166c3778081049a1244145847100860edc616805f19d6097c1e88026849b0d346028f210b3e1e1c126434d95de1e145b143478a3a0d1c546855518f217541b5852f053a003470b8760868f0eb41a38a890832082c1888e2b08be1e521a3c223029238ac197cda904a90c462718aaf041a2d1a164caa9152a2ad479b8aa2849b2bbc56f8e6d15b1089e2718b2681bb144c28b8bf6817302e42ea801a817302e406e82a1003506c61138254817306c405c801b049a0b245c58aa516fa0e841df88f70ada176c47c42c988ba24ea126c6030363037400d824d0362023c13d873f142e137c7288ddf053a140c1218344836306c406e801b0baa0a74806897b063a0b2423541b1849a14740b48011003624ec22e81b1080a20747ca900d096a25ec806832f07aa39942b4424d82d2006c79a820b1e6605a400880dd183202e400d83110b9e171c126877d064b15842b284de86232c64137829d201a25ec7f78b8d0a2a37945c182c98dbe37a215cc419083a3ce206ec0dd054b392c00d423f944e2e2a06ec01b01ba175414d80e312f6403412c803d1eda08fa12cc9491715037615280dd0356333a06ec2c9054a06ac01e80dd00360a5c14580b902d22a94084825917162df41d081ea84b315442a5825906210a9606e801b052e0a2c05c816904de3cd41058f3315b62a945c68b650056167c126838705923244525424d96da07ae47b856d11f1037600d8297201a0a2c310832f064a18e4789845501ba1ae405b40dd84de3cd41058cbb15b62a945c68b6517022e0c59c802b054a07ac1a3808701ba011c33340b9803602e4725420b84820c7419d890504163b8c12683e905720bca05cc0b90f290d1619d86df0553039c13641378306012a05cc01b0baa02e44bd900d0552122c2478b8b026e0d0e4fd856d13f102e616482a902d2006c4bd900d023a046c0848b8b01720a6c4a4823f8dbe16b412a8e87047d02e6084811b023a0a2c05c825902360474623831d1cd509662a8897b201a3cd4008825908aa341c2b4834484b3096420340b9971604742a5855109160c4405c8342868b2a0c3be4343863a17fc65d85e515e628242b68a0a8173023c05c431192f6403479a8011017202442b482208593117c49d42a980361754806832b103509661af8465076e1044048802706f60de412c87b308961df2152c5c109d216ea12cc503079a159c2278f351a0e119210bc72115420a720b8c5db09a60cac32041698036392c00d817102d2085c0eb88c2842f123c0eb897882e305c40facab7130505c639c854b0aa2261c12a841d07920882056c11d104d01961af8d5c803702b47f18cb302e2006c4a08b848037006c0568fe31ee605c4056806503ea258445e86030c02178c5b9856d042e0c1c18d8e4d1225085e0ee87a50b6e18c435084c509762564489895f0966174411041f5815a180c2e681f502e202b40328fc5059107d60b880ad0c06019400d85cd03ea2fca0b8c0ad00ca05c445e848b1fb625720b8c065015a05c47ed894a83e71ce41a7417182e2006c0568fe31ee505c603280ad0c0617340b88fc51fb607ca0facd45115d05c603282a9015a180c7ed8065131a3f14245898b0ada2fdc56481451662309c22d846317c62fc45f68dd919f61bfa056c065003615442a9854b02e202b410b87a504b217cc15281f50e5e256a152c5530549096680689610cba0a9480089130c7218ec190895509860962152c96116c2258a10bc2a5015a05c400d80650622173400d806502e202b415283110aa6085c4628b61118d085e2f985530a960b24769821700263cbc5568b5b1e3a2f3c11b80e1172d085e2f98ed30aa2154c10b43118aa640344bd8b0f0bfe1b7c164900106421c9438387d11eee074c4b6891512ca197426186b912d10b265998bce854b02b45c24285811e09ee1228eec815b02b40b8801b0a96154c2a8806504f61e9445e8961091605244ae85e5044204cc2ff8dc50a060c444b181f712a609a42b68ac1054a2af213dc0ad0036154c03282850b9a09ea142c0ad02e2006c2a9806504f60aa42a9814909160b24188828513150b265998ab2850b0524801898c84f740344bd85ff0dbe17940f9c2a90592122c4b540ad82e2006c2a9806504f602b44b085cd1932258a056c27b0b9a006c2a98065015a23140b88c99118d02b613d85cd091609ec2db81710036154c2a88065015a1edc4c9898b0b8a0c5c188896d154a051414281f309bd0a162a987b70a96154430b861512e20a144c740ad84f6006c2a885b702e2152c03280ad06220d0c3dc896f154a05141a284df088e10a44c443458f72152c2a886170c2a25cc4c8830905090d0e2b68ac9028a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f12022c45f077d006e07382688023006c6a1801104aa011430185cd003601147f181af1956320465981e50d8e09440b18fa3022a044c1128330802300440228c5c8213118c2be4011803607940b2812b0c1a01140088a55077a0e5c37a4073825e36242428208808b01cc022801b035e1ce412a81e5190205940958f7709ee09444bd85290eb5004e0f7801280e70474022801b02c606bc0088cab04aa0794122810900e201cc28e8e83083e0532039c573151a3e8c0f785550e8216343f782f10c6a116c14b8cbb00e5042600d804503ca059412a824103de04240b1411d8c1a006a022c01b02c600440d7811d0aa632ac30681d30b2e0794038841f084a3cbc02287e10d31074e00d860d0036058c00881af023a165c39c85470a9a154c65581e513de01c40488f0503f21fbc23181d283f3192c2f089f2823b165c39c854d0aa604740fc8567059228841ef8c3d12ea218c213898083f307bc01e808f024619520e9ce830de906be0e38cca823b151c3b280130bfd004600d8cab03ca32040088cb30d8e2d22008c01b02c6043c00840718a5a236a008c11d003600440b18c8103ca05940958f7703a21834655807104aa074c12881d11f46079408a8113044a0cc43cb847d028101c62cb854711b6107c3144011803607940b2812b19023ddc0b181d11f46004408e81150a4e01c43b080b7012206bc12a825103a725ec28d8ee0835f15342cb85470ffe0884198861b0ad101c600d801103ca059409581630a4e044c08a8c811eee07447d1811d199e026c0388255044a0cc43cb86b908fa31043a5407183ca058c2a6859704a601c4164874a828336a46e8413796b22b9411c8bc8823b006c0f28165025604747f18cb315562d2208ec01b03ca05940958c811eee154c008825502c607940b281098a96154409581d10442149c2c480a784520942039c61f066206bc2574071802205940e88c3d1f9a29043b04043886a216a00dc2a500e2010c5bb80430aa6006c1d682551b5226dc217835f1619006e03985510a960424021850700360edc02f8ceb130a30b4103841d0bce3c4c12e8aab10aa20942ff4073808601c4053814080e3010c00d807100e6006c1d6855303ae0d7c12a8da9152504260eb801a80e7006c0218071023a0edc2a8854b00e6010c283801b0baa40344bd87890dbe074c11081091296233c73b8f328213140c7b685d512f615442a58d3314e6085c3ec83cf079204241058385063a0cec09b41d38a0e3db405b854b0aa2088428185d512f60edc10b825f069d047600d83b7185a179c0c740738086006c2a9807183ae2342021c01b1c96010c00d8071068e01cc797407180e2147408e801b0baa4034342804300e2029c08e83ad06f5029e59a8b8480e3006c038834700863cbc00d807100e7175412640718036010c08e8b8500e62cd4746807080e7006c021811d170a029c7468aad174e2f3c1f78b45008e145c0178b350dee1b2436986a30cf20954039823d0f0207e414581d2814f2e145d38aad1d1a029c1ed8b08814f2f3c0f48b35005e145c5a286f7008e1b4c33c80731eda333c3c040a5814e0294427437b84aa36a44c3407191623cbc12a823d06520c7465d87db155a2e9c5738b4500e2028421b891c841b163c1bd411d8036392c08e87390086006c2a985470a9a19642cb850307aa0f0c79788b1064a32fc2b28a210dbe285c14e820d0e2d0f561a38f2e8787006c39c86590a9a151c2a9811d0086299c2818b851e5e2cd43ec8975086a218a08ec2a50e72006c2a985470a9a19642cb85030baa403436f811c83d307a45e7439798ba1f821bdc0cd04a10d761af80b6869f3d9439c82a105360cfc6678aa10b5a09b40e18d4d01010d1e12081eb04ba08b4534822a842b085479a4345893615a21a1c09107850c46150831d14e9097e08d8a5b1d0e12a2021c01b0baa010c30185530bfe17844bd900d0dbe006c39c86590a9a151c12f811d86220a8414d8109023604741368ccf10420c0a188c311053a0d0c2b482e91bd229d43c9846886871e2c456846e8623046c08e8a5b016e311c1e789f284bf010c30185530bfe179412f85e112f6403436f854d0a8e006c1888761197e0d0c14e8fef04da083600e820c8687288416483df11f90c46129820485932884205425f92f2123c4fb420d84a608aa021c01b0baa010a0f5c2411cd105a600a81830f95010e0218602817328cc55940438036175400d81eb008602e40b4897b05420834105825f035a0c4212fcccf0541083600d804312f640347b686df041907ae02180b902d2006c2ea81ea841b3a1c7bb41eba01a25ec0f5829d1eda0c7436f820d0e2e022c536424d92f640347b68e87155508362d6834483d700f40d58c47051640344bd820d10123ccc0d5803d06560cec2ff85e10bca24b4126825f03d61224484856d1215097e247848b06850936008877d0ad2100c188420d867622ac555420b867e3fd412a404382d202e4021823518763ccc529823b152a083456a4043803617540b480b90086082c00d824d201a25ec12f8573151a33cc74782c905d20d1212fc1690172010c105801b049a07bc1c3854b05920a2c417840a849b006c2ea900d0a3a0d7c342420b8086082c05c801b0baa301411183a1029209bc1a685f10d9e093479086ef0516166c2488471042d) (q (ReplayFast.packedGroup 6 0x32d4008469f80661a7a0d9ce5113e206ca302c1e10e72208c6d9860519591f06170855a8be3078439c81b7037632b40468173006e17c22adc7c103c2358439c816102c63f8c3018cb300ee048c12a86010ab6178c053875a8f831ce40f087c10bf205840b180770246152c6b08e970aa209542e2850c8f831f043e2854b0aa207846b086950fae1ce40f0807500ee0e4c3f785e10a1a09523ebc73900ee01d43a381e110191f161708a068f830b840b1442380ee1552127c9af0862108c43b40938126093c11784e08d5b1ce424e86ac8f7f309c3f247b9841e2cfa3dbca3716f91ec61228f408b5b072c17942c38b5a0b0a3d5cb8b0b2a2e22286c0810a1a029a3d2c82b079d0816325865304090abe157880081830b5c06047a199663f8c555479b88ca31e42344795830e0bc23c2c27301b21f0236ec2c50021168629683ad0aa9110e1d88f5283db022c36e415b80a628a2078c05303da00dc538844302a6056c3c180f10b42075207fc0ff14dd1e0e4078a768ef700dc74287990de61b920abc15702a20e5a3bbc7cb1eed121e09c8985090d01860e6817300c101a603488628eeb1c1c62047719ca2280c0da476d863a060a0c5c18b05e10b0e161801a8d6b06f46e38d92891b1c5c2844089824a12340444375878234ca178c6b51246214421a84371242249c1af8851086a248417885531abe0ed41ba8a548d6b10c442840978d6a0bec04b85611cad1d9611783e88ec73cd419c8234857b3b4c15e85a9010118c66ce8630890312046a5847e8ec31184208475f8aa21d7a3aec07f00211d4e4d6843710e50ace007801700f9033e02780ce840b0acc102475184223afa0a6c8af02991d1646c89d513a2342c4e7472f808214c2117c565045d14c628e836a89673b44259863a80bb017409d43838556006a08ec5ad023a0fa2080c129020108ce2988382813302643978aca812f025c56585650465021e04383c48d873cd43aa820f0d851cfe45a84248cbb30445ee416793d2059a315c1ed00be009a184c62b06121974488473784762a9a397c4ab07ad0e8e1118c0507461d52394c249114111f623e8aa68aef14542bb8c6118a91c8e19c801087171fa4797838b18090fe61fc8b9a8d4f1a9c103471989b615ea383cd2504a2083477b40258bf20092253c0ed0132129c3d946ff8246149c0b046f593ae10bc4ed4571884e124627184908463371c65d82310c3212b2254c5710951197e11d8aea83d708d40f58a14832f065c686454f8cbe24422a4c5490a9d1bbe7e682348ab332542ac8732844b090c11246e198f60abc7d245019b1214020d3c0b7034e201a36dcaf9171d03c639c802701e202ca363c173036d1aa604580ce8d4f197c18b891e86130c5418489168bdb01d43c144c19d5a17b225cc79b098212e445946a5838e07443ee81608d471d04300854b044103c63a380f08d4318743708c1e8a870fd42a1410b8e72042a34dc0cb1acd031618f8cbc814f031405346998642383a127c561049d07c60f888048d0b07b440c4293866e0a4a25fc4bf1005073e0e181ce866b02443bb41c1866a070233dc58f0cdf15f4335c3790b35199e75389b68853216421b842910b1197e18c8315129d197618589428c7b0ccc31e87008cab1d1c0dc4633801a288a318c27b07d1041e08c8107004d0afe0718e7d05f2099210bc217057d028e051894687a30f441f4434b869610c4217887c8c57244c49f830f12a9093e1278eb88c3b187413f880b163509fe13f827d165918765bd860d971a0a0c58c460580ee17c603a80268bdb0ed41df805519b117ae0de84688bd319bc0b245dd81ce09922c6cb971d8a2c9213cc2791e3d13a62c684e913a5173e02981a88b8f0074078844d07ad0ae661682b88a7f10744c2853e8b87031c2e0c5df1879141e72c85068b772a8454545b98342065432b45a181da009a2cdc0c7083d16362198435111d15f601380c711fd15ee232856f089d03de34480f68417067c105457184ca16c418143018c2e0c022b7cf0108dd15ae42984371251141e283842f183514fe20d841901963c92294c847140914660e681c703650b0e15682af05862b2c0ea4279890a09e423e8b3704222dd2289c435086621aa063c0c70ee1141e72c8c1d13d913be0738716885310a442b44e9886e2212261cb75166e084455142f98b6236ba161c1d505f22c2a093c127058512d60698adc8963314c25844af82f212ba259c6130e4912a661482690252057a248c3f31731080e1028203147e194a242cab517b608445a6447d956a09e4551447796520a0c5ed444b88d606f43b943f387e62f5a213cb9717a209e45b844259b5230b410643e587ca221a1f6ceab10021dca1f2c42f1fc10f7e34a8c2d076905760ca815c87bb0c747d143d5812e1aa21e8c56505ee1f5c38b43cf81261efa1e1c0b1015e048a1cbc6e91af50e16071870086f70f4451d434f8e7229421a3cc3d160a032c1c1411d85ee0472178c85108562492052c0a51236028443142c98e721fe438042a583be0b9a12fca1d1ca109363f086f4842f07445214207927e081c4b141f983f2102a105c1070326012c01342078636244a04dc56701361fd42f641f994e638ca04ac095019d074e14d8df5054106be7aa837c82d3005c0b4414d929a253c2b58946823b159430f41138ca6) (ReplayFast.packedGroup 6 0x3a40f98a390c8e30640148dd10fc606d422e8eab1eb506d6234851f0b8a0dac20683cb0e720acc2ef8805004d03a660c8a390c8e3e4c51c864708a2217460c82dd10ae115c16b81bd03e61f8c00080290e72145420984190b36107c076844d01d20acc0e381b5070e3b6c2e383e51c1a02a42ab8e9317d219743f38ae91952148c36c837090bb28e43238c190fc6115c54384511469215e51c864718321f8c22b8eaa83e728e43238c190fc6215c2bf81f30e72219242ccaed00622caa42bcc191472191c3f1859890a72c8c0188ae48fe32ca40188aea8b9f2b840188b1e83e713c427e858103e61f8c2e78f930681191e56f8031163916162fc8010891f37243f8448787d232cc00985fe885b17142ef84de8217141c7f8874a811316142c18eae8087010c24781bf05e2214c13782d7070e10d4044875304a60a3c2434089870e216c32d81dd091e21e4044868b085a1d4c31486fd10ea042c32384e490a7123c02181bf05e210d40ee838710e210b4219887510a621ec42d84bb17fa34241734043859a010a429c87d021618a2428c7531ec2199a0b5c16b1b190be617c877280db2134036889e80130024423c45d108b2e5c41ec4e31731002641e80091c36145241ec83d075e36a41d98c5d04a9106e20d8ab9083d16d620c851101c616d241ec03b107a030c3f18ab91eb520f601d87f700f920de5448234842f0bbc10b483188021f22417cb1b16f609cc5b3465f9736197c5ec466982c605bc37244ed8cd2281a1d5c3ab09d9149e0f38526825b04b4738482983ca1aa450380ea82f701d403b817a8c8f12ec43d41a185b216620cac77f002101ae0ca81a103a901a644a806b00d2230224bc647092d1a1e06d8686892b125459548259ef63e02406c32f0a510be613282f904d10bb61f482ed0e011ffe137880d0c3906be01f87fe826722b401f851d1f36209461e81af0e7204cc063482794de311c3e748259f36106240bc2e91149201e0f18806900717cc42a80808d0b00cc0178a9480bf14e402f86848f871ce44f5475f8b9a0d4431c44f389e213cc3af464783ca04bc1708c430c8e3f6a0b7c1c302dd07b601c80e114b63a140f646a983ca35822dfc5230b7d13b610884ec831f19440c7464b80fe1dec7d042878e72192c143825e8af711942d5857a80af015c35447079ce6203c3e18d9083a31ce47668a5d07963b3424181d11f2d1bce0aa880280f739cc01b807b1d0a1bcc32b40a58e0e029229bc8170e02007429b80e69047096411f8821811e367a40ec3b30021206e3f1801084d70cb41354537848608aa104c2b70a6e082440cc0170e2d09ae26b85a903c60cfc2c482891aa609aa40bc2451dc505460a8814f00211fd63098a608ea71fd421a8752901f01446c8480d85861dca040c51b0b460202405c1ab0186082a340c39f0d010fc61f88b7c900f05dc18f81b68bdb002c00a85ec8be3043c2f843fb83c23eac03a8077100e0fea302c82302ea18120ecc1d9097d20262f085fe8097012c70f480580aa166a3fdc7cb11451ede1858a6a892b2b4c11c8b1485cb2e045c18495170d06360b582e4827f04fc0a1818c8dc30c5427f46df89ba2b6a329c7b71755083e5ec820f16951376575820f15a90bae11a866685b3092479f42ad871a1fa20aec9ad014224c2089cfa3055a0b642f382eb02ba044c6e2833082bb07940968ce505b2193426e8d608227079469782d90dbe194c1248d2902ba044a175c1e5025a34bc67282d905d6229c0ea86530fdd13764978384855b04b40f28dd4850f192c26e409381c60a1c15780930ff60f4427083850dc20ab44544093848a024a370c28709c20e14309828701c60abc41483850dc20472164c5970591024e14381ef01260b5c19e85dd13fe0952401c3cf0725000e09680028d1b1a344d045c186ee17023acc7471f950fee0f0875880df0a0c1fd862500dd1ffe2008f908ff7379c1208015040a1d922d0c51d0b411fd63a9843310f916b61248d2684fb0904482833b0b5a044a138c27104fa2c5a3d4c041007a10423b3c91d014225322dfc4730b7d1c4620f80088cef00442a9807e8b7f37cc6ee4237965608dc58a45778fea2eb228acdd106be14a2288c0c7083513b602384ed07561d9a276c67709d901ae44a806b00da210a1ebc50307ad13b6108851081a70fec11d86250a2a1ea2037c06f09da15da037c5150b7e33dc388400581a600ac33c867d00de001463747f99c1a3e9465d47f596aa08dc5c747b189a6162239bca950e6e2aca31fc235049d143605d863e803f007c28645ad839a16b23bac5610f6119ae06687748033006433541cf839a073a157c651055d1fbe02b8e2c8b130c847c340a78b12029a1f6c26f07d9112e137844a868f177c1a3409b83de026a10bced3042d082e01e820a8cd7002c335465581861952180c0c3060106be29681ae85ff030c17f47eb9a761262052c9cd08562212051c0a505e2028c42d421b84360c3c6be46ef8dde102a3b6c3290ed90e461c887548fcb17442a886028fc3210421b88f68ce300a40598c1888f3222c23c88828a27135433841318a2604c22a2c29d1fde37a2109c213029215123eec05300f91f6e27080108fb3181c25d8a3c8e0f10d478340599a4a083402c87068faf084c5188bd881971ce40e381d10116032c08383968f8b))) (q (ReplayFast.packedGroup 6 0xe044dc810111a6122c091899d0b9a063c25e84cd1375063e0ee84e50d221eda091c11d02e226f208ec02105e20e044dc810111a6122c0ee83db0cb61cd426286f90df61afc3078705023a1edc1898609099e1e9c39681911a921cc42cf85bd0e1e31a208ec38113720404469848b0e6a1bf43458125134a04744ce825d134621f44a682cb00ce36d208ec38113720404469848b06f606fa010c021134a047414740219eda267408088d300420dec08088d3070226e42458b84804300844de8f6d133a0e044dc82c505ae268c6df833909aa0abc4dd402182463db44ce83811372008426c85cd200213443fa82d7137626946c189a282473db44ce838113720404469848b03ba0c1c7268fa7058a268c09189bd09b217343fa8333134a1c947758fed0d6e03cc3464123861a269408ec4d50207201c02580c482030794081899d05b6044c1ee818f0baa0404246410383ca040c39c811305c2281c0b1816106ca047403b825515fe08a40914365870226e44d6848906c90d3e2e08a808207079408a899d021e0bc408180f310fa077c1c089b90e721d4c1c789bd098a0b841b2834f13463bf47d187bf023a269430d801102f609521c7c87d08620e3c4d94365970a0d944a6438f8d721e5a1c0c85104a90dee166894c869f122c1a74367886226ca1b2c2c7059a268c1a7c11311a50d06452836706c90bbe3a08600857f0ce4157c1e302f218b402581b684f305940b080750a4d082e6648a770076014c01341ad86be06ae2638d2a8327134c3af411d85c20ff2085c55300ad031e27d837a80af0d3c70d404b8356067c0d68d530236030c0c9810f007a1dfc177804b01161d5c063820b00ae042c1de824d014a09e415785fa821706ac061804b0116082c01e819f035a354c0638193021e1dfc08d810b014a225c1db410b8356030c025808b041600f40cf81ad1aa6031c3ab811b05de042c21382af0c7a0afc22c85150962165c08e889703d218a215fc4270a021564232410b835606b408d82ef092203567d3810a8097067c0c981d505de043c3bf81ab035a354c0618fa700962a1c2fd8f6b18ee1fec02e841b1c320f9a025c0d508b206ac7d382ef033e064c08781ad1aa6046c061803d01e617dc28e8f4f00960d7c6f783ad02162a142b886f48217024c15f404b8a3a1dfc06182c502663124456852b009602bc25788010d560e3c2b8874481ab06ac7d3819f03260754177810f0efe06b423280d5015e0244415847b076e042a06ac1ab033e064c0ea82ef021e1dfc0d68d53018600f410580d5076e0d0423283810b2e15cc227844d1e22141a226c5971ba10e0623280c30af6138420f85ab0c321acc6e84341833e064c087877f076e06ac06185fb083638646e842ef833e064c087877f035606b46a980c3007a118c22d844d03aa3e9c2e685c50ba217e42fa8c27077e0e04083820b0f960bba0f7c34103dd0bbe2fc80c308360efc17782271ba10e0606180150122023c41584af0b86108423f866519460e02226c19f0326043c3bf84630356030c045820b076e00f40d68d530eae031c02b82ef044e0952177c5f501861d6c42a84070215049e177812687cf068c3138986878b0f9c1e242758e7217b2040c081069a09d43c3444584761e5207fc1a501fe24dc00844198d7a381a1bac0c306e905ae185816a84ff13e427940618396018204cc8550131088613f860c801b003411044179472191a009c553002510262cb87748033005c00c41cf807a073a1f6cdaf02ee16c417e42f58f7a0fb204bc1c3012d06ce3b881b2841f0bd42774175841e2e2a030c17500c10ff63f286a283df07bc54f43cd882e19ea176c8170c390ade40082b705d90d9e13a8281162d0d965968b7904e62292182c2a9053d05f639c8dd1078e35dc0be84f106ca1024182864d1a3e12b47438444860b0f1c6158f5d039a3ea20bec3c702fa1d0c2e18367080d020656d808115dd05ee39c817b00ee089418243af8bb61a621baced10b92297a1b9c09f06ea348a1b8c8251efe255a1b5ca97108610ac47d8435054e23ba0ebc2dd03ad0d165238598865f3e4c197432584463cd40a184948443007404787ce81ff02bc3f981e1032603fc356410d8ac21594270408184ea2b62009ce9500fe02043cc82b30fc615342a387390a56004c24b8deb021a200c205810a821b1ce480682c110120d12009c54d0a561f8c2a387390026121c16085350ace2a44085408180fe05540a78dd50f5a0204404810d00fe00e403e8f53029e3d7c0aa86570f320acc3f1810f0ffa08843a68699030508867458718810300e403e807f02aa195c2a685470be60204281832510aa27cc087876a8103151c39c859701010436086807f0f5a00e403e81550cae0dac0298d2f1ea6053c7af87e30a9a151c39c82210792159c253862907163cbc3f48f35049a0294163813708e6278a086c2b30f3201fc3d6803900fa055432b836b0e72043432c83cd07ba060a1b5c7e30815089e2f185470a75079e2ce8473069106d639c85108223079c08840e9829e203a000ca7d036a00c451c8647000203a4301845d15f906d651c8647000203a4301845d044d03a651c86470fc63062000ca390c8e30643f180e9036a0e1c1d78a7d00021fc442988590b9e11cc28785950a460ff41b941f39d56161c2c5875a836b) (q (ReplayFast.packedGroup 6 0x2c00680c308d606f40458093021a08b41228b00812702242a9825501260b5c19e8777041a0b7401f800b001a112c444409385ae0b7401f800b001a02242a9846b037a022c2a581cd01da095404980970a0613dc0fb849e812f0034005803f05ae0b740448553089611ac12a85f701862c042c78888812704344f8408b811217dc06182ff0602185c0e58097048a1382044c2d7007e002c006844b05ba13a47d182dd06e201fc2fb82d7007e002c2a685470b2e1a0c15e828701721f7a036c067128d01860258ed6807f002c01f82dd05363db47d1806d0cee0182036c33f0386038c66780c1201a25ec181871680c3002c01f82dd0536038c19f81c3001a0184281806d03660304136861b1a9a15843ed406d8a06102c54888551a9a179c0804061801600fc16e80c300c20c2c11a82dd00160a6c0068fa30186102c3778cbb048a098417b877d00fe1f6a030c3fd0ea500fe01f8fa31c9a3434008403f80c20b5c0068fa3067a055c01f807f06e21cdc3ef406180c23e8c0368e4d067e1f440e280891b160e142d6832281130cfc0e18fa31c9a18cc06080e31cfa20042d8827b060501b6071800d1f460b5c06a8c290966362c0de87d10c663b5c28184651eee17dc07182c9012609541068e2507b2136a030cc1f0f1e003436d84270732059c2fb8fa301860cf40ab8e91007e01fc34283590d961b8c030825519821f0c4ff8683143e08d40c78fd5132a19244cf40619f46094c3a98dd102621f8439b84130b1e1cfc03384390fb6184c036805d8ada0c5c5ce403f8aa6152c2a88255007e01741db81b3032e104202ec55304aa15442a58de1185a323c06f805d03aa018410682ea80c309140a587da807f21447b082350a52091404d840a801b00341d6855304aa36a42a98514801b206c16e800d08b201042fb82d70bf23e8c061872f007e151c12989ff03a20cf43418157045e022411a87df11a2109a01fc5a102820952006c81b034617e416e82d70186003419e830513fe04cc04480a4801b206c0d1808b0fc614743da8ee10aaa0cf41828255001a00fc0598061036d068e045881b0bf2154c1d681a306ba078c7fb86e9112d068e32082dd1f4606ec12a8da90345022e18683ad0aa6206c16b8fa30626101401f88971cea11440d3808b04aa12044154313903617e418683ad0aa617dc16e82d704aa36a4444877305d609141e8430d8a3a19d4182c81b0fc617dc16e82d70bf214747d1833d0a560af47ea8371046a1ffc0868cf2857b1cdc3ef858d0ee623440de893d0905092e5538a9b05062ad20a4c56709ed002e2fc800b060a19da011c2231e5e052479a400b84aa0c142fc875d049617e42f9800b057a008c185c1b300210af618285f904b60042011c35f0a96102c11e80230be617e428d880310aa092415e424b8616146c2c28de1060a36a40d987e3199229dc2f9833b126e1284208840b09be2154744824b0946204a185c30b0a96146c2c28de11b520c342fc823d00460cfc0e38aff07f90c362f985f90812121a185c3050bf21d72182c30b060a05ec2c2430b8bf2146c18583050a5a0c340b185f30e721d6c2e2845b10aa32c41a3837c861b14b4221801308450c2e18285f90a361614295830d140e107c185430d8566146c29587390072166c185c0131ba10c162fc854b0aa617cc12a801f048a121a16dc0c3007e1d6211bc2371635068e44484290346098c48342d385a60c1207ec30b070e0c3416d80fd0ef61f0a186c3870a9a14aa07ec73901fa1f6a185c7390b2e03f400987da85b71ce407e84de859713f428184f510210b0e66b85fe854b043c3024173816203342c783cd187a05cc20181b682af012c0ab8726845f1e94117426785860fe2119c0550465098e18c84fe84bb135c2e6832d0c8102963b980a484530dd42cc420783ca17a20e9c0371b0e2a3a0e0c33d058506fe0e681c7140e1e320d9c507076220320d5c7271635064610386a70a9d063e2a98235117624fc4a78043128902260448724831b12ec15240cb8d2e1b141b98e04817f043c2ad401583ea008400a89930cb621ac0ef87390262261c1af81ab131e181c0c6891d0ece0c6c0b68e05097e1a3c2db86f101821ac4691896d08760f042358d330d361074065803d14de15f44a88d170af202fc0e0898a831b00544c9898702620d7c0d5898f0976008439c84d51a6a101c1e481e307fa012c40381b3067230fa00ac73903ea064c098400b801600540fe873c82f701fc3bd8fa28113099404485dc82e31e0c6cf414b8aca0f52091c4350866212a00fc01100ee0634008807500ee044c39c8695003e25ec0b8401f8a9600440898739003e1a9457f85d2803f154c09185510a96004408986950e72052c00e80a7003e2b442e585a503ca3e8c0bd83308297154c091854b0022044c34a807500ee1ce4013814b0efa172c13183311f45052e0a584f6831b00440898075026a1ce47f181718f9e094400e814b838e1bfa09ac6950f41048e08787c0823b00e403c85b90fa104060e98266804300841b3887c804304744de80210f622692010c11d137a00840b8899c80430084178838113720404469848b03ba049407a81230d160dec0a5412380420bc4185810111a603d40918643023a26f434986c11e2a05ac0c689bb1346095c3088134824704744de802105e2) (ReplayFast.packedGroup 6 0x312068c73901c2165c52c80e10b2e1a6408080d101de03f439c881f05961a844cc410182020384195881f0eb90346800810101c2094c34c859701fa034431080110fc629dc664822b0e023014686834d092a0d0467c410185c23e84077c0e101a2004c39140e194ae0ce430140d19782038406883390c81038607080d102021902070c7390a9218e4068c00b0265031652383e8815709dc5514093880e0d0c208407b89aa30fc2898d6a805b024c05580c512623d2401689ad00f60b744e98315173101ee01680ab00f63d34062802d113a05747d088f7135a024c7a489310156274c18a80f503562bea03dc9ad018a24c4500831b005a024c7a480ab173100b6062889d02ba008403d89d3113a024c4fe80c512620c1c702842b13ea1a3c37886bf005a3d2405580d1140216244f3860b1afa086c0b58c7f093208644df89e504ae0f0416a8c590cd5034604989fd018a24c41838e050d1e1bc401681e50a0e02ac69183c1002e101a03dc02d03ca2274183809313fa031449880ab0656280432d81d90b6e005c7a5402d860e024c4fe80c5126205b447b80ef013e01ec19581d7178600b203dc0ef00f6024c4fe80c512620c1c04f88f7113a05b40ed8f490156274c07080f5145e2a7419c80d1163103be03f88f7113a0c1c04989fd018a24c40b681db1e9202ac19c815d15ee286c54c80d181a204fa062c507018a097450040c58e7226b40f180c5021e142c1708160818b03147b689d2818b078c055826f01de279c18f80c5100e0a3c6a9806081df23dc04989fd09760c5c44e80ab01de0ce403f801500ce0b3456340ef85c609bc0f180ab1aa63e9c5f289e481ab368c193826b0c8102ae283809313fa1354498816d113a02ac50084b71ba226b40ae831b1eea1d3c34786f11a461ac41e0843b083a26fc149812108ea3f644fc40ab913a134c7224093913a3914263817c80930d7c1ec402d92621d3c500402b8b2a28b2004c40708220244237856f08ca1ea401383790f6500165ce8b9700122a9c1d3884700562e5c0048aa7000a2e6c422879308be12d458d814501aa2102002cb9f005600145ca853d0b2a00b422f8b990c82188c02b8a00805b14f45cf859d172e00245538b1b0092036c2df8b90800b001422c8b1a800b00140158b9700122a9c0798457173e11445cc802d15ba0e9c055402d81260122002c457172200145cd8b970a1e00245538459163600b41098b7b028a11445cc839500562e7c320871b0c460eac5b388f916763e74077400580562e5c0048aa717220e540058459173e2c6c0498add015600145cc40ab896e188c0c48641037624ca049c02b0a3a2e5c33a883c805700ac00483bd108a117422f8049973e2e6c5cb8009154e2c6c30183ab0e362cec1008b6680570e1c5cb8009154e0eb45c88049031e2e6422f845d08a22c6c5cf8b95005a05142ce80db08e60d2437586e70cf21b5c1b7400597222e5c0048aa715ba12d401583ff08a220dc22f8b951636036c0058145173e001437581e6805700ac5c88b93082a10fc0558b3b01263cc20c7c4e3172d05fe01c87c700f2043c0a78155072d023e1208205011d033e067862881d3154c52640cf82fe063c0cb864b0eaa31740d0807f01d2055412980ce82ff0acc0cb818f1652192c3aa814b07b626c40d0817f00fe180c5e681a90c9e2eac49c878516e9065e0cb818f0c05033e1e780cf05e5065e03f81a7032e06a60d4816f03ca195a0cbc1a7031e052c62e83db0c9600044d8819702fe164c12686530f720e342918a2a834f01fc23080391ea6118c087864b032e063c39c814b044e17343ad840f0ace1b0c0d389190fcd069e32583a51e5d068e174853683433e8403f41978342063e325801282ff192c79a80130f32025a0b3c74b0b06059c01b8f5a82cf004c0a5416580721bca0a5cc5d0e950506602839f0ea904d653880108257022c095864b002104b6096870682671ce41a2412d821e1c4c6cf412b8026048e0458010821b043c08e41018ef60042076c1230fc1029e44788e10041010644884bb111900764178271163209dc5b2401785c203b46728739002e030413a8163140e00ec1d983930c06147c39c82ef04aa04d40534017802e010401d8162802f040429880171e8a04343e9816f02c6281c0388710802f1ce400e80170dfd040630184630cd103b617080ed01c6035423184590c0625ec28e81010f36043602087390fc614540b2812b0af9040617080ed08c6207430140ed85c203b42d481610baa04b2076c0ed02c2058c503860312f604bc224871081db358406a82df0bd50356170883308be1f8c0b1404386d6010c4da40c3812e18fa060c4631036180a054c5390fdd0296054835f02fd023e04780a481670aac40c8e10814b0a143b2409b85560cf4101409784f61662049c27d0019022e19c800c811339347d18cb480fb169c5c5403f807201f402981550f320acc087873901120c8401f84c90c22095431c845b0b5e08c43e7408982aa056419f403f85661b943cc8182801b3e8c044875d0aa6095401f878f0aa2154c044833f038e3934005800d1f46030c00882c10f8a06cc5488afe807f002c045803f018237a201fc00b007e0034235408b8112002c2a985510a960cfc0e1803f001a030c30b830308d606c47644089811217dc16e82d7007e)))) (q (q (ReplayFast.packedGroup 6 0x2e342ba8b65006209bc30183b1043606ca018cb8d031200cc58c8035070e2e2c28b835b0d96198c367870300622e2471184eb0b2a1502018c38700662c640c48007027a2e342ba8b651716145c67f8b830b66037406b8075006a0d6c36486d506a60ec40d98b7f0e4211c403982ba800f06240198b19006a0e1c5c5851706b61b2436a8353000e2b6c01b825b14e206fc0288055167208645bf83b516f638fc005841304420a841304007831200cc58c8b8b006a0e1c28b835b0d9a29dc66480070062002c5c4806f16a21b2c331825d167214943d5854080df1c342a1403186a60fc404f8b19006a2e2c28b835b0d9a1c34369867d00622d4479a8c69086e37c2018c34104de0bb470e400783120d4c1f88033070e2e2c003818914ee332458c8517006a0d6c36486cf0e062e345128b8300de2dec366870d18721c2403c8e3d16ca00c434e8b5104fa04e42a2403186a61f540188efa80f32e0c5c68b1906a601e438a8e3d16c901e624d8079089d001e0c4835307e233240198b19006a0e1c5c5851706b61b24357800b1712001c2298b8301b62bc40c38b7b01062d946d282a307be00ac59c4083851a38c4327803185c619845a8400786a60fc404f8b19006a2e2c28b835b0da619f45c387ed006203ec5a8800701b21a7c5b2864f04b101e62498087170100ce5c28189070e00e40418b8b0a2e336c03c805505922ce45bf83550d921b3c36686d50e061c343d781651706116c5c687c700662b6c0698b7b023a0a2c22a8b6507ee2e1a0b2c26f1a1a04747264083971606241c3851705920d543648c3900ea059412f8155029e00e40d481f708c2116c0418b81170e0b941e242c987de06220b2c155029e043c4118a0f03b2059479a425f84be06241c3851706aa1b3438680751b8606dc5c0425f971a18945bd860302aa053c03a818906a606cc50781b7081506e61da83df135506864038cba81270cb47a784d1065a40040f1825f07c633440dc855d035e02c402580930d8e06820dcc32d1aa2334426881e3066a02640dc42c189aa119a15ec84d0ada06d2016c2bd0ada00b2074c83b086e03a215ec02d086e227a06ec387163206242208cd507b606cc06e425f89a6132426b8e0d016e0a9c31b82348027004c12f420580260812114c013045100b6009802c81db004c07640a78026029a00bc013002d00fe009803e8367004c0d9401580260052010c01300410abe00987528557004c28a414d80260532153c01306950a6e009856a850f004c274427980260f9213ac013120d04c6009813084e3004c2b9426b802614a2130c013111109560098abe83eb004c0fa42538026261a127c013187509360098666845b004c72f421f80263742109c0130b2107660098254836b004c425417b802624a20b3c0131395052e00988ec8257004c46b410b8026223a074c01311bd039600989dc81c3004c48440cf802622e2062c01313c1030e009892a812f004c486409580262762036c013121d015e00989de8093004c076835f06d610c4217884a808706d407281d88027010c009806d054e042c2cc857f012a0b840248056812b0044021801306be010c009806d0b3215fc153810b012a070c0e58212812b01b40218013021616642bf82a70092010c009810b081601b42cc858104a60a9c0f28075012a1062024ca77009101b62a9801380260ce40958c5d1d2a0b5c085824d03d618a2009c0110216004c62e80ce8087010c16e80e8808705ec074810b04c20ce406282350086025c39b404380860a9c061826101d20b5c036821e818b010c153824e8087098406180e906720314085816700d21cdc4cd8043134d030e0bd814b01d20ce4130817b02160a9c0708a770185038613582a702f6094c11680e084d70b5c07440e181c2087a036c17b01d20ce4085806303d601b204bca77012d098617080e882f7022c074c0e902f5038608580e082f7059c008414182823cba085c057021605ea103ca1305a5048e103825080af048c02b40ff816203fc044403380662b6a12fc2550ea6199c1d88da884bb014c120827d1c2a3e8453b4165848605920c4cb7d002206243f18a4c83130cbc28a408787d6021a018c1890062378a12bc26f066105760ae8a348473173431d8a8701164032118c8311cc908263288208845f043c1fd422d9ba635920e3c51b038d01be11d806e8457092415b4229884a374201fc03f00fd089e0028b8e817f03a405f40cb81961caa10dc5010b7508665088e86842f3c146cf406d86d601b443a42138816123c251420b969e08e456c42078e52228a102c5071ece14a2068c73901a1002639c800882cb1ce40b241d38e72074a101c7390581080639c820683271ce40c941278e72049a0fbc73904f103fe39c80fe83e71ce410541e78e72085a088c7390221076639c85b483a31ce40f941c78e7210b20e2c73909d906de39c852680071ce400141b18e720d3a0d5c7390a1906a639c86fe820f1ce408341a78e720ff20d0c7390cdd02b639c80ac832f1ce41bb418f8e720f0a0bec7390ef905ae39c877882bb1ce41a8413f8e721852099c7390e8d048639c844682031ce424e40bb8e7202ea013c739004d03f626582ae81df39442b0825e81c314141fa8cf081a3161c2c58ab0818b0314068800b04510316068800b1c32034431a86370e72) (q (ReplayFast.packedGroup 6 0xce419d803d04120fa4073822b0e2e0ad433981990dd2016c77a846d0ed9016e0ce8e84807b0a741a0800e806b01b419e8072804b00f402d8091004a014c6cf803714e207640f0818f0266091c0ea402583b2091c124805b003600f420080350f9a1b74391823f067a01ac03985a300f60ac439481ff03aa158c25580250c3d01ee61683b9045101ce3ff8207001d01ae005852f0ffe02cc14f800e80b71f343b182c500221f343b182c5006a125411a803d03b20cec1238f2f028e019402981610d5204bc7bb8073045100d601e87cd006a0f2c03782350676016c005852f03b210943f7824903fa037c056809480b71f3401a803d079601bc11a807900f601ac02d810680f700f401a83cb0f9a01bc11a833b078e01ec18e8169015901ee03c87cd006a01bc3b182c501a21f3401a803d079601bc11a833b01be107c04a862b08c21ea201ac21f00f600d43e68087011b01bc11a83390ec6003c04a80e3010100d62af85330069021e3e6806f046a0ce408a8cdb004609d203dc03d06be00f40378760807b07641238249007a002c3e6807b058a0ce4416833d05ba17d43b181570132024405b81d51fa23fda03dc01100a61e8201ec08d012202d401e8791016e37fc04385ad001a022c03d4087811a024405a803d016e37fc3e687bd0126003c17c8091016a00f46ff878b0672021a049c08d1eda02da046c7cd0126023411a833b0ec60b140ec8249048e037c04a832906561ef46778763058a331410a80a3029a2bb204ac763058a08d400782b70101024e3e68763058a06cc008408d8f9a1d8c162834d046a1254140800f053a023429781d90fde0cec18e824901ce1c5c10480990ce502363e68763058a180a043c26f068209a435a83d680f70ca400782b7068101e612381d880af015c1b5406f80de055c03c81cf0e4e078c0ca4079821e07940a8839680df0b740bf80108037006c0bb808d1b3e004419c801b02ee02346cf80110386072c1cb818100de0bec7a182dd001e09ec416877280df006c0bb808d1b3e004477a8e87039a0764037864d04a20b5c38f8c2d083e087a037c01b030202340e181d9039a05dc7438d9f0022048c2c78e6103960e5c65680b71dea101c0ec80b708061074037407386be06e2037c24d03d208dc05c814504e9006e03782d705c20b740ab807903c60c7c081800d00f610841f680730036144c6ff407b83b21dfc12184e709aa37fc3c88205027501e603782dd02ae003c17082d714de05c403981d9067a0ce4142808b049e090c11c820f14c601e403286e100f6213c041c437002901ee1fc8f1f0ea202ac54d406580ca013203cc02105e201940108263086e21fa039c2dd001e0b5c19c808b05fa29ec17a406f851e004474387c5104228a400fc01f03b101b630e82a1001d019621b800880c710dc010405f84ea015c1b58dad09aa078c03180af03b236a4066841d00be202c0d0820c80c7015c1b58d3501d9013602b836b0042013404b8063019e135413a80ed009234d42038da7012601b425d81e300ca0ce4025817300f50196026809700ae008403180cf01da0dac26a8049080e09d41e481a680c709d425e816d001202841b580ed0092018c036865b063637046dc868f0de2348c35883c1087610747cc812b01c211d414940638012028425e84d300c616248038e0502960f043f5404d80ae0132031c315061e003c1d7814a80af10c4004c1b500ae20e40768009106a018c42484bd03b601bc426835f09a601948038589013e0f0441f84991a762bd2037c009106a018c42481b50636032c6d54063836a10bc026c27501da06b41b540098012011e0f1817909960afc008877f199229dc0b5400981da01340da842f04ea0dac02484d50012101c2e885c5032e0f240be862e801309d4024804709aa34d40048edb0ade369c0e7819f02020eda026c06300de20e415e884d0652078c08d84d50f3a01340bc883f1b7a2122037c32903c63ba426c8eb32002176414a80d51aa204140dd81170176076407780af0192009a031c1b500af10bc1b5402589a61dbc2eb81aa803332cc005900c801f076413c8261004a00541438019083a3d8402b83c9004a0394143810b001e08e47d180c501d209540338125031a1bf434581a7058a36d2007c025001e098200ccd1b04f1003e19c801103b2163c00a800f030a029c1438da91ec2006410b800708921e8426e400f84c200940858431012a076468d8025067205ec80080c500ae12ec0ec8307063e059c304800f04c20044086828700c636a47b086d1089216dc3014063850e1cfc7b086a904a9003e0ef800e80a3001c0084041800e01fa012c437001f0a1c028827904c2011c44581ad111a064c448835f00de03a45618125001e0b143f281a70a060f240d8841d080e02f444084d5066e205414d400f84f20984023888b035a2b0c0748193112201040ee82e70dfa1bb4345835f1a162e1433f80f300c626a41df83b70a961544270817d0bf200941b681b1032e159406385bb001e11e43f7812680df098413c828705c21f940e281a70a0606c2028c2610c9a07440e3808b12f5011e7b4827f024100d61248212806708340ec403183f6011c2f7402b87be1aa453840078062001c0c4838717160d4c1f7800b171200ac59c811307bd00c60198007027a2c640c48353070e) (ReplayFast.packedGroup 6 0xa9419e8029000a00cc1df836308be1954612843d05550016017833901fa0a9419e802904de00dc011877308fa046400283bb19da30b4054871c800b1dcc7a782a506be001422f83f30972019c02b40338062008a017c02f008a00ca017c339006600d4014802f00461cec018cf1f08ee092c242821105062c4a017c33d067200d41c3802904de04f469882d5195a00ec075803103b208f401781910e160c2201dc15f025232b4698802904de1dcc3ff84a9048a0762019c339006a0e1c01482e105ae0574011803b1e3e01bc019403b97a609bc01881bd0d6a0294233403397a607ac0c5850480633c7c1fc84c304ee00ca017cf1f044e2a9c0178030806f026c1238249038100d616b8d6280672a6c1088b1280632e6c5538031167500b603f8cc90f76130469a81b2801f392c007402b84ce003a011c015086e00ac01684bb0046213c0238868805b00ac0118083109e216c01680331eda003a019c0150ada0c5c5fc84d503e900b60418023109e04c41948339001e004402080251f8a217a015c02b002a10dc43640238056008c436801b129d008e011813103ea020c0ee801510b615b418d81d904a63d8468d886710d2122c3ec402b83ea134c11c85cd06720b0a011c00900be22dc45d801b803600440c2800d003600b405080010056008c28280828057003400d802a805b00441ae802b81160efa00dc00d014210dc0128001030a076400a801b1fc61b7c01b88268037061416e801b067205c456e4027821e009a014c2dd001d0096045800b8022002c01183b103660094014821b007900a60078039005201d40aa814f036e102c0f686e903e2307a014cd0d01fe34d2012c00b12f600640d985510046009420580ff006e311c2b48202804b002c0d98023004a00f40eb85ba804b009403a8110804b15440058cdb19b2013c101814903b1008e045881a803b0034157401b862a003a006c029003601bc0068339004a0074602802300561e24797838b07421124111402b804a006c0378029003a008c602800d067217f41d187550a6a0ab200ec029001a0ce4012801d00160064300801112721794119401d801a0ce400e85fd0bc2178c0148521197e00943b48f831eae24e200ec029003601bc006833b003a06cc01c8a9114061b92014c01b001a0ce4060401b803a003419d801b002e01fa00dc01d0036002c006802503b201fc3cc877b092e00a43188059072100a629a8938803b1c8c006401b801a0cec00d8339000200a400e8d2f027201fc0388e8300490076006833906220072014c00d067200f400e831d0676006c00081cb039a0c8c13882a8803b003419d8339001e0d040d18001004a00cc116401b801a0cec19c8025073a3e0c2fe87bd0bc200f43a48a4512710036014800d025a3a54036800b005200340968e95003a3f8c7d1801b1f8a3a8438b400d80520094006839b035e076420e822c8053009401487370752003432f4029804a22c41d283990cbe089c3f18adf04762eb2013c01b0f3d0096012823906720cac2e686990022173403f82b3007e044c132803c804b00b40ec821f026236a4012800119e2022c7994025800201fc74a8055092e376c0ba402380160502000c0490672004400080490672008c22b87e30c05008e0158035004a102a000c0790056093c0128001013a008c0248339002205bc53b40018056093c011804900a60ca401a8001026e009c0148671082e0d7c3ee40278056093c011849500a609bc01a802501b6009c369868900b603e2013c1d9049200ac1278023092a014c024831d06760ce401a83db00ca07f40ff803b007a0d3407382090ce6315401383e90eda30141b4813e807700ac1278023092a012419c8053006a0f6c012800b051a1d5410a87a3180a147c01d81e680cb0764124802b049e008c24a805300920c7419d8339006a0f6c01284ef007a103400587550f46117460240018056093c01184950ec6014c137800100ca0b4435d8687026d01960158035004a016e02d840a8003008c015800080b7012419c8023049e00ac09e81f30649014e0248339001e008c127802b0ec63cbc24a814704e60a041a6805310520192029c20b00f9008e0248339004600e40084023806a00ac0128109004a00ac127804900a61d8c19c800f011a020416c80e30046080402f811e80a70124145829705220044029850919b10126127802b046900d6012853f04d500ae024805b006a01bc19c802b0021016e01a815b0e4500d602d81d9048e00d419e82490b4601ac0788049001600940348c2d05720ee410f4069806a016c19e81d9048e09242d1806b0016012404780f1017200940fe82d505621ca437481d500e602dc27383e1077e01a2039c073016204ca039c01b14de060c252840680d70a241c1405b803624d401a806f003a16a4044800b00923c9c00d8577047e08dc02d83db01720e6c0a186f70da619b4035826f01ee0614537826d05461f5c167406b803601bc3998e31058229ba00ec299003a003a02dc025016e1e4402d8a7103b2000c15c826a80b701bc11b823f0172050c0b180568093012409a806b1f420126012804905aa0ae4155404980d6023c0f4805b046e29c405c8145009101ae19c806b016e069400b805b14e21e0402b406b80220d7c0ad405b88c600d60ec824f00de006c1248247006a))) (q (q (ReplayFast.packedGroup 4 0x8c005817480270014031801110b6003c0098025000e3f141638870802700640088873002e1d72002c08b0009003e0148013001a003a009c00f00260042006c0250019005e24b81e50466005c1c4402b844a0762001c00303b100861378264800b0074002802904de0ce419e8021005629dc664802f00c2040401c8357005a118c02a835f06c21f2402182aa805f0ce40158cc901fa0cf4017825b0efe01540cd803106fe17940e9403180aa08c43fb82aa805f0ce40158a770f3e146476a802f197600c2017c235054d00ae0a985f109aa08ba010c005005209bc01081591a19008600282e114ee367c0ec8005005e0b846648a77067a0ce41c3802904de0084015824304f61ffc0e089a9006607bc20581f90ba2065a019ca770ff200c60e4826a805708f420b8f27046a08341788b0706b61b2436687090e1a021418c8b031b8600ac1ed8fbb162a111456b402b85e2015c07a82f507a62c82010c23d000a00bc20b833d067200a4137800105b200dc123824105e200840158a6314fe1a043648709010a1654581402f800a3e4c1af81d91b5209aa002c02f000a012c0188339067a0efc1af879105b500c6017800500960ce4014826f0ee600dc0188023000a0ce4017804b067a0b5401d4005805e0ce4002821d0e7606ea002c02f0672) (ReplayFast.packedGroup 2 0x347e2864511d10006000801300360074007800b0022005400382c7017e004c00680028017000400e800f009a004401182cd000d000e7e280c280031884009801d001e15b4000801100ea0174005800f021e3554013800300fa04a4010400b803a004403b81e5001e095c015801e8003004c2b6801d0002)) (q (ReplayFast.packedGroup 1 0xc000800f00120b340114001803a0004001c013002201dc0f2800f001a3e8c05f801f0c8a00ac12b4001803a003c0088023000e0b1c16680010026) (ReplayFast.packedGroup 0 0x1400e8051003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22247 : (runProg 6 (evenMask 217) (s22247,get4 s22247 0) p22247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h72 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s22247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4448,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,Z5787,Z962,Z962⟩,⟨Z1957,Z7742,Z1957,Z1957⟩,(R (R u124 (R Z3122 u108 108) 124) u128 128)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4799 u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1304,(R Z6612 u108 108),Z1304,Z1304⟩,(R Z2237 u108 108),Z3412⟩,⟨⟨Z488,Z5026,Z488,Z488⟩,⟨(R Z1496 u95 95),(R Z6996 u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2533 113),Z3765⟩,⟨⟨(R u79 Z660 79),(R Z5277 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1814,(R (R Z7230 u18 18) u82 82),Z1814,Z1814⟩,(R u127 Z2837 127),Z4104⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4604,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R (R Z6104 u18 18) u82 82),Z1048,Z1048⟩,Z2029,Z3177⟩,⟨⟨Z261,(R Z4868 u72 72),Z261,Z261⟩,⟨(R Z1340 u82 82),(R (R Z6749 u18 18) u82 82),(R Z1340 u82 82),(R Z1340 u82 82)⟩,Z2329,Z3465⟩,⟨⟨Z512,(R Z5078 u86 86),Z512,Z512⟩,⟨(R u96 Z1530 96),(R (R Z7045 u18 18) u82 82),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2593 u82 82) u118 118),Z3868⟩,⟨⟨Z709,(R Z5346 u86 86),Z709,Z709⟩,⟨Z1833,(R (R Z7248 u18 18) u82 82),Z1833,Z1833⟩,(R u49 Z2932 49),(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4741 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),(R (R Z6204 u18 18) u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R Z2107 u42 42),(R (R Z3229 u118 118) u128 128)⟩,⟨⟨(R u15 Z309 15),(R Z4928 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1392 u95 95),(R Z6816 u118 118),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u48 Z2362 48),Z3593⟩,⟨⟨Z574,(R (R Z5195 u84 84) u86 86),Z574,Z574⟩,⟨Z1659,(R (R Z7180 u18 18) u82 82),Z1659,Z1659⟩,(R Z2668 u60 60),(R Z3994 u72 72)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5511,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1871,(R (R Z7268 u18 18) u82 82),Z1871,Z1871⟩,(R (R Z2991 u42 42) u60 60),(R Z4262 u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z4774 u72 72) u84 84),Z139,Z139⟩,⟨Z1268,(R Z6444 u118 118),Z1268,Z1268⟩,(R u106 Z2181 106),Z3318⟩,⟨⟨(R u65 Z437 65),Z4978,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z6908 u18 18) u82 82),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,(R u127 (R u79 Z2447 79) 127),Z3666⟩,⟨⟨(R Z614 u108 108),(R Z5232 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u106 Z1752 106),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2739 113),(R Z4054 u84 84)⟩,⟨⟨(R u79 Z785 79),Z5585,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1929,Z7412,Z1929,Z1929⟩,(R u127 (R u124 Z3045 124) 127),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4476,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5804,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1972 u104 104),(R (R Z7761 u108 108) u118 118),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z213 1),(R Z4818 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1318,(R Z6668 u118 118),Z1318,Z1318⟩,(R u48 Z2247 48),Z3420⟩,⟨⟨(R u106 Z495 106),Z5044,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1505,Z7010,Z1505,Z1505⟩,(R u113 Z2537 113),Z3794⟩,⟨⟨Z689,(R Z5291 u84 84),Z689,Z689⟩,⟨(R u40 Z1819 40),(R (R Z7235 u18 18) u82 82),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u127 Z2847 127),(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z35,Z4640,Z35,Z35⟩,⟨Z1065,Z6140,Z1065,Z1065⟩,(R u48 (R u40 Z2038 40) 48),Z3198⟩,⟨⟨Z269,(R Z4875 u72 72),Z269,Z269⟩,⟨Z1366,(R (R Z6754 u18 18) u82 82),Z1366,Z1366⟩,Z2340,Z3517⟩,⟨⟨(R u79 Z539 79),Z5112,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1538 96),(R (R Z7050 u18 18) u82 82),(R u96 Z1538 96),(R u96 Z1538 96)⟩,(R u113 Z2621 113),Z3876⟩,⟨⟨Z713,(R Z5374 u86 86),Z713,Z713⟩,⟨(R u40 Z1837 40),(R (R Z7253 u18 18) u82 82),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2947 113),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4746 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R (R Z6224 u18 18) u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u106 Z2113 106),(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z343 79),(R Z4938 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1397,(R Z6827 u118 118),Z1397,Z1397⟩,(R u106 Z2380 106),Z3632⟩,⟨⟨Z585,(R (R Z5200 u84 84) u86 86),Z585,Z585⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7185 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2679,(R Z4012 u72 72)⟩,⟨⟨(R u79 Z746 79),Z5522,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1900,(R (R (R Z7281 u18 18) u82 82) u118 118),Z1900,Z1900⟩,(R u106 Z2997 106),(R Z4280 u86 86)⟩⟩,⟨⟨⟨Z159,(R (R Z4779 u72 72) u84 84),Z159,Z159⟩,⟨Z1285,Z6500,Z1285,Z1285⟩,(R (R u106 Z2185 106) u108 108),Z3324⟩,⟨⟨(R u65 Z447 65),Z4990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,(R (R Z6913 u18 18) u82 82),Z1478,Z1478⟩,(R u49 Z2511 49),Z3703⟩,⟨⟨Z618,(R Z5238 u84 84),Z618,Z618⟩,⟨(R u106 Z1758 106),(R (R Z7217 u18 18) u82 82),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R Z2750 u118 118),Z4064⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5753,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,Z7644,Z1933,Z1933⟩,(R u127 Z3056 127),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z5836,Z980,Z980⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7788 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z227 65),(R Z4825 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1326,(R Z6696 u118 118),Z1326,Z1326⟩,(R (R Z2266 u42 42) u60 60),Z3452⟩,⟨⟨Z499,(R (R Z5057 u84 84) u86 86),Z499,Z499⟩,⟨Z1509,(R (R Z7029 u108 108) u118 118),Z1509,Z1509⟩,(R u49 Z2543 49),Z3823⟩,⟨⟨Z695,(R Z5306 u84 84),Z695,Z695⟩,⟨(R u40 Z1824 40),(R (R Z7239 u18 18) u82 82),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2855,Z4134⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z6164 u118 118),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u48 (R u40 Z2045 40) 48),Z3203⟩,⟨⟨Z291,(R Z4882 u72 72),Z291,Z291⟩,⟨Z1375,(R (R Z6761 u18 18) u82 82),Z1375,Z1375⟩,Z2344,Z3566⟩,⟨⟨(R u79 Z550 79),Z5154,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1551 u86 86),(R Z7116 u118 118),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u113 Z2632 113),Z3881⟩,⟨⟨Z717,(R Z5384 u86 86),Z717,Z717⟩,⟨Z1854,(R (R Z7257 u18 18) u82 82),Z1854,Z1854⟩,(R u113 Z2956 113),(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4752 u72 72) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1181 u95 95),Z6272,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u106 Z2167 106),(R u127 Z3257 127)⟩,⟨⟨(R u40 Z360 40),(R Z4946 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6875 u108 108),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2384,Z3639⟩,⟨⟨Z594,(R Z5219 u84 84),Z594,Z594⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7190 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z2687 124),(R Z4025 u72 72)⟩,⟨⟨(R u79 Z751 79),Z5546,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,(R (R (R Z7286 u18 18) u82 82) u108 108),Z1913,Z1913⟩,(R u124 (R u106 Z3005 106) 124),(R Z4310 u86 86)⟩⟩,⟨⟨⟨Z164,(R (R Z4786 u72 72) u86 86),Z164,Z164⟩,⟨Z1289,Z6556,Z1289,Z1289⟩,Z2189,Z3351⟩,⟨⟨Z455,Z5013,Z455,Z455⟩,⟨Z1482,Z6931,Z1482,Z1482⟩,(R u113 Z2525 113),Z3733⟩,⟨⟨(R u15 Z634 15),(R Z5255 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1788,(R (R (R Z7222 u18 18) u82 82) u108 108),Z1788,Z1788⟩,Z2773,Z4074⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5762,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1937 40),(R Z7676 u118 118),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u127 Z3063 127),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z6068,Z1023,Z1023⟩,(R Z2024 u104 104),(R u127 Z3164 127)⟩,⟨⟨(R u65 Z238 65),(R Z4862 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1335 u82 82),Z6727,(R Z1335 u82 82),(R Z1335 u82 82)⟩,(R Z2319 u47 47),Z3458⟩,⟨⟨(R u106 Z503 106),(R Z5063 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1519,(R (R Z7041 u18 18) u82 82),Z1519,Z1519⟩,(R u49 Z2549 49),Z3848⟩,⟨⟨Z705,(R Z5330 u86 86),Z705,Z705⟩,⟨(R u40 Z1829 40),(R (R Z7244 u18 18) u82 82),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R (R Z2906 u104 104) u118 118) u128 128),Z4142⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4735 u72 72) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,(R (R Z6188 u18 18) u82 82),Z1086,Z1086⟩,(R u40 Z2053 40),(R (R Z3224 u118 118) u128 128)⟩,⟨⟨(R Z298 u86 86),Z4918,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1387,Z6766,Z1387,Z1387⟩,(R u48 Z2350 48),Z3579⟩,⟨⟨(R u79 Z557 79),Z5164,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z7176 u18 18) u82 82),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u113 Z2636 113),(R Z3978 u72 72)⟩,⟨⟨Z721,(R Z5405 u86 86),Z721,Z721⟩,⟨(R Z1867 u104 104),(R (R (R Z7263 u18 18) u82 82) u118 118),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2986 u42 42) u60 60),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4765 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z6348,Z1236,Z1236⟩,(R u106 Z2171 106),(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),Z4969,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1430 124),(R (R Z6904 u18 18) u82 82),(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2394,Z3645⟩,⟨⟨Z605,(R Z5226 u84 84),Z605,Z605⟩,⟨Z1735,(R (R Z7196 u18 18) u82 82),Z1735,Z1735⟩,(R u49 Z2706 49),(R Z4040 u72 72)⟩,⟨⟨(R u15 Z760 15),Z5556,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R (R Z7290 u18 18) u82 82) u118 118),Z1923,Z1923⟩,Z3009,Z4322⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4793 u72 72) u86 86),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1295,(R Z6584 u108 108),Z1295,Z1295⟩,(R Z2214 u47 47),Z3359⟩,⟨⟨(R Z483 u42 42),Z5020,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1492,(R Z6980 u118 118),Z1492,Z1492⟩,(R u113 Z2529 113),Z3758⟩,⟨⟨(R u79 Z648 79),(R Z5271 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1798,(R (R Z7226 u18 18) u82 82),Z1798,Z1798⟩,Z2806,Z4086⟩,⟨⟨Z938,Z5776,Z938,Z938⟩,⟨Z1942,(R Z7728 u118 118),Z1942,Z1942⟩,(R u124 Z3112 124),Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4450,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5790,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z7743 u108 108),Z1959,Z1959⟩,(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨Z194,(R Z4813 u72 72),Z194,Z194⟩,⟨Z1307,(R Z6624 u118 118),Z1307,Z1307⟩,(R Z2238 u108 108),Z3413⟩,⟨⟨(R u106 Z489 106),Z5028,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1497 u95 95),(R Z6999 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2534 113),Z3767⟩,⟨⟨Z669,(R Z5282 u84 84),Z669,Z669⟩,⟨Z1815,(R (R Z7232 u18 18) u82 82),Z1815,Z1815⟩,(R u127 Z2840 127),Z4118⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4612,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z6108,Z1049,Z1049⟩,(R u48 (R u40 Z2032 40) 48),Z3194⟩,⟨⟨Z262,(R Z4870 u72 72),Z262,Z262⟩,⟨Z1341,(R (R Z6751 u18 18) u82 82),Z1341,Z1341⟩,Z2330,Z3498⟩,⟨⟨(R u15 Z518 15),(R Z5079 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1532,(R (R Z7047 u18 18) u82 82),Z1532,Z1532⟩,(R u49 Z2597 49),Z3873⟩,⟨⟨Z710,(R Z5349 u86 86),Z710,Z710⟩,⟨Z1834,(R (R Z7249 u18 18) u82 82),Z1834,Z1834⟩,(R u113 Z2940 113),(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4742 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1158 88),(R (R Z6212 u18 18) u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R Z2108 u42 42),(R u63 Z3232 63)⟩,⟨⟨(R u15 Z317 15),(R Z4931 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1393 u95 95),Z6819,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u48 Z2363 48),Z3595⟩,⟨⟨Z579,(R (R Z5196 u84 84) u86 86),Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7182 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2670,(R Z3996 u72 72)⟩,⟨⟨(R u79 Z742 79),Z5515,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R (R (R Z7270 u18 18) u82 82) u118 118),Z1894,Z1894⟩,(R u124 Z2992 124),(R Z4266 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4775 u72 72) u84 84),Z141,Z141⟩,⟨Z1280,Z6448,Z1280,Z1280⟩,(R u106 Z2182 106),Z3320⟩,⟨⟨(R u65 Z440 65),Z4981,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z6909 u18 18) u82 82),Z1447,Z1447⟩,(R u48 (R u40 Z2465 40) 48),Z3690⟩,⟨⟨(R Z615 u108 108),(R Z5234 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u106 Z1753 106),(R (R Z7201 u18 18) u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2743 113),(R Z4058 u86 86)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5611,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1930,(R Z7576 u118 118),Z1930,Z1930⟩,(R u127 (R u124 Z3049 124) 127),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4480,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5806,Z969,Z969⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7764 u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z221 65),(R Z4820 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1320,Z6672,Z1320,Z1320⟩,(R u48 Z2249 48),Z3434⟩,⟨⟨Z496,Z5046,Z496,Z496⟩,⟨Z1506,(R Z7011 u108 108),Z1506,Z1506⟩,(R u113 Z2538 113),Z3799⟩,⟨⟨Z691,(R Z5300 u84 84),Z691,Z691⟩,⟨Z1820,(R (R (R Z7236 u18 18) u82 82) u118 118),Z1820,Z1820⟩,(R u127 Z2849 127),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),Z6148,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u48 (R u40 Z2039 40) 48),Z3200⟩,⟨⟨Z270,(R Z4877 u72 72),Z270,Z270⟩,⟨Z1369,(R (R Z6755 u18 18) u82 82),Z1369,Z1369⟩,Z2341,Z3521⟩,⟨⟨(R u79 Z543 79),Z5124,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1539 96),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u113 Z2622 113),Z3878⟩,⟨⟨Z714,(R Z5376 u86 86),Z714,Z714⟩,⟨Z1838,(R (R Z7254 u18 18) u82 82),Z1838,Z1838⟩,(R u113 Z2952 113),(R Z4214 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4748 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u106 Z2115 106),(R u127 Z3253 127)⟩,⟨⟨(R u79 Z344 79),(R Z4939 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1402,(R Z6843 u108 108),Z1402,Z1402⟩,(R u106 Z2381 106),Z3633⟩,⟨⟨Z588,(R (R Z5202 u84 84) u86 86),Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2681 124),(R Z4016 u72 72)⟩,⟨⟨(R u79 Z747 79),Z5529,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,(R (R (R Z7283 u18 18) u82 82) u108 108),Z1901,Z1901⟩,(R u124 Z3002 124),(R Z4282 u86 86)⟩⟩,⟨⟨⟨Z160,(R (R Z4781 u72 72) u84 84),Z160,Z160⟩,⟨Z1286,Z6540,Z1286,Z1286⟩,(R (R u106 Z2186 106) u108 108),Z3325⟩,⟨⟨(R u65 Z449 65),Z4992,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R (R Z6914 u18 18) u82 82),Z1479,Z1479⟩,(R u49 Z2515 49),Z3706⟩,⟨⟨(R u15 Z621 15),(R Z5241 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1761,(R (R Z7218 u18 18) u82 82),Z1761,Z1761⟩,Z2767,Z4066⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5755,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,Z7648,Z1934,Z1934⟩,(R u127 Z3057 127),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4556,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z5960,Z990,Z990⟩,⟨Z1977,(R Z7806 u118 118),Z1977,Z1977⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z232 65),(R Z4832 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R Z6712 u118 118),Z1327,Z1327⟩,Z2295,Z3454⟩,⟨⟨(R u106 Z500 106),(R Z5059 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1510,(R (R Z7037 u18 18) u82 82),Z1510,Z1510⟩,(R u49 Z2544 49),Z3830⟩,⟨⟨Z702,(R Z5311 u84 84),Z702,Z702⟩,⟨(R u40 Z1825 40),(R (R Z7240 u18 18) u82 82),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2859,Z4136⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4728,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R (R Z6172 u18 18) u82 82),Z1075,Z1075⟩,(R u48 (R u40 Z2047 40) 48),Z3209⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4897 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1376,(R (R (R Z6762 u18 18) u82 82) u118 118),Z1376,Z1376⟩,Z2345,Z3575⟩,⟨⟨(R u79 Z551 79),Z5156,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7150 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2633 113),Z3885⟩,⟨⟨Z718,(R Z5387 u86 86),Z718,Z718⟩,⟨Z1860,(R (R Z7259 u18 18) u82 82),Z1860,Z1860⟩,(R u113 Z2958 113),(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4754 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z6276 u108 108),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,(R u106 Z2168 106),(R u127 Z3258 127)⟩,⟨⟨(R u40 Z366 40),(R Z4949 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u96 Z1421 96),(R (R Z6884 u18 18) u82 82),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u106 Z2391 106),Z3641⟩,⟨⟨Z599,(R Z5222 u84 84),Z599,Z599⟩,⟨Z1712,(R (R Z7191 u18 18) u82 82),Z1712,Z1712⟩,(R u124 Z2690 124),(R Z4027 u72 72)⟩,⟨⟨(R u79 Z753 79),Z5548,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,(R (R Z7287 u18 18) u82 82),Z1919,Z1919⟩,(R u124 Z3006 124),Z4314⟩⟩,⟨⟨⟨Z165,(R (R Z4789 u72 72) u86 86),Z165,Z165⟩,⟨Z1291,(R Z6564 u118 118),Z1291,Z1291⟩,Z2191,Z3352⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1483,Z6972,Z1483,Z1483⟩,(R u113 Z2526 113),Z3739⟩,⟨⟨(R u79 Z645 79),(R Z5257 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1789,(R (R Z7223 u18 18) u82 82),Z1789,Z1789⟩,Z2774,Z4076⟩,⟨⟨Z917,Z5763,Z917,Z917⟩,⟨(R u40 Z1938 40),(R (R Z7680 u108 108) u118 118),(R u40 Z1938 40),(R u40 Z1938 40)⟩,(R u124 Z3099 124),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4588,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z6085,Z1025,Z1025⟩,(R Z2025 u104 104),(R u127 Z3165 127)⟩,⟨⟨(R u65 Z239 65),(R Z4863 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1336 u82 82),(R (R Z6731 u18 18) u82 82),(R Z1336 u82 82),(R Z1336 u82 82)⟩,Z2326,Z3460⟩,⟨⟨(R u106 Z504 106),(R Z5064 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1520,(R (R Z7042 u18 18) u82 82),Z1520,Z1520⟩,(R u113 Z2569 113),Z3854⟩,⟨⟨Z706,(R Z5331 u86 86),Z706,Z706⟩,⟨(R u40 Z1830 40),(R (R Z7245 u18 18) u82 82),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2912,Z4156⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4737 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z6192 u18 18) u82 82),Z1096,Z1096⟩,Z2083,(R (R Z3225 u118 118) u128 128)⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z4921 u84 84) u86 86),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R Z1388 u95 95),Z6767,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u48 Z2351 48),Z3586⟩,⟨⟨Z562,Z5169,Z562,Z562⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z7177 u18 18) u82 82),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,Z2645,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨Z722,(R Z5409 u86 86),Z722,Z722⟩,⟨(R Z1868 u108 108),(R (R Z7264 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2988 u42 42) u60 60),(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,Z6412,Z1259,Z1259⟩,(R u106 Z2172 106),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u1 Z415 1),Z4971,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1432 96),(R (R Z6905 u18 18) u82 82),(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2398 u112 112),Z3647⟩,⟨⟨Z608,(R Z5227 u84 84),Z608,Z608⟩,⟨(R Z1736 u42 42),(R (R (R Z7197 u18 18) u82 82) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2707 49),(R Z4046 u72 72)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5563,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1924,(R (R Z7291 u18 18) u82 82),Z1924,Z1924⟩,(R u106 Z3010 106),Z4336⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4794 u72 72) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1298,(R Z6596 u118 118),Z1298,Z1298⟩,Z2230,Z3372⟩,⟨⟨(R Z484 u42 42),Z5021,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1493,Z6988,Z1493,Z1493⟩,(R u113 Z2530 113),Z3759⟩,⟨⟨(R u79 Z656 79),(R Z5272 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,(R (R Z7227 u18 18) u82 82),Z1800,Z1800⟩,(R u63 Z2814 63),Z4088⟩,⟨⟨Z940,Z5778,Z940,Z940⟩,⟨Z1943,Z7733,Z1943,Z1943⟩,(R (R u124 (R Z3118 u108 108) 124) u128 128),Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4466,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z965 u84 84),Z5793,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1968,(R Z7746 u118 118),Z1968,Z1968⟩,Z3124⟩,⟨⟨(R u1 Z200 1),(R Z4816 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1311,Z6628,Z1311,Z1311⟩,(R Z2240 u108 108),Z3417⟩,⟨⟨Z491,Z5030,Z491,Z491⟩,⟨(R Z1499 u95 95),Z7001,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2535 113),Z3773⟩,⟨⟨Z671,(R Z5284 u84 84),Z671,Z671⟩,⟨Z1817,(R (R (R Z7233 u18 18) u82 82) u108 108),Z1817,Z1817⟩,(R u127 Z2841 127),Z4120⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,Z6132,Z1063,Z1063⟩,(R u48 (R u40 Z2035 40) 48),Z3195⟩,⟨⟨Z263,(R Z4871 u72 72),Z263,Z263⟩,⟨Z1343,(R (R Z6752 u18 18) u82 82),Z1343,Z1343⟩,Z2331,Z3510⟩,⟨⟨(R u15 Z519 15),(R Z5080 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1533,(R (R (R Z7048 u18 18) u82 82) u108 108),Z1533,Z1533⟩,(R u49 Z2598 49),Z3874⟩,⟨⟨Z711,(R Z5360 u86 86),Z711,Z711⟩,⟨(R u40 Z1835 40),(R (R Z7251 u18 18) u82 82),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u113 Z2943 113),(R Z4198 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4743 u72 72),Z88,Z88⟩,⟨(R u88 Z1159 88),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u106 Z2110 106),(R u63 Z3237 63)⟩,⟨⟨(R u79 Z340 79),(R Z4934 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z6824 u108 108),Z1394,Z1394⟩,(R u48 Z2364 48),Z3613⟩,⟨⟨Z580,(R (R Z5198 u84 84) u86 86),Z580,Z580⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2671 u60 60),(R Z3998 u72 72)⟩,⟨⟨(R u79 Z743 79),Z5518,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R (R Z7271 u18 18) u82 82),Z1896,Z1896⟩,(R u124 (R u106 Z2994 106) 124),(R Z4274 u86 86)⟩⟩,⟨⟨⟨Z147,(R (R Z4776 u72 72) u84 84),Z147,Z147⟩,⟨Z1282,Z6464,Z1282,Z1282⟩,(R (R u106 Z2183 106) u108 108),Z3321⟩,⟨⟨(R u65 Z441 65),Z4985,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R (R Z6911 u18 18) u82 82),Z1470,Z1470⟩,(R u48 (R Z2477 u47 47) 48),Z3697⟩,⟨⟨(R Z616 u108 108),(R Z5235 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u106 Z1755 106),(R (R Z7215 u18 18) u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2744 113),(R Z4060 u86 86)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5614,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1931,Z7584,Z1931,Z1931⟩,(R u127 (R u124 Z3050 124) 127),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,Z5810,Z978,Z978⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7774 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z225 65),(R Z4821 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1321,(R (R Z6684 u108 108) u118 118),Z1321,Z1321⟩,Z2251,Z3437⟩,⟨⟨Z497,Z5048,Z497,Z497⟩,⟨Z1507,(R Z7014 u118 118),Z1507,Z1507⟩,(R u113 Z2540 113),Z3813⟩,⟨⟨Z692,(R Z5302 u84 84),Z692,Z692⟩,⟨Z1821,(R (R Z7237 u18 18) u82 82),Z1821,Z1821⟩,(R u127 Z2850 127),Z4130⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),(R Z6152 u108 108),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u48 (R u40 Z2041 40) 48),Z3201⟩,⟨⟨Z272,(R Z4878 u72 72),Z272,Z272⟩,⟨Z1370,(R (R (R Z6759 u18 18) u82 82) u108 108),Z1370,Z1370⟩,Z2342,Z3540⟩,⟨⟨(R u79 Z544 79),Z5149,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1542 96),(R (R Z7052 u18 18) u82 82),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u113 Z2623 113),Z3879⟩,⟨⟨Z715,(R Z5379 u86 86),Z715,Z715⟩,⟨Z1847,(R (R (R Z7255 u18 18) u82 82) u118 118),Z1847,Z1847⟩,(R u113 Z2953 113),(R Z4216 u84 84)⟩⟩,⟨⟨⟨Z113,(R Z4750 u72 72),Z113,Z113⟩,⟨Z1167,(R (R Z6232 u18 18) u82 82),Z1167,Z1167⟩,(R u106 Z2116 106),(R u127 Z3254 127)⟩,⟨⟨(R u79 Z346 79),(R Z4942 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1408,(R Z6851 u108 108),Z1408,Z1408⟩,Z2382,Z3635⟩,⟨⟨Z590,(R (R Z5205 u84 84) u86 86),Z590,Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7187 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u124 Z2684 124),(R Z4018 u72 72)⟩,⟨⟨(R u79 Z748 79),Z5543,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,(R (R (R Z7284 u18 18) u82 82) u108 108),Z1905,Z1905⟩,(R u124 (R u106 Z3003 106) 124),(R Z4290 u86 86)⟩⟩,⟨⟨⟨Z161,(R (R Z4783 u72 72) u84 84),Z161,Z161⟩,⟨Z1287,Z6548,Z1287,Z1287⟩,(R u106 Z2187 106),Z3328⟩,⟨⟨(R u65 Z450 65),Z4999,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,(R (R (R Z6915 u18 18) u82 82) u118 118),Z1480,Z1480⟩,(R u49 Z2518 49),Z3719⟩,⟨⟨(R u15 Z622 15),(R Z5244 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z7219 u18 18) u82 82),Z1765,Z1765⟩,Z2768,Z4068⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5758,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1935 40),(R Z7650 u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u127 Z3061 127),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5964 u18 18) u82 82),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u40 Z1978 40),(R (R Z7810 u108 108) u118 118),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z233 65),(R Z4859 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R (R Z6714 u18 18) u82 82),Z1330,Z1330⟩,Z2300,Z3455⟩,⟨⟨(R u106 Z501 106),(R Z5060 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1517,(R (R Z7038 u18 18) u82 82),Z1517,Z1517⟩,(R u49 Z2546 49),Z3842⟩,⟨⟨Z703,(R Z5317 u86 86),Z703,Z703⟩,⟨Z1827,(R (R Z7242 u18 18) u82 82),Z1827,Z1827⟩,(R u40 Z2871 40),Z4138⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4733 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1084,(R (R Z6176 u18 18) u82 82),Z1084,Z1084⟩,(R u48 (R u40 Z2048 40) 48),Z3210⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4902 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1381,(R (R Z6763 u18 18) u82 82),Z1381,Z1381⟩,Z2347,Z3577⟩,⟨⟨(R u79 Z555 79),Z5157,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7173 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2634 113),Z3886⟩,⟨⟨Z719,(R Z5389 u86 86),Z719,Z719⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z7260 u18 18) u82 82) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2961,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4758 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z6292,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,(R u106 Z2169 106),(R u127 Z3260 127)⟩,⟨⟨(R Z374 u24 24),Z4956,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u96 Z1426 96),(R (R Z6901 u18 18) u82 82),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u106 Z2392 106),Z3642⟩,⟨⟨Z602,(R Z5223 u84 84),Z602,Z602⟩,⟨(R Z1733 u42 42),(R (R Z7192 u18 18) u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R Z2696 u84 84),(R Z4032 u72 72)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5550,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1920,(R (R (R Z7288 u18 18) u82 82) u118 118),Z1920,Z1920⟩,(R u124 (R u106 Z3007 106) 124),Z4316⟩⟩,⟨⟨⟨Z176,(R (R Z4790 u72 72) u86 86),Z176,Z176⟩,⟨Z1292,Z6572,Z1292,Z1292⟩,Z2193,Z3355⟩,⟨⟨Z471,Z5016,Z471,Z471⟩,⟨Z1490,Z6974,Z1490,Z1490⟩,(R u113 Z2527 113),Z3741⟩,⟨⟨(R u79 Z646 79),(R Z5268 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,(R (R Z7224 u18 18) u82 82),Z1796,Z1796⟩,Z2776,Z4081⟩,⟨⟨Z922,Z5765,Z922,Z922⟩,⟨(R u40 Z1940 40),(R Z7683 u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u124 Z3101 124),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4592,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z6096 u118 118),Z1031,Z1031⟩,(R Z2027 u104 104),(R u127 Z3166 127)⟩,⟨⟨Z244,(R Z4865 u72 72),Z244,Z244⟩,⟨(R Z1338 u82 82),Z6744,(R Z1338 u82 82),(R Z1338 u82 82)⟩,Z2327,Z3462⟩,⟨⟨(R u106 Z505 106),(R Z5070 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 Z1527 96),(R (R Z7043 u18 18) u82 82),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u113 Z2570 113),Z3861⟩,⟨⟨Z707,(R Z5337 u86 86),Z707,Z707⟩,⟨(R u40 Z1831 40),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u49 Z2920 49),Z4168⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4738 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z6196 u18 18) u82 82),Z1129,Z1129⟩,Z2096,(R Z3226 u128 128)⟩,⟨⟨Z300,(R Z4923 u84 84),Z300,Z300⟩,⟨(R Z1389 u95 95),(R Z6777 u118 118),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u48 Z2352 48),Z3587⟩,⟨⟨Z565,Z5186,Z565,Z565⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z7178 u18 18) u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,Z2647,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z723,(R Z5416 u86 86),Z723,Z723⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7266 u18 18) u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z2989 u42 42) u60 60),(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4770 u72 72) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1262,Z6420,Z1262,Z1262⟩,(R u106 Z2179 106),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u1 Z426 1),Z4973,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z6906 u18 18) u82 82),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,(R u127 (R u79 Z2443 79) 127),Z3661⟩,⟨⟨Z612,(R Z5229 u84 84),Z612,Z612⟩,⟨(R Z1737 u42 42),(R (R Z7198 u18 18) u82 82),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2719 49),(R Z4048 u72 72)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5574,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1925 40),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3018,Z4338⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4796 u72 72) u86 86),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1300,Z6600,Z1300,Z1300⟩,Z2235,Z3380⟩,⟨⟨(R Z485 u42 42),Z5023,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1494 u95 95),Z6992,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2531 113),Z3760⟩,⟨⟨(R u79 Z657 79),(R Z5274 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,(R (R Z7228 u18 18) u82 82),Z1812,Z1812⟩,(R u63 Z2815 63),Z4098⟩,⟨⟨Z960,Z5780,Z960,Z960⟩,⟨Z1944,(R Z7736 u108 108),Z1944,Z1944⟩,(R (R u124 Z3119 124) u128 128),Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4468,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5802,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7757 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z201 1),(R Z4817 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,(R Z6656 u108 108),Z1317,Z1317⟩,Z2241,Z3418⟩,⟨⟨(R u106 Z492 106),Z5033,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1500,(R Z7007 u118 118),Z1500,Z1500⟩,(R u113 Z2536 113),Z3793⟩,⟨⟨Z688,(R Z5289 u84 84),Z688,Z688⟩,⟨Z1818,(R (R Z7234 u18 18) u82 82),Z1818,Z1818⟩,(R u127 Z2846 127),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4638,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z6136,Z1064,Z1064⟩,(R u40 Z2037 40),Z3197⟩,⟨⟨Z267,(R Z4873 u72 72),Z267,Z267⟩,⟨Z1364,(R (R Z6753 u18 18) u82 82),Z1364,Z1364⟩,Z2339,Z3512⟩,⟨⟨(R u15 Z531 15),(R Z5085 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R (R Z7049 u18 18) u82 82),Z1536,Z1536⟩,(R u49 Z2610 49),Z3875⟩,⟨⟨Z712,(R Z5373 u86 86),Z712,Z712⟩,⟨(R u40 Z1836 40),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u113 Z2946 113),(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4745 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R (R Z6220 u18 18) u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u106 Z2112 106),(R u63 Z3240 63)⟩,⟨⟨(R u79 Z341 79),(R Z4936 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1396,Z6825,Z1396,Z1396⟩,(R u106 Z2379 106),Z3620⟩,⟨⟨Z581,(R (R Z5199 u84 84) u86 86),Z581,Z581⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7184 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 Z2678 124),(R Z4002 u72 72)⟩,⟨⟨(R u79 Z744 79),Z5520,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,(R (R (R Z7278 u18 18) u82 82) u108 108),Z1899,Z1899⟩,(R u124 Z2995 124),(R Z4276 u86 86)⟩⟩,⟨⟨⟨Z158,(R (R Z4778 u72 72) u84 84),Z158,Z158⟩,⟨Z1283,Z6472,Z1283,Z1283⟩,(R (R u106 Z2184 106) u108 108),Z3323⟩,⟨⟨(R u65 Z446 65),Z4988,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R (R Z6912 u18 18) u82 82) u108 108),Z1471,Z1471⟩,(R u49 Z2509 49),Z3699⟩,⟨⟨(R Z617 u108 108),(R Z5237 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u106 Z1756 106),(R (R Z7216 u18 18) u82 82),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2745 113),Z4062⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5669,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,(R Z7641 u118 118),Z1932,Z1932⟩,(R u127 (R u124 Z3051 124) 127),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z5825,Z979,Z979⟩,⟨(R Z1975 u118 118),(R Z7785 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z226 65),(R Z4823 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1324,(R Z6688 u108 108),Z1324,Z1324⟩,(R u48 Z2260 48),Z3451⟩,⟨⟨(R u106 Z498 106),Z5055,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1508,(R Z7025 u118 118),Z1508,Z1508⟩,(R u49 Z2542 49),Z3814⟩,⟨⟨Z694,(R Z5304 u84 84),Z694,Z694⟩,⟨(R u40 Z1823 40),(R (R Z7238 u18 18) u82 82),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u127 Z2852 127),Z4132⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4700,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z6153,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u48 (R u40 Z2044 40) 48),Z3202⟩,⟨⟨Z282,(R Z4880 u72 72),Z282,Z282⟩,⟨Z1371,(R (R Z6760 u18 18) u82 82),Z1371,Z1371⟩,Z2343,Z3553⟩,⟨⟨(R u79 Z545 79),Z5152,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1545,Z7095,Z1545,Z1545⟩,(R u113 Z2624 113),Z3880⟩,⟨⟨Z716,(R Z5382 u86 86),Z716,Z716⟩,⟨Z1848,(R (R Z7256 u18 18) u82 82),Z1848,Z1848⟩,(R u113 Z2955 113),(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4751 u72 72) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,Z6264,Z1171,Z1171⟩,Z2135,(R u127 Z3255 127)⟩,⟨⟨(R Z349 u72 72),(R Z4943 u86 86),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1415 u32 32),(R Z6874 u108 108),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2383,Z3637⟩,⟨⟨Z593,(R (R Z5207 u84 84) u86 86),Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7189 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2685,(R Z4020 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5545,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1907,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z1907,Z1907⟩,(R u124 Z3004 124),(R Z4292 u86 86)⟩⟩,⟨⟨⟨Z163,(R (R Z4785 u72 72) u86 86),Z163,Z163⟩,⟨Z1288,(R Z6552 u108 108),Z1288,Z1288⟩,(R (R u106 Z2188 106) u108 108),Z3347⟩,⟨⟨(R u65 Z452 65),Z5012,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,(R (R Z6916 u18 18) u82 82),Z1481,Z1481⟩,(R u49 Z2524 49),Z3729⟩,⟨⟨(R u15 Z631 15),(R Z5246 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1787,(R (R Z7221 u18 18) u82 82),Z1787,Z1787⟩,Z2769,Z4070⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5760,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1936 40),(R Z7665 u118 118),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u127 Z3062 127),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z6036 u18 18) u82 82),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u40 Z1980 40),(R Z7817 u118 118),(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z237 65),(R Z4860 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1333,Z6719,Z1333,Z1333⟩,(R Z2318 u47 47),Z3456⟩,⟨⟨Z502,(R Z5061 u84 84),Z502,Z502⟩,⟨Z1518,(R (R Z7040 u18 18) u82 82),Z1518,Z1518⟩,(R u49 Z2547 49),Z3847⟩,⟨⟨Z704,(R Z5327 u86 86),Z704,Z704⟩,⟨Z1828,(R (R (R Z7243 u18 18) u82 82) u108 108),Z1828,Z1828⟩,(R u88 Z2892 88),Z4140⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4734 u72 72) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1085,(R (R Z6184 u18 18) u82 82),Z1085,Z1085⟩,(R u48 (R u40 Z2050 40) 48),Z3222⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4904 u84 84),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1382,Z6764,Z1382,Z1382⟩,Z2348,Z3578⟩,⟨⟨(R u79 Z556 79),Z5160,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7175 u18 18) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2635 113),Z3918⟩,⟨⟨Z720,(R Z5394 u86 86),Z720,Z720⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7262 u18 18) u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2965,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4760 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z6332 u108 108),Z1235,Z1235⟩,(R u106 Z2170 106),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z406,Z4963,Z406,Z406⟩,⟨(R u124 (R u96 Z1427 96) 124),(R (R Z6902 u18 18) u82 82),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,(R u106 Z2393 106),Z3644⟩,⟨⟨Z603,(R Z5225 u84 84),Z603,Z603⟩,⟨(R Z1734 u42 42),(R (R Z7193 u18 18) u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2700,(R Z4038 u72 72)⟩,⟨⟨(R u15 Z759 15),Z5551,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,(R (R Z7289 u18 18) u82 82),Z1922,Z1922⟩,(R u106 Z3008 106),Z4318⟩⟩,⟨⟨⟨Z182,(R (R Z4791 u72 72) u86 86),Z182,Z182⟩,⟨Z1294,Z6580,Z1294,Z1294⟩,Z2198,Z3357⟩,⟨⟨(R Z482 u42 42),Z5018,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1491,Z6978,Z1491,Z1491⟩,(R u113 Z2528 113),Z3756⟩,⟨⟨(R u79 Z647 79),(R Z5269 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1797,(R (R (R Z7225 u18 18) u82 82) u118 118),Z1797,Z1797⟩,Z2778,Z4084⟩,⟨⟨Z926,Z5767,Z926,Z926⟩,⟨Z1941,(R Z7685 u118 118),Z1941,Z1941⟩,(R u124 Z3106 124),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z6100,Z1046,Z1046⟩,(R Z2028 u104 104),Z3175⟩,⟨⟨Z247,(R Z4867 u72 72),Z247,Z247⟩,⟨(R Z1339 u82 82),(R (R Z6748 u18 18) u82 82),(R Z1339 u82 82),(R Z1339 u82 82)⟩,Z2328,Z3464⟩,⟨⟨Z506,(R Z5072 u84 84),Z506,Z506⟩,⟨(R u96 Z1529 96),(R (R Z7044 u18 18) u82 82),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u113 Z2575 113),Z3866⟩,⟨⟨Z708,(R Z5342 u86 86),Z708,Z708⟩,⟨Z1832,(R (R Z7247 u18 18) u82 82),Z1832,Z1832⟩,(R u49 Z2921 49),Z4186⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4739 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R (R Z6200 u18 18) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2102,(R (R Z3227 u118 118) u128 128)⟩,⟨⟨(R u15 Z308 15),(R Z4927 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u95 95),Z6782,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2358,Z3589⟩,⟨⟨Z573,(R (R Z5194 u84 84) u86 86),Z573,Z573⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z7179 u18 18) u82 82),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2660,(R Z3990 u72 72)⟩,⟨⟨(R u15 Z731 15),Z5470,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z7267 u18 18) u82 82) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2990 u42 42),(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4771 u72 72) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1264,Z6428,Z1264,Z1264⟩,(R u106 Z2180 106),Z3317⟩,⟨⟨(R u65 Z434 65),Z4976,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1436 124),(R (R Z6907 u18 18) u82 82),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u127 (R u79 Z2446 79) 127),Z3665⟩,⟨⟨(R Z613 u108 108),(R Z5230 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u106 Z1749 106),(R (R Z7199 u18 18) u82 82),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2738 113),Z4050⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5578,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1928 40),(R Z7375 u118 118),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u63 Z3037 63),Z4346⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4798 u72 72) u86 86),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1301,Z6608,Z1301,Z1301⟩,(R Z2236 u108 108),Z3395⟩,⟨⟨Z486,Z5024,Z486,Z486⟩,⟨(R Z1495 u95 95),Z6995,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2532 113),Z3763⟩,⟨⟨(R u79 Z658 79),(R Z5276 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,(R (R Z7229 u18 18) u82 82),Z1813,Z1813⟩,(R u127 Z2834 127),Z4100⟩,⟨⟨Z961,Z5782,Z961,Z961⟩,⟨Z1955,(R Z7739 u118 118),Z1955,Z1955⟩,(R (R u124 (R Z3120 u108 108) 124) u128 128),Z4436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22247 ok22247)
