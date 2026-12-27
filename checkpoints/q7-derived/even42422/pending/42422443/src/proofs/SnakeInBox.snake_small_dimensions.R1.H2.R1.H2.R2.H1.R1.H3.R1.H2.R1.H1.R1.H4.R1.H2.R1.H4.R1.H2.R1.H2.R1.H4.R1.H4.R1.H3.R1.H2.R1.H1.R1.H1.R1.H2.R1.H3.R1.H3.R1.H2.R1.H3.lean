import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s21395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1004384089891045384) (lf 57349) (lf 57349)) (node (lf 102266259726474) (lf 909808493555744788) (lf 102266259726474) (lf 102266259726474)) (lf 134704470319301) (lf 8658067521)) (node (node (lf 13624254603) (lf 882810541331480612) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 7748461263454904713252) (lf 135802102669491) (lf 135802102669491)) (lf 1990885) (lf 3342663)) (node (node (lf 14161207443) (lf 1004411581708681284) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 1098989367538040880) (lf 532543) (lf 532543)) (lf 909415) (lf 102264245534736)) (node (node (lf 1269903) (lf 7231790286609372577804) (lf 1269903) (lf 1269903)) (node (lf 44535523139655) (lf 9003074071839315427408) (lf 44535523139655) (lf 44535523139655)) (lf 13872528070710259515448) (lf 123159530176596))) (node (node (node (lf 2483134469) (lf 860268902083624972) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622121) (lf 7748461254658811691028) (lf 35737416622121) (lf 35737416622121)) (lf 8120885333) (lf 3293443)) (node (node (lf 85771370446980) (lf 1004411579695415334) (lf 85771370446980) (lf 85771370446980)) (node (lf 106115288719529) (lf 9002956954059747770404) (lf 106115288719529) (lf 106115288719529)) (lf 16443613413) (lf 3490139)) (node (node (lf 5838921751) (lf 7453115184498247565320) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151800) (lf 7748515314347014651954) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852679219) (lf 7896161305839299887120)) (node (node (lf 12953329821) (lf 846753699786522636) (lf 12953329821) (lf 12953329821)) (lf 5436465169) (lf 16846315739) (lf 100066832859176))) (node (node (node (lf 1105927) (lf 860277698713649172) (lf 1105927) (lf 1105927)) (node (lf 102266796662930) (lf 7674755343157132083220) (lf 102266796662930) (lf 102266796662930)) (lf 15101288661) (lf 3522845)) (node (node (lf 1187857) (lf 114362027737136) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 9002947947960004640806) (lf 138001394393259) (lf 138001394393259)) (lf 15503777959) (lf 3539313)) (node (node (lf 8043618171440365453450) (lf 8707601867903835865096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1712327) (lf 8707746009480191049784) (lf 1712327) (lf 1712327)) (lf 8389599349) (lf 138549740404776)) (node (node (lf 100617059360903) (lf 7231970430594467725324) (lf 100617059360903) (lf 100617059360903)) (lf 63227623530515) (lf 17249050869) (lf 136351119769646))) (node (node (node (lf 1188972292462395396) (lf 1004413777510744084) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4094107669) (lf 846766893926055972) (lf 4094107669) (lf 4094107669)) (lf 778331) (lf 3350935)) (node (node (lf 720655664502898824) (lf 882810542673657912) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 68723570860061) (lf 1062950674377408560) (lf 68723570860061) (lf 68723570860061)) (lf 16040943819) (lf 85771570872336)) (node (node (lf 12684894365) (lf 7231925392399170682888) (lf 12684894365) (lf 12684894365)) (node (lf 128657491845258) (lf 7674755365147364638780) (lf 128657491845258) (lf 128657491845258)) (lf 1135043461982748884) (lf 102266795671606)) (node (node (lf 31338833158153) (lf 6789140490831622602772) (lf 31338833158153) (lf 31338833158153)) (lf 1089990970819895442) (lf 2105583) (lf 138551351017536)))) (node (node (node (node (lf 1138821) (lf 105012487651336) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422538) (lf 6789203541226405904404) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 14295802005) (lf 1056833)) (node (node (lf 13624369291) (lf 1004413778584485924) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 7674692301558441803812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 133056612319460) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 1062957277017636932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 1062964968028782640) (lf 1564859) (lf 1564859)) (lf 16040943791) (lf 119856431841296)) (node (node (lf 1564823) (lf 9002677717688710758412) (lf 1564823) (lf 1564823)) (lf 131405666967755) (lf 17249018101) (lf 136354475212896))) (node (node (node (lf 4630814725) (lf 105012756086796) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 7305757411287486660628) (lf 4362477615) (lf 4362477615)) (lf 189124053745748) (lf 3211529)) (node (node (lf 1140973575) (lf 105014769352746) (lf 1140973575) (lf 1140973575)) (node (lf 136352328261814) (lf 846767993437683750) (lf 136352328261814) (lf 136352328261814)) (lf 16443547813) (lf 3473761)) (node (node (lf 14429642887) (lf 6124985639985762959368) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 9002902918560800620594) (lf 1613893) (lf 1613893)) (lf 16846332147) (lf 113260167282716)) (node (node (lf 1008911880453062800) (lf 1062926485121531916) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 794705) (lf 16846119099) (lf 123156577386536))) (node (node (node (lf 9597689991) (lf 105013292957716) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322962) (lf 8707800032884510294036) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 14698586269) (lf 3326245)) (node (node (lf 44531361882121) (lf 134155384815664) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109979) (lf 7674728333653995716650) (lf 138001260109979) (lf 138001260109979)) (lf 2040037) (lf 3424633)) (node (node (lf 10478020867438799962132) (lf 7231871349203642138632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1712265) (lf 7674755362948341383224) (lf 1712265) (lf 1712265)) (lf 139104933028083) (lf 1572928)) (node (node (lf 1035923583082487942) (lf 7674728317161321299980) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12470512451469814947858) (lf 16980549869) (lf 105565599039546))) (node (node (node (lf 9731907719) (lf 1098983322371915796) (lf 9731907719) (lf 9731907719)) (node (lf 7852204053) (lf 1098968476816900132) (lf 7852204053) (lf 7852204053)) (lf 1827035) (lf 3473729)) (node (node (lf 936836693155233928) (lf 1004413779926663224) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8389107741) (lf 1062952873400696880) (lf 8389107741) (lf 8389107741)) (lf 15772246187) (lf 116557896908816)) (node (node (lf 12684861581) (lf 7453313342881852227592) (lf 12684861581) (lf 12684861581)) (node (lf 5436432397) (lf 9002956967253887303740) (lf 5436432397) (lf 5436432397)) (lf 16712130791) (lf 136351656640566)) (node (node (lf 12416524455) (lf 7674584206371291693076) (lf 12416524455) (lf 12416524455)) (lf 7852433491) (lf 2056431) (lf 138553498501216)))) (node (node (node (node (lf 1204363) (lf 860288693024784392) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 7674647256766074994708) (lf 96218744414351) (lf 96218744414351)) (lf 1761367) (lf 17249050817)) (node (node (lf 1946296333) (lf 1098983323445657636) (lf 1946296333) (lf 1946296333)) (node (lf 1515577) (lf 7674728330355460833316) (lf 1515577) (lf 1515577)) (lf 7315693605) (lf 3162451)) (node (node (lf 117108525670547) (lf 1099000918181838922) (lf 117108525670547) (lf 117108525670547)) (node (lf 96716463925156082222497824) (lf 7231952437086679138354) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1076488969238724782) (lf 7084333429808762830864)) (node (node (lf 8191210140627507527822) (lf 7453223273088327909388) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 131405532717199) (lf 2056315) (lf 113260167282716))) (node (node (node (lf 13221568645) (lf 860288693293219852) (lf 13221568645) (lf 13221568645)) (node (lf 3288670225) (lf 8707709960891962720276) (lf 3288670225) (lf 3288670225)) (lf 12765696389844702937114) (lf 3244301)) (node (node (lf 9731956871) (lf 105015306240048) (lf 9731956871) (lf 9731956871)) (node (lf 1531963) (lf 1062940778772693030) (lf 1531963) (lf 1531963)) (lf 1958119) (lf 3162467)) (node (node (lf 6107144219) (lf 7453151213295266594824) (lf 6107144219) (lf 6107144219)) (node (lf 1468220762757849094) (lf 9002956961756329164850) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16577880243) (lf 1376296)) (node (node (lf 125355601207428) (lf 9002812825677532119052) (lf 125355601207428) (lf 125355601207428)) (lf 15101206735) (lf 114852675792889672658419772) (lf 8265006128515753967656))) (node (node (node (lf 11208351879) (lf 860288693830090772) (lf 11208351879) (lf 11208351879)) (node (lf 7852204083) (lf 747687701318516772) (lf 7852204083) (lf 7852204083)) (lf 16980385949) (lf 3309867)) (node (node (lf 82209907429036952849072140) (lf 1004406082942500914) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9224227824150619963546) (lf 936846584397054000) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136354878750888) (lf 3391869)) (node (node (lf 86322065875085) (lf 801715503818473480) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081278475) (lf 9002947957855609290808) (lf 50033081278475) (lf 50033081278475)) (lf 139104933028053) (lf 1785946)) (node (node (lf 26940786663461) (lf 8707773006888699510796) (lf 26940786663461) (lf 26940786663461)) (lf 118211795902611) (lf 9445872513900345131196) (lf 136351925076026))) (node (node (node (lf 11342520453) (lf 105014366699556) (lf 11342520453) (lf 11342520453)) (node (lf 7852040213) (lf 7305712384087305895972) (lf 7852040213) (lf 7852040213)) (lf 12987084341976450596896) (lf 3178821)) (node (node (lf 5570207763) (lf 1098983324787834936) (lf 5570207763) (lf 5570207763)) (node (lf 139101174472861) (lf 936856480001851440) (lf 139101174472861) (lf 139101174472861)) (lf 138554371817700) (lf 136349106503696)) (node (node (lf 221207) (lf 8707709954294892953608) (lf 221207) (lf 221207)) (node (lf 7315529797) (lf 9002920942854914785348) (lf 7315529797) (lf 7315529797)) (lf 16577880247) (lf 117660629778496)) (node (node (lf 11342749833) (lf 6789149498030877360148) (lf 11342749833) (lf 11342749833)) (lf 64327135158293) (lf 2023647) (lf 8265006131814288850990)))) (node (node (node (node (lf 1409359877) (lf 1004411577682149384) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 7231952420594004721684) (lf 855780147877691534) (lf 855780147877691534)) (lf 999917328870719638) (lf 1157563659344150720)) (node (node (lf 702640716170477700) (lf 860288695038050342) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558569) (lf 7674755351953225105444) (lf 35737953558569) (lf 35737953558569)) (lf 1941733) (lf 3211609)) (node (node (lf 116558702747794) (lf 1099008059235991647) (lf 116558702747794) (lf 116558702747794)) (node (lf 96718788228421268019740704) (lf 9002857882564526833714) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13577380159482921353264) (lf 7896071233846752313360)) (node (node (lf 4362346513) (lf 7674593209172499939340) (lf 4362346513) (lf 4362346513)) (lf 8781650092566125265038) (lf 16980599027) (lf 7084387479601361141788))) (node (node (node (lf 11074183301) (lf 1004411577950584844) (lf 11074183301) (lf 11074183301)) (node (lf 102816619585683) (lf 7748515297854340235284) (lf 102816619585683) (lf 102816619585683)) (lf 16846119115) (lf 3326229)) (node (node (lf 13892706443) (lf 105015977410608) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648939) (lf 7674674288259443916838) (lf 103916399648939) (lf 103916399648939)) (lf 16040911047) (lf 3441009)) (node (node (lf 12550643867) (lf 6567779555349635563528) (lf 12550643867) (lf 12550643867)) (node (lf 14430036103) (lf 7305793459875714990136) (lf 14430036103) (lf 14430036103)) (lf 9224480056519836713138) (lf 116559507521576)) (node (node (lf 10847144907794660253702) (lf 7674674273965792755724) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 123159329751184) (lf 16980599029) (lf 105564793733166))) (node (node (node (lf 1122313) (lf 882810540257738772) (lf 1122313) (lf 1122313)) (node (lf 3422855189) (lf 8707610890496253411364) (lf 3422855189) (lf 3422855189)) (lf 1135030266031145116) (lf 3424567)) (node (node (lf 114908697059465) (lf 1004418177570586674) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738222026781) (lf 882806686598234160) (lf 35738222026781) (lf 35738222026781)) (lf 16040960235) (lf 3539325)) (node (node (lf 12684861595) (lf 936823494652854280) (lf 12684861595) (lf 12684861595)) (node (lf 129207314768011) (lf 7453367414664683094076) (lf 129207314768011) (lf 129207314768011)) (lf 1135043461982863588) (lf 100067235512366)) (node (node (lf 26940786663433) (lf 9002947933666353479692) (lf 26940786663433) (lf 26940786663433)) (lf 120410953375891) (lf 974959) (lf 117660629778496))) (node (node (node (lf 5033517067) (lf 860288694903832612) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 6936804524210208047140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 942183) (lf 3342661)) (node (node (lf 10403094675) (lf 1004411581171810364) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671898730652) (lf 936857579513495600) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 138554371817700) (lf 92368640737296)) (node (node (lf 1319055) (lf 8707773004689676255240) (lf 1319055) (lf 1319055)) (node (lf 1495239061718728716) (lf 9003074065242245660740) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 9150697582724241866934) (lf 116562057658446)) (node (node (lf 1342130966965346314) (lf 801722100888240148) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 64327135043605) (lf 9445859000902036996286) (lf 7896161339924160348238))))) (node (node (node (node (node (lf 155655) (lf 860277697908342792) (lf 155655) (lf 155655)) (node (lf 128655344124075) (lf 936830091722620948) (lf 128655344124075) (lf 128655344124075)) (lf 117112149942421) (lf 1056889)) (node (node (lf 11476787339) (lf 1004410480049553444) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 8707691955289546227748) (lf 101717107859607) (lf 101717107859607)) (lf 1925351) (lf 3162443)) (node (node (lf 12013756563) (lf 909834889686761540) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 945870276460675120) (lf 516155) (lf 516155)) (lf 909391) (lf 105562780467216)) (node (node (lf 1564827) (lf 7453151215494289850380) (lf 1564827) (lf 1564827)) (lf 100949364644900102929465414) (lf 16712130805) (lf 136353669906516))) (node (node (node (lf 4630618117) (lf 1004384090159480844) (lf 4630618117) (lf 4630618117)) (node (lf 26941189333009) (lf 8707691946493453205524) (lf 26941189333009) (lf 26941189333009)) (lf 8120967255) (lf 3318163)) (node (node (lf 85771571798148) (lf 1004418176765280294) (lf 85771571798148) (lf 85771571798148)) (node (lf 136902151184567) (lf 9003074047650059616292) (lf 136902151184567) (lf 136902151184567)) (lf 15906676933) (lf 3318163)) (node (node (lf 12282159251) (lf 7674476113383164837896) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595545760) (lf 8707746006181656166450) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8255332435) (lf 9298122862643030704144)) (node (node (lf 12953329809) (lf 882782497342357516) (lf 12953329809) (lf 12953329809)) (lf 6510223439) (lf 16846315707) (lf 102265856147496))) (node (node (node (lf 2617319431) (lf 1004392886789505044) (lf 2617319431) (lf 2617319431)) (node (lf 133053390700723) (lf 8707773011286746021908) (lf 133053390700723) (lf 133053390700723)) (lf 16980386011) (lf 3178789)) (node (node (lf 26939175854089) (lf 122609640030256) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001394393243) (lf 936842186350526506) (lf 138001394393243) (lf 138001394393243)) (lf 2040039) (lf 3309941)) (node (node (lf 1286173) (lf 9002749773083725561864) (lf 1286173) (lf 1286173)) (node (lf 1630345) (lf 9002893914660080746552) (lf 1630345) (lf 1630345)) (lf 8121131093) (lf 1425454)) (node (node (lf 127005875364007) (lf 7674692288364302270476) (lf 127005875364007) (lf 127005875364007)) (lf 63228026183699) (lf 141304224719037) (lf 138550143057966))) (node (node (node (lf 1188972292932182022) (lf 1004417076045676564) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7852236857) (lf 882795691481890852) (lf 7852236857) (lf 7852236857)) (lf 778327) (lf 3375425)) (node (node (lf 7674566190327676371080) (lf 1004410481391730744) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362575901) (lf 1098979471933243440) (lf 4362575901) (lf 4362575901)) (lf 16040943787) (lf 1179664)) (node (node (lf 103914386137229) (lf 7674647250169005228040) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053962173398212746) (lf 8707773033276978577468) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8121147447) (lf 105565330604086)) (node (node (lf 31339370061833) (lf 6936714443421567451156) (lf 31339370061833) (lf 31339370061833)) (lf 1089990970954113170) (lf 2105567) (lf 123159127523406)))) (node (node (node (node (lf 1204357) (lf 122604673695752) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 6936777493816350752788) (lf 1433647) (lf 1433647)) (lf 16443416725) (lf 8657838145)) (node (node (lf 13624500363) (lf 1004417077119418404) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 8707709969688055742500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3359055)) (node (node (lf 1220629) (lf 1098986074036666436) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 1098993765584617520) (lf 1564855) (lf 1564855)) (lf 16040911055) (lf 123154966773776)) (node (node (lf 1826967) (lf 738667307924226060) (lf 1826967) (lf 1826967)) (lf 114912858300559) (lf 16712114361) (lf 95667980976156))) (node (node (node (lf 9463472261) (lf 122604942131212) (lf 9463472261) (lf 9463472261)) (node (lf 3288719377) (lf 7453331363877431509012) (lf 3288719377) (lf 3288719377)) (lf 189124053827668) (lf 3227913)) (node (node (lf 3154255887) (lf 122606955397162) (lf 3154255887) (lf 3154255887)) (node (lf 136351858475176) (lf 882796790993518630) (lf 136351858475176) (lf 136351858475176)) (lf 15369543845) (lf 3490145)) (node (node (lf 14429905047) (lf 6567707497755597504520) (lf 14429905047) (lf 14429905047)) (node (lf 1459221260487139332) (lf 9002920932959310135346) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 16443662547) (lf 117658213859356)) (node (node (lf 1351717) (lf 1098955282677366796) (lf 1351717) (lf 1351717)) (lf 6510223377) (lf 70926889558077) (lf 136350717116456))) (node (node (node (lf 10134560903) (lf 122605479002132) (lf 10134560903) (lf 10134560903)) (node (lf 4094107699) (lf 9002947938064399990804) (lf 4094107699) (lf 4094107699)) (lf 16980336797) (lf 3162407)) (node (node (lf 44533509398541) (lf 860288695843356722) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010609527555859234970) (lf 828760191729549360) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16711983273) (lf 3449251)) (node (node (lf 10478020867438799962124) (lf 7674593206973476683784) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114362498449544) (lf 8707773031077955321912) (lf 114362498449544) (lf 114362498449544)) (lf 136905641320661) (lf 1687630)) (node (node (lf 1035927981128999046) (lf 8707745985290935238668) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12470512453668838203410) (lf 139104664527037) (lf 113262180548666))) (node (node (node (lf 11342520455) (lf 1099000914557960212) (lf 11342520455) (lf 11342520455)) (node (lf 4093943829) (lf 6789203550022498926628) (lf 4093943829) (lf 4093943829)) (lf 1827031) (lf 3506497)) (node (node (lf 936836693155217544) (lf 1004417078461595704) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106115557187741) (lf 1098981670956531760) (lf 106115557187741) (lf 106115557187741)) (lf 1941613) (lf 117657408552976)) (node (node (lf 6936696433977169445004) (lf 7674674271766769500168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315480645) (lf 9003074060844199149628) (lf 7315480645) (lf 7315480645)) (lf 16712130775) (lf 105565599039546)) (node (node (lf 11342766217) (lf 7748371182666264117268) (lf 11342766217) (lf 11342766217)) (lf 5704933397) (lf 2056415) (lf 138555109113976)))) (node (node (node (node (lf 80273610948740) (lf 1004403881100640264) (lf 80273610948740) (lf 80273610948740)) (node (lf 131403384971431) (lf 7748434233061047418900) (lf 131403384971431) (lf 131403384971431)) (lf 5839151175) (lf 17249018081)) (node (node (lf 9887580933094851559428) (lf 1099000915631702052) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362543159) (lf 8707745998485074772004) (lf 4362543159) (lf 4362543159)) (lf 7852564549) (lf 3277139)) (node (node (lf 117108525670533) (lf 1099000918584492112) (lf 117108525670533) (lf 117108525670533)) (node (lf 96718788228421268288241712) (lf 7674674294856513683506) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7315529777) (lf 7084369458605781860368)) (node (node (lf 2214830097) (lf 7674584201973245181964) (lf 2214830097) (lf 2214830097)) (lf 8781650092566125297862) (lf 8389615707) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 1004403881369075724) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 9002857866071852417044) (lf 4362477585) (lf 4362477585)) (lf 14698569931) (lf 3457297)) (node (node (lf 11745239183) (lf 122607492284464) (lf 11745239183) (lf 11745239183)) (node (lf 33539064487979) (lf 1098969576328527910) (lf 33539064487979) (lf 33539064487979)) (lf 2023655) (lf 3309923)) (node (node (lf 6107389979) (lf 9002677715489687502856) (lf 6107389979) (lf 6107389979)) (node (lf 1468229558850871302) (lf 9003074055346641010738) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16846315731) (lf 95668786282536)) (node (node (lf 15302172804) (lf 7231952416195958210572) (lf 15302172804) (lf 15302172804)) (lf 14027448465) (lf 14020102025499227619388) (lf 7896161319033439420456))) (node (node (node (lf 11208417415) (lf 1004403881905946644) (lf 11208417415) (lf 11208417415)) (node (lf 4094058533) (lf 6789149506826970382372) (lf 4094058533) (lf 4094058533)) (lf 16980287645) (lf 3359023)) (node (node (lf 82209907429036952849055752) (lf 882810542271004722) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9224227823600260169882) (lf 1062947375842476080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925227) (lf 3416479)) (node (node (lf 103914386186389) (lf 828737101985349640) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519692063694858) (lf 8707809059874974351416) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 136905641205973) (lf 1835104)) (node (node (lf 31338833174565) (lf 9002920912068589207564) (lf 31338833174565) (lf 31338833174565)) (lf 133605361361107) (lf 1056891) (lf 138550948364346))) (node (node (node (lf 11342585993) (lf 122606552743972) (lf 11342585993) (lf 11342585993)) (node (lf 11363716799950966112292) (lf 7674647265562168016932) (lf 11363716799950966112292) (lf 11363716799950966112292)) (lf 15101206689) (lf 3195205)) (node (node (lf 5570256915) (lf 1099000916973879352) (lf 5570256915) (lf 5570256915)) (node (lf 105565801365660) (lf 945863679390810160) (lf 105565801365660) (lf 105565801365660)) (lf 138554371817700) (lf 138548129792016)) (node (node (lf 188431) (lf 7453367386077380771848) (lf 188431) (lf 188431)) (node (lf 5436383245) (lf 8707800059272789360708) (lf 5436383245) (lf 5436383245)) (lf 16577781975) (lf 119859653066816)) (node (node (lf 12416524425) (lf 9002758786880050085908) (lf 12416524425) (lf 12416524425)) (lf 7852433477) (lf 2023615) (lf 9150449847353957941294)))) (node (node (node (node (lf 2483101701) (lf 1004418174752014344) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 7305739396888977145876) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1108007568553951382) (lf 3162371)) (node (node (lf 702640716170477700) (lf 1004403883113906214) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362543145) (lf 8707773020082839044132) (lf 4362543145) (lf 4362543145)) (lf 2007269) (lf 3277145)) (node (node (lf 116558232961156) (lf 1099008066416705644) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171361) (lf 7305793456577180106802) (lf 106115557171361) (lf 106115557171361)) (lf 1657395038999150640) (lf 8265006115321614434320)) (node (node (lf 6509830161) (lf 8707610877302113878028) (lf 6509830161) (lf 6509830161)) (lf 8781650092016033906830) (lf 16980599019) (lf 9297996768450533867548))) (node (node (node (lf 13221666949) (lf 1004418175020449804) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 8707745989688981749780) (lf 133603213631667) (lf 133603213631667)) (lf 14698504347) (lf 3375389)) (node (node (lf 11745222791) (lf 122608163455024) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648923) (lf 7674728331454972461094) (lf 103916399648923) (lf 103916399648923)) (lf 16040911015) (lf 3457393)) (node (node (lf 14698127515) (lf 6789140484234552836104) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442438) (lf 7453367412465659838520) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2007157) (lf 117659019165736)) (node (node (lf 100617059377319) (lf 7748461250260765179916) (lf 100617059377319) (lf 100617059377319)) (lf 1728595) (lf 139105067245757) (lf 113261375242286))) (node (node (node (lf 22541129293829) (lf 1004410478975811604) (lf 22541129293829) (lf 22541129293829)) (node (lf 7852154917) (lf 8707628904894762926116) (lf 7852154917) (lf 7852154917)) (lf 138553499271324) (lf 3506487)) (node (node (lf 88520417976457) (lf 1098983324385181746) (lf 88520417976457) (lf 88520417976457)) (node (lf 68723839311931) (lf 891813885987192880) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 3383707)) (node (node (lf 88521223348365) (lf 1062924286098276360) (lf 88521223348365) (lf 88521223348365)) (node (lf 128657491869899) (lf 7674728343549600366652) (lf 128657491869899) (lf 128657491869899)) (lf 1135043461982863572) (lf 117659421818926)) (node (node (lf 31338833174537) (lf 9003074034455920082956) (lf 31338833174537) (lf 31338833174537)) (lf 1089990970954121427) (lf 115457138689183988937637950) (lf 119859653066816))) (node (node (node (lf 9597722763) (lf 1004403882979688484) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 7231952429390097743908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1594336947366314084) (lf 3162439)) (node (node (lf 12013707411) (lf 1004417078730031164) (lf 12013707411) (lf 12013707411)) (node (lf 138551150198940) (lf 1062958370958917680) (lf 138551150198940) (lf 138551150198940)) (lf 16913375460) (lf 7895963147455695224848)) (node (node (lf 1564833) (lf 666609713886167052) (lf 1564833) (lf 1564833)) (node (lf 1495254455284219916) (lf 8707800062571324244042) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 2039929) (lf 117661569302606)) (node (node (lf 102816082649227) (lf 828743699055116308) (lf 102816082649227) (lf 102816082649227)) (lf 14295916741) (lf 8658067577) (lf 8265105231896812109908))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1004392885984198664) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128654538793098) (lf 1062930883168043028) (lf 128654538793098) (lf 128654538793098)) (lf 134704470319253) (lf 8658034785)) (node (node (lf 13624270987) (lf 891817740586237988) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 9002839860469435924516) (lf 135802102669479) (lf 135802102669479)) (lf 1990887) (lf 3293515)) (node (node (lf 14161240211) (lf 945863686705791044) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 1062963868517138480) (lf 516151) (lf 516151)) (lf 909359) (lf 113259361976336)) (node (node (lf 1826971) (lf 7674512144379207122956) (lf 1826971) (lf 1826971)) (lf 100949364644900102929465358) (lf 136905775554745) (lf 123159664394326))) (node (node (node (lf 2483200005) (lf 860277698176778252) (lf 2483200005) (lf 2483200005)) (node (lf 3288719401) (lf 9002839851673342902292) (lf 3288719401) (lf 3288719401)) (lf 8120967253) (lf 3326211)) (node (node (lf 1171471) (lf 1098983323579875366) (lf 1171471) (lf 1171471)) (node (lf 136902151184553) (lf 801731996492890150) (lf 136902151184553) (lf 136902151184553)) (lf 15906676901) (lf 3408225)) (node (node (lf 14429642899) (lf 8707493781512778776584) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151776) (lf 9002893911361545863218) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7718199347) (lf 1277980)) (node (node (lf 15100813457) (lf 909804095509233676) (lf 15100813457) (lf 15100813457)) (lf 53331750412305) (lf 16846250203) (lf 105564391079976))) (node (node (node (lf 4764803079) (lf 860278798225293332) (lf 4764803079) (lf 4764803079)) (node (lf 133053122240658) (lf 9002920916466635718676) (lf 133053122240658) (lf 133053122240658)) (lf 15101288605) (lf 3195173)) (node (node (lf 44531361898505) (lf 129755190755376) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816351084699) (lf 7231925411090868355114) (lf 102816351084699) (lf 102816351084699)) (lf 16711999657) (lf 3252619)) (node (node (lf 33537050976269) (lf 747672308155727880) (lf 33537050976269) (lf 33537050976269)) (node (lf 1712325) (lf 7674737348549831868472) (lf 1712325) (lf 1712325)) (lf 8389566549) (lf 1490998)) (node (node (lf 819750800968704134) (lf 8707709956493916209164) (lf 819750800968704134) (lf 819750800968704134)) (lf 12470512453668972429395) (lf 17249050861) (lf 105565330604086))) (node (node (node (lf 1188972292932182020) (lf 945860935041040404) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3825508373) (lf 936838887815643172) (lf 3825508373) (lf 3825508373)) (lf 778319) (lf 3408193)) (node (node (lf 936828446616682632) (lf 891817741928415288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389140541) (lf 882808885621522480) (lf 8389140541) (lf 8389140541)) (lf 16846250187) (lf 100065222246416)) (node (node (lf 10537312397) (lf 9002812823478508863496) (lf 10537312397) (lf 10537312397)) (node (lf 5436432453) (lf 8707800054874742849596) (lf 5436432453) (lf 5436432453)) (lf 7986667575) (lf 117659958689846)) (node (node (lf 101716168335525) (lf 7231862348601457147924) (lf 101716168335525) (lf 101716168335525)) (lf 1744981) (lf 2105535) (lf 119860995244116)))) (node (node (node (node (lf 1138823) (lf 860285394489851912) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 7231925398996240449556) (lf 26941189349415) (lf 26941189349415)) (lf 134704470204565) (lf 17249050873)) (node (node (lf 7453250302387237781643) (lf 1004418176631062564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 9002857874867945439268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852630117) (lf 3457359)) (node (node (lf 5704491029) (lf 1099000917779185732) (lf 5704491029) (lf 5704491029)) (node (lf 1564847) (lf 1099008059235991600) (lf 1564847) (lf 1564847)) (lf 16040911023) (lf 138548129792016)) (node (node (lf 1564815) (lf 6789140486433576091660) (lf 1564815) (lf 1564815)) (lf 131405666967695) (lf 17249018041) (lf 102265050841116))) (node (node (node (lf 10000343173) (lf 860285394758287372) (lf 10000343173) (lf 10000343173)) (node (lf 35737416572945) (lf 7674692292762348781588) (lf 35737416572945) (lf 35737416572945)) (lf 1794139) (lf 3293449)) (node (node (lf 5301739535) (lf 1004403883382341674) (lf 5301739535) (lf 5301739535)) (node (lf 1116998273120780456) (lf 891803990382477350) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1892455) (lf 3514795)) (node (node (lf 963870385950048390) (lf 6789068426640514777096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125358554259588) (lf 7748569357542543196210) (lf 125358554259588) (lf 125358554259588)) (lf 16443662515) (lf 123155772080156)) (node (node (lf 1315106069458231300) (lf 6789203536828359393292) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 663569) (lf 68727329366077) (lf 138549740404776))) (node (node (node (lf 11208302727) (lf 860285395295158292) (lf 11208302727) (lf 11208302727)) (node (lf 3825623077) (lf 9002956945263654748180) (lf 3825623077) (lf 3825623077)) (lf 16980386005) (lf 3309863)) (node (node (lf 44533509398537) (lf 1004403883919212594) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150620029098) (lf 846774590507466800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876137) (lf 3187075)) (node (node (lf 10478020865789331144716) (lf 8707610875103090622472) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663051) (lf 7748569360841078079544) (lf 1663051) (lf 1663051)) (lf 139104664576213) (lf 1736788)) (node (node (lf 1035927981531652230) (lf 9002893890470824935436) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 120410953392339) (lf 16980549821) (lf 116560715481146))) (node (node (node (lf 92918464454789) (lf 860278799299035172) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852236837) (lf 6936777502612443775012) (lf 7852236837) (lf 7852236837)) (lf 1827023) (lf 3522881)) (node (node (lf 1204243) (lf 1004418177973239864) (lf 1204243) (lf 1204243)) (node (lf 139101174472891) (lf 891820483057057840) (lf 139101174472891) (lf 139101174472891)) (lf 893029) (lf 119856431841296)) (node (node (lf 270363) (lf 8707691939896383438856) (lf 270363) (lf 270363)) (node (lf 5033730061) (lf 7674755369545411149892) (lf 5033730061) (lf 5033730061)) (lf 16712130743) (lf 113262583201856)) (node (node (lf 101716168319113) (lf 8707601874500905631764) (lf 101716168319113) (lf 101716168319113)) (lf 64327135158341) (lf 2056383) (lf 7084369475098456277038)))) (node (node (node (node (lf 1089541) (lf 1004406080123928584) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 9002812830075578630164) (lf 131403384971407) (lf 131403384971407)) (lf 103367511432038389123694614) (lf 17249018049)) (node (node (lf 86321394720907) (lf 122606686961702) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655849) (lf 9002893903664964468772) (lf 3825655849) (lf 3825655849)) (lf 7852564517) (lf 3342675)) (node (node (lf 85771907383428) (lf 1098993770618060882) (lf 85771907383428) (lf 85771907383428)) (node (lf 96718788228421268288241696) (lf 9002839868166017318962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1657395038999380048) (lf 7084387473004291375120)) (node (node (lf 4362346525) (lf 8707601870102859120652) (lf 4362346525) (lf 4362346525)) (lf 8191291231262545068174) (lf 8389615675) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 1004406080392364044) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 7453367392674450538516) (lf 1466419) (lf 1466419)) (lf 16846119123) (lf 3490065)) (node (node (lf 13892722831) (lf 105015708942384) (lf 13892722831) (lf 13892722831)) (node (lf 67624059232307) (lf 7231925408891845099558) (lf 67624059232307) (lf 67624059232307)) (lf 1892551) (lf 3285391)) (node (node (lf 10537361555) (lf 6125057697579801018376) (lf 10537361555) (lf 10537361555)) (node (lf 1468229559387742214) (lf 7674692312553558081592) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16846315699) (lf 100066832859176)) (node (node (lf 1368103) (lf 7305739392490930634764) (lf 1368103) (lf 1368103)) (lf 123709085573265) (lf 14020102025499227553852) (lf 100067235512366))) (node (node (node (lf 13356032135) (lf 860290892853379092) (lf 13356032135) (lf 13356032135)) (node (lf 4094058517) (lf 7231871364596804927524) (lf 4094058517) (lf 4094058517)) (lf 138553499271380) (lf 3424565)) (node (node (lf 79724190736521) (lf 1004410480989077554) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 1098976173398310960) (lf 1548349) (lf 1548349)) (lf 7315742763) (lf 3441021)) (node (node (lf 103914386186381) (lf 846751500763267080) (lf 103914386186381) (lf 103914386186381)) (node (lf 129207314800843) (lf 9002956965054864048184) (lf 129207314800843) (lf 129207314800843)) (lf 139104664461525) (lf 2031736)) (node (node (lf 22542605918217) (lf 7748569336651822268428) (lf 22542605918217) (lf 22542605918217)) (lf 133604958691475) (lf 1007735) (lf 113262583201856))) (node (node (node (lf 756683911430455428) (lf 860285396368900132) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339772796967) (lf 8707664933691781955620) (lf 31339772796967) (lf 31339772796967)) (lf 1153045214564843680) (lf 3260741)) (node (node (lf 5570453523) (lf 882810542942093372) (lf 5570453523) (lf 5570453523)) (node (lf 138551351550138) (lf 1062957271447273520) (lf 138551351550138) (lf 138551351550138)) (lf 15906717924) (lf 85771570872336)) (node (node (lf 1319067) (lf 7674728314962298044424) (lf 1319067) (lf 1319067)) (node (lf 7315529741) (lf 9002947964452679057476) (lf 7315529741) (lf 7315529741)) (lf 16577781943) (lf 123158187999296)) (node (node (lf 828755251310133384) (lf 6789167512429386874900) (lf 828755251310133384) (lf 828755251310133384)) (lf 5704818709) (lf 1958111) (lf 9298023806540972556346)))) (node (node (node (node (lf 4630585349) (lf 1098983321566609416) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 7453313349478921994260) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1108007568553853078) (lf 3187075)) (node (node (lf 79174300680324) (lf 1004406082137194534) (lf 79174300680324) (lf 79174300680324)) (node (lf 8120705081) (lf 8707800041680603316260) (lf 8120705081) (lf 8120705081)) (lf 1876165) (lf 3359067)) (node (node (lf 954848892909928580) (lf 6789032397843495747592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197728441) (lf 7453367409167124955186) (lf 141300197728441) (lf 141300197728441)) (lf 1990771) (lf 9150449830861283524624)) (node (node (lf 6510092321) (lf 801717702841729036) (lf 6510092321) (lf 6510092321)) (lf 1712209) (lf 16980599003) (lf 9298023790048298139676))) (node (node (node (lf 13221798021) (lf 1098983321835044876) (lf 13221798021) (lf 13221798021)) (node (lf 133602945163411) (lf 9002893894868871446548) (lf 133602945163411) (lf 133602945163411)) (lf 16846119067) (lf 3391773)) (node (node (lf 13892706439) (lf 107764957872176) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393267) (lf 8707745999584586399782) (lf 138001394393267) (lf 138001394393267)) (lf 16577781959) (lf 3482023)) (node (node (lf 12550627467) (lf 7231862342004387381256) (lf 12550627467) (lf 12550627467)) (node (lf 14027382981) (lf 7674728341350577111096) (lf 14027382981) (lf 14027382981)) (lf 8389566579) (lf 123156577386536)) (node (node (lf 96218610196615) (lf 8707691942095406694412) (lf 96218610196615) (lf 96218610196615)) (lf 63228026200147) (lf 16980599021) (lf 116559910174766))) (node (node (node (lf 1188959098322862084) (lf 891817739512496148) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7852154901) (lf 801730896981262372) (lf 7852154901) (lf 7852154901)) (lf 138553499222172) (lf 3359035)) (node (node (lf 114908697043081) (lf 1099000916571226162) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124061) (lf 909828284765110320) (lf 4094124061) (lf 4094124061)) (lf 15906726091) (lf 3408255)) (node (node (lf 103914654638221) (lf 1098953083654111240) (lf 103914654638221) (lf 103914654638221)) (node (lf 119860593516682) (lf 8707746011679214305340) (lf 119860593516682) (lf 119860593516682)) (lf 1117027414004498644) (lf 123156980039726)) (node (node (lf 31339370061861) (lf 738671705970737172) (lf 31339370061861) (lf 31339370061861)) (lf 981902380739747986) (lf 2105595) (lf 123158187999296))) (node (node (node (lf 10403029131) (lf 860290893927120932) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957927) (lf 7305739405685070168100) (lf 101717107957927) (lf 101717107957927)) (lf 1892581) (lf 3260743)) (node (node (lf 14161191059) (lf 1004418178241675324) (lf 14161191059) (lf 14161191059)) (node (lf 138551351550108) (lf 936859778536783920) (lf 138551351550108) (lf 138551351550108)) (lf 1957999) (lf 8264898028930557345808)) (node (node (lf 1826977) (lf 6789068428839538032652) (lf 1826977) (lf 1826977)) (node (lf 1495254455284170764) (lf 9003074068540780544074) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 8658034805) (lf 123159127523406)) (node (node (lf 129205167055019) (lf 846758097833033748) (lf 129205167055019) (lf 129205167055019)) (lf 16443416787) (lf 1056893) (lf 105014367084580))))) (node (node (node (node (node (lf 1106053) (lf 1004393985495842824) (lf 1106053) (lf 1106053)) (node (lf 128655344099466) (lf 1098959680723877908) (lf 128655344099466) (lf 128655344099466)) (lf 16443416773) (lf 1056865)) (node (node (lf 11476885643) (lf 1004411579561197604) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 7231970443788607258660) (lf 135801968418983) (lf 135801968418983)) (lf 1990891) (lf 3342667)) (node (node (lf 14161436819) (lf 1004418178778546244) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 1098992666072973360) (lf 1581247) (lf 1581247)) (lf 16040943823) (lf 116557896908816)) (node (node (lf 1237135) (lf 8707529812508821061644) (lf 1237135) (lf 1237135)) (lf 100949364644900102929432590) (lf 16712130745) (lf 136353804124246))) (node (node (node (lf 4630683653) (lf 1004392886252634124) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622097) (lf 7231970434992514236436) (lf 35737416622097) (lf 35737416622097)) (lf 1549304248956272724) (lf 3178761)) (node (node (lf 1140973579) (lf 1099000915765919782) (lf 1140973579) (lf 1140973579)) (node (lf 105565532897448) (lf 828753594659766310) (lf 105565532897448) (lf 105565532897448)) (lf 16443547845) (lf 3440993)) (node (node (lf 12282159239) (lf 6051198663690790535176) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231119008) (lf 7674737345251296985138) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577896691) (lf 105563585773596)) (node (node (lf 15101075617) (lf 936825693676109836) (lf 15101075617) (lf 15101075617)) (lf 5436465169) (lf 16846250171) (lf 113260972589096))) (node (node (node (lf 4765048839) (lf 1004393986301149204) (lf 4765048839) (lf 4765048839)) (node (lf 133053390676114) (lf 7748569341049868779540) (lf 133053390676114) (lf 133053390676114)) (lf 16980336853) (lf 3309861)) (node (node (lf 26939175837705) (lf 134153237332016) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001260109995) (lf 9002812842170206535722) (lf 138001260109995) (lf 138001260109995)) (lf 1892521) (lf 3375481)) (node (node (lf 10477894764999764770828) (lf 6789149491433807593480) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613961) (lf 8707755016679445807160) (lf 1613961) (lf 1613961)) (lf 112434676557187077582389332) (lf 1523770)) (node (node (lf 1035927981531660455) (lf 7453367388276404027404) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 12470404365078758055954) (lf 17249050813) (lf 123157516910646))) (node (node (node (lf 92918464454791) (lf 1004418175557320724) (lf 92918464454791) (lf 92918464454791)) (node (lf 7852204069) (lf 1062939679261065252) (lf 7852204069) (lf 7852204069)) (lf 1843423) (lf 3440961)) (node (node (lf 936836693155233932) (lf 1004411580903374904) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 68723839311901) (lf 936852081955274800) (lf 68723839311901) (lf 68723839311901)) (lf 16846250155) (lf 105562780467216)) (node (node (lf 12684861589) (lf 7231952413996934955016) (lf 12684861589) (lf 12684861589)) (node (lf 7315529803) (lf 9002947960054632546364) (lf 7315529803) (lf 7315529803)) (lf 16712130803) (lf 123157516910646)) (node (node (lf 11342766245) (lf 7305649324896429572116) (lf 11342766245) (lf 11342766245)) (lf 5704933445) (lf 2056439) (lf 136354475212896)))) (node (node (node (node (lf 1204359) (lf 1004400582565707784) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 7305712375291212873748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1098995421161226388) (lf 17249050849)) (node (node (lf 1155085) (lf 1062972118612672548) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 7453367401470543560740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315693637) (lf 3490127)) (node (node (lf 10182981046450943836164) (lf 1099000917913403462) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222010417) (lf 6936804531906789441586) (lf 35738222010417) (lf 35738222010417)) (lf 16040714415) (lf 6715398548333900709904)) (node (node (lf 1826959) (lf 7231862344203410636812) (lf 1826959) (lf 1826959)) (lf 131405532717255) (lf 1153058410315284664) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 1004400582834143244) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 7748479269057321205780) (lf 4362477609) (lf 4362477609)) (lf 12765696389844703002650) (lf 3326217)) (node (node (lf 9731956875) (lf 882810541734133802) (lf 9731956875) (lf 9731956875)) (node (lf 136352328261800) (lf 936839987327270950) (lf 136352328261800) (lf 136352328261800)) (lf 6912794663) (lf 3539297)) (node (node (lf 3959660571) (lf 6936642379230459625480) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 9002947954557074407474) (lf 1630279) (lf 1630279)) (lf 16577880275) (lf 136349911810076)) (node (node (lf 15302197413) (lf 7231925394598193938444) (lf 15302197413) (lf 15302197413)) (lf 6510223377) (lf 14020102025499227619436) (lf 8264925063722461151272))) (node (node (node (lf 13355786375) (lf 1004400583371014164) (lf 13355786375) (lf 13355786375)) (node (lf 3825623061) (lf 9003074038853966594068) (lf 3825623061) (lf 3825623061)) (lf 15101239453) (lf 3162411)) (node (node (lf 82209907356971112272592904) (lf 860290894866645042) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227824150620029082) (lf 882803388063301680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2039977) (lf 3219847)) (node (node (lf 10478020867438799912972) (lf 9002758780282980319240) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 6107553867) (lf 8707800052675719594040) (lf 6107553867) (lf 6107553867)) (lf 139104933028069) (lf 1753174)) (node (node (lf 1384489) (lf 7674755338759085572108) (lf 1384489) (lf 1384489)) (lf 133605092925651) (lf 16980484285) (lf 123157785346106))) (node (node (node (lf 9731907717) (lf 1004393987374891044) (lf 9731907717) (lf 9731907717)) (node (lf 7852236821) (lf 7231925407792333471780) (lf 7852236821) (lf 7852236821)) (lf 1843297) (lf 3547567)) (node (node (lf 3422724115) (lf 1062972119954849848) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021021) (lf 909834881834975280) (lf 139100906021021) (lf 139100906021021)) (lf 1024109) (lf 123154966773776)) (node (node (lf 270351) (lf 9002839845076273135624) (lf 270351) (lf 270351)) (node (lf 7315480589) (lf 8707773037675025088580) (lf 7315480589) (lf 7315480589)) (lf 16577880279) (lf 116561118134336)) (node (node (lf 12416524453) (lf 9002749779680795328532) (lf 12416524453) (lf 12416524453)) (lf 46734814781461) (lf 2023663) (lf 7600923345159537033262)))) (node (node (node (node (lf 872488965) (lf 1004410478170505224) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 6936804515414115024916) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568553951430) (lf 17248821441)) (node (node (lf 86321394720901) (lf 860285396503117862) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639543) (lf 9002902910864219226148) (lf 8120639543) (lf 8120639543)) (lf 6778560549) (lf 3424599)) (node (node (lf 954848892909928580) (lf 1099000918718709842) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96718788228421268288176160) (lf 7674692309255023198258) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1657395038999380016) (lf 7822284257551779889168)) (node (node (lf 6509830173) (lf 7231871351402665394188) (lf 6509830173) (lf 6509830173)) (lf 8781650092566125297806) (lf 8255135803) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 882810539720867852) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 7674728321559367811092) (lf 3959873587) (lf 3959873587)) (lf 14698569883) (lf 3522833)) (node (node (lf 11745222795) (lf 122607894986800) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 9002812839971183280166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892519) (lf 3375473)) (node (node (lf 10537361547) (lf 738665108900970504) (lf 10537361547) (lf 10537361547)) (node (lf 14430101703) (lf 9002857885863061717048) (lf 14430101703) (lf 14430101703)) (lf 16309182643) (lf 105564391079976)) (node (node (lf 30239724216359) (lf 7453313345080875483148) (lf 30239724216359) (lf 30239724216359)) (lf 15101206673) (lf 14020102025498824900668) (lf 102266258800686))) (node (node (node (lf 7305658333200028598407) (lf 1004406080929234964) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852236851) (lf 7674593222366639472676) (lf 7852236851) (lf 7852236851)) (lf 123159933780124) (lf 3359031)) (node (node (lf 114908697059469) (lf 1004411580500721714) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362575931) (lf 846777889042399280) (lf 4362575931) (lf 4362575931)) (lf 7181262891) (lf 3506557)) (node (node (lf 10537361549) (lf 882780298319101960) (lf 10537361549) (lf 10537361549)) (node (lf 129206509461643) (lf 9003074058645175894072) (lf 129206509461643) (lf 129206509461643)) (lf 9298276040563618513108) (lf 2064508)) (node (node (lf 31339370061863) (lf 8707800028486463782924) (lf 31339370061863) (lf 31339370061863)) (lf 133605361377491) (lf 1007727) (lf 116561118134336))) (node (node (node (lf 2885787659) (lf 1004400584444756004) (lf 2885787659) (lf 2885787659)) (node (lf 65424767508531) (lf 9002812838871671652388) (lf 65424767508531) (lf 65424767508531)) (lf 843877) (lf 3293509)) (node (node (lf 10134659219) (lf 1004410481660166204) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671898730652) (lf 1098986069003108400) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16913375466) (lf 6862891436130552741904)) (node (node (lf 1319063) (lf 8707745983091911983112) (lf 1319063) (lf 1319063)) (node (lf 7315431437) (lf 9002956971651933814852) (lf 7315431437) (lf 7315431437)) (lf 16577650871) (lf 136352327729216)) (node (node (lf 1342130966160039946) (lf 9002776801278559600660) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 7852433429) (lf 1958079) (lf 9150566950839874437184)))) (node (node (node (node (lf 1409392645) (lf 1099000913752653832) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 7674674278363839266836) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510272597) (lf 3285391)) (node (node (lf 85771571798154) (lf 1004410480183771174) (lf 85771571798154) (lf 85771571798154)) (node (lf 8120639529) (lf 9002947946860493013028) (lf 8120639529) (lf 8120639529)) (lf 1876133) (lf 3391835)) (node (node (lf 116558702747780) (lf 7231754255613330292744) (lf 116558702747780) (lf 116558702747780)) (node (lf 869299194305118368) (lf 7674728338052042227762) (lf 869299194305118368) (lf 869299194305118368)) (lf 7852679251) (lf 8265069165716397735952)) (node (node (lf 10805813393) (lf 828739301008605196) (lf 10805813393) (lf 10805813393)) (lf 663631) (lf 16980598971) (lf 95668786282536))) (node (node (node (lf 7231862348606289805445) (lf 1099000914021089292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 133603213598867) (lf 9002902902068126203924) (lf 133603213598867) (lf 133603213598867)) (lf 9224371956382669815962) (lf 3490077)) (node (node (lf 13892968591) (lf 111063492804656) (lf 13892968591) (lf 13892968591)) (node (lf 103916399583387) (lf 8707800042780114944038) (lf 103916399583387) (lf 103916399583387)) (lf 16577781927) (lf 3506545)) (node (node (lf 14698373275) (lf 7674584199774221926408) (lf 14698373275) (lf 14698373275)) (node (lf 1630405) (lf 7748515317645549535288) (lf 1630405) (lf 1630405)) (lf 68727597867093) (lf 136350717116456)) (node (node (lf 100616656707719) (lf 9002839847275296391180) (lf 100616656707719) (lf 100616656707719)) (lf 50033483997203) (lf 16980598973) (lf 123156980039726))) (node (node (node (lf 9740061023700435124228) (lf 1004411578487455764) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094107685) (lf 828752495148138532) (lf 4094107685) (lf 4094107685)) (lf 794719) (lf 3391803)) (node (node (lf 114909770817677) (lf 1004406083345154104) (lf 114909770817677) (lf 114909770817677)) (node (lf 8389107771) (lf 936849882931986480) (lf 8389107771) (lf 8389107771)) (lf 15906726059) (lf 3473791)) (node (node (lf 10805813389) (lf 6789203534629336137736) (lf 10805813389) (lf 10805813389)) (node (lf 128656686538890) (lf 9002893916859104002108) (lf 128656686538890) (lf 128656686538890)) (lf 1135041812513980628) (lf 136351119769646)) (node (node (lf 26940786647049) (lf 6567779561946705330196) (lf 26940786647049) (lf 26940786647049)) (lf 1089988771796639890) (lf 2105591) (lf 136352327729216))) (node (node (node (lf 11476770955) (lf 1004406082002976804) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957911) (lf 7674674287159932289060) (lf 101717107957911) (lf 101717107957911)) (lf 1925349) (lf 3293511)) (node (node (lf 12013723795) (lf 1099000917242314812) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1062960569982206000) (lf 1564735) (lf 1564735)) (lf 909419) (lf 95667175669776)) (node (node (lf 1269911) (lf 6936642381429482881036) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 9002956978249003581520) (lf 1695823) (lf 1695823)) (lf 8121131065) (lf 136353267253326)) (node (node (lf 129204361715851) (lf 882786895388868628) (lf 129204361715851) (lf 129204361715851)) (lf 14295916693) (lf 8658067553) (lf 860268901815189512))))))
set_option maxRecDepth 524288 in
private def p21395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4e180831286230c04188443188c210c21c2c465070919b6337866c8c6f19bc31b463f8d5a18fa347c6ad0d1d198635686a08c6b1ab431a40058cc20012324c6610c9118be330862e8c371a8c30d46b38d7a1aea346c6bd0d19195636586548d2f1b2c34b46b18da61b4234fc6d30d3d1a2636986888cbf1b4c32f469d8db61a72345c6db0d15197636d865c8caf1b6c32b469b8d6a1a6a318c6c50c611a66367869888f71b3423d44638d9a118a348c6cd0d21176e36f85da8c4b1b742ed447b8d6211ea310c6b308f5001631280048c37188400244638c360012181c03b08120cb215bc303056d10be230842e882b118c20a438388ca0e0a1c3c465070d31560f386ae8d070c1c3414327834e0c9a614c30918512fd62608bf4980f066c6034c0b8346302a5fdc53717f504ce1818132818b0c24062421b861a086a1cdc46d07350e562368394872711b41c9439988da0e62146c30b05190a3e185828e85a70c2416942cd86120b32165c30905951076235841c883711ac20d428986160a22145c30b051515861848560882f11ac20b441988d61062190c30706410c8e1838322863f0c1c18f443f88d210fa629c4a917f930260d08c08975311ac5d44baf86162eba206c03b0819314624d8558989f12dc0e54c4d843202ec05980749897126c2688c49890a156232cc6cb0cb11b0e33b86c2988f06841924c4589460cb2621c5f9042e0642620c05509820cea61fc0bb016e004a51cc3e907ee0fcc51c46af896e2fdc00381ca8293065c35781490c8319bc3204c3d83fa0b3261dc42508421e12364c6cb0d91305625b84d093a70dac1bb89d296ef12ac60a47d1947a0fac5bb43df8a6e0f7a3cac7d10f2930e65198b6907de2d7a585caf7140e0fbc58543df820e0f7a61bc4e909111f463ef82d90fa10b3e18482ce986b00f41964c3381fa0f82618c7f3185930be0078074985b01340e54c2b88d211ac1ed47f3897e12ec2fc471d861e1c7411587f29853167c16746838c220c8a316c6a30c59194e25b81c6841f02ac18285050c0e0ebc107851b0d06194a168c30905a1309e184859f05a13096274808b040d087e186821e98470c1c0d0831e984312a40d94c1f843630762868509091110a6209842883f301dc0fc43278c2e0c9a065c0cb12a603244cf40cb8196033448e4c1b8bfa16ca33bc6a30ced306601a81b2982f19e431cc6610c71305601e81b0973313045cc4c13860e185c0d3832298231aa4607c6bd0d76146a606c617034e0c92605c0b301cd302617886018c220c9218ac6010629301e22f8607075e11c2602c1a30649300e5f4860d0bf130060d28be488eb185c23a4bff8b0e16342fc47e980f207da075c4ef0fd10396075817901c92ff601c81b088eb119c0d38474891b123424a849116f11236549848d152929560ef81d914a92aae53181d515552fee08383e284f30c1413c4bf98c5219ca5fbc49f03612fd613e8b9897e7127c01a81b097e302041ae4bef88d613ec009813503212fb622f8471028e2fae352863d8da618f25f4c59b0b3212225f3c1a317cb02cc07440a394ca2abc0ea8958813f027c00480a297c702041af4bd9960a0dac57e4b7b860e1854151832696db273c5b98bd916d9273e4e7836d06d6275a4e7cb7b06ee273a5f0c4e506b616842444bdf860e0c9a5eec49b0b1613425edc13108612f661b7836b1391083e28281b7041d0e5e23680bf072d2f5e040836097ab12645e9c4dd09e92f3622f819d179a11c45e8c66b0d571ab43554bcf834603a25e6c19d06312f2e01980c3002504ce2cb8133056d2f2629b810704892f1e05981a301c12f16257804706692f0e0d6805f17831914314c6cf0c512efe0198114977b03ec5ddc03302c604525dcc61d0ce12ede2e784f6976b02640a8815b03212ece15f81909763057406d8098975f15dc095828a975b008c5d5c49703592ea62bb812b08352e9e2c185890bf12e960bc8177043e17bc146411f893e06ba08cc11f001604625d1c46708e92e7625b81e915db0a0c35bc05303951a4e06181148c9b13a4045835e818b169c16640c381f203dc0c8405b818602ac062805b015a19321cbc50f072d0876186821c8d0b11b4287839a8c9b1a4c326801b0d091a4e3268b9c8cff11b41cb464d974a00745788ba315da000425781b906661934351867e8d071b6c35b467b8d9a1a0a30ec61d0cf5193e366864e8c3f187c3494ba5895600540d94ba3803a127c00a8aab1743079c0d84b9f895606ca5cec01d0036298a5cdc33f15f12bb61a08aec8d0b0d14532440d894e10341964219861a0862311c6230d09192e366864a81a7034c319c6a90d7a18ca27dc1250252004a27bc4fb08fe13da093c1270246004a192c30706492e6602a81ca8ac30bac0d08324862f0c0418b406d81f60912033c06700da004a2adc5610902156a3b1cb9917360a5c3b14b9b8eee2e6614e82930ed12e5e212841f0f0d2e5607d852d04892e465c88b4b06ee2cea5c8c36f06da2d025c7c27d05512e2e5c78b8b17222a341268b18971f2e3c131824b04be29da5c6cb8d04c6097c5344b938bca177409c82ce972309441338a6c97172e2c5c7cb8f04ae09b45354b8f950a094c58a4b8d94be09b45714b8b94f22c3c12d8b36971301440298190970f00dc1964b85806604725c1c19d0629) (ReplayFast.packedGroup 6 0xc0c32981e703d6232c44288e1110209dc014801d100509de185830d096e073400780070ca607ac0f3880d11222e5443a8d1710fa09dc185830d096e0734007800702ca102c08b427790e20c3c40187fd0612063417f817b06160c3418380e11a5e209438987110e2a09dc26782b506ee0dcc38e86030a0a176a68bc16702292036185830d096e07340078041000e194c0e781eb092e097c1268d25119e2034458811502c6345c4164d1382c60282440c8e1110a232c185830d0ca6079c440890b172a093446948e191962384132824d1a4a2132470c30b061a194c0f38841049e349443a488591960c2c1868653039e07ac0f38d1311c234ac2498267110a200c420801d07f234b4698cbf906552386465830b061a194c0f388e11a57099c44048e186160c3425b81cd001e003402080070ca6073c0f581e711c2124c69588e5018202741338d2f90e2031c4124d2b84ce200a636c02918da06b2472c01d06562fe402f48e187ca046a465c30b061a12dc0e6800d0082001c32981cf03d207ac0f38d1310f223844088497005206b4323862d00be2394060809b06160c3432981e903d620440f388790052073c6898497035a191c31688e502ca0c2c186865303d2079c43c885104b2349446548e591ca22d441880451a553446184830b061a080c6888200844f1e7c11387a49a5b01140304d2b818e017a694c4f11a4f121c2ac4d2586120c2c1868d2384860904242800f03993486184830b121633ec4694d1f89d2022c1044303893a0c0a42ec8650826217268ec00b06590c0e18188449a370c241858cfa9a33187c33e4d17818e2f0a5e0cbc103593456209878686070c2c1868303065a001c0e284c703990c0e185830d060e0c0c203865303ce07a4267876311e2214413888789a270c2c18684c100aa0732688c483001a0732687c4dd17ad343624e83029a1710cc5eb4d07894e341a684c52b0aad341e2038b869a0b0c241858d03820e14dc1244d0189ba13c267fc49d170d33f6184830d19d931d6184830d18e933ee296824299f3129460c4cf78072308267ac1650231226618583070551211644c884519e70c2c1838cf1899e0aa2677c49b0ab92e160b28b8499db01fc1004525808a0cd207ac52501ea0f2244cc899108a33ae1858307099e1d8a672c5e50be6163a452c3090616090c1208481001606c244bc52b186521b61858307054d2116672889719d621b467688a504ba298c4224ceb99ca225c1858307049a33aa676cce5112e0c2c1838c53108a093c675c2a7113133a60178ce7895206c2672c3090616090c1208cb5090214b4005884503622294138886c99c70c2c186804d038914c629a853099c3287c5a8827114fd337e2f08ba299bb18342a8858e99b702bc058801299b31594090827a99af068c5e5c2a5179525c610f8c6f0bc2158232fca8b12e2077c57446258cbe189266ac3a30e95176e28a86b30bb52e0e24b832a8b6f2e0c2db4bcb8c2a2f7a082c07f1795040608281010321334e277875699a30f3420b4ccf800e00340504ccd861204e40c84ccb82720b42361c50f017e0e622a3c6c30a8d32be0908cae8ccb197c3324cc980fe331e26f820499130bbc6444317833a0c5a662c1391851330e296855c998318cc0684cbf80560262658c50f196132f6273820699771acc28a4cb9832e0ea463c45b58b2616d2346c68d0d5132de11b813298372e0c60d4cb581f60902659c12b083932c605f821e995f159413c4cad872e30945da4cab801e0452654c2a117be177c2f08ca88c8319040a54ca98376087c0c3828c994f0f345d44bb5817e2ed2652c0371889328e0168ca18fa201d264fc18101d130f60ce8c3c993b03ec08d4c9b80e630025eccbd915e132660d28c978c1e2e8a64ac47f090e1572649c02f192312940d9469f8d3e1a92636cc6d0655323e2778636826f05e41924067826a04dc0334bef812e2fba646c135026e004a645c1a30c01322609c8c26990f079c6294c8586da2bd2641c56f0bf114c629885f89903137c63fc49909e931f601c81b28c6f02ac282863698f706046134c798bfe11c263bc5e905a131d626f820298e71ac43324c7182d2302a637c219043e14241034c6d8c9219e2635c60f17d931a60398be698cf10fc1e6845c98cb00cc04d4c63816203a236cc66d0a31198627785fd0262164c1a785b50cc210c2320c6410db1318603980e498bf02d40744c5d809a072262dc4b703911b5e25281ae8cc3198436b4c59832e11c262bc0b304390c5e3058316988700bc0d84c3d8c160c5c5e8cbd108e1307e04080a097d70dc44d146c182962fac238466d8cda1b025f6c3b717b706945d14bcd88e21aac35f4bb58a1e0872585ca3916152ec630f8674974b0db45484b838d621a92193c307064d2aae33b862094c700e45fb4a5595c22b641bb899e8fd306845ef47d18092012c0c8461b8c361882069c3af01a6301a31bc0d10a3218dc36046df801a01d236ec33f08391b6e531849314d11b4e05b82188da300bc5fb46cf820e14dc12346cd861a310a365c03317691b161868c1e8d7b065c5f646bb94721f42107c231041d1ad652a8aaa86030c045e646ad861a30f218ac3010629135e26b87e888c311845ed46a382f62e92350c02b17610c66180831888e3117c238427b860a09ea337c3011705)) (q (ReplayFast.packedGroup 6 0x3a22edc1630bb6045265dccbb045608a43814cbb8f7208cc37f47ad82d2027a1b1c7ad06c530160dd828c8f5b126c3d64a5b871219324a0c47f08fa17dc6c180e11aba02cc28847ad8bd217842e884cd0bc213bc37ac7ad0dea08bc60287e090432084381822f0df1208611882330f491e8e27787ac8deb1eb4118870c8b5713bc3f043639b32126c1b1849f1506098c5514363899a0d8a245c0b304310d8e2f485e10ba2127c5518d9906c608bc17287ac86c712745498d990bc213f41b18a590916303419281a30b5608c437145ab8f5a1ea437c85ab180e0ebc26bccbb0d51122e2f087a5044a08c40ec87b90e06250428787d506922a745f683a30fb90d8e2f485e11b0a296c1b1832502ea0b4437a87a286c7361452d847f091617a43d287e1044a36243dc801d0a1e13243ef853f065619c432784d71536363c42e882106c5363e6c08d8f0f91366624f8a8a8fa7366417282d70fa536663e482df0fc1365e6cb8a8f06de263a6cbc37706d626426cac37106ea263a6c9ca9106ee264a3f5c07f013915162a285430fd5360e0ba818101c12df65bc8b7d06da276a369c5110da60d7a618cc311b053646015809c8f4736043d18d8f856629d26c6c19f02d5362e1c48be289af082c10984d714b5361623f847d1b09362623f847d0bc225040268c5d105a084c6c18a7514b61bd4159822f0f91361e0cf80e09b0b084c0e4800d0409360e2f482cd059e084c0438204986309f461846f5864a311c11881a30dea1c04170870c9b03120423e827d105a003c1244637845618da448c1df112130c66718c309acf0fcc6bb4c3b8962359a3c4cc3b0f1102ae0cd80aa9aff00840d64c7198e230326bec19718f11ab62d386ac8cdf182c3374897880a225a6bdc1750302039a26ac037183d07de03b84d503ed35e61fa832a9aef124c1954d7588660d826b9cc6f040132ce2bb8cb29ae312c425985f884f3158c13c4d6f893e07d26b6c07f00f608726b5c4710d1a0e1a2dbc60709de16dc65c4d698022002c06f815f0135359e26c8499091135966b2825904e22cba6b2ca4b04b62842507ca0f04b6096451f4a0f941e09c45944d6383e21b426b0c27703aa07444044d5f8a62091a6aec46d016a06425cbc7270edf04343b74789972e1e226adc4e90116112c1b04d598a0e1222055c22b01560ebc6608c068603182c1804d57811210ec1b04d5580fe081a6a9c1311aa3065c0a543dd92720f726a7c27104ba21da6a6c0290605352e20980f49a9303c407788d89a8f14b42ac4d459a8a21dc13588d09a8b096412a887e940332945004d43857208725cfc03d173d11ee235846d08f53506135889c9a7f058c6324d3d82ca115a69dc07f040934e669c824d04be234269cc8df04a62332069c19b01a534de0e78b7691030ff44404d3580220452699c0fb022930d62558c349a5f173c22d4d2b8702305a22cc16708ce11a420584589a43137c103487d87fe21f223dc86f1882221a1e1c463078611ea68ec5cd0abd345e235846d114e31044874c4580763112682c0fb048d32de13e8b94805f00bc0d94c438bc605f4615c325054d305e02384af0665304619282ae981f11fc1034a018bd6178c233846908aa115c0b485d09273120468e492b88d211b404584e906c511662e68458924f14b4123478188ce11b43c083a30ef119a61198668922b12a460c48f188d611a45fd48e197be1d8a34ccc17021d19ce34c86728cd318242818199074e19a418c48cf8c0e0ebc6088c068c4b165c3128cb6919718241894669981e19a2452c4df09ee0bb41034891802e031c442cbc100c906e610681b890fb11ac234887c910314ac615487d81fa0f7243ac4a5188521962528c7c90bb16a409f82d090ab25ec500836d13fd214602381b8909b12dc4164845908a096c12e8926908b24ac13889389083137c27a483d89ba0d7a418c4e906c107e626a81f8905b09f40e548258b3e1742410c08901160b4240ec01101411ffe0e881ac8e2b00a45c142f78ffe1c5415a82f710420ad412c882c85ef207417b884d04e2236a40ec2f704b6096443442f786120c1c0b485cd05ed1ffe38a82b50ffe233c12c8854901b1724250855e8fff1c5415a826b04a6213238ac2b50e2a1ffc43c887510fa095c448830b060e162c15447ff8ffe20923fec43306b91c5641288750ffe092c43e42b5856a1c544128309061632d4121852d0ffa1ffe184830702d20bca3fec891108209bc43e471586120c2c68d824309021c5460c883c8e2b0c24185824309020bfc38a82691832208238ac3090616090c24088a5183207bc41842b5846a0ad424b84951a410ad615a87fd0e2a0bfc15a87fd04e220823fec309061609043d9c00b0022027238ec00d01391c4600585db8022026a181c32b17620f2215ac2ff06060a442ed8d1b056a21a22edc265060513e62e784f886070c0c17f85db0e211c5668d883c8e231c5438e82711a3603046828277122a20741f787108e3b1c54184830b0e3a09c467d88f08e3b341468d81f3081e0fd439c47159a0a06242f9886510a2346c43483ed0e2a1ffc0f9841b081e1ecc1a1885c8e2b34144328d1b10d20fb406082770e23010c47245db84ee07440e7830b060e0a9c45a430385fe08d442c82711a410bfe184830b19690ad6133827110a109de422830b061a) (q (ReplayFast.packedGroup 6 0x1d546e58ba9079e30720b7c2f91b56068c059850d02dd24a63a6810d0e4905be1db8c0b18e205bc07442f99b561d4c3a685e11b1e214415181a3064a04d40d780b30a1a107c3a78bdd1252250460582f901d1250605981a30bde0d241a08bc7082e1afc498cbc905c124a609a850d0a1212242f7805917ce2f1c1a0816d082e0f5c22b4885978e0d2460548518e9a21163aa8425884a1d4a416c52b0ab91f6e2e6855a8fb317a42f085ef079e1be420d8539173205dc0c3812504320c943d0c2b904811be61e784168cdf0674171866e845b10743d08416844f020c1024223853a1d22110c223044e1c0c11086fe844f1be4111c227045a088c3dc462582560a3a182c3050c4905260a484708f7f359454f8a7513d10b8617089428f57067c6ae47a988a213da3d0c12507c11e2e0bf828e8edf182c337cbd10cdd1bd650789e6826b126409a46cd9b3a064235fc0331b411ae62fb85f50bde0a3c16281908cbf006c442464182060642319cb91137a26cc1b589b68b6b08a43df45ab876211d228ac12b051904d62668134819f18cc0674387895e214209acdab026a0e1c3e244d79b961d521c3c1a314e20d244a04315832a0b9c18a436387461ea217cc16f02db17840d18325012a05540b6413b826219042da41359b5611fc23e8135027637546e2851102de20b209dc5e1026a36ac0d1832505aa0d8c39881df011e089409d82f105da0be43c587bf0f6e181c0cb8dd885f311fc2f081a3064a0bb46aa82f11b1e11f40b7848b0d9a36046dd803309360b860d58845126609644b2413b8e62089409a836303be07446d584fd1baa04ec3c587c30f7e17f42778cb90752135a09dc5e103460c946c7847d027605be2f081a3064a363c01580a11b7601fc3668c4c827711fc2878be308fa17a422e845b027610fc36683ff07fa24a4138894e82db068c2f08d8f01661b344b84135826a0b841b1873103be07746d5847f045e1e9428787d515da05b45f184430fb60d3c5a480dd12d105b66d583630e6207740ef82e1026a08bc57685ab169e03744b6413586c61cc46d581d103ba023c11787a50fba143c30387d507460be416a816f0ede02cc23e85f70bea067c04a809702aa0bbc0c8813502d905be3f0816f05f90be611787a50a1e1f541d1860703a2077427e87ab0fc205bc560878e85c330c41b1873103be07446d5847f045e1e9428787d515da0b846e9878f05f22f8c221844d0fb61f5c67a834f021a24c406e8a4085f31e3c16a87a50a1e1f540d2847d0fc20be427786610fb604fc3668abf01ba2532170c5e90bc20b8437a849b0ba10b866d583630e6230c41178aed034a077c0e881dd035614543c7822f0f4a143c3ea847f0cbe0b843e4838701ba362c277894d12f236141a7885d0fb50e1e23f8d9b070e2afc2d686be8cbf1ae406e84ef0cbd1ae60d28cde8a2b17f43d2850f0faa02cc2fb85f509fa025404b81350f4213bc1cf85150d72196466c87d909f6055c0c84c318e6236ac618808f045e1e943ee850f0c0e1f541d187ab05aa374c3b7c78f032e11c4352863d029a354c3ed84470edd1eae2f485e10ba215542a787d7084a1eaa618c3630e6236ac0e881dd045e1f743f0816f0f1e13f43d2850f0faa0e8c3038ac19afa1aa435981c08d7f126c56043878bd217d42f08c3082df1e9428787d50746181c05984fd0bde067c04a8097026a1e8427785150d721afc32c86ab0d1e336423887d902de13ec1c3416d8d6e31ba0a7c4d708e105360a6816d029d17562ea85809bb304bc6a8863d0d4a0ea42384dd78a8216da6eac5e1034605a41924dd38166067c04a8097026a0a9a576c1a50bc20e745d141c189de145209ac5f70bea049c666819118de04d40e08012870f2bb41c34dd187fa2ea2576c32f08391b362f485f50bc217bc57686cc9b3305a417e4a978de20a5c372493583c6075c49a4a7188fe11f46058d9901cd279e54b89e704ba29c204cc07d01312a6e040809c95271b3c1474995952626541b68a9a9b93365454983731329015602a81c89b7f00dc0504dad8bd217d42f085ef173a1b326d3c0b71b4d250e42289429b3b06046d68218827704fc09d82fa93db32cc155482d876e366a1b1c363105a13342f08d8f1b5520b626687c486c7127c1b18dbf093613346ce83491b5601bc03489ed0a26370c18d847f08fa02cc6058da113d220b454f8a7584ba29ca4f6cdc3063611fc23e80b3181636844f6882d905a122c15c8d5493db27b4551825d14e9367618d8dc91b3a0edc1a084c9099a0aac6e7ccb31b9b1d543a98dcb88461d3a6e4c4cd1b55194631686508133055404c479f8f3e089411886fe9b8f113408c45db8066176a6e2c3b508e9370e3a182250e61370611b87ce9b3b11fc23e8d9c8f3f1be4115879e9b7f133426482ae9b7b0dbc1c24dbb80fa05540504db98dc608ac3a14db78e9208a43a14db5808a23923e0c2290f8136ce3388db18c3a0cd26cdc1a508fe11f46008d9a9b5f03344724dad857e021c6374dab8dc608c439847c58e6208bc3a447a18f8a08bc3d04da982ce04626d3c07f043136963a48da384661b8a3d2c7a5045208bc3cf47a58f4a08943dc46d3871219343694da18bee17d40b18692928325046cfc18701c136765f38d9b81d2366605a85109b1f068c5ef47ab8fbe08bc3d54d898766) (ReplayFast.packedGroup 6 0x32f24f2c9e504ba29ba6cfc531048514ce3268d9d06bd14be299852f0bf1367605b821c9b3707bc08f4d8d8a52149c2fc4d8b8b161f6a6c2c4a90abd15a62b485670911360611983189aff18546c74d7d898613245f440658b9e3632031c56b08390006032800100c512f625e85f89af3004c61f804d043d359e3eb82d70f992a4e272835a8db304ac6598ba900aa2a4a304c61317450c4e30486d90625335624c848309b62ffc26847bb83be2dba077c0f101de2c823b3c2990ecd12ee10984ba8f6308943dd47af8f621eba662c0191af1323e2758cd485f315bc17c46f98ade1be25e6c01d1acd2dbe2488d7e9403341c50045158c262fb2260c5770a290156260805496db0bbc66249c7875a323a4c8cb6d13220dc41ba8367138d29365268b6f06e20dd44d94b6f93720ddc59e4a4d969e2d041b989bc94730d9c59d49ff93fe0fcc1fa8a0693a3107c3a749cb89c20d6a4c8c99106d20dcc5b7499193960d944e846bb8d7628e41fa83e7149912ee02684ba8fe3264c1b289908f9f0edc07245178a2e0c623d8c22f0fe114663038bcd0a311ebe3d787b08f4f1cfc211873a8f271f3c18c414f8c0e053a1b1c3630f4d19b63c987dc8a2f19b428b41bf837e142a3e7c66d0f9d35ae251850a8ca3194402f4d59943228941f68a20928b07844a244bb897607226a8ca9d06d62a6236dc6db092a125c57b4cdf99be0fe41f78b5499bf2d0c1f88b3e98d3111c63449ff95ee0fdc4ff481d801620723f8c2250fe11ebe11487ae9297337c6a8894b127d35460ed81e114ad337e55c8a7f03aa25aa4a5c1d3129531be1098940955b01140218aac8a6f14dc6374cd5891e1232538c36706e22bba396c72d14e21dd218cc60906311f3e30485188f271f3c3c945178c12145a3e7c2d90f9d1cb653881950e5932e6083840e87a70f4c22e4ca986da2d2264fc96f018e26fa3f6c5e11746110c15bc4e107120d6a13cc27902e20ada360c19b01221b02387c9b9018e25aa337c66f0e1d1e7616e82df0f391bde17182d70ded1ac61358a4a8b5f1ac42d7466f84661fb2305c60b0cdd033e06784708e231c445df4c9b866e32ca638c4ef16ad31be08383e08e271b9c14e86f08e1f1c3c38947ed84561fb2387c2290e1d2f065e0806098d30f8c2074c4d868230c665982a897a32f7c0bb828c978712842784bb38bee17d407f864097232cbc1298a9e8f832a2458b825b16cd16d63e085b508461dc4114875a961f0db451d4aed816a0e523c1c7830e5d2b060228a7580362f0a538c19d032e1c9a4f3c1771b3d06fe23e89e680af003400381bf024e015a507cb37142e097458747c18f821dda3c1c10d0f0516d62da87748f370b5c17182e50f35117e0bb845e93cf11fc28843d58bd217bc29c83d50025253e270835e929b01f403d81908d9b17dc2fa8213042a1b323ecc5f70bea1f641138bb29287040c15d82409283138c1024931846e32ba48cc087032122160ba8c9e860b05dc18247ef816a01cc6c447d989c6080a3ddc3a30fdd1e36025812c8e0b065c23886a70d4a196431e827b02e235420dbc1b719b1172e2e5855e8d7f252c0ef8a568d1b217422b4661890a121c28844d782ee106a232c2e305ae1e3222fc18701d10c160c380e685f30f3c20d413582ea0c92090c1211b6e0be42f08bed026a048417c85e10d7e068c19282d509fa135c2b0870508ca1d4c3a287550e8e117c3038563060a11243a844d7826a048417c85e10d7e068c19282d509fa1c1423287530e8a1c943aa845f0c0e158c6eb875705da1d1c18284470ea104d609082f90bc21afc09a87bb0d1a3024330855b0e0a11943a2874d0eae1d542b185430bfa13bc48c84d68d1b1eec09082f90bc21afc0d18325026a142c3a687250eaa04642a1810d0fb61a323ddc12105f21afc42847058242370a35fccd71b8516de2db87d48d470cdc20b468d949e144c1db8a4a8cc3136427945b784521eea2b2c4e31a7514363de82290fad142e26c84f488cb0a846c7433d8a16356217ccdb90243048426782f902420cf41c1c3b719350cf66d282f90242143c1d38c0d0eaa180c3a5874508ca158c26b87250dc60b543d68383089a0cf21c1c74d1b521f6c2a1838289af303416a85e109fa15842228747060a1d421c1c10d0122262219ec757088219843a842f98ea6159426b8607067a0484284850d0a1e04d46d280b3091233542f484fd0bde01cc3a587490eaa067417c86f9079e0cbc20d817f02ee03a40708d8b087e1d441a784710d1a0e0a2b2c4cf0241109629b8488867b048426787530eaa0cf46e543a7854232a40dd86a2867b048426787550a1e048419e839d084a1f8c1d38c690e1510961ce83a3075e31a4382433d8ea6159409a8121183a178428784250fb2068c0598073064a2f9c5e382d5067a1afc17c83cf081e05a429d85cd0e4a16dc3ab47d98c0613f43a586e3033602b46b54565865e109609a8c1d0bde1be417cc4250e9905be37c83cf06820d0c0b7841a824304843e2416f82ee03a20b6c7890e9904866d585e117da05bc6d585e103460c946c78291026a06bc059850d0a1e1cc43a58753183a0e8c30382f90546152c3a287d9110a1d3c0b686bf0aca04843928941126203a43df83470a6e103a498c345069224c42074941832e076413d865b0d5611c217cc1350556)))) (q (q (ReplayFast.packedGroup 6 0x153c24447fd834a039a3faccb10c991eee17487f48f4f1e9c39e404f809e01d2391c61110491bee1fa83f3149d07b60f68ce88ca30dd44cb464f881636a2312c4df0c4919060bc821e8c6302d4057835e8c5735b405046259a42080c041821e8b2f35b46bc44798b923402217c0b3043d0ac6098842e83f308c446741f78b2e10ba0d5c5770c4903be56a8259140d01de0d58a94802f0cdc1d98de48003005c23c8377000229bc567849108f20ddc077889112c1000623c8377159e0ddc23c807701de258400086270c9e1a0403b837706ea11e458f836f163a0d040f387fd163500060e78001018e2b3a00bc47906ee03bc4b0801700ee073c1ba8b1f0c5e0d046968b1a8393010c66f40ef86ee0dd423c8349163d024e3208c4080ef0ddc1ba8479163e0dbc58e83490682258458d804500ee13a4045864d106235d41bf842d1642104c198867d0c3e024c23c837706ea2c7c1a4896106822c6c1b78b1d00ee13a40458d751642007c506864d06fe011420983310d02192421c8a5b164a2e046298ab5162629ba00fc3eb003d01de23c8377158a01dc56740938a3e377a03bc47906ee0dd458f834116360d244b08045002e031c02e847906ee0dd458f834912c20d0458d80450ca22ad425b80c700ee005c077823711aa0dbc58e86270c56193c2318631195207dc0fc80ed0126082c15881430392014c028819108760502328c0c7002e1942077c37706ea11e458f836f163a2b3c1a4834112c22c6c00b80c7008a340c37d8ac501de2ad4328c1d90ca22a72077c37708f20dbc58e8375163e2b3c1a48961018e340c37d8179096e03bc00681c902420872077c37708f20dbc58e8375163e2b3c1a48961018e340c37d83411636011400b823711aa03bc3918b1103c6017c31486450f76298c537472388720d04239817718ea0d741af843308321c8a63ac3b3176a1e7a391c4e117fe3732077c47906ee0dbc58e8375163e2b3c1a48961018e340c37d8ac500ee0d0458d8045002e11cc506805d0c4e18ac32784630c6207dc07680ef0126082c2198c751aea050c329845b08ae121c6598c688df70d0458d834912c205dc27584e90116193421c8d7507662c8420c84130df613bc11781d903c61c8c38c8ab51622184418d84b717ba1742681c47906ee0dd458f834116360d244b08045159e031c00b836f163a073c02f86270c52193c30e86450f7629bc0f387fd956a2a743fe808b15892e0611b88d5164a2e045d38c148ffb2f1460b841306fe1ff45904cdf83b6018263ac3fd18e932a61b7837708f22c74006808b03922b1410581f68873139421c8360990720c45da835c965b00341ae4b27810a0e2c1ae4b1383aa2dba549c4391525258e0e5865300a2087223cc47906ea0d146868a108d2b0dfc216835a88f30dd423c8345164d11e658983e506ea0fec5968963003f03c400f804508261a5423c833519061a0234ac0f1003e011420983c919061a52593c33f164d2c4e61a8375068a29cc138826b165e2c5c1328d8b1625320e31c862f021e024402e4b2d868a2cb24b1c347068a258a63ac52b174b10cc1f04b81893612745924a0b84b609b41388a0a96772cec12c826b16312cee519825314291a7e0dd821e885f065c6ea869f085d2a9e20387da953b08340fb47998f361e743cc48978866225a54cc46b190509262988248951f128427a49b79aea103a4a2c407094e0cb23bec3a9073e1df248cc27710060764438443188e21a7c21846c187561b02485c25d14d12426176832484f30b7c13c49058402020c48c490383a607544a948f5928a2a9a469ccdf1ab1216642c89db139a0dc44ec48bd95ee26ac1b98b06915f22bc5d28a98915f0da41b98a8e90b321641b98377170121665bc837516e920de26e83608f731ee44d989b906ca26da3dcc7b9167a0da459d47b986e632a20d5c1ab13ca2c9412c8a3c8f6f0dcc1bb8a9c8f6b120c23f84d08c832ea45cc43f19966015426041238616048c32082db8ada0a2a11bcc75121208dc67e8837061230941b78902846f31d445e830906160c344578de90f6e1ed416d8cb5046d0b6e16d88f506160c343da83090f6e21641f88237846e234a1f8c30906160c341838d031a36241448582f505e60fc422987bc85b70c3418487b7060e1ee42f685e505aa0b6c15987c311a6346c2e84c75917a0c2418683071bd631d46f487b905ae1eda6f5c8f506120c1c2e782f49bd309dc10688ae9bcf030c6f0c02d0235344e0cc86ee942701dc23146c7893e31f232bc0331a2517ee1d48dd48b2b147c1e545818b0228541f68a128b030fe41f78b3084f30a5c11b85630b2a17ec2a082790d8e160213cc6570cba09e269ac56b082d154e2a9854b091116a60158de0822f00ec08b431f83460c7a09fc13f0b520b3a37ec3ad0df9155e24d85568b4b002469a4359879a1be466884190bce15cc0bf84fb09120d6421f45a18b4216942444de5816a0e6264ccc9909ed19ce24184f4884f0cac33984269bc705946324c3387fe30ca5d8cbb10655378604080129bbf0fa41e24ddd8d3619f203dc07b010219fa6edc03302ca307a6ecc61106411ffe24b87fe9baf005c02f4dd58c0e11c23b7c19d0edd374e0d187ee9b8b15242a7833c9b770c2c2b685f89063022c4184b89971207324f2c9e504e2096c5064da18582) (q (ReplayFast.packedGroup 6 0x17c423687871a2a11ec470825f172a116447e828d0826310447c48e18afe22043c3855f1a2a11ec132846b08da238462088670826217a68ac1db03a6223440284130686221a3c3c55f05360a442f1846b02fa2f7c3b8457f9c4636bc2bf802d0522157c14d829f0be2178c2c787871a6511ee446841308f51e1e2f1817d02ce0c8c3bb457f8abe15fc40281db08f6388c43e888d053e0a442f1846b0be2163c68a457f84ce078440f455f9bba388c68b88930abe11ec43e888d0522178c23585f10b1e104c2bf87869a2f37747118daf0abe0a442f185f104ce097c68b88ff02ce163c70d83e50812243424b8029065619e43178d2d103e38960168d329c37119c235816c9b5f36bc70d88dc9bbb157c24d88810522062c23585f11bba0a2c713810b04ca387c446847b0b9a3892713c46708d6389c4218e2988162742713c46b08da0a442f8818b1bba0a34620828b0a5a097c7138e2918e60f9420584071626216a714c88108d6173447c88fd08261cea713c2910be2062c6ee828b0936389c2e68e1f0816133c6614e278936133c6a34ddd8abe126c440829108d611b45ca8e1f0b9a23846208e2710ce210c42f824d082637744274e278abe2e541488e1f0b9a126c440846b04ca093c446847b10ee38962098ddd9a8e133c39d48e1908e0994437455f8522062c2f881b5051a238470f8e23110217346ee8265049a219c427849b0a5a157c12283e5080e003c42d8e1d092e00a442f8bb91c1d377614885f1031606d414688e11c3e388c2e68881111a210c1f5824f10ee14b4122800f093638746a388870af63772711ce23112609a44214e2384ca099c43548e1852217c40c581b5051a2e542f1858f052217c40c581b5051a0a442f1817d11c137767078ddd085134e61f28409162624325cac291172a116469c8877049621fa710c915105d2ff624f81e717f9387e70f8e2110a6097c42b4e2184ca09ac46f4e1f90f6210c130887e9c3b11ac236833a9b2f12dc6cb4e1b84ce21da6d7c251049a224a68cc1d91b5d0cee25a833a81eb104c7078d1901e9386646a825910b5385e0168114925724ac47f825311b9385642f825911ad3846708826b1c2722740ea88149c23211c0ea8800900f201c40d8e0f88262f12495c25b04da2342478c46908d6353c5fd8e0910cd148628f8521111a23c443b48e9925623a2706c8d90826235a41fc83f04b620ba705c91704b62362704c91704e222326a7cd4f10d6210c12d884e9a9f353c46e82591125381e243848109e9381600486de9c0700ac6504d21893e3482700c1ef16ed12ae2558c7c9bff03c41f783c89bfb100c622456f8ade049420c4dfb8936162c6a34a0984e228226fcc1ab055137de5688b0704b629924cec98b133a096c4d54de98b1633ba6ceca0713f2096c4ee45cb8942172a639c49b0abd27463a689d10ea5316626484c30911232e3038c588b6317f42a0829d0b6231cc4654d81811613a41024a6d951a097453640bd817a004a6b0cccf01c110c60988197086134860f78bfc9a27126c202852b0b1615722b7c417196615bc1224d0397c611fc5c38bf1089213525c0c4a317a512f600c8060897312e425e49cb8c9a320c4e58d9c811b35ec046459780de165c073490b921629720c1c1831bd11f662fe87d892070b545c047ff83a2240a3cec0290ffd1b36366879c975700a45d54b238c2a340a48ccd61123129460ce8d12938f06646c0416f8ade05ba3ecc22b138d1e7627187d885af0b5c3ce493791ea294452f81db126d26be5918001135d330605a867e8c6f181c31b49558ada0aba1d5c3ab198211c2166c1d512a904de2f0813685970b2c0ba8d21059937d66fa83e707d628626faca2107ea2cfa6f9c4b703d630b26f8c2cf0596139c69d4b7d82ca02046324699804e03c434c832a819f065c1d58091019d10fe21f859d08b92dc64d28aef06ee2bfa278c49909e118de0cd83af0c6d23d648188f493a715b4146409b98460c7c04d49cd96fa274c5b8836f139937be3088d8e8d830eac360809104c21af234fc0b30d3d16be2d786a4836f0a540db4ded816a0e6a579c3f315e5053e1d18503029d051e04881469bd715b42c7495183aa07444a84de9830a17e2343c0050d0e0d4a6efc6150641365e0f381ca9b2b124c4724bb997720caa6c9c5e70bba163a5c9c5e70ba12cee1758b929417282c59d4d598a061462693c1a11795050e0a1845a85e3068417886829a43177419241358c220bb409a8c288d0b02fc3424b939726311a332c6650265340e151832099d30a8c2b6828b02ee2dea654c3a909de146263acb99196126566cb899498db36546c94c6796a22a7c12f8b6696d7002c004815902812a2e5188a8b04e22daa5c0cb8104da2cea5c0cb8113de095c4ef4b8184aa09bc53b41f78b8a16f42fc412f825e07da5a4c52f07c105260cb8148964318c44c84b1d98ce116a4f2c4e70582082203bc9e500ed2c6e0d2860889b7136426d85f896232c443d24909843e086c0bc89090c49190632083249627125c6364b1190422b3e090842e958b307424484df04392ad6646819f0322039c04a8126953b136426f8c568e3f0ea41d6839f0e3d2586658894f12c12a5623f8d2694df368418e85f883ff07fc2848c5694c706ac506c1071751265e1b58b4892c3193410d48258a92) (ReplayFast.packedGroup 6 0x6c46a285f11a8221ba0d8c02101c6101c20583e500460d0c08b8143061e03d4421885f10ce213c42d8029092e0cac338861d1c1e17c442340e38042045c2c58e1a804700840a1811701ea008c40a8805101e09ac2968801081637a2011c0210286045c07a846908da162c24d802310ee37ec66185c9080e223c441836b06ee22245f888268047008424d81170b16008c0e781df01c6102c60a8e1081c7126c08b858b01ea330c45940238042126c08b858b02860c3c07a802301c6102c661869911b1038e08b80210b1617d40c785e308ce11ac0be87a703d20c9410f85b5117609ac4254023822e00842c5846708d6008c0b6840711ee09ac42d4023836200860a180f508f6008444988dd11fe09ac43580fb01c6378440f80230d323434486469987ce2c4a071c0210286224c47f826b10d603d446e847b022e0f94204890d005234e4011881f0686243c5c186710c3a383c2f888a6804700840a1889303be2322010c02301ea23440a1887f04e2215c07d847b022e0fa4071802d068634cc47c811b02ca102441a88f700422e0c338861d1c1e22742f8c04d0cdd038e23d83e90046050c43f827110ae063c235817d102a17c447b8409067e28041a288f9106a23ec071841301921c822f8c023102a11ec1f4814310fe125408b8bcd0ce218742f881e9113a22ec70780431a3223e41a088fa8be3008c0a1887f08f60fa407a88d1022e17c413e8e13162517c662181168bd7006c02181d500c1008e23d814304da17ac44183ed04de210c07a8877022e008c338861d0d3221bc0f484b704fa19bc61680070be1008e24980f510ee2f34402802d1a660594413802306551a660a1826d08f61bfc2f883430d311bfe0038e1d0d33383c443466f83d221322f8c26d0286201423d85eb110609bc42180f510ee045c2f1817d179a19c430e8d3302ca17c443781e904fa30aa2f8c8271c1e221c1a0871a8bd709b41378d0d108511ee0a1830f111a245c13688fc861f0eec440887d11e10a362c582ae8287366c08bc293028623cc08b88df04da09bc43d86c710a5045e149814311e603d4466828d10f609c442980fb02ce0c3c4718409022d0c3e149830f11de11ec1bb883288f70a4c146887b01ea23340a188f304e22ef4429430f8526050c479828d10f609c4429816708f50a3614980f5119a17d40c7849f051a0ae408f81b303ce002410f8200851b0a4c24f8c19115a0a4c4198d63102617d40c7817d023e079c44d821f116e0384106818b818e1bfa0c2c011040d050e14980f5119a17ac233846b030a126c0d881431a8e05b42e485cd080e23bc70f88e303160dac47482d082870a4c234846b01ea23345fd88ed0362214c2f8830f080e3374471828d10f6125c1f5846708d2050c34c428d899e047a0c5c49b0a5a062c2f889270486002c5d0828c861f0a4c234846b01ea23345fd88ed0362214c1f5874c8363119c2358e2881eb0a4c233846b01ea095c12a8253061e06c4429887b0816314c267816c861f19bc43541b18b160b542f1817d036207bc60841b18b16119c2358843081605b207ac23505260c3c12e80f511be351447f858b03de178c0be8c1081eb0c3c12c825d046a0a4c0c585f10e320a2c479887b110212a447683eb01ea226c0f38d97000e06c207ac293110223b43c380f511cd1e1e149891510660cfc471834106e623aa38cc30f1b36096408582351a9e362c20388830abe209c38c83490e370dcc4454719904e162c0c7846708d605f4402887301c2031c2bfc6ef0dd6108c378455f8b9a119c234816908b50c3e11a8293061e157c4298d9b1a9e210c4408d8b10ce0f94203885b0e3200a424b8235068615fc70a47199002212c372c1df1625157e149855f0dca1b1c43d46e5852611642af866f02ce21f4690888d07d21b944138da90812220c24980230e2e38742bf88868e2f001c65546e59a42059c23d888f08d211b46d4840911060dac5f888888cdf23cc69088928abf059c22c887d046a096c7058da907ca102448684970052157c41f8bbf001e3874487857f9762352a2afc459081224340b3846708d2116c2e78377123511ee23384691a5d0c3e14988df10ae0c3c4958d2110fd0c3e42b829311be119c235840b0b1605b2149c55f110211ec24f8d630526202c461830f116614b42bf884b04c20064078866f117620ac38c8291031617c414688950486010c66f82b90c4e284c455457f8072102c64e430f8526157c127824b1096116445d42938bc605f41488bdf08f6358c0c7818b0be20c3c33780e10e2e0a2c38d8801104615fc06382930dc91c6e0c582910be20a2c2af847b1ac6093c710880f018e1b9414986e68e2f11ec24f87170e33079c0d747178abe14b40be847b03160a442f18bdf093e17c41468763048a002c26781b08cdf157c48a847a8aff20040be82910bc62f7c0c7882301c2031c373430f8bc605f41488bdf0abe11ec6b1818f08ce11ac01c840b193a15fc125830f101e19bc070882f018e1c5c38d841f0e3119be205846708d234f22bfc039190e102c64e818f0bea087c14885f103160a3422c8d6308ce11a444e88d104ea34f42f1817d05222f7c0c780e10cdd157e0be818b052217c42af81b5051a178c5ef858f0ec5157e23d849f023e31f40f388a704d2211a23dc57f1102157c148818b08d6))) (q (ReplayFast.packedGroup 6 0x363a413c5a70911208e01a87ea903f171c08b481b961e290a40cc981130e0dac4c14575825a1b322b8c5750ae2122240bc7b3013a04b4233481589ca045a409c01102590afe15f8114901f05ec0c680e89017127c60c48078a16087a402c64d1321200603f8df104011fee3bd84f2850f06d413b8303050e136c24447f983ce047a3f9c60d0ba11cae252872a8fa333e4072415f83963234093811482af057c0ab81148f4315dc26d41b183d23052029c07f00a63192082c6cb13d1014e03f81b102b6014c0824787825a04523c2cb3704e2285a3c0c0fb0b3917e62fc8b668ef715a40be476f8c1a163a39cc39b07711cae54e84f48e4310a424440e78346039a38dc26915191c6618184888dff03ec00940ef81de242a370c6e9021a1b82379c26504d229a2376c26514c91b660bd818d01cd1b5607f812c8d9709941348a9e81df09c4077469388120fec51046558a220c0a31cca7f15be074455c460583ae077452b45f984e228b22cec303048905062ce81408beb09ac1368a068be3126468045eb93462bc41b48aee8bc72f642daca7115fe0d9457a45b3941629b44f141fb83f604f463b821c80a3014c02881148b270b1408a457d88162e12290c02d02850a0e1838285050614842afc087022904ae2bb812b0db2298c0098cdb027a0452001c003194114c60018e028973000c25c452f8006367a26dc00309b5148e0018b4883ef000c0fb4521800629ba23dc003156911b600189048493000c124446b8006379a091c003024511a60018d5e88cf000c4a64459800614ba214c0031b190f1e0018b88874b000c66a4351800636ea187c0031ae10c0e001853085cf000c666410580060412080c00302010a4e0018ca284e7000c3e841b180061b2a0c8c0030fe5063e0018bfe82fb000c601414980062e9a0a1c0030d25030e00180c2822f000c2fc411580060642087c775083e1dc207ac7390e76107c39e40f3809a07ac62d405d85ce1dba020c34b096a1342014c48109a1008e31784bc804330541474005890a1572001c1171b360c3c0118003000a23c40108893110e0fa41a0833f0052222a010c00500060c3c011802106820cfc02e86bb0053103c3c040218046217c138890e800b000c01081670e2e001470e8886800b0454001802102ce1c5c0be8003004236a420481670e2e008c08b80f51c3a235c4878901177a19bc5e68839114219e40ea86491759000e08a830f0046008408b80f50362000c46c88f11036059c6d4871708122ef400d83e5120e20ec5c186790cde192445181d51759000e08a81b1000a0c3c001841300460084707802902ce353c079810f008201141988381068a0172020c023103e09c44004029800a383c18781150362000c010811701ea00a46d4871708122354337889e80530014707830f022a06c400184130046045c6a780f3068a01740878381066201040228028821f045c234846d021e09c44238861165a19ba087c02308d211b40878b2d122103ce011890d04e2216a02ec14310c5000e011846708d60ca4001840f13a1000e7078021022e03d408581670e2e043c001880f005319bc403400388260f9c0148b830ce21a4428f83c900060cc407986750d3619e4317802105aa104c233846b0f0a1cac02e8429074a15f40a4410f8046045c07a88dd0cde229a002c1b1022a008430e8671000a36a413983e50e29001633e869b0c3e1a043178639082606c408a802308ce11ac2368d4f031e21ac40f80f107d600640878045000a0f241e387850ef6017421483510a460e943028430831f19f430f84130042045c2fa818f04e2125428f83e910020f240768293108e09f40f482411a86194a149c01b0d0219240f642738d0219240118021022e03d40b38da90e2e1024486881711aa125400d866f113e07b60ea81ac83630c3c011802111261484446841307d206c444181ed0cfa187c1e480f1108610246d441ed822a2014022830f111a104c07a88770042045c2fa818f1c1e0cd443784ad04fa07a433781c7001e1e8410e41b1822a2014187888d082603d443b8023112614840108117179a19c430e86911c1e37fc43788430cde059c38b417d9c3a2062071c01b01c62e0a08ac1b102fa008c08b81151a9e23c4435884307d20d0c2f8885f108e011c257834710b600a46d98b82822b0c3c011802101ea059c0168da9022a34cc1f2840901da237443b88d911aa147c24a8d4c83630c3c01080f50362059c0168d33068638320d8c17d004623c4209834310bd05f61878023021638241a18347081e05f4209890f04e2221a0bec023061e38241f5846708d611b43fc87fb06920e8c0a1c023122609c444540238042045c2e68dfb0a7603d4149802105aa008c13986550daa173408b818f08ce05f423488771c4207b448a880f1166038406386f30dda1bbc2c985ff0b65038e5fc85ea8047008c01280210b9a116408b888101ea162c24d8d8b1bf62a9c2ac83e511b238646a4851d092e038c1a18e0d0605038e01081170b162a9c22c85cd1bf6386424b80e301ea20bc40788911165038e2af8020804700842e68459022e03d46fd884e804311ec0108117028606c46a28dfb0b92038c20383e500460d0c18785b5004a09ac47e88f911ee383c24b8bb88b6b2234443888f1106383c2478027177111ee08b80230286) (q (ReplayFast.packedGroup 6 0x145e64d856d06160a4446184eb09ba14e452884c9098613c40be84fd0a2d1ec61a384498062112441088c2889322bc70284dd106e120c22487b0890715445e1404f80620abc1558475009e01a40378c0b0346039c318848318ba04ae0958dcc809f0abc155847511ea0d0c6594049805a013c02447fb8cc210a2399c4e110290a4e05a80e6809322bc183802d1c2e01d40d0804905260e642f08c46847b08f414746558616122c32a828e889337842248e168e33253c44946fd8242315c3d246f387521bf2376c6f313ba099c50346d984de29a2302c25704da29ca25dc6ed1405023647e8a64806300c404687fd08ea02cc3d288f7011a326401843d58c1e13da046c34701190e9641c82a6821f0d44419408d932200c448086d90932242c24c850b1202130c0188425060a02346b186d9085e043c30287330e6d043e2c383a5054d02360188499096e01bc47984250912013418289010686018c08785530e3212ec42b808d0cde0f5238cc499096e23cc36c87fa874b12644e9828f0b1a0e9438c490b9afe0e9427a46df8dbe2982480c3471201241607d8cb88063241447f8031115e381414c4905920a264231cc6150ada18e2483c3d3081d241648288ff120213243cf8e0710821b12482c99111fe37cc48088210ada18541518ce911f2163c2968c58920323ec4c848ff868e109247eca0304e22c1a47dc7b518fd12862e484a091f30c2c2b684da81df03bc6ce48f791f223ec47b89a891f70dd41b389a491f3269c57e836f160923de1b48afe91eb0eb42bf48f389062a7462e48f182421e9462b88ef8d862012476cb2101cd04fe4b0813e907f08b40b64533824238143cf87af12c220fc29947658eca32144d448e98c62039a449cbe1022d1d961b587648f5f31d436144d98242315a1b1c7af09b20d8a3b3c94f0872045a3b2c36f1345107e449873081eb03d43a64299824235e43cf410f821e1d3207ac53901ea1d9c14c841f0ec9224e4498748821f0f94474810e91d7045c21789e491d308bc07a413f906204fc68f41259b9a04944284029890a00a2399c2290e65239e1d28c7e91c70cf41cc48e1983a087a339c47d0ce522be0058c2e8bd72bdc580836d13550a4e2f58153052521e656e899f06da2b6231cc2a317a1014e6888052811b02bc0464535915e21e20fdc5350c7102de05b81fa91bf10cc1fd847f06c2004424083e091bb01c40358012832306d40c847b189ba26da26cc22f0f610e9626c83a48d9727ec52f827115c501561cb80548bd7385c07c8292884b1b2c2f58afd06da269a0e1cbaf0386109246cc26b04da289238ec02b0e3a01d221ec02b00ea0034047843d01310f461e8873091af10746e648d59b9a1be442848d191a20dc44cb48d196960d945a748cd95622bec7078b088fe3041467046058f721fc4302473d85361cf2464c1270515230e46189a917d6269a461c8c315e20ddc58248c386ea0dcc57a48b7916e2b7a45dc96b03be29fa45bcae106e22b62412c77b104a3392459c103022922be13b81d303ae21c2456c8c511570ddc414487990f209da3f8c7f103ba1b2a3ddc96706ee25b216bc2d70f7512ce25981168f0f1e1c58e48a7914e24841b58924914f0ddc1b689789147021c10445af8202148a238c5ff0b5e11c2111c2230ea915ce2b98116914306d413b804d110a0142077c10b01dd227e5d98240913b09e43a348898ffe297c49d81d914a50b3653082cd15511ffe47a87ff03be07744a34879916a074443c4639857a090a044c08906b9181631c86051111226e17d8895812a025c00947978f2e1d22449c2990e8922462148cee8f2f0b94171879690232d944e1837716b504ae185812a90070dc41ba89c083b709dc40881db03a6200a408c2771022075443c419184ee0642447c23b054d2236185812700260454081828e85830b0408a47f1915e1fc44c74787881e056421b845a84e709cc3c343d185360a7c3bb4125824a0f423f8c8af0fe1222e5328a0304ca2b7a444ca65155e074c56f488786120452441c6b512ad220656f8add06ca2b6243fc0c30202103a43ec35f132121ee2578aaa8af3139c08b44b3896615e236fc9fd04e22baa365c5eb06e60d944d24105820a1b2c1338a4a813300ac36f809890ef061c5ce821e8d4300344b8871686b30d6422d40998d420262439c2b90486121c6aa486f83fa0ae4435c571051d219e0fa8d6f18311d663ac875e878f0f1c0fa43d187a210621e9c3d308b5169e2d385a318b1218e24c84f290c30c3c5ee485f80d2318a42dc3ff0831209e5e381eb085d1bd62498497191e2a8a169c2d30b46209a170c49b0852156203bc6f500ee36d417043c7896e0f1a22cc42908b2103a42bc5ef0bc2163a429ca0d175d11b62d182d2857f0afc236443d9a7e0bda161c2c3087a2daa279c4db09e5213e04a8bee8eb30a5c3ac420389ce080a40bc15d102d026601580990a6112862508d289027119c05042c1801a204a101c2c1040521360bd818d01c1212e02881c4903f16fc40f484781be035c08a48438bce0af4145483f890630b241dca8514d609744f041af85da2fdc0d78009181d0a0e18d8282907318341a84835903a2efa419c19103950a1614281168adf2f242b74573953215cc244482f890e081a29cc10f0e990f3e29c8101079e04b2415cc570bc2) (ReplayFast.packedGroup 6 0xebc1ac81b503aa252c542853d05750d660cd8cd906b2196a1b1c93b12de096c138895f0f0224b2117c33d076633020cec1a10ea61d240ce822f063219ac1acc6ab0bf50c160288c5a85eb018c44441c3899213041f88baf10a62ea40e189270a12169c0a4406397321adc03142e78b12160c0be842918e50aee1a2834114f629f4249887b17990ab65d48b99082e106425f86b6853f1cc414f87548537068430a8351052b1cc414a8744853302cc11342938f0a29e2139c26714c107fe07f824683430a4c398417b971a2b5a0b7c29f0535057e19e839282b30dcc5ae4151962e0964516412b84da1ac2091c5f9151103c61f483f713d5036e3b8877708421d32050c3f716fd02664bf8369145501f613f82bb022901be48185b280d33724037404b82c2056408a4031860a103a001c349068604ac03e800302f60624304806313a1000e01880db025600c45f9834906860d1c3048363000616242c58bdf09ca01a40a8804b024637cc0ae888b0b1602645ea841f116d02661ca877c809704ac2c4858b17be0d2402581210b2e1e92025c34300620d2403485a9072a04ac2c5860917e605ba001c031000601a40a88363069204ac304807d098613241a183470056012c40e881302fe026411e815d0242185431c8d7f04e6063c69a85a10b5d02660798b9d10ae165a025c84f13a1000e0188363025601f45f98347005638144578075197e026414c843d0006012c17389ff1ace1b7a03ec03101b604ac0188bf300fa16242c5855117be028418683090a6a1e9417a80f1117102860188349068e04ac03e85830aa2162426484f30986154c399871d00d205441a1854b06c6238c2c58bdf0c122fcc015815f014207fc3d2816f8efa222a0afc09502be05742f1407d825601f4183830b054e339203ec03109ca0354034812b00fa0d2430484c309922fcc1a18347005621fc00985a9112a119c6d3816f02ba048431c8d7f0f1a161c0be835882df0e5443f8609098613245df840f02de068424383e3088e13dc2f141a1891214443bd83d282df13240b7856b06b23164306808d09b616d203ec34700620d240158ce3009a03cc1b1807510fe004c2cb807d1b5a215a095c0310256036e06d871c82570684095802919de00c438e806906921ed463f81a106c604ac5f9834700560ab40a8847b162211d4428447b88f60aac1aa447b88f6028404085e286c7060406a8530855b00c41a481a102560d0c015804d1be603cc03a8cb3016611ec31585e117b605b20d0c307061a0c2c3d282ac825700c427280d503420d2401487b506860d1c095849b09a223844718be30ab20d8c64586110b760c3a095c0310692139406a806903420d1c015887f002616a444a8da702a20d8c23a812b17be0c7c6f785dd0f0e3732095c12b05550d8e3d282af07a22202156c2ad06c50686018834906860d1c0158ce3009a37cc60a80f300ea32cc24d80b310fe165c2f08bdb1b99057656787a482a3035406d815082ab05740aa8114813338140188cbf060e18540d080990649145e23e8c4889e327f4575825d1599056e36c89dc82a3030c44a852081ff03fc4594003805605440ad800289cb1c74018c3490061046e061811a89b3206440d836f06ee28d2224cd75090e2e9221bc9ed02d90f2e08180ff110e090a1b1c3d111690d5637686ca860b10dc1f142db8e660d8214dc2950ed10886135822085270a6c3a4422184b22b32087c9b7081e121c1aa83e281eb1d945b840f18e820b9439b404f94c22c4c57240498b9213da018c347006203c4183804f009223b40738538809301241a180f1060e00c4702879f0d860d7c4b084390f6a185408740e789c213940c787b480df2a443db8992809f03c401884dd11d23814018804906860d8c41e40499186012407880e7015e0a4c03740499186013c43a8a65006213747028af101e20d7c1bf804914060fd438a86710c3a0d0c57c86c3182e03cc55740f18a6603c41a188f1104203c636888c3009e299411080f1060a00c426e834307a20a4458d8063098631641e585530a5a0b6c07a43cb84ce2c1a110c04f15be230411040f1806203c414883d111861374264851709e103c64578e05009e2bc40188adf055e230c41b887509ba10b45328d75160611241f38de10e2a280c33880f104d61a441e58ae70b2a14742e588bc809f0d1c02783430a66230c26c88f10a7335fc3da88ec89b314cc4618031009e358c26c8343104211d4379871f03ae07743618c6d01e62962299cbd50061145e306856918b215242c744d997aa29321b1c6c30f3d043e0268121021d01be41e8030809f0d1c027806f060e00c41b18d7b060a068c0738d5d015e18c44a784e5031d0d8e027806f0546185423a83070062381438f80490b16161c39989b70a6608f64ff874c80df0d1c018836300de022c5da87a5054e0c2c110c8e7118501be1108363016a0a9c027830500de01a42b6803100260d0c361839901e6138411e8c5886c70a9c0278221163601bc034830b0062193428b8011015e11ec70b853909b20d8a29cc64d060a15b4461887509ba16342c584c318b2195413e80ee8a2f19344a7883d18ae0d8c4614221809e0a9c2b6830b0062381428b86130e661d9c1b0822108860d1c27888c28a2f0a9c02780310e3e1ec411083470a2d08861a186c30441))))) (q (q (q (ReplayFast.packedGroup 6 0x21042d98e07018a07bc25281b30016210470384f7027a15e4097880718f6091a062c7630552091450780c50f2a359c23285430b1d04be0dd8289030e201a018c057094a13dc22684f50366002c4208b9f0b66381c01887630552091450780c5096a1194336840f0776111c3b9876b025e1c9a018c5b300ae129427b84f509ba21045cf809f1c0e00c40f286c51976089c25f84f0844f17142b8403180ae129427b81b3001621045cf8e070062309c1238baf18d104f60dd857880630c2c02b84a509ee13d40d9800b173e381c2e287a10061015e09e80568353142c27a8673050e15c40fa413d894613dc285806f05260aa4140830b03ed015e2d9806f05262e3c154805709ee183c2b88c7e80af015c149806f1c0e13dc0d4828104fe0c2c22b85c503ee15c409e83e310ba091c0ff8011020610fc1c8835e80af13dc226829300de0a0413f830b1c0e13dc0d4805709be04f40fb42158fea360209ec30b027a1ae40ff413d842a089a02bc06f013e381c27b8057120a091a02bc29300de0a046138239030204f446e803f0026015c19c80308b6b0ea41d6870a84af095c52e45b389ee16a6228845310a1165e60e821c87470e8c5a84579997615e2149c2930b27164c2cb871b13c5165e131826113dd0a4e14988d9150a09bc4f041b7836e319c131826715110e6e1a0839a8b2b305414d41b798ce06dc53f457f87721c7c3f845798afe15e22c9c26504be099c519459195ae2b8c12b8aca8b1f2e5c512457f8afe281c1308aea8aff098c13489fc8af32b5c571826f13f515ce07f82408627175c18940f181e22a841f589ee8ae30c2c14084da8adb332c34640b981720cf433f456b84e229922b4c3eb07ee2da22b3c1f300050e6605c83988abf289c1388b5e8aa70c241204547884608ac2bf446b87d22bca0b5c46b02d50e5605c85a90729150603980028a7b0c7430c42cb85960b442d182448a730ff4684453588ee36c4313453394d22acc0ea895c80af015c446442188421baa09bc219026e086a211c75d08461d7a298c1d903a224fa290c5a7059d146633f871e8a2315c411d878b185114263fa8d1e82a3054413582531421085e691852f042e227a27ec5d70a3113ce61f821889db0f6c35d442388461d6a272cbb510621a12269c27d1a450fe612a822114b9013e57289fd15d60fe402740f9977e03de38880f701f2211a268c039193912fe42a826f0bd512d61d4866c88f72a5443582a885932b140c0817902d5060e13f82810592060c08a42d784aa27a205ec7990f360b5a05cc0b9017909260918d050491071e0e3841a88d32cac1b689b0887b35dc2498546849309243e042c9822a0b240ff43f1848214bc12180ff071a1982010c57100410fb65d4816c87c714dc42e86ce87a725fc1b68a2a87a3090c330852e8797103c5e4806e849318145c841c78bce17bc2f9857282570f2c1224123824604ac54f826f13d105060e381910b3e06d413b81c7038a212c0c8800d001e05020c2c4e7058e061412443af86e20d9c5ac43a3967a0fb45a6436397d217421acc0830abd0bd607d8468813b027c04e800d102d0bc65ad8b6106d62d9214bc745052e1d5209fc08b027d0ac667e85791aa90a7e3dd891c84631e3c0488702833b1b542c9416f82de06720eec54d0aaa12220d0c32d0016148a0cbc1dd03c624fa0bdc8d1168228e459e40cb82f608c42518197034214541788345064e208406584f70a160ac2118c197034214540bd83271042126417884f717aa142c6be8839083e21e2065cadf01961b8a0d0c8fb02f7065c0bd8b77068a11d40d0851510421cc437183ad053d06860cb817b068a11d419f8b7704622c441e8829b15c2254c56f8a5f09da2ab41d68a7482f7065c193817b0a2a0684193882115c22b641ac83b114aa0dac04f8add088a2fc20bdc197064e0f4417a849f09360d8c1db88210d9605ec2ed8a5486c7065c1938359034a039460080e90f4a02bc365865702f50d6641088b685eb065c19383d10f6a134460a84b516220d2c5708ad9076229541b58be315b90bc628a87a9013d0b7e07f824485770d0439c4273971a05ec1398aea8563107c6be8838853f29944ac81e115bd0a6e49b88890ffe24d214ac0cb0e1e2b7a118c49d1829083e25b896283f30074013892c83b70fcc1fa8a2480c732cc031405580aa31020e1c0451b2906de1368b34832f047c0cb88511b9a1d4c398829f0f6a00a40e181b711123054156849b093a0f340fc81db0eae30cc3f8845306820ecc659835b189e333c31941f9873a0e8c1a583370e95070e0cb88511b9a1cc43a9829f0dc60ebc11881c3182a0ab424c849b07760f343a881db0eae0c040fc87490bae0bc4158872483b71d542a08c7083871cc40cb829f111106de0cb88fa833b1cfc14b8734832f1cc40cb81c30529065e0cb819d023e130c0e1875305ea14ec08f81db099227442a585510e8a1d5c6bf86e30336083c1d781b70e8630740a441c3832e14ec0ce811f03b6070c4e885510ea61d5c6bf86e31b56066c1d781b7029213f446741b78b22169c3a382df183631e20cbc19d0c2a047c0ed84c30992364c42b858f05360d442b3856b0912134c1b182bb05e21d4c3a2874f0e4a0ea40cb8dd50d4e196449881b7195e1d1c3a1823505da1ab215dc7530e8a1d5c3a78d7f0dc6) (ReplayFast.packedGroup 6 0xd146fe8b2f067e2cc40668b29088b104c0228a750a6a017a000c0011a1a2c92130c261101626c2130c08f173e2c94130837708d22ccc25284dd09f1098658c8d9b162a09843638a14886b04fc59540f99bae0114594400191b600041b889b101f22cba211c1ef17ed103e1a38b2482b71b7c2fa815a87a30144627401185b6004429143638c1a13142658362879b10740b6439b873619fa1e5c5df172508b611684ec82ab010c0ea8154800b00142548720876b0c046ac876c80e701cc0874183830604aa1b7ca5d12a22a921abc71f014714c4051428f899e0912068c7930cd618d43478dbd01a10a1626780ca848b000c065423998c2000c072422f800603a207cc16501f1044e2288dc680fb2fb46e64017805a00cc01c803b03460c1c070807d0226185400b85870bf608e200bc0170e61044e00b807d005a00cc0d180e1007200ec3da863106de03d44ca81df0e61005e0898307005a335c00b840b023101f603e84f6822700b46048113045e0c1c66b855b002d08be0198113005a039411782ab068232cc11dc3b702d908e61b780f503be2652117c1a30c2a059c19242279576194455e4225892a125c5a142118a82317a102c117050214ba029c21100a5055600d8bc0828f064c0a340b18162358209cccb10a1e0a12088c7a7044a108a087c4cf002d02be0b180f880fb2edc6454017802e01f407289e71b06043c0d18115015e02c409c83b70222214209cc07d13ce005c0728119076e0d0442d8dcc821f0aa403e80e50f9e163a06fc4e7040902e64d5837715ed01f600b804f82ca20d200bc4cf002e039403e804f01be03944f381a3064a177c1a088d6809f1f3c00bc07d002e07bc27b8c8b18fe0aa4113806e802f02e403e81ef009e322c2d9801701bf163c154404f817201f40f780df021e0a8409c8155011a073c3be87ef033e1e5c0274155867e373a09cc121002f177400b8dcc821f037c05c807d03de0aa46e985dc81bf02e403e81e903de0d1406b80df0682373c15483250bc210bc087813900dd043e1e5845c81730edc64c807d034a0edc42f82d9098e13340f481ef021e02e404b8445112a113c5f8832d0bc6303430282a900de151411c81070fa630e205cc07d099a131c08781a5076e117c0f78813006e02e2087c60f06c502e660683b70f2e048c545837108c901f60f781cf00fa039426783b706820ecc1a280b9021e0a8418e8bc705da0f442e78154821f373c15440b983de01f4072834506820edc26781cf09ee0b1405c856f1b9902e6060810e80fb07bc0e784cf00fa0a8418e8dd301723024176881d048208bc5f685ca845f0edc1a085cf068a2074120815581820b14087c84500ed02e603e8dd3063a0a840f78bed01722f9c2e583d105d6207412240b983d201f4150831d1ba6068c06b80b910e6122c07f40b9868a01f4150831d17da133c0f783b501dd01f626384cd099e07a40f781cf1b3205a403e845f110a31ac15482f302aa0a0411d848901720bcc11d881d051e326c1178357021e05b205cc81d006e135405c828f903e04843be808c82ab0bcc169828f10de17bc6c08cc10b9501f663582a9068a035c06f834100fa025c04a812702a901f61548cb305e601f42e780c1058a1e2403b43b5824221440b4840f08b2116c21a83cd09650b660d280b5076a03a209cc573025604e42d182d905a111962af8a868407080c3668116810f09fc043811484531f0c11487e085bb119416e4609876e2142302c1210fae10bc11487bc8bf71ccc31845f98aee05b22eec77d0245172e3be87be805300a467745b38bc217a42e845b1857215ca298c5310d7d12364ca81df06dd10ee6a88a9086df229c1b742df806a204a16ccd3b1002121c09542c58dea1232122c43b048907fe3ea879105b21f2a002c47d0009021e04382c5105e07fa07fc0ff05bd135e2478db485bf0b7c21dc66109ad022621d808885bb1f2416e878e8b3b35f43f942d7892a29d20a8c15114e60b5c544458f8682373a278ca5109e21dd20acc80302b115e644186b5127a07444a4415982b227120a2c9d7149205145b2436f92ee25cc1b7891e8adf32cc2b744a38b92128a27ac4a109e915c612989f88aa706ec658451989ee172428c4543824232ec18681168a3312d426784f5894613da278c19b0dcd08864fe822114c1135e2a9859c897f135c19244b590da239a251c5cf006110fe57883f51405065e0cb88ba87c7162c62543d394ca2b9c1358a02879f0d240fa42c1920e1172104c2091146020c160433b86760d2a1ddc08511c50e461e98a2686bf102c3ed433985da1c8a15dc187079d092605d86a083cb0b942d841a9898e12220c2c7c304561c32088c1130222004a09ec75904562a5a09ac0910e0d04be0c28116818b048410d8cba80db1c2c11987dc806323ec01885b309ee046422680310b66219470384f7018a1844097806d064a04d40bc8e0718762f5415d8519049104be43282a1074e1a0c5c581751a0a34cc6138009198d040e5d48dcc818b16cc01880c5055204647038dcd1752329c61940c590ca381c27b8b8b1a0a01b47128499108206a461385df02fe301465d8272806300c447d4057848a090c0818c26806313dc018805703de376202bc0311c0e13dc03782930542091412181031902309a018c03100ae129427a81b30016)) (q (ReplayFast.packedGroup 6 0x79c0f782de87c3011c499838717e627ba1dac3e502021aea1c3ca0700e6293c19a8a3d10d20dc40ef8a4b06ee2c4c4c4836b07ca1aec52281019a1610cc2438b2707c235a408042df93e60724512420b866a28f400e82de80e701cc023820b019501ce039886911cd01ce43480730a310e0664586fc866b011c1a28a4b140e0cd407281ff0a26293a19ac3451496011c4998a07019a1b8a199c04500490b7e02389328537063c0654047808e358c4f7404780060d1c51e83491496073c0f58a0713e61e74321861d0c960a6c1a18a3f008e12bc69581b9148a19344fb429b868e28f450381eb13e61e74321864b039e32c414d8a4f05be262466489f7041a0e1c1a18a3e85bf0d1c51e834906e6292a14dc347147a0d241b88a4a841721a41058a4b06920b7a105c20b13e607ac0f4893305362892105c1cf04160cfc1998347147e1a04499829b008e18bc51281ef140e27bc066801b00bd082e51e8335147e011c10586270c860e0449981f1140e1e744f74381839e007402f80cd140d082e2578047039e18743258d2b070e29141058d8113ee06e4503433590d20d0c16fc93305362894087851885370a6c16f433397020cfc5228d2b147d0b7e16f89ef1496073c02c8a07019a1b8c32f80e5092e28f40ffc1ff19490b7e525805903ce281c4f98121019a1b8c072842f19921d0c10689f68537073c24c8345068228f451f801d008a34b4313864b0536079c50389f3095e06e442089f685372edc2c940c9819229d2143cacd15d6094456b42638b22092c1318000845f073c0018918844b17dc2f085ef10c50746059822e838700dc54d4191931a24740ef899e81f30d141a08541018203e40c88ad881f303e41f283410a8203040e881c283ff008c27b41c3962624ec53e81c3150903e62a080d70682030407c83e50682150406081ff044a2b8452f895315b612446da4225818215041a0834503220f940ff8b13127629f426b8a8283ff15040e8c1cf019503e624d81d1039e165407c829b0a96120c2c488f9158a194a0e8c3e5162624ec53e801d008a239402f84770c4e187419a841307fa2a020c8ca7b12ce2ce40ef801b008a29d402f8477044a189c30e833508260ff459f417f821e0aba0aec6110645053e4b7825b12bd008e2a085bd0b9e17140a781910932008c70380cb03ce142c4208b8b050e015a011c1b504ee008a0a7c3810b9e114c22684eb0a82322c396815d03a2133c6b781f51082142c5ea872b1bda36dc0bf814f03fe2b5a0a7c14f0cd907fe6458222829f053c0ff417f8612309c0ba817f05be360a0e8c54103a2043a0aec453089a173c645872d1c0e0e04275854102ba0ccc1488bd51876239c6f68309101e22e41ce83b50cd90e0618183810a8207d41a087d087030c0c199c54101950c8e0d1832286071504130c4b503ab33cc08741d1861633c20c1c303030506560ca874882b3056440841638c2a0a8c6f541558922055207cc4b7053500960ef8a74804707a44734001804603040008b2503a20cfc594402383a20094594400184c229dc0008ab701f22cbc0b1896506e626c424b804303aa008c23288e483a3000455b816312ca010c1308a7703aa006c0118333164a12740e8805f0c4e18a430e86451c1e2cc42018c45170e2ccc5b789b083a3058c4b280f903a22cba199c16312ca03e45978001156e010c1308a7703aa125c1998ad4804b008c19f8025164907460668ad482c7103c0118541004b03e4597836506e62cac5be89b080472854012802312ca0d1c1fa8b24804700941f28a1500462cac0b18b25093a0cb4004800b07d61124598416381f22cbc2c0837106e610cc5998d0f1361008e07c8b2f00460d94592402380022adc021826114ee075450a80f9165e0cfc5948d2b00461a02012cad500022adc1308a7703a200945898b24804b0cfc1308a77142a009407c8b2f00022adc59484af008e2b540e88b13164a0e042488b33068e2594066805f0c4e18743258d2b03722cac0b18ac68703098453b80f9165e2ca456a8001156e07445898b25008e0ccc1a389648667033453a40f995aa000455b826114ee0ccc32180f886670ccc1308a7700020e0455b40f98f3a03e2199c33306922592199c001156e0d14592820d158e11a4599804306d60ccc21a446980022adc23484a9041608346648ac68953000455b826114ee0d14592879d0c860e0632581d1070e0e02234c0f917aa11a20b1c64d011632c466340f9868a2c92000cad504c229dc00089b108b225940ef8163164a03e43238b6f16660d14597836917aa2caa07ccad5000226c422c8965018e098453b81df0c5a03e40b1833f1649058e56a8001136211644b280c704c229dc0ef8bab0c8e18b41b98b2f02c60e061a08b2882c701146eb40018952000456a84c502c62ca2199c26114ee077c00d8491035a29d432380cd0cee2cbc1a28b25162612cc1f28da91429058e022826114ee077c00d8163164a0d1459780cd14ea017c23b84910c4e2ccc30e8b8106660e04595416384c229dc0ef8497175629d432380c10cee027c2598163142913160008341067e2cbc5928371176e2cca000c261000201ba259c26114ee125c6624001800212a64b2845983d6000a000c00116662b5422c8b2504c229dc56a81df162611961f28cf488b3098453b81df0036) (q (ReplayFast.packedGroup 6 0x364033406580f2302422585411b0e360c0598b2700ca026e6db80f480f308e403c845319fd01e61588211012a048c03c81b315f901e615883e3012e336c0c0809b1912048c06a829902ca2b0c4ac8af10166061c03c8109020e2b44501825502d22b9a084ca03003a03b4581810907de3084532871504ca19c456f846309a6010c5574299853205945014299960e09a456f827103aa2fcc53241b388960d72091c3e3016630246db409b87c602cc04b82b10422336c640829919da193423f8b6d05de03ec0d98453170e026c09143e3833e15040744211833e0842158c19f042211443be409181221c920f6c49b057e122200dc01b03d9089e2e284f681930324113410f87c6170c158402587ba0a540128ae112a6297c52a8491067e29d40228ada804b293419f810f004a0b5e4b6896b06ea2472087ca7f131a0dd45414025804a2d1c022810f05ae2d4c2078b56804b12440128045168a0dd44da43dd868a0d04199ca550c660ccc4d9898d16261a641f983f5137626fc44b897c86671eec1ee80c70666125c1bb8ac1168d0f7653d837715050cce5a08b3909220cca121c56901310906120893904850f6e1ee83da82d7113c228855a80cf067c03380dd02d50146028830e88f7046c016803301c111de0fa80ca88d320ec234804704b20002234c25b1411119e1ac8da0819303241b98377157d03264cd837113310046064801081ef032407b41018192040216fc0c905bd046e064811a82ff03240bf435981920d62002c0c900090f4606483d0815f032405741a181920682101c0c9040508160648204810f032404341838192060a09cc0c9027103fe06480fe88cb03242d843c781920f1a230c0c90ae50276064809c825f03240974209819208220b5c0c902d50fc606483f085eb032417a4449819222420abc0c902ad0c16064830485cf032417342db81920b6a025c0c900950d6e064835a81cf0324073444581921c6221dc0c90e6510d606487fa88530324475441f819216ba1c8c0c9103d0b8606482e087030324409430f819220ca028c0c900a10c3606484b88617032429743098192136a183c0c90a4507de06481f685ef032423342bf819210a215ac0c91ab9063e064818e82fb03240be4149819205220a1c0c90285030e06480c2822f032408b411581920452068c267008d02b60cc82330a0602b406889c685672ba44d0837715c90a6e064829a8563032443085bb07c50a1e17c81a884ef03242a082de84eb0324187426381921b3410f82be84270fcc1fa804681370bc421d899104d6084c04d8a368427026c520836b1491026e07d857c8133026c5138345145a0264518821306ce28aa109c09b144e084c4bf80991462098c1ba8a2c84c7026c1a28a268427084c0e1409b813624bc04c8a3106920dc4516409b93fa098c4f18213013228c41b58377145625fc04080350846026c0408bf303ce258465d426393fa077c064809914621a64589837706d60dc451783e512fe28ac0808a2c8497079c60a421393fa026451881210a8224bc12589e304c6289c1bb897f1b36084c18f842f1b6d098e2a0892f04962e7c4f1424b813228c424880c100b2092c19983411451092e0648099146228b4072845f110a0d9c1b88a2b144e13543d58d02821f006c22240998132043c0248cf9052502664bf824b145a02641b98b81144d092e5ea83450721043e06485190a8213dc2e4810f070227f211bc5cf1bb104d609a8724845f098c143421383ce2fca100c2010562084c6b940c9846e0d1411b80c9061a0c1c1a3880f1975032612588b508d203244248871045e231c68d8259116108be43880c904e22122064c871045e092c45a804f105208dc13b82750b16231c24a8347068a20244608043019109d612588991169092e185830719d6107a11bc465046e11dc45c423784ee06d418485f708f6189411b82b504ea11841258435089109d615a827706120c2c45488291162013c15982f708d222d413a8760846f08dc047836d089211845ea88be88f711ec047804f056a0bdc125c46908ee092c458447b846e0c34183847b1159092e12588b488f7112465d446588ca11de183830d1b6d1196232884908ee20a417b891508d2231c13488b488ef08dc0478477115911a60f7886c88cb013c232882908d2231423bc23706da22fc2e785f088d308dc232804f11551196027844908c317b42f285f3060e150a224c541109910d602782f6881f100441641d999ce002c49341b9808a12bc0ec81b880eb150403a401188660adc0084099813228b21c0cc81070213da204c5d30ba9100e01184f687f714b468e432d91be0fec19680090016112207bc16501ee15f21fcc453089614da1f0c40902310bfe17f87808047172401143bb803a07220c6c18d0bf50ed660386a90d66181c28283a90456146a0e5c3290bc507160e5848508fa165c0e242bb9a8e11ea0c4c18905750676184819c85cf126c1734395839e16521c3c4e10da50e16015839486b7067c42742179a4a085a1a7c2d507f1051e0568131069e051c31d868b0d3a0e142eb8460866b0d841dd835a835313340d442df821e0a9a105c4b5048901ce0e7811e808f0cd451e8073149e011c1bb8988808f011c499838713de082c19a8a3d00e6293c247886906e20dac5258a45076a0cac33c862f07c2) (ReplayFast.packedGroup 6 0x12c408f857906360d0404b83f101fe15bc17683b309ee02740834097839e000c299836f04ba096c4ee814301862eec4ce803106ee0894533408d8bd21854131846509c60d0462c80ef0236050c0c486f90ac209241044051801a073c001829b02fa0c6c30a8183023e01cc2c585a71afa0bec0b380ee807f0d14009401580260d142bd8073001a003c0be81cf0006162c003800b002a00fc237831b023e14cc2bc86db07e6014414d82c3022a04b4208842680a32edc25885150f5a041a01fc00b0012001c009800f039e000c006817d023e162c2c3831b00e6185401f80e1012e005c1a289ff00a2098c2148a5b0402368409682ed0f0e1d32028c48b076603fc077403f80260034007817d0a32130c1a284c90012161c0398615007e176c07a810701b900fe0e78003023e0d143d6803e8027003c006817d039e047c23a831b039e000c05180e90b69003e0e780030196073c357800d00e6185418d801305d6014405b8181001e023205bc1cf001a0c6c1e8405183f6250c0284013801a0c6c0e786af00e6185410b8013011b162c0774013839e003418d861500e6004c0a983d08027085c35782fb0282004c0778717189d004e2c2808d0a92153c60e400f8e2e16941878da1038900360068ddf0c2a311c0e780730b16047c0e7800f01be313a007c1cf00060b34299815b196a09b412b400d8c2a0c940ba800d0b4e0b42006c1cf00e6377c08f800d0b1618546238013016e003a009c1cf00e604bc6ef811f0b16185462384e30026250405bc5a502b5004e6ef8615064a05d42f482cf039e047c0018073001a0b342c581a3181a32c405b84b502c22f240e780030a6615ec2bc846b18b2147411f8013002a10f413685ad14cd04be6ef811f0b16185462380df8e2e056a007c0030c2a0a6c32080de801b377c2c38615064a05d4627800d001e0b2c637812f0a4105260ef81e313c101ce0ab814900e6073c0be82a30f5e1e7a0bec1cf0489055e0e7800302ae032a0b2c583087607b20abc1210682130c26480730292073c0c785a109ca1e7a0a4c073039e000c05a81a31b1101ce0ab858702ca068c0398149039e000c30a817d01c203940c68345091905f60e7815702ca18540d183250986161c264800302420a6c0be85a702d20bea0cbca93070e063a0b2c1570546073c001861502420a6c3cf88770b4e0594627820f001a32f20b2c64104360c6c2334161868a0d5a0abc073039e000c30a8d8f064e1c7c1dc8196829305240ab8475039e000c30a8d8f17be0c840bc81210f3e1c7c27b821d035e065a0abc6150292363c19383b88293073c25a413387be13045e441279902315a08ec0391b0a00c408e412383aa07d2084c119033e11ea083c0f5070e230a06ec1170b420b6a068c26501a103661848c7e80fb17042e68c8b0a5a162c677807d055103560f782ae80fb0ff45d4807c815b1cbc14e87268137133c6774057813e00c6604803100ae000c14680ca811b170c2dd811680af30243a48451006202342a88c090446026c02b80d50e16036438f80ad0fc503662288dcd1812088c19b8c9b0ade0aa43e38b6d1b822b2a06ac031011a15442288c090446026c02b84f1063219ac3558c070dc5026e02b8da318121d22046c451099e214203cc1490891012e110834f0ae22772018c03100ae302465d807902ce114c025827309a208ba03cc03100ae302465d804b06aa114c61a823c80cb1bfc4644031806201941cb807908a6012c02b84510e3e06dc61a808d132219cc7038865094a0b22046c0350f6633e44118c3f0b660872032c44b1ab62ed44e5403188a6112c02b8451006218341dc84e5066e026a018c05700ca01e4018808c813711440b64031899e00c2046c06500f217442cc859b035101e6025806518120bbc0b385c702c201e404683cf099e06ec3b1821708d102362298c3500f2173c0b4804b00ca015c604845107722ed42a984cf1ab61d8c31940798b9e05a41778453089632b44e58079186a264203cc05708a2059c2bf804b80ae114403c80d501b20bbc025809b195a171c2df871f011a048410287be8137012c032805708a20ee40f48cb0811b035403c808c8097015c6048cbb01aa01e4228804b0b6a0232025c0d90136302415480571976035403c845101de0a0413f839100960e341dc40d988a6035404d807918121144154806f07f20fb206ac1ef00c9026e267806480f301e403285a902ce0d8a04ac21b19620ee4402407980ae1462032c20b00ca059c1228c090b3a0aba033c0ef04fa0d52032c05700ce019408f80ee80cb019417784510d9e01e41f28b0b04822ea44e84079981202542288c0900ae019416a82ef046a112c04d819901aa198c32e845300f1035618883170e79026e381870b0e021c243328316812b114c3eb407985de1f3416a82350266112c3f2406798122082032cc0900ca1b5c02b882102b5019622984510b3a214202bc07900ca035c04a809708a2114c0ab84fb02da1144604807900ca03740b4816508a6025c04a80d702ae13ec093805700ce162c142406785be0f2c3b7816c80af32042e48cf91c0e015c037406580ca0d1403c406580f2302422880650896114c0b380671b0e2c9c05980b50136320470385c50b7a172443281bf0ada341408b8b8b03aa255413b406780ca059c22980790006)))) (q (q (ReplayFast.packedGroup 6 0xe400b8007001e07d425b81cd00ba003c0e786e3052e0f7414a403b800e00b401c800f002e07d425b81cd00ba0484019800917be0c843f48179043a00ec17d82b90dc60b8414b80b68077003c45281cf05da081c14b847f0049005e00782a1054a073c0908039007600cc004801700ae185c60682ff176e36a41af83e50882320c4e689951626096c4d74017802e36e204ac6fb14760fdc5bc408f801e254a036c05f09ed015e02e8da5001e133c02b81e910a2048410d887705421d5c3aa84cf0e8a09e43a38dcd03fa0a1a02bc0cb1962023c148805d0a32015c1dc805d00da32c438f8121043e02940188095173e1c9430587030462181c0678999132605544eb408f801e07a4308800f05420484047809d06720c2c018805d043632c46128d9b0e3e027c05983e1068a1efa059c3b913210276308812101962422047c121001e18442e681e90c8101760078121085e07a4090800f0d3e10bc066854100ba37bc3b18031024e073c62a84cd004a35b46df80cd0242003c34f805d1bde1d8c2178c55024e15040e784cd004a02f40188c5702f620c422380c280bb150404e80cd0eaa158c3ab85fd001e048421781bd036a315c059869f00ba023c06c8be7073a0a5c13c874701ba1c9417483830e0a1d4a06ec1a306b6067459d40d9819a1d5c02e808f013a1d542b18121001e10bc0de81b501661a7c3b180d906b60e0c6e640d98e921d5c3928797032a0c54333866b0cb218fc13d8171029501760598121001e1a7c5e380e11b0e03943b18749034a1c941ce805d0ea50336267800e819707a4007409d8242003c34f87448127003c00c405581ba2f3200cc09d00320d1c4ac401981b2006456f80550975006602a8a030196036456f80cd01262c1c04e81e7155e0064313861d01c62c0c7078b9a81c7100409940198196079c55780551406036456f80190391032e04e83470196036602a8a03013a380406c409d80aa0274445809d00aa0364501409d9ac6024c583849b013a038c46184790849038e01a809318422c1a04ec05512b210fc5788093160e29940718aaf1116126c2c581b081270154501856b013a00f421180550126280a04ecd6315e225645e686790c5e027455783bb1b362b7a04ec0551406097456881e717ee001c337809384d22b7a02ac05509560274583809312b201545788bcd0cf218bc6908adf07762ff4557409d99ee0152049cd6300ab03b4581805507ce3434578405594ca015456f8267049a097c5838ad115ce126c20583fa80ab34342b380ed0696024c0f4805517ea102c6fb409395e2299438a86790c92125c07e895880ab07a4156809317ea01541c7809d1bed03f600d8aae81db03b41ff8a65160e09b46d48ae681db03f420680ed15e103f629583ff101903b644b81ca81bf03f4295811c81b3299408580d911f9037633c862f07750366532810b07a6096456885cd1bf503361278ad0804715042e7815d00be0a1424c850b00de008c0fb85f90ec5017e037805f019a008c42840cd8946017e00585c50b7a09d424c85c9099e215c41284dd001e017c44040c3823224a41118014811b023438f40bd81f2182205bc0b7193e031c4d6825b131902de0a7893a81471b841198b96813b12dc1738028812f0b3c05e408d970235ac1c9408784d609b40234073874a0aba005c0870a820124130808700e6100c08c808700e62edc0248541050a01bc20184990526089c5db83231902115c42e8e070496324460c800b13ce091c144876312520052043c4f50a320d241424073806213da037c3d517da13dc228809f17aa036427a84cf0b0e0a14007834911fd017e1a380ca80a31fac062403f8682105a00ac015007e286200ac015144601444be836d17aa2872028c015144601444f08073125a27ec0a4801500de288a028c01519f2288a00ac08d03f224b40438a1f06ee25f400a89fb0dca278402886710cf2192c3178341143601145f981cf03ce017c4f880c10372208c4fa408d810e0d2450f403f807e021e04e837f011a25f40438a19012e287419f8a1b068e24b4022849d170e0f9401b839d1a0e1a4c02384130a3e0cc433e861f078a0f2421680ed17ae13841cc409d811a25f40438a19012e287424e8b8701020d74220877c812f021c50c808d12fa0d9c5118d0703fe015c27b408d810e28640468b8106ea288a046c3691439021e04383711445021e1b9897d19f20d9450e84dd176e2a3c149407393f6003c64989e1039e0d1c50c806f962601240ed4051891e0cac00ac01507ca014450c837706d60dc44be8a1d143e04046fa4051808e129c5c3897d06ea00fa00ac53b002a0fa4510832d143a0d9c01fc345143d00561f28a1911a60ddc1b5837112fa28740808a1e8027077c066865e801f1f1400780730e61003e6d580030196000c3e281a30242003c6458dc318ae02cc5e382ab17e6021c0278c4b00dd003e09087c51b8610bc62b80b305060aaa006c073039e000c006800f02fa047c0098015007e028c02880b50ef90146006800f007e073c001817d023e028c03980150b6900fe0e7817d096a0034009803f01ae1eb201fc00f02fa01cc1a28013098603d41c58196802b130c23a85ab0a2a0d145db87ad032e03d2009c00f039e00340be811f00e6162c2c3831b0c2a004c00a803f00a2023410c81cf0006) (q (ReplayFast.packedGroup 6 0xedc0b6883f007e32cc20e83d913ce04a443381cd1056209c0fe889a80eb13bc18087e080bb334c57440539a1a008a016c88517ca0f1a011c02d0032003c0f4805300462dcc277805d00620614114823902d20c7a02ec019001e00b40f5897500ba272411c80c70dc5017602e801900462dcc007802d03d2027c6f78cd280bb014c6db80188047014c00c800f005a07a427b8023046e32ea029c075003204840bc821d00ba00b400781eb12ea07a459e81e715221b8c06389c900a6099451b4075805a006400781bb03d22cf400c800f01ba2f2c14b402d8032003c090807f152202040428cb10436087c0bc81870176020c03a811d00422dd40168de304e228da03aca9100322cf41328a37000e01d41268b1e810b0064007807f1b7202062a08123004207d203fc1f1093e020403f884116e502064ba849f157600640908ac90436083460c8019139208e40c5407f83ce13ac4058215132100961ca802480bf0a743bf400b80be002c3dc405f80be17c203ec01507d60fdc5aa407581f61bfc1ac84f280df084c5ba83f7146d01b66ef806d02c60a9407f873080db00846ef406b88421bc2028c01d091e34c2025c17b01022932020c0bf07350086020849b0b1606c4035806d0c220144226854d00de322c30083b902ea05dc0bc833d073601d4613804b03de076401082aa809701bc028806d00d6162c020844d191618040bb83411b9a012c689841880eb30dc09f8509058e09d2025cdcd0ade03b40254041800601ac028806d089a01bc2c5849b00fa322c300807502ea010461381ef054233ec20585b502a101f624d858b0362000c035805100da1534037811d191618040bc88e100ea01042638c371b72178a03ac40700a101b602884070b16314403680750682235203ac06f1bf6162c24d81b100ea04fc54a806d023a178c4c880571a7501d6035858b00de3144293852b093606c4001806d00a204dc6e686f905f21a8c1a0845f01f901b6035806f181901462c5855b0b16126c2ae806b0c2201bc2c5852b0a4e014425f816c80d7162c24d806b198601b403a807d00fe121c15782a902020fb40bb8c9680ff01ac6f4407d8b16126c035882c80eb162c035855a80db01ac2c5855b0b1601ac03e80db093601d40d883b719860354037806d055e0aa404d81190166012c051809904661bda03ec58b189901d61a0806b0b1630c40b64071876e3732035c07100d6126c2c581b100ea0aa415d81ab18d6373203ac0710936162c0d8806b0ace117c1db8df91b9901c606e807100de01b42c5811d013e373420382b3118603d422683b101122a4c6fd809680e3162c6e882a880df1734036858b0936156417e852b0a4e01bc35185ab1b9901be24d858b0ab214a403682fd063a149c08b812100de01c41dc80e280e3126c2c585590a5201b417e831d0a4e045c090851700de027c08e8475021e0d140f4810680df01b42c5849b0a82043c0f4806f06820ecc1db85cd0ab2156c17e853d057e1be421a831b05422f1c24580b1103a15d2037c10f098e15042c5849b00da221422f85cd019e156417d82fd0a4e0b4c18d831d17ce080a036c58b02d601b40f484c70062156c203806f02d214f4170811d0242041a037c49b0b1601b40188d470ab6102c2ac85270a7207bc0b58dcd11aa1a8c1a0877d02a101b62c580290b16114c625406b80fa37ea034c03108ad01466c58c0c809b173460940338092014449d808f039e25b4026834512ce1eec1b5891d12d2376c0194051809225b44a9851312d60d143dd8915123901364b5896d05ae0dc46838966807705645eb8102807317fc1d5402b82321b8400a40038a820d1c01c8349007600ac00181f3099e11d46c8808100fe03141118880805700ac02681eb00e900ee001803906920d0c01d8541068e07ac23a88c3018a23bc65d403b80de00e6034803b000607cc01c8169184500ee22c80690a8200ac1a4803b00a20062034c003099e150427a83490076000c00c81f303d615041a3899100d225845268547098204f2034c9910a82021404582191b7100ee1a48541068e1c7c1a186c301e6159c01d806d00d6032403886f303a6358c03440718a820d2438f834300d600ec1a38071099e230c0928121073101ae0938c7e80770d242a0871f0686000c035803a80db01b4526412788fe121c26e815e805b00b443e408d867e0d14085806f011904760858518823715040bf411588820b641ae410b814a042c2c584a082170c0c052c02309ed0006234800104ce0292081c2f1075e2d8c1b28b5c820307a4266886a80431ed401040ff801a0a9a07ec71f1b720062076c0571b71038e38f801881bf0b8c39240dd802e3692016c4df005903661d081468167121c05940cf8b9a351a065c49f0495030e253840e817b101406f40b787ca08b2059c4810a210296128826913bd00060238001049e11a204ec88f08d900ee3d98384806700cc58940398a82027a019c3f5002900b62748990800f001c6d28007002f01746db40078242001c0198017064e00e400b802d18460462016c121000e00cc00b8327005a18440b3845d00730ffc081402d8242001c019800f005a00e400b81f503760c9c5ef8d8f02ee00ec08b85770a8d00ee2f3884305ea0a2a019c615164633a41a882bd05e9001e00784cf0076184427b8033005a) (ReplayFast.packedGroup 6 0x1141978a05097a189c30e801b0a4a2f142568ab103ce032c031873a80372814570841108262c240288ae1140a10041ef824f15a5005e57a801714ce125c00d8a05198a19e43248a67092e00740d6827103c22c340108ae0803700d4586801b1bb603dc2f1401b806a2c3457a801714ce125c07a801f0e2a19e4324864f15d2094c00d825f15a62ac465b8ae0806b2bd400b8a67179a0fcc338861d0d22099c570804f1352230c07a826d15d2059c01a8b090a3e0d0457d88cd008a104c0f48331078a039c34a403587fe015200bc6c7002d007e1f983e7161a225c5844017940a2bd41fa801f0032230c0e58035183e01643a6844f0752005a00fc01f140a0184025401f940a2bd41fa803f003e012e025834115f5007e5028af509262c341a08afb00be26a400f83fd1611018657a8a0507ea124c586805906822bec02f89a9003e2c241fe874c80bf2bd42498915161901661d680188097011457a801d07ea0cac33c862f00c2073c33a869b065e01646cd8ae103922ac425b80cb069615ec215846f000e2fcc07a8389009601461348b0c800b0afc002806b1b09004e02f876c801726340058051068a009c04689bd0922004c4cf400b801629341a0806503220cca032c05900c900ce001803280cb0d240194051868e00ce028896b00660d144b340518066259c046896d073a0d9c16b806512d100ce019802b12d900ce02880331bb60dac4b44051865201c2019c32900e200cc01a836b00a225a2019c015127600cc138896e80e313ac14f406d88a2010a035c06700561672033c021051d017601084768083143c0204033804200ca025c58902c90006025800080570174267820a8003000401540658002070a02ec00109e90156000813480a700042da402d800200b2028c0011535012e0008712809300043d640438002027a01fc0010dd100be00086e2802f00043774007877200060258001033e001a000c02f0a8201fc0178043055e01240178043001e00fc08e801700021e5c02e4001805e0474000805100e6330403d843880a337142d94049800215040178043054e221401f82f305fa167c3068073002e04e42838565013a3162003c0070a82000402440438086005e00b804b800211d428a802f0042046a017c0010a8200fc017804b00a22bb426a834a805f014419b828f005e3732028c02f002d012e0cf8245005e001c3f7877c8093117c44282b50ef9010e05a854100022f3a01bc729021a1de2017c54100020394405802f00920cfc2678042805f00045ed85e11bca177c0d2803f005e150422f88a1083a00dc67f833a806f00040d2803f0a82113c1c080370675012601781a50a82000444281d1060900be2a08476805b01ac37440178efa001e00080070a8201fc04940078002006401785410002003c00b80e508be068c18f8d8f1afe217c17b85df101600b426680070516033c082402f80021504072880b000229fc0178491092a2d3c0248b50805f1504000896b14fe00bc0e780c10cbd010e19382230a8206940008be5064e00fc052817b009603a416c88b7022a18c42db8bf10a1a121c1cf84430866155c1d1402f8002024a013c0271372047402881cf005d009e01389930086099c4ec4051801e269a021c0031246010c024802e8087009c4c981e100cd00be029802713262c4c34c83f307ea273c4ea89d9112e2612002cc950009009e6cd87f900a226144dc849f133201544ec801903ae009c0178922804f014c1fa8027008612f431786790656123c02489d680ab014c4dc899900aa0192028c9b91ac6248c029806d13b2321c05e899913aa01241dd83e700a2275a036cd631246014c02a8bfd1331019e01089b880cb358c491405380ce264c029898500ca09c44ec4067973e2722032c9c9173e014c4c28993004209944dc4007800e0192023c3eb07d2011a01fc54100020392014c4fd08e100061db8753007e00c40008029073a037c61e400180021d2201fc00101ba00040338223007e15041424067807e042c5708001076e0e7403a80ea807f0ecc01f80010a82366c010858700fe163426184c905be003c03680e7031a11145f181971b0e1694033406d8002042c1a280f51b32013c0ad403f852200041db839d19a600a43ab803f0fce0c043ef403f8e920794172831280530374000c1a300022dec00680011afe00840858cd700522fcc03680af01ae068c5bd8169007e0ce4007846101dd00fe0008cd7068a35fc010810b00522fcc162806d015e035c1a081a316f60edc2a080c1058204ac22e83e500ed00a6014800119ae003a014c0011afe068c2a080e10c2a161c0c6810b068a03d2000c1a30a8200fc3da83410002279c0708bc70c6201c41558d8f0bbe1074014407183461504000803f178e1ed40708631068232cc014c10b068a0edc08880f4800300fc1a08001005232cc038402997e60aac0b780f8800300fc1a080290102035c5f98109047632cc2b782ab0001020601f8341076e15044f38437076e363c2ef83cc807f150401f807f8042075201fc3411b1e177c01f841700e100fe01f8d8f0bbe0d0403f8cd100e101fe6c785df1bde0c7c0d1810b068a0edc2a0845b05d605a436789e701c20a2c59382970c6500fe03f8def1b1e177c1db816d007e0f5c22a407f8a8206a46c785e10bbe37bc18f8341098e))) (q (ReplayFast.packedGroup 5 0x260008756800b00141a986870cf6188c338862107820caa002c3c30ce20cac1df83bd0c35000e0d3861717be0a94007811d0002003400b400182260014005800300ce173400080988007004c002800900060d14015844d0c1e1aec008806d09b1004e004800500060d14015844308e6113430784510bce17bc03c86bb083e0c1c593881d09b1002e004800500060d14015844308e6113430780210d76002c2f783cb083e012459384d88017110c001834500120084002802b0c1e002c1a285d10b320d0405b400b80920e4400c84d8801311343a6400588a21134494400188a21134609800100060ec422180050f060054056801305c603643fb400588a21134609800100060ec42218005002a02b400980d9053a1dca002c451089a304c000800307622e5c14e8669006d000e3078451089a2e8c08c8177000630d40028067192a129c06185cd0aba071c296802d075a0542002c44d0e9a001422680030c1e2e8c0bb84510232110c00485ef0016106c023802d075a0284523400b8dba0f6a004c44d0006183c2218009093a0682004c005089a114408c847500122ea43b182a900f900262268003186a114408c80f1000a11d4068807d055200b4043824307220a041d68d64800b000c066800a80071134228802b0006010c08c874d10b2025403783f307ee0dd44c040038056000c03689908007001422385c10012000c2dc80790242007a002c067000a325422984070816002400185cd0b92010c3928053004e008c1bb8144800b0024002855500d1001600480030b721704034854d000a0772004c0030b9a1724033844d088611444188021009a32546ab8361184e00244a282dd0075001618683348007006c002800300b900160128005000d009600d8cb1006217342e4806700862e7c0108dd9044636dc52a401b8b9a172400d84530aaa010c1a48067019600840128dd90445006e00c80670b82112200cc38900320ada002c5c10b9a113423987ed00090066221800680170074686834500320dd4022897b007a262c132800b0042006a01ecd0d12f600f42118945133e09a44d54045973e01246838d0d02b5006e138801a807f334c00b400d85460a9400687a2806b1d0c1da802e803f014c00c401d8056005a00dc01d15ee007c0ad8355023a005c1bb801a803f047c6b1801d03de079c43385eb093e02e45e98016803b2e7c0ad835514d2047400e834500320dd400dc0491355005e00b800312b5005e00b8d0d0036366c5338021161a09c4502401d940a006c01082711619006e001895b002e006c19f8afa80372814570801b04ca299a00dc00312b6005c69b800312b6) (q (ReplayFast.packedGroup 4 0x13bc0048752800300143a4875300160004301802f000e02442208c0d0e4a1d5c3a882d5032604ea005c0010eae1d3400084f70af600bc0038091008614fc4ed87db1819001e0028753000213dc3ab84ef002e00043ab802f045603740078c0d1a4e1d0c1d382eb0eaa22743a24005805e11bc0038005006a002c06380dd00ae003c69383a7052e00ca005c02b001600fa002c007005e066c1d6800b0eae13bc63c87d90d4e1a943a186970cb21a241be837b069a00341bf8685065e0cdc3a78011007200a46548173014e02a424985d90a0213fc20a80d300b60012008c0dd001e32c42a98d27036a1d1414b8cd8801b00bc1d6819b00161d5c63c86a90d66181c3a585030381002e018800788de00bc1d680910016001c27787570e4a1d4446586a50c7a00342238850801b1c94223806b05aa24a40a6400788de00bc1d680430122009c00386370e4a1d0c46586a50d120dec1a6804080171c940178c070d4a1a2431e809101560eb430381310d7a354c16a800b09de1d5c3a1806b0eaa00441a6800d06f10046237802f075a010c0488027000e1a1419b8dca801b04c460386a70d92181c1d6836b08621b041378408801700bc0488c070d4a181c1d681310d1202ac021846f00560df41bd8329069a1b04319874300ae005a001c0030ea9) (ReplayFast.packedGroup 1 0x28001000e1d4c0018748800f001c004802e8003001c0178001001308cc00e4007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21395 : (runProg 6 (evenMask 217) (s21395,get4 s21395 0) p21395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h76 h86 h88 h90 h100 h102 h108 h110 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4057 u12 12) u22 22) u76 76) u86 86)
  have u81 := (R (R (R (R Z4058 u12 12) u22 22) u76 76) u86 86)
  have u33 := (R (R (R (R Z4059 u12 12) u22 22) u76 76) u86 86)
  have u97 := (R (R (R (R Z4060 u12 12) u22 22) u76 76) u86 86)
  have u26 := (R (R (R (R (R Z4938 u12 12) u22 22) u76 76) u86 86) u90 90)
  have u56 := (R (R (R (R (R Z4949 u12 12) u22 22) u76 76) u86 86) u120 120)
  have good : Claims4 f s21395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5960,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z7087 u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2170,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z227 65),Z6194,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,Z7232,Z1371,Z1371⟩,(R u113 Z2527 113),Z3651⟩,⟨⟨(R u65 Z447 65),Z6536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7545 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 (R u56 Z2811 56) 63),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),Z6891,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1978,Z7832,Z1978,Z1978⟩,(R Z3093 u52 52),(R (R Z5038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,Z7112,Z1187,Z1187⟩,(R u44 Z2245 44),Z3325⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6260,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1425,Z7282,Z1425,Z1425⟩,(R u113 Z2572 113),Z3739⟩,⟨⟨(R u15 Z531 15),Z6723,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1654 u88 88),Z7591,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2921 49),Z4883⟩,⟨⟨(R u79 Z787 79),(R Z6948 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u38 Z2034 38),(R u127 Z3162 127),(R (R Z5195 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,Z6102,Z88,Z88⟩,⟨(R (R Z1282 u81 81) u90 90),Z7145,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u110 Z2375 110),Z3458⟩,⟨⟨Z353,(R Z6374 u88 88),Z353,Z353⟩,⟨Z1482,Z7382,Z1482,Z1482⟩,(R u113 Z2636 113),Z3832⟩,⟨⟨Z669,Z6762,Z669,Z669⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7650,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u26 Z2978 26),(R (R Z4936 u12 12) u76 76)⟩,⟨⟨Z960,Z6982,Z960,Z960⟩,Z2093,(R u110 Z3215 110),(R (R Z5325 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z6140,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u26 Z1300 26),(R Z7204 u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3613⟩,⟨⟨(R Z400 u88 88),Z6454,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1510,(R Z7510 u88 88),Z1510,Z1510⟩,(R u113 Z2738 113),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u110 Z713 110),Z6808,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7705,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R Z3017 u90 90),(R (R Z4979 u12 12) u76 76)⟩,⟨⟨Z984,Z7041,Z984,Z984⟩,(R Z2134 u97 97),(R u127 Z3250 127),(R (R Z5372 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5974 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u81 81),Z7095,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u110 Z2180 110),(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨(R u65 Z238 65),Z6204,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,Z7241,Z1388,Z1388⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3672⟩,⟨⟨Z455,Z6562,Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7555 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2847 127),(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u79 Z752 79),Z6900,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2006,(R u116 Z3108 116),(R (R Z5052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6046 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1191 56),Z7119,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u44 (R (R Z2266 u12 12) u36 36) 44),Z3352⟩,⟨⟨(R u15 Z305 15),(R Z6294 u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7309 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u113 Z2576 113),Z3761⟩,⟨⟨(R u79 Z556 79),Z6732,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z7604,Z1712,Z1712⟩,(R u113 Z2943 113),(R (R Z4913 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z6957 u88 88),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u56 (R u38 Z2044 38) 56),(R u127 Z3166 127),(R (R Z5204 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6114 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1287 u81 81),Z7156,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u110 Z2381 110),Z3496⟩,⟨⟨Z366,(R Z6400 u88 88),Z366,Z366⟩,⟨Z1492,Z7446,Z1492,Z1492⟩,(R u116 (R u100 Z2687 100) 116),Z3860⟩,⟨⟨(R Z694 u46 46),Z6769,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7660,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2992,(R (R (R (R Z4941 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R Z966 u81 81),Z6994,(R Z966 u81 81),(R Z966 u81 81)⟩,(R Z2107 u33 33),(R u110 Z3220 110),(R (R Z5352 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6166,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u26 Z1304 26),(R Z7214 u88 88),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3617⟩,⟨⟨(R Z404 u88 88),Z6464,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1519 26),(R Z7520 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2745 113),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u110 Z717 110),Z6821,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u38 Z1928 38),Z7722,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u127 Z3049 127),(R (R Z4989 u12 12) u76 76)⟩,⟨⟨(R u116 Z1005 116),Z7046,(R u116 Z1005 116),(R u116 Z1005 116)⟩,(R u44 Z2139 44),(R u127 Z3254 127),(R (R Z5414 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5982,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z7100,Z1167,Z1167⟩,Z2189,(R u127 Z3294 127)⟩,⟨⟨(R u38 Z262 38),Z6230,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1394,Z7250,Z1394,Z1394⟩,(R u49 Z2548 49),Z3697⟩,⟨⟨Z492,Z6628,Z492,Z492⟩,⟨Z1627,Z7568,Z1627,Z1627⟩,(R Z2855 u120 120),Z4802⟩,⟨⟨(R u79 Z757 79),Z6909,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2019,Z3124,(R (R Z5080 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6054,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1201 56),Z7126,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R Z2319 u46 46),Z3375⟩,⟨⟨(R u79 Z331 79),(R Z6350 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1447,(R Z7318 u88 88),Z1447,Z1447⟩,(R u116 (R u113 Z2621 113) 116),Z3765⟩,⟨⟨(R u15 Z622 15),Z6740,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1787 u33 33) u36 36),Z7622,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u113 Z2953 113),(R (R (R (R Z4921 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R (R Z914 u81 81) u90 90),Z6970,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,(R u100 Z2061 100),Z3199,Z5264⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6122,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1292 26),(R Z7174 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u110 Z2390 110),Z3524⟩,⟨⟨Z377,Z6408,Z377,Z377⟩,⟨Z1497,(R Z7494 u88 88),Z1497,Z1497⟩,(R (R u116 Z2695 116) u120 120),Z3874⟩,⟨⟨Z702,(R Z6793 u88 88),Z702,Z702⟩,⟨Z1886,Z7672,Z1886,Z1886⟩,Z3003,(R (R (R (R Z4947 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z971,Z7014,Z971,Z971⟩,Z2113,Z3225,(R (R Z5361 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z6178 u88 88),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1308 26),Z7218,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2478 u46 46),Z3632⟩,⟨⟨(R u1 Z415 1),Z6490,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1542,(R Z7524 u88 88),Z1542,Z1542⟩,(R (R Z2800 u102 102) u120 120),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u15 Z731 15),Z6837,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1936 38),Z7747,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u127 Z3057 127),(R (R Z5006 u12 12) u76 76)⟩,⟨⟨(R u116 Z1012 116),Z7056,(R u116 Z1012 116),(R u116 Z1012 116)⟩,Z2146,(R u127 Z3258 127),Z5460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5996,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),Z7108,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2237 u108 108),(R Z3316 u120 120)⟩,⟨⟨(R Z294 u86 86),Z6246,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1399,Z7265,Z1399,Z1399⟩,(R u116 (R u113 Z2568 113) 116),Z3726⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z6711,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1631,Z7587,Z1631,Z1631⟩,(R u56 Z2883 56),Z4853⟩,⟨⟨(R u15 Z766 15),Z6925,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2028,(R u127 Z3151 127),Z5127⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6068,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1273,Z7131,Z1273,Z1273⟩,(R u110 Z2329 110),Z3420⟩,⟨⟨(R u79 Z341 79),(R Z6358 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1478,Z7336,Z1478,Z1478⟩,(R u113 Z2632 113),Z3828⟩,⟨⟨(R u79 Z647 79),Z6751,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1800 100),Z7643,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2961,(R (R Z4930 u12 12) u76 76)⟩,⟨⟨(R Z940 u17 17),Z6975,(R Z940 u17 17),(R Z940 u17 17)⟩,(R (R Z2080 u102 102) u120 120),(R u110 Z3209 110),(R (R Z5316 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,Z6130,Z141,Z141⟩,⟨(R u26 Z1296 26),Z7186,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u110 Z2397 110),Z3575⟩,⟨⟨Z386,Z6428,Z386,Z386⟩,⟨Z1503,(R Z7502 u88 88),Z1503,Z1503⟩,(R u113 Z2727 113),Z3879⟩,⟨⟨(R u110 Z707 110),(R Z6799 u88 88),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1917,Z7689,Z1917,Z1917⟩,(R Z3013 u90 90),(R (R Z4953 u12 12) u76 76)⟩,⟨⟨Z976,Z7021,Z976,Z976⟩,Z2122,(R u63 Z3241 63),(R (R Z5367 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,Z7227,Z1364,Z1364⟩,(R u49 Z2515 49),Z3641⟩,⟨⟨(R u65 Z437 65),Z6500,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1550 u86 86),(R Z7532 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R (R Z2804 u86 86) u102 102),(R (R Z4768 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),Z6861,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u38 Z1946 38) u46 46),Z7768,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,Z3068,(R (R Z5029 u12 12) u76 76)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z7082 u88 88),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2156,(R u127 Z3263 127),Z5817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5962,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z7088 u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2171,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R u65 Z232 65),Z6196,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,Z7236,Z1375,Z1375⟩,(R u113 Z2530 113),Z3661⟩,⟨⟨(R u65 Z449 65),Z6538,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7546 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 (R u56 Z2814 56) 63),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u79 Z749 79),Z6893,(R u79 Z749 79),(R u79 Z749 79)⟩,Z1998,(R u116 Z3099 116),(R (R Z5040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6032,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1188,Z7116,Z1188,Z1188⟩,(R u44 Z2248 44),Z3326⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6272,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1427,Z7292,Z1427,Z1427⟩,(R u113 Z2573 113),Z3756⟩,⟨⟨(R u79 Z550 79),Z6724,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1655,Z7595,Z1655,Z1655⟩,(R u49 Z2929 49),Z4893⟩,⟨⟨(R u79 Z792 79),(R Z6949 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u56 Z2038 56),(R u127 Z3163 127),(R (R Z5196 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7150,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u110 Z2377 110),Z3488⟩,⟨⟨Z359,(R Z6380 u88 88),Z359,Z359⟩,⟨Z1483,(R Z7404 u88 88),Z1483,Z1483⟩,(R u116 (R u100 Z2681 100) 116),Z3848⟩,⟨⟨Z671,Z6763,Z671,Z671⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7651,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u26 Z2981 26),(R (R (R (R Z4937 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z961,Z6985,Z961,Z961⟩,Z2102,Z3216,(R (R Z5326 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z6144,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u26 Z1301 26),(R Z7205 u88 88),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u63 (R u15 Z2420 15) 63),Z3614⟩,⟨⟨Z401,Z6456,Z401,Z401⟩,⟨(R u26 Z1512 26),(R Z7511 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2739 113),(R (R (R (R Z4735 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z714,Z6811,Z714,Z714⟩,⟨(R Z1923 u97 97),Z7710,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3025 63),(R (R Z4980 u12 12) u76 76)⟩,⟨⟨Z987,Z7042,Z987,Z987⟩,(R Z2135 u97 97),(R u127 Z3251 127),(R (R Z5393 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5976 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z7096,Z1129,Z1129⟩,(R u110 Z2181 110),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z239 65),Z6208,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,Z7246,Z1390,Z1390⟩,Z2541,Z3680⟩,⟨⟨Z459,Z6566,Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7556 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2849 127),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z6903 u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2007,(R u116 Z3112 116),(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6048 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1192 56),Z7120,(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u44 (R (R Z2268 u12 12) u36 36) 44),Z3353⟩,⟨⟨(R u15 Z308 15),(R Z6296 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z7310 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2577 113),Z3762⟩,⟨⟨(R u79 Z557 79),Z6735,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1736 u33 33) u36 36),Z7611,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u113 Z2946 113),(R (R Z4915 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6958 u88 88),Z864,Z864⟩,(R u38 Z2045 38),Z3190,(R (R Z5206 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6116 u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1289 26),Z7157,(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R u110 Z2384 110),Z3498⟩,⟨⟨Z369,Z6402,Z369,Z369⟩,⟨Z1494,(R Z7489 u88 88),Z1494,Z1494⟩,(R u116 Z2688 116),Z3861⟩,⟨⟨(R Z695 u46 46),Z6772,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R u100 Z1866 100) u108 108),Z7665,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2994,(R (R (R (R Z4944 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R Z967 u81 81),Z6999,(R Z967 u81 81),(R Z967 u81 81)⟩,(R Z2108 u33 33),Z3221,(R (R Z5355 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6168,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u26 Z1305 26),Z7215,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3618⟩,⟨⟨(R Z405 u88 88),Z6468,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1529,(R Z7521 u88 88),Z1529,Z1529⟩,Z2753,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z718,Z6822,Z718,Z718⟩,⟨(R u38 Z1930 38),Z7732,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3050 127),(R (R Z4991 u12 12) u76 76)⟩,⟨⟨(R u116 Z1006 116),Z7047,(R u116 Z1006 116),(R u116 Z1006 116)⟩,(R u44 Z2140 44),(R u127 Z3255 127),(R (R Z5417 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5984,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1168,Z7101,Z1168,Z1168⟩,(R u44 Z2191 44),(R u127 Z3296 127)⟩,⟨⟨(R Z268 u22 22),Z6232,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1395 26),Z7255,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u49 Z2549 49),Z3703⟩,⟨⟨Z503,Z6652,Z503,Z503⟩,⟨Z1628,Z7571,Z1628,Z1628⟩,(R u56 Z2875 56),Z4827⟩,⟨⟨(R u15 Z760 15),Z6910,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2024,(R u63 Z3127 63),(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1202 56),Z7127,(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u110 Z2326 110),Z3395⟩,⟨⟨(R u79 Z334 79),(R Z6352 u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1452,(R Z7319 u88 88),Z1452,Z1452⟩,(R u116 (R u113 Z2622 113) 116),Z3773⟩,⟨⟨(R u15 Z634 15),Z6747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7632,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u113 Z2955 113),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z6972,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,(R u100 Z2063 100),(R Z3200 u46 46),Z5292⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6124,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1293 26),Z7176,(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R u110 Z2393 110),Z3536⟩,⟨⟨Z379,Z6410,Z379,Z379⟩,⟨Z1499,(R Z7499 u88 88),Z1499,Z1499⟩,Z2700,Z3875⟩,⟨⟨Z703,(R Z6794 u88 88),Z703,Z703⟩,⟨(R Z1897 u33 33),Z7676,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z3005,(R (R (R (R Z4948 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z972,Z7015,Z972,Z972⟩,Z2115,(R u63 Z3232 63),(R (R Z5362 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z6180 u88 88),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1310 26),Z7220,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u110 Z2495 110),Z3633⟩,⟨⟨(R u1 Z424 1),Z6492,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7525 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R (R Z2801 u86 86) u120 120),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u15 Z735 15),Z6840,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1937 38),Z7752,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3061 127),(R (R Z5007 u12 12) u76 76)⟩,⟨⟨(R u116 Z1016 116),Z7067,(R u116 Z1016 116),(R u116 Z1016 116)⟩,(R u44 Z2150 44),(R u127 Z3259 127),Z5462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1177 u88 88),Z7109,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2238 u108 108),Z3317⟩,⟨⟨(R Z295 u102 102),Z6248,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1405 26),Z7270,(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R u116 (R u113 Z2569 113) 116),Z3729⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6712,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1644,Z7588,Z1644,Z1644⟩,(R u56 (R Z2884 u52 52) 56),Z4855⟩,⟨⟨(R u15 Z767 15),Z6930,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2029,(R u127 Z3152 127),Z5137⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,Z7135,Z1274,Z1274⟩,(R u110 Z2330 110),Z3451⟩,⟨⟨(R u79 Z343 79),(R Z6360 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1479,Z7355,Z1479,Z1479⟩,(R u113 Z2633 113),Z3829⟩,⟨⟨(R u79 Z648 79),Z6752,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1817 u97 97),Z7644,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2965,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨Z948,Z6976,Z948,Z948⟩,Z2083,Z3210,(R (R Z5319 u22 22) u86 86)⟩⟩,⟨⟨⟨Z153,Z6132,Z153,Z153⟩,⟨(R u26 Z1297 26),Z7200,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u110 (R Z2398 u102 102) 110),Z3578⟩,⟨⟨Z390,Z6446,Z390,Z390⟩,⟨Z1504,(R Z7503 u88 88),Z1504,Z1504⟩,(R u113 Z2731 113),Z3881⟩,⟨⟨Z708,(R Z6804 u88 88),Z708,Z708⟩,⟨(R (R Z1918 u97 97) u102 102),Z7690,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R Z3014 u90 90),(R (R Z4960 u12 12) u76 76)⟩,⟨⟨Z978,Z7036,Z978,Z978⟩,(R Z2130 u97 97),(R u63 Z3247 63),(R (R Z5368 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1366,Z7228,Z1366,Z1366⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3642⟩,⟨⟨(R u65 Z440 65),Z6508,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7537 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z4778⟩,⟨⟨(R u79 Z745 79),(R Z6887 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u38 Z1948 38) u46 46),Z7801,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z3071,(R (R Z5030 u12 12) u76 76)⟩,⟨⟨Z1063,(R Z7083 u88 88),Z1063,Z1063⟩,(R u110 Z2167 110),(R u63 Z3265 63),Z5839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5964,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z7093 u88 88),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2172,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z233 65),Z6198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,Z7237,Z1376,Z1376⟩,(R u113 Z2531 113),Z3668⟩,⟨⟨(R u65 Z450 65),Z6546,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7550 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 (R u56 Z2815 56) 63),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),Z6894,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2001,Z3101,(R (R Z5043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6034,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u56 Z1189 56),Z7117,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u44 Z2254 44),Z3327⟩,⟨⟨Z300,Z6290,Z300,Z300⟩,⟨Z1438,(R Z7307 u88 88),Z1438,Z1438⟩,(R u113 Z2574 113),Z3759⟩,⟨⟨(R u79 Z551 79),Z6729,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1656 u88 88),Z7596,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u49 Z2932 49),(R (R (R (R Z4905 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z793 79),(R Z6951 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2039,(R u127 Z3164 127),(R (R Z5197 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6106,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7151,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u110 Z2378 110),Z3489⟩,⟨⟨Z360,(R Z6394 u88 88),Z360,Z360⟩,⟨Z1490,Z7413,Z1490,Z1490⟩,(R u116 Z2682 116),Z3854⟩,⟨⟨Z688,(R Z6765 u88 88),Z688,Z688⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7653,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u26 Z2984 26),(R (R (R (R Z4939 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R Z964 u81 81),Z6990,(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2104 u33 33),(R u110 Z3217 110),(R (R Z5341 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z6146,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u26 Z1302 26),(R Z7208 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u63 (R u15 Z2421 15) 63),Z3615⟩,⟨⟨(R Z402 u88 88),Z6458,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1513 26),(R Z7512 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2743 113),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u110 Z715 110),Z6817,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u38 Z1925 38),Z7716,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u63 Z3037 63),(R (R Z4985 u12 12) u76 76)⟩,⟨⟨Z998,Z7043,Z998,Z998⟩,Z2136,(R u127 Z3252 127),(R (R Z5398 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5978,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z7097,Z1130,Z1130⟩,Z2182,(R u127 Z3291 127)⟩,⟨⟨Z244,Z6212,Z244,Z244⟩,⟨Z1392,Z7247,Z1392,Z1392⟩,(R u49 Z2546 49),Z3684⟩,⟨⟨(R u26 Z478 26),Z6568,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7566 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2850 127),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u79 Z754 79),Z6905,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2013,(R u116 Z3115 116),(R (R Z5076 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6050,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,Z7121,Z1199,Z1199⟩,Z2295,Z3357⟩,⟨⟨(R u15 Z309 15),Z6304,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1445 u76 76),(R Z7311 u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,Z2594,Z3763⟩,⟨⟨(R Z562 u76 76),Z6736,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7612,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u113 Z2947 113),(R (R Z4917 u12 12) u76 76)⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6959,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,(R u56 (R u38 Z2046 38) 56),Z3195,(R (R Z5207 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6118,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1290 26),Z7162,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u110 Z2386 110),Z3505⟩,⟨⟨Z372,Z6404,Z372,Z372⟩,⟨Z1495,(R Z7490 u88 88),Z1495,Z1495⟩,(R u116 (R u100 Z2689 100) 116),Z3866⟩,⟨⟨(R Z696 u46 46),Z6777,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1871,Z7667,Z1871,Z1871⟩,Z2997,(R (R (R (R Z4945 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R Z969 u81 81),Z7000,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2110,(R u110 Z3222 110),(R (R Z5356 u22 22) u86 86)⟩⟩,⟨⟨⟨Z179,Z6170,Z179,Z179⟩,⟨(R u26 Z1306 26),Z7216,(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3619⟩,⟨⟨Z406,Z6472,Z406,Z406⟩,⟨Z1530,(R Z7522 u88 88),Z1530,Z1530⟩,(R u56 (R u38 Z2765 38) 56),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u15 Z726 15),Z6827,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1931 38),Z7741,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3051 127),(R (R Z5004 u12 12) u76 76)⟩,⟨⟨Z1010,Z7051,Z1010,Z1010⟩,Z2144,(R u127 Z3256 127),Z5432⟩⟩⟩,⟨⟨⟨⟨Z35,Z5988,Z35,Z35⟩,⟨Z1171,Z7106,Z1171,Z1171⟩,Z2215,(R u127 Z3297 127)⟩,⟨⟨Z275,(R Z6240 u88 88),Z275,Z275⟩,⟨(R u26 Z1396 26),Z7256,(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u49 Z2550 49),Z3706⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6670,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1629,Z7577,Z1629,Z1629⟩,(R u56 (R Z2880 u52 52) 56),Z4838⟩,⟨⟨(R u15 Z761 15),Z6915,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2025,(R u63 Z3128 63),(R (R Z5086 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6060,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z7129,Z1235,Z1235⟩,(R u110 Z2327 110),Z3397⟩,⟨⟨(R u79 Z335 79),(R Z6354 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1454,Z7322,Z1454,Z1454⟩,(R u116 (R u113 Z2623 113) 116),Z3823⟩,⟨⟨(R u79 Z645 79),Z6748,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z7636,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u113 Z2956 113),(R (R Z4924 u12 12) u76 76)⟩,⟨⟨Z917,Z6973,Z917,Z917⟩,Z2065,(R Z3201 u46 46),(R (R Z5314 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6126,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1294 26),Z7178,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R u110 (R Z2395 u102 102) 110),Z3566⟩,⟨⟨Z380,Z6412,Z380,Z380⟩,⟨Z1500,(R Z7500 u88 88),Z1500,Z1500⟩,(R u49 Z2707 49),Z3876⟩,⟨⟨Z705,(R Z6795 u88 88),Z705,Z705⟩,⟨Z1911,Z7677,Z1911,Z1911⟩,Z3008,(R (R (R (R Z4950 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z973,Z7016,Z973,Z973⟩,Z2119,(R u63 Z3237 63),(R (R Z5365 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6182,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1343,Z7225,Z1343,Z1343⟩,(R Z2505 u108 108),Z3637⟩,⟨⟨(R u1 Z426 1),Z6494,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7529 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),Z6841,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1940 38),Z7753,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3062 127),(R (R Z5008 u12 12) u76 76)⟩,⟨⟨(R Z1017 u88 88),Z7070,(R Z1017 u88 88),(R Z1017 u88 88)⟩,(R u44 Z2151 44),(R u127 Z3260 127),Z5662⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6026,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1179 u88 88),Z7110,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2240 u108 108),Z3318⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6252,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1407 26),Z7276,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u116 (R u113 Z2570 113) 116),Z3733⟩,⟨⟨(R Z510 u90 90),Z6719,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1645,Z7589,Z1645,Z1645⟩,Z2912,Z4857⟩,⟨⟨(R u15 Z768 15),(R Z6946 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2030,(R u127 Z3153 127),Z5147⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6098,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1277,Z7136,Z1277,Z1277⟩,(R u110 Z2331 110),Z3452⟩,⟨⟨(R u79 Z344 79),(R Z6362 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1480,Z7360,Z1480,Z1480⟩,(R u113 Z2634 113),Z3830⟩,⟨⟨(R u79 Z658 79),Z6754,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1845 100),Z7645,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u26 Z2972 26),(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z949,Z6980,Z949,Z949⟩,Z2089,(R u110 Z3211 110),(R (R Z5320 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6134,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1298 26),(R Z7202 u88 88),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u110 (R Z2400 u102 102) 110),Z3589⟩,⟨⟨Z392,Z6448,Z392,Z392⟩,⟨(R u26 Z1506 26),(R Z7504 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2732 113),Z3882⟩,⟨⟨Z711,(R Z6805 u88 88),Z711,Z711⟩,⟨(R (R Z1919 u97 97) u102 102),Z7695,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z3015 u90 90),(R (R Z4962 u12 12) u76 76)⟩,⟨⟨Z981,(R Z7039 u88 88),Z981,Z981⟩,(R Z2131 u97 97),(R u127 Z3248 127),(R (R Z5369 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6190,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1369,Z7229,Z1369,Z1369⟩,(R u113 Z2525 113),Z3647⟩,⟨⟨(R u65 Z441 65),Z6512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7539 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,Z2806,Z4780⟩,⟨⟨(R u79 Z746 79),Z6889,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u38 Z1950 38) u46 46),Z7817,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,(R u44 Z3083 44),(R (R Z5032 u12 12) u76 76)⟩,⟨⟨Z1064,(R Z7084 u88 88),Z1064,Z1064⟩,(R u110 Z2168 110),(R u63 (R u56 Z3266 56) 63),Z5887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5968,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z7094 u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u110 Z2179 110),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R u65 Z237 65),Z6200,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,Z7238,Z1382,Z1382⟩,(R u113 Z2534 113),Z3670⟩,⟨⟨(R u65 Z452 65),Z6548,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7551 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2846 127),(R (R Z4792 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),Z6899,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2002,(R u116 Z3106 116),(R (R Z5045 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6036,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,Z7118,Z1190,Z1190⟩,(R u44 (R Z2263 u36 36) 44),Z3351⟩,⟨⟨(R u15 Z302 15),Z6292,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z7308 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u113 Z2575 113),Z3760⟩,⟨⟨(R u79 Z555 79),Z6731,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1657 u88 88),Z7598,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2940 113),(R (R Z4910 u12 12) u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z6952 u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u56 Z2040 56),(R u127 Z3165 127),(R (R Z5200 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6108,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z7152,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u110 Z2380 110),Z3495⟩,⟨⟨Z365,(R Z6398 u88 88),Z365,Z365⟩,⟨Z1491,Z7422,Z1491,Z1491⟩,(R u116 (R u100 Z2683 100) 116),Z3858⟩,⟨⟨(R Z693 u46 46),Z6767,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7658,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2986,(R (R (R (R Z4940 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨(R Z965 u81 81),Z6993,(R Z965 u81 81),(R Z965 u81 81)⟩,(R Z2105 u33 33),(R u110 Z3219 110),(R (R Z5348 u22 22) u86 86)⟩⟩,⟨⟨⟨Z173,Z6148,Z173,Z173⟩,⟨(R u26 Z1303 26),(R Z7213 u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u127 (R u79 Z2437 79) 127),Z3616⟩,⟨⟨(R Z403 u88 88),Z6460,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1516,(R Z7515 u88 88),Z1516,Z1516⟩,(R u113 Z2744 113),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u110 Z716 110),Z6819,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u38 Z1927 38),Z7717,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z3045 127),(R (R Z4987 u12 12) u76 76)⟩,⟨⟨(R u116 Z1000 116),Z7044,(R u116 Z1000 116),(R u116 Z1000 116)⟩,(R u44 Z2138 44),(R u127 Z3253 127),(R (R Z5413 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5980,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,Z7098,Z1154,Z1154⟩,(R Z2186 u108 108),(R u127 Z3293 127)⟩,⟨⟨Z247,Z6228,Z247,Z247⟩,⟨Z1393,Z7249,Z1393,Z1393⟩,(R u49 Z2547 49),Z3686⟩,⟨⟨(R Z481 u12 12),Z6600,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1617,Z7567,Z1617,Z1617⟩,(R u127 Z2852 127),Z4800⟩,⟨⟨(R u79 Z755 79),Z6907,(R u79 Z755 79),(R u79 Z755 79)⟩,Z2015,(R Z3120 u108 108),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6052,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1200 56),Z7122,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R Z2318 u46 46),Z3359⟩,⟨⟨(R u79 Z328 79),Z6310,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z7313 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,(R u49 Z2610 49),Z3764⟩,⟨⟨(R u15 Z621 15),Z6737,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z7617,Z1765,Z1765⟩,(R u113 Z2952 113),(R (R Z4919 u12 12) u76 76)⟩,⟨⟨(R (R (R Z912 u81 81) u86 86) u90 90),Z6961,(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,(R u56 Z2050 56),(R Z3198 u46 46),Z5218⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6120,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1291 26),Z7172,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u110 Z2387 110),Z3517⟩,⟨⟨Z375,Z6406,Z375,Z375⟩,⟨Z1496,(R Z7491 u88 88),Z1496,Z1496⟩,(R u116 (R u100 Z2693 100) 116),Z3868⟩,⟨⟨(R Z697 u46 46),Z6778,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u38 Z1873 38),Z7671,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3002,(R (R (R (R Z4946 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z970,Z7009,Z970,Z970⟩,Z2112,(R u110 Z3223 110),(R (R Z5359 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z6172,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u26 Z1307 26),Z7217,(R u26 Z1307 26),(R u26 Z1307 26)⟩,Z2454,Z3620⟩,⟨⟨(R u1 Z414 1),Z6488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1536,(R Z7523 u88 88),Z1536,Z1536⟩,(R u56 (R u38 Z2767 38) 56),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u15 Z728 15),Z6828,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1934 38),Z7746,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3056 127),(R (R Z5005 u12 12) u76 76)⟩,⟨⟨(R u116 Z1011 116),Z7052,(R u116 Z1011 116),(R u116 Z1011 116)⟩,Z2145,(R u127 Z3257 127),Z5456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5992,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,Z7107,Z1174,Z1174⟩,(R Z2236 u108 108),(R u127 Z3300 127)⟩,⟨⟨Z284,Z6242,Z284,Z284⟩,⟨(R u26 Z1398 26),Z7264,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u49 Z2551 49),Z3719⟩,⟨⟨(R Z507 u76 76),Z6672,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1630,Z7581,Z1630,Z1630⟩,(R u56 (R Z2881 u52 52) 56),Z4852⟩,⟨⟨(R u15 Z762 15),Z6922,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2027,(R u63 Z3140 63),(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6062,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1236 26),Z7130,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u110 Z2328 110),Z3399⟩,⟨⟨(R u79 Z340 79),(R Z6356 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,Z7331,Z1470,Z1470⟩,(R u116 (R u113 Z2624 113) 116),Z3826⟩,⟨⟨(R u79 Z646 79),(R Z6750 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1796 100),Z7642,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u113 Z2958 113),(R (R Z4926 u12 12) u76 76)⟩,⟨⟨Z922,Z6974,Z922,Z922⟩,(R u100 Z2074 100),(R Z3203 u46 46),(R (R Z5315 u22 22) u86 86)⟩⟩,⟨⟨⟨Z139,Z6128,Z139,Z139⟩,⟨(R u26 Z1295 26),Z7181,(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u110 (R Z2396 u102 102) 110),Z3572⟩,⟨⟨Z383,Z6416,Z383,Z383⟩,⟨(R u26 Z1501 26),(R Z7501 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u49 Z2719 49),Z3878⟩,⟨⟨(R u110 Z706 110),(R Z6796 u88 88),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1913,Z7687,Z1913,Z1913⟩,Z3012,(R (R (R (R Z4951 u12 12) u22 22) u76 76) u86 86)⟩,⟨⟨Z975,Z7020,Z975,Z975⟩,Z2121,(R u63 Z3238 63),(R (R Z5366 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6184,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1345,Z7226,Z1345,Z1345⟩,(R u49 Z2509 49),Z3639⟩,⟨⟨(R u65 Z434 65),Z6496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1549 u90 90),(R Z7530 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z4756⟩,⟨⟨(R u79 Z743 79),Z6846,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1943 38),Z7758,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3063 127),(R (R Z5010 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z7081,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u44 Z2152 44),(R u127 Z3261 127),Z5745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6028,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),Z7111,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u44 Z2243 44),Z3324⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6256,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1409 26),Z7277,(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u116 (R u113 Z2571 113) 116),Z3735⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6721,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1653 u88 88),Z7590,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u49 Z2920 49),Z4879⟩,⟨⟨(R u79 Z786 79),(R Z6947 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u56 (R u38 Z2033 38) 56),(R u127 Z3154 127),(R (R Z5193 u22 22) u86 86)⟩⟩,⟨⟨⟨Z87,Z6100,Z87,Z87⟩,⟨Z1280,Z7144,Z1280,Z1280⟩,Z2347,Z3456⟩,⟨⟨(R u79 Z346 79),(R Z6370 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1481,Z7381,Z1481,Z1481⟩,(R u113 Z2635 113),Z3831⟩,⟨⟨(R u79 Z660 79),Z6757,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7646,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2977,(R (R Z4935 u12 12) u76 76)⟩,⟨⟨Z951,Z6981,Z951,Z951⟩,Z2090,(R u110 Z3213 110),(R (R Z5323 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6136,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1299 26),(R Z7203 u88 88),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u63 (R u15 Z2411 15) 63),Z3591⟩,⟨⟨Z394,Z6452,Z394,Z394⟩,⟨(R u26 Z1507 26),(R Z7505 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2733 113),Z3884⟩,⟨⟨(R u110 Z712 110),Z6806,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7696,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z3016 u90 90),(R (R Z4964 u12 12) u76 76)⟩,⟨⟨Z982,Z7040,Z982,Z982⟩,(R Z2133 u97 97),(R u127 Z3249 127),(R (R Z5371 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6192,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z7231,Z1370,Z1370⟩,(R u113 Z2526 113),Z3649⟩,⟨⟨(R u65 Z446 65),Z6532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R Z7544 u88 88),Z1553,Z1553⟩,(R u63 (R u56 Z2808 56) 63),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),Z6890,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z7822,Z1977,Z1977⟩,(R u44 Z3087 44),(R (R Z5034 u12 12) u76 76)⟩,⟨⟨Z1065,(R Z7085 u88 88),Z1065,Z1065⟩,(R u110 Z2169 110),(R u63 Z3267 63),Z5958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21395 ok21395)
