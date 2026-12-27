import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s38060 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 8560090972305744085012) (lf 90117)) (node (lf 15101075617) (lf 119857706909748) (lf 1098987168514752572) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 1134999473396580392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542568) (lf 1098983323848310826) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11476770955) (lf 3440993) (lf 972878680487821348) (lf 11476770955)) (node (lf 102815948431499) (lf 1008919579315667022) (lf 9003074076237361938520) (lf 102815948431499)) (node (lf 15101190289) (lf 1008901982096457774) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 1004418178912763974) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 878304191582781456) (lf 107763548586026) (lf 12013723795)) (node (lf 33538661834773) (lf 819734300642934800) (lf 33538661834773) (lf 33538661834773)) (node (lf 794713) (lf 9298239979323086733370) (lf 794713) (lf 794713)) (node (lf 113643749955258445145505848) (lf 8560036922513145774088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143888187405) (lf 1080971124227833896) (lf 127557442535506) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 8043645193033766928412) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821409) (lf 990866691188293640) (lf 17248821409) (lf 17248821409)) (node (lf 2056383) (lf 93467883945996) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8560172037099036901396) (lf 1335443)) (node (lf 30239724216359) (lf 837769597188259894) (lf 8707755023276515573828) (lf 30239724216359)) (node (lf 1477237858288320580) (lf 7084369473998944649260) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16846250187) (lf 14967046232) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049483) (lf 3408241) (lf 1044943972181000228) (lf 95118293049483)) (node (lf 33538124849165) (lf 1080983770423492698) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089988771729391762) (lf 963875879145439284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 1044950569250971730) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 774704900767768604) (lf 8707854088174666743850) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 8265123208911926280208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 9298167925027583557696) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 127552476479496) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 864785697394393132) (lf 990889780730888242) (lf 121506840682645)) (node (lf 33539064438813) (lf 7600833269868454576168) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 8707691942095406694412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 11140382756) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 1135014320695902262) (lf 8117477228414757322822) (lf 8486322021408760414342)) (node (lf 1941707) (lf 9298023798844391161900) (lf 1941707) (lf 1941707)) (node (lf 139104127639725) (lf 990896933328093234) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301985295) (lf 3219847) (lf 101166210285606) (lf 5301985295)) (node (lf 11142328850567594852390) (lf 138549404860536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852466245) (lf 1008926169741606964) (lf 7852466245) (lf 7852466245)) (node (lf 8389566517) (lf 1062977062656868447) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805747849) (lf 963859940924637212) (lf 127555697705016) (lf 10805747849)) (node (lf 135802102669479) (lf 8264898035527627112476) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 8265123247394833252438) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792886373586534460) (lf 1044909887320457224) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 95668450787374) (lf 990893079265771576) (lf 188431)) (node (lf 516151) (lf 1008898681950601256) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 945837291984273428) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 8560280119092047478796) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 14093533220) (lf 13356032135)) (node (lf 128105521160359) (lf 1135014320964337722) (lf 9002983996548232970314) (lf 128105521160359)) (node (lf 1062970471896088716) (lf 1080958476622889004) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584210991) (lf 120952655151164) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784712) (lf 117660831105059) (lf 990883183661121574) (lf 1224996691971784712)) (node (lf 92487031301390908245950482) (lf 7084306408210998558736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1080963974181027894) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 92362466721827) (lf 129755526299716) (lf 1269787)) (node (lf 66524279119913) (lf 819740897712701468) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 105012487553032) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 9003056017858387312648) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 95668451344430) (lf 8117540271112959230008) (lf 8191210140627507527822)) (node (lf 140750441922720) (lf 8855301938875533361192) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781927) (lf 118753631862820) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 9002758786880050085908) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 7969822183543728963604) (lf 1106053)) (node (lf 352291) (lf 131948911951907) (lf 990910671452045372) (lf 352291)) (node (lf 1035941177349128326) (lf 783720901215895596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 778300) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 3539297) (lf 1098979471933243428) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 1135020368882270286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429406352) (lf 927841584031383604) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200706664) (lf 1044943972181205062) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 120957688315946) (lf 14161436819)) (node (lf 64324987412501) (lf 963849490866274320) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272279) (lf 9298086860234290741312) (lf 15101272279) (lf 15101272279)) (node (lf 8389615723) (lf 765686707470549000) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569877) (lf 107213658980392) (lf 127557845188696) (lf 51131384569877)) (node (lf 855786745484361882) (lf 7896134290838605381660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 666609717040283660) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 9395732492) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3277117) (lf 9002920916466635718676) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 927841589735833654) (lf 7969939303522319876164) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 819749698234925100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 15570821224) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3506545) (lf 1062964968028782628) (lf 9731940485)) (node (lf 11068316684945203691532) (lf 1135026963804553306) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5973368901) (lf 105561169854516) (lf 5973368901) (lf 5973368901)) (node (lf 16577880243) (lf 1098993765584617535) (lf 16577880243) (lf 16577880243))) (node (node (lf 1761431) (lf 783715955829489692) (lf 107764085456946) (lf 1761431)) (node (lf 31339772796967) (lf 1008885489422041104) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 8043744299713359953998) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 7748434226463977652232) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 963864889196724268) (lf 8117450195821876772914) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 774711502937882664) (lf 35738221977629) (lf 35738221977629)) (node (lf 1597603) (lf 747678908379611156) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 1044912086343712780) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 882786900221427845) (lf 3195211) (lf 1044926379994693668) (lf 882786900221427845)) (node (lf 22542605918217) (lf 927848738104918074) (lf 9002956972751445442630) (lf 22542605918217)) (node (lf 15906611403) (lf 927836089292013612) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 882806688410271800) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892722831) (lf 3441021) (lf 120957419880486) (lf 13892722831)) (node (lf 96218744414351) (lf 6420169578360718196752) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241689621) (lf 1080987063388209204) (lf 6241689621) (lf 6241689621)) (node (lf 16913441010) (lf 630578717038575624) (lf 16913441010) (lf 16913441010))) (node (node (lf 14563844233) (lf 1008892084880695324) (lf 13288128572) (lf 14563844233)) (node (lf 9076653869361651925142) (lf 6420241642551826022428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1080981566367072342) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 9002893888271801679880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 837765199141748782) (lf 7748515317645549535288) (lf 1319063)) (node (lf 1564855) (lf 7084369471799921393704) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 1044916484390510612) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 747678904554389524) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9731907719) (lf 3424597) (lf 15838576676) (lf 9731907719)) (node (lf 127555698237606) (lf 981891934036115520) (lf 9003074068540780544074) (lf 127555698237606)) (node (lf 12322920488879339945998) (lf 837765192095268910) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1004411581708681284) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 7748515307749944885286) (lf 9731940489)) (node (lf 133602945163411) (lf 9297915697060171284496) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 8043645209526441345082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 9127100424) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107389979) (lf 819747502097350696) (lf 118760544075846) (lf 6107389979)) (node (lf 12953526455) (lf 963856087936040988) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 860285394489851912) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 747674506507878412) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 100066497314868) (lf 8707854095871248138296) (lf 6509830173)) (node (lf 581699) (lf 927833890268758056) (lf 581699) (lf 581699)) (node (lf 7584161895) (lf 12819152934) (lf 7584161895) (lf 7584161895)) (node (lf 3260709) (lf 107762072190996) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 972858889278554132) (lf 1597573)) (node (lf 1466531) (lf 8053489699) (lf 1062970465587003452) (lf 1466531)) (node (lf 4765294601) (lf 864785690750517292) (lf 4765294601) (lf 4765294601)) (node (lf 7449960523) (lf 14966882372) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3309923) (lf 134148203708452) (lf 1155085)) (node (lf 8633913991695749628042) (lf 1080981569252753494) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107586579) (lf 864793387331960884) (lf 6107586579) (lf 6107586579)) (node (lf 141303419347177) (lf 990902975072010314) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946329093) (lf 1008913528579162128) (lf 801734196187250730) (lf 1946329093)) (node (lf 31339638464533) (lf 1134986279256490000) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978131) (lf 963875881427320896) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332411) (lf 101164197019656) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280084) (lf 94561490010147) (lf 129757136912476) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 9396019212) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 115458116829196) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 9002956945263654748180) (lf 1409392645)) (node (lf 100616656707719) (lf 981891933365026870) (lf 8117540277710028996676) (lf 100616656707719)) (node (lf 14698537163) (lf 8855274919476792344620) (lf 14698537163) (lf 14698537163)) (node (lf 110016824881924623630630956) (lf 16376127604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049477) (lf 3375481) (lf 1098997064119549988) (lf 95118293049477)) (node (lf 15839109290) (lf 123156242038880) (lf 15839109290) (lf 15839109290)) (node (lf 7852499027) (lf 1080977167783411764) (lf 7852499027) (lf 7852499027)) (node (lf 9224480056519836713138) (lf 1044953873624399960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 819744752848519196) (lf 134152364916786) (lf 14429642887)) (node (lf 65424633159703) (lf 1134986279257047056) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 9298122896727891165262) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 7231952413996934955016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489035404) (lf 1008900885470511148) (lf 9002902918560800620594) (lf 990879889489035404)) (node (lf 68723839311901) (lf 8264925063722461151272) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 14966489108) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 7969876222341210996748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 93462515236900) (lf 9597689991)) (node (lf 57727112241161) (lf 981891933633462330) (lf 8560280150977884684358) (lf 57727112241161)) (node (lf 1613965) (lf 963864886311043116) (lf 1613965) (lf 1613965)) (node (lf 139104127590573) (lf 1044940129259290680) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706439) (lf 3383707) (lf 801731997163995174) (lf 13892706439)) (node (lf 1071961176664260774) (lf 7084252365015470014480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711091220) (lf 1135039055815114804) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 14564139169) (lf 89620667629596) (lf 15838576700) (lf 14564139169)) (node (lf 35737953558581) (lf 7084324429206577840156) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 1080983765390327898) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975724) (lf 8117477194329896861704) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269911) (lf 927848737299611694) (lf 9002893914660080746552) (lf 1269911)) (node (lf 11806492703664705601592) (lf 819747499211669544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 891794094777729044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342585993) (lf 3473751) (lf 882803388063301668) (lf 11342585993)) (node (lf 127555698237576) (lf 105564055994432) (lf 8560280157574954451026) (lf 127555698237576)) (node (lf 13893197967) (lf 95665565106222) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 972885278027612228) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 774708755769425936) (lf 8707773021182350671910) (lf 1204243)) (node (lf 1089971177395601554) (lf 7600833256674315042832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 9298023806540972556346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 891787497707962376) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 864783498371137576) (lf 134153707094086) (lf 14698127515)) (node (lf 1531963) (lf 85769960456220) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 882810539452432392) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 882782497342259212) (lf 2105595) (lf 2105595))) (node (node (lf 1319069) (lf 105557411659811) (lf 945863679390810172) (lf 1319069)) (node (lf 1630403) (lf 8265123222106065813544) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1044926379995160614) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 120956211920916) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 7453367392674450538516) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 138546787024931) (lf 1099008059235991612) (lf 88255274378863047984037892)) (node (lf 7047159877) (lf 1008900880973856812) (lf 7047159877) (lf 7047159877)) (node (lf 16846266603) (lf 13556768842) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 1044942872669356068) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 1135024766928781398) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 1080966172666970164) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731837160) (lf 1098989372571549770) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312389) (lf 1134996725959720976) (lf 7305793452179133595690) (lf 10537312389)) (node (lf 64325524299813) (lf 864770301345923088) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 981890279936835648) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 111059801817096) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 819749701120606252) (lf 134156257230956) (lf 86322065875085)) (node (lf 68723839311931) (lf 774711498374479912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 882782499154460684) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 129751768203276) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8560280123490093989908) (lf 4630683653)) (node (lf 127005875298439) (lf 1080971125167358006) (lf 9003002007648207601732) (lf 127005875298439)) (node (lf 14698504331) (lf 8043645201829859950636) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 909824987639660594) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 1099005860212703268) (lf 6346382602072256233604)) (node (lf 15839109260) (lf 131952335061104) (lf 15839109260) (lf 15839109260)) (node (lf 7852417045) (lf 1008923970718318644) (lf 7852417045) (lf 7852417045)) (node (lf 8389599349) (lf 1098997069152944216) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563860629) (lf 864780749122306076) (lf 111063023042616) (lf 14563860629)) (node (lf 93696104730989123407757334) (lf 6715371533333206204444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 9298167932724164952142) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 882780298319200264) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 94568939716652) (lf 8560280139982768406578) (lf 778273)) (node (lf 68723570745373) (lf 864783491727261736) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 882786897200971796) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8560199054298754662412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 491556) (lf 11208351879)) (node (lf 57728185999369) (lf 1080971125435793466) (lf 8117513259410799607882) (lf 57728185999369)) (node (lf 15906611397) (lf 9298140892434703007788) (lf 15906611397) (lf 15906611397)) (node (lf 1957999) (lf 122608700391484) (lf 1957999) (lf 1957999))) (node (node (lf 18143082815497) (lf 3539327) (lf 8560118003799113007142) (lf 18143082815497)) (node (lf 1466419) (lf 6346436645261274316816) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 864791192066850870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 7969624018563054534664) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878685320429716) (lf 774711505823563816) (lf 115461874925636) (lf 972878685320429716)) (node (lf 66524816023607) (lf 8855211860285916020764) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 1135039055815180400) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609204256988) (lf 9002983960264349253640) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1237135) (lf 1008901984982138926) (lf 8707773031077955321912) (lf 1237135)) (node (lf 141300197695649) (lf 8855274917277769089064) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257831) (lf 107758515421220) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3277149) (lf 1044932977064558628) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 963883583041880142) (lf 8560280160873489334360) (lf 90068884532266470469812234)) (node (lf 1843407) (lf 7600923345159537033262) (lf 1843407) (lf 1843407)) (node (lf 16040714415) (lf 1044942872669577284) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 107212047810576) (lf 8707908129171172032550) (lf 10134659219)) (node (lf 31339638579237) (lf 8855211853688846254096) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 9298122885732774887482) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 1098953083654012936) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 127556905664586) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 9297978754052024352796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450662432) (lf 1004411577682149384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 1062926485121433612) (lf 2105535) (lf 2105535))) (node (node (lf 1319057) (lf 113260637044788) (lf 1098986069003108412) (lf 1319057)) (node (lf 827461) (lf 1008898683561574440) (lf 827461) (lf 827461)) (node (lf 132506789388457) (lf 909832139498405930) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 801722101559345172) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 9002812830075578630164) (lf 155653)) (node (lf 1335331) (lf 119859854393396) (lf 1098989367538040892) (lf 1335331)) (node (lf 118211393151111) (lf 783720896652492844) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582760) (lf 12819251250) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 13624254603) (lf 3473761) (lf 990893079265738788) (lf 13624254603)) (node (lf 129205167038635) (lf 1080977173353726030) (lf 9003056064037875679324) (lf 129205167038635)) (node (lf 1974497) (lf 1135002771931463726) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 972886377069330495) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 108863060230186) (lf 14161207443)) (node (lf 64325524299827) (lf 837748699420852240) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967257) (lf 1135009369001230394) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955257345633878072) (lf 8707610875103090622472) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537319477269) (lf 92367030124579) (lf 129756465823826) (lf 33537319477269)) (node (lf 102816351084699) (lf 8265006121918684200988) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 1044909887320743944) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 765688906493804556) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9002893894868871446548) (lf 1597587)) (node (lf 30239724199943) (lf 878304194132918326) (lf 9002902928456405270596) (lf 30239724199943)) (node (lf 1477237858288320520) (lf 7600878308063751618604) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16846250155) (lf 14765514844) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3441009) (lf 1062958370958917668) (lf 10537246859)) (node (lf 59927477723173) (lf 119857707155546) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970752647314) (lf 981890277923356724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 1062964973599031378) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237139) (lf 774708756574732316) (lf 9003001993354556440618) (lf 1237139)) (node (lf 93091568025196665124454420) (lf 8855419019271705673744) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120410684874907) (lf 1080969471739166784) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 129751499767816) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 878307491996762156) (lf 1044932977064640562) (lf 121506840682637)) (node (lf 68723570860077) (lf 7895981175048344272936) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 1062954524816015372) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 9002839847275296391180) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 828753594659684388) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 864793393975787578) (lf 7969939304621831503942) (lf 8486322024707295297670)) (node (lf 1663117) (lf 7896134299634698403884) (lf 1663117) (lf 1663117)) (node (lf 15906726061) (lf 1044940128856637490) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 3375485) (lf 11140562982) (lf 9731956875)) (node (lf 11142328850567594852366) (lf 138551552344184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973254165) (lf 1080983764853276724) (lf 5973254165) (lf 5973254165)) (node (lf 112434676557187077582389300) (lf 1099005860212703295) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12416458901) (lf 963877533110681628) (lf 129754720993336) (lf 12416458901)) (node (lf 135801968418983) (lf 8855193845887406506012) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 8855419057754612645974) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 1098953083654209544) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778255) (lf 107214061076526) (lf 1044936275599523896) (lf 778255)) (node (lf 516143) (lf 1080956277062271016) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1004418175557320724) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 9003001976861882023948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 14496235556) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 927848738507571264) (lf 8560280153176907939914) (lf 128104447402121)) (node (lf 1695823) (lf 9298239971626505338924) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 129749620613180) (lf 7449927759) (lf 7449927759))) (node (node (lf 1224996691971768328) (lf 119859854393379) (lf 1044926379994873894) (lf 1224996691971768328)) (node (lf 92487031319405306755432466) (lf 8264898028930557345808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 1135007169977974838) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378259) (lf 92369915904040) (lf 134153572876356) (lf 1946378259)) (node (lf 66524816023593) (lf 837755296490618908) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 74773166325768) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 81373255860236) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 107214061633582) (lf 8560262128882793775160) (lf 1318945)) (node (lf 1153027620231119008) (lf 864783495485456424) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 120952655151140) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 97866467393556) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8117396136133673811988) (lf 1138821)) (node (lf 417827) (lf 131952334995508) (lf 1044953867785797692) (lf 417827)) (node (lf 1035945575395639430) (lf 9297942734051098345516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 13153894463) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624369291) (lf 3162467) (lf 118753161871396) (lf 13624369291)) (node (lf 8633913991695816810658) (lf 981902377450422358) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 1008906378532012084) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1062958370959122502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 963859940119330832) (lf 127554758180906) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1008885487811067920) (lf 33538930286629) (lf 33538930286629)) (node (lf 15034163414) (lf 8043744292016778559552) (lf 15034163414) (lf 15034163414)) (node (lf 8389615707) (lf 7231889363602151653384) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 1134999476013858856) (lf 129756868477016) (lf 51131384569869)) (node (lf 1126004372998078634) (lf 8043708243428550230044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106994141370981130044981282) (lf 76972189581324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 107761535320076) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7969939277134040809492) (lf 1409359877)) (node (lf 100617059377319) (lf 927848737836482614) (lf 8117513256112264724548) (lf 100617059377319)) (node (lf 12175328513094792527882) (lf 7084387488397454164012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 15571083368) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95118293082253) (lf 3539313) (lf 990910671452045348) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 1135026965952036954) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7852466259) (lf 1135012667535654964) (lf 7852466259) (lf 7852466259)) (node (lf 16846315731) (lf 1098993770618060882) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 118759201898546) (lf 12282159251)) (node (lf 30239992635415) (lf 9298167898639304491024) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 8265105228598277226574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 7969795155348894924808) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990879889489084564) (lf 963877534184423468) (lf 9002893911361545863218) (lf 990879889489084564)) (node (lf 68723839311925) (lf 9297933724652820332584) (lf 68723839311925) (lf 68723839311925)) (node (lf 8929278100447367282850) (lf 860280997248581652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 1098955282677465100) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 1062940778772611108) (lf 2617319431)) (node (lf 57727112241189) (lf 963872585778118714) (lf 8117540278809540624454) (lf 57727112241189)) (node (lf 14832722061) (lf 9298086849239174463532) (lf 14832722061) (lf 14832722061)) (node (lf 139104396091565) (lf 972882535221231672) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222795) (lf 3506557) (lf 127554489745446) (lf 11745222795)) (node (lf 131403384971431) (lf 702640710196887568) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852498965) (lf 123153356161076) (lf 7852498965) (lf 7852498965)) (node (lf 16443654372) (lf 6124949611188743929864) (lf 16443654372) (lf 16443654372))) (node (node (lf 14564139157) (lf 1008895937198424092) (lf 14496235580) (lf 14564139157)) (node (lf 9076653869361651826838) (lf 774704901304713244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 8855446081551400173658) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 7969885227341442498568) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319055) (lf 878304193596047406) (lf 7969876246530466807864) (lf 1319055)) (node (lf 1564847) (lf 7896026211044618059816) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1062954525352886292) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 9932406804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11342520455) (lf 3359063) (lf 16375513124) (lf 11342520455)) (node (lf 127554691580040) (lf 1008913531800387648) (lf 8117540285406610391122) (lf 127554691580040)) (node (lf 12322920488879339913230) (lf 864786790262145070) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 909834883244310596) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 878287698908119056) (lf 8560172046994641551398) (lf 10805715085)) (node (lf 133603213598867) (lf 774698304234946576) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 8265006138411358617658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393785) (lf 801715503818375176) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361555) (lf 878301994170105896) (lf 120959567364166) (lf 10537361555)) (node (lf 12416639145) (lf 981870486713958428) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 801715506838388744) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 9395535884) (lf 974943) (lf 974943))) (node (node (lf 4362346513) (lf 107214597963828) (lf 9003002001051137835064) (lf 4362346513)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 8121032807) (lf 882796792805621798) (lf 8121032807) (lf 8121032807)) (node (lf 3309861) (lf 108861583835156) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 990873288056471572) (lf 1138823)) (node (lf 29140078370853) (lf 10939727924) (lf 1098999263142838332) (lf 29140078370853)) (node (lf 7047159879) (lf 927836086473228332) (lf 7047159879) (lf 7047159879)) (node (lf 8255266859) (lf 13289119814) (lf 8255266859) (lf 8255266859))) (node (node (lf 24740957921293) (lf 3342691) (lf 891820483057057828) (lf 24740957921293)) (node (lf 1417261) (lf 1080981571400237142) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 963872580610506804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175177961) (lf 1044946171204460618) (lf 16175177961) (lf 16175177961))) (node (node (lf 3557007381) (lf 1080953530431176720) (lf 828755793951522858) (lf 3557007381)) (node (lf 64325255864357) (lf 7084369458605781860368) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978123) (lf 9298122889031309770816) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 9127297032) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736280076) (lf 94568939159596) (lf 134155183489116) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 8855446047466539712540) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 860285394758287372) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 118756651761676) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 8117540251321749930004) (lf 2483134469)) (node (lf 127005875314855) (lf 1008906383028650038) (lf 8560262135479863541828) (lf 127005875314855)) (node (lf 15772278987) (lf 9297996777246626889772) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 16375513183) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10537246853) (lf 3408249) (lf 1044956066809085988) (lf 10537246853)) (node (lf 129753983303820) (lf 123158389522528) (lf 129753983303820) (lf 129753983303820)) (node (lf 6241804309) (lf 113257751363636) (lf 6241804309) (lf 6241804309)) (node (lf 2007157) (lf 1044953867785855064) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 12348522552) (lf 14429905047)) (node (lf 93694038668630720082395158) (lf 6346436651858344083484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321755) (lf 8265123242996786741326) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366077) (lf 7305739390291907379208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 1008913530458210348) (lf 8560235103986494619698) (lf 270363)) (node (lf 33538661785629) (lf 783718702192640040) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258149) (lf 860285395295158292) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 972870983906312228) (lf 10134560903)) (node (lf 31338833158153) (lf 1008908582051905594) (lf 9003002008747719229510) (lf 31338833158153)) (node (lf 1941725) (lf 9298122878036193493036) (lf 1941725) (lf 1941725)) (node (lf 15906676909) (lf 1044936275599810616) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892968591) (lf 3408255) (lf 9002812839971183280166) (lf 13892968591)) (node (lf 1071961176664260750) (lf 8855139796094808195088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 138546787582004) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 630578718649188360) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139145) (lf 107212853674012) (lf 16375513148) (lf 14564139145)) (node (lf 31339772813353) (lf 7600833263271384809500) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 1080987063925211232) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975708) (lf 8117513223126915891208) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269903) (lf 963877534318641198) (lf 8560181064089500958776) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 9297978760649094119464) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 1564708) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 972858889278357524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 756683911430455428) (lf 3359067) (lf 891810587452260388) (lf 756683911430455428)) (node (lf 1400875) (lf 107215269593152) (lf 9003002015344788996178) (lf 1400875)) (node (lf 16040714439) (lf 1135002771930906670) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 1004421477313478724) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 878296495001272336) (lf 9002956955159259398182) (lf 3422724115)) (node (lf 1089973376418857106) (lf 7895981161854204739600) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 7896134307331279798330) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 972852292208590856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 878307491728326696) (lf 115462277578826) (lf 12550627475)) (node (lf 33539064487979) (lf 1134992876326256668) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517664) (lf 882780300131205128) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 972854491231846412) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 105564055535668) (lf 972885277557686332) (lf 10805813393)) (node (lf 1663171) (lf 8855419032465845207080) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 12819185706) (lf 7584161833) (lf 7584161833)) (node (lf 3227943) (lf 127553281785876) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 7748515297854340235284) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 138549404860468) (lf 7969885260326791331908) (lf 88255274414891845003001860)) (node (lf 5973254153) (lf 1080958476085526572) (lf 5973254153) (lf 5973254153)) (node (lf 15906726059) (lf 14094426194) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997286160605188) (lf 3342701) (lf 1062957271447273508) (lf 9887652997286160605188)) (node (lf 33538124898317) (lf 1008926174237950042) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361344659) (lf 102262634922036) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 972892974609006674) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 1135014318145765392) (lf 8560172049193664806954) (lf 85771907383428)) (node (lf 64325524299797) (lf 9298023783451228373008) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 9298140903429819285568) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 115457848393736) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 878301994438541356) (lf 828760191998033970) (lf 121506572230805)) (node (lf 33539064504365) (lf 6715389554328785485864) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 909804096918732812) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 134149814779916) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 9003001981259928535060) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 100066497855542) (lf 8707908145663846449220) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 8265006130714777223212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 945860937054306354) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3506553) (lf 1099008059235991588) (lf 1171471)) (node (lf 1433647) (lf 131954482544752) (lf 1433647) (lf 1433647)) (node (lf 6241853509) (lf 1080981565829988404) (lf 6241853509) (lf 6241853509)) (node (lf 68727597867061) (lf 1044956066809110620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416376969) (lf 878307490923020316) (lf 115461069619256) (lf 12416376969)) (node (lf 101717107957927) (lf 6862945485923151052828) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1080977168320561230) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 891787497708158984) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 107213927415852) (lf 9003001997752602951730) (lf 221207)) (node (lf 95509714816837451367415836) (lf 927833887449972776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 8117540246923703418892) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 13153894436) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 102265521111098) (lf 9002956974950468698186) (lf 10920940896786378440712)) (node (lf 14832672909) (lf 8855446056262632734764) (lf 14832672909) (lf 14832672909)) (node (lf 7584211051) (lf 111057050353724) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035172900632860393480) (lf 92369916026920) (lf 9002839861568947552294) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 756683905725431824) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 9298023804341949300790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 8117197971152999383048) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684649324680) (lf 878296496611885096) (lf 118760409858116) (lf 972878684649324680)) (node (lf 66524279136297) (lf 774704905868115996) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 860264503768612872) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 8560280116893024223240) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 1008913530592428078) (lf 9002920936257845018680) (lf 1564823)) (node (lf 106115624272032) (lf 837761897721184296) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911047) (lf 108858027065380) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3318163) (lf 1098976173398310948) (lf 5033517067)) (node (lf 102816082665643) (lf 981897979403911246) (lf 8707854113463434182744) (lf 102816082665643)) (node (lf 1974479) (lf 8265006131814288850990) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 1062957271447494724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 9003056034351061729318) (lf 10403094675)) (node (lf 31339638579221) (lf 774698308798349328) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 981886981401952314) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950943288) (lf 91268592222216) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 1008898686447255592) (lf 134153975529546) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 7084387479601361141788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305049) (lf 909801897895477256) (lf 15101305049) (lf 15101305049)) (node (lf 2056439) (lf 6272640659568023879692) (lf 2056439) (lf 2056439))) (node (node (lf 1581217) (lf 113262784528436) (lf 972886377069330492) (lf 1581217)) (node (lf 125357547602052) (lf 9298167911833444024360) (lf 125357547602052) (lf 125357547602052)) (node (lf 131957033582820) (lf 945860936517435434) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244331) (lf 7231925398996240449556) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155659) (lf 3457325) (lf 7231952420594004721684) (lf 155659)) (node (lf 303139) (lf 123156241842228) (lf 990907372917112892) (lf 303139)) (node (lf 1035945575865442498) (lf 7084333445201925619756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033566376) (lf 12819300408) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 11476787339) (lf 3490145) (lf 1044936275599491108) (lf 11476787339)) (node (lf 129204227498123) (lf 113262784872526) (lf 9003074078436385194076) (lf 129204227498123)) (node (lf 1843345) (lf 837769590141796404) (lf 1843345) (lf 1843345)) (node (lf 1657395039200723052) (lf 972886377539240006) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 111062083518506) (lf 12013756563)) (node (lf 29140480991253) (lf 864770297587728400) (lf 29140480991253) (lf 29140480991253)) (node (lf 991321) (lf 7896134310629814681664) (lf 991321) (lf 991321)) (node (lf 2056315) (lf 9002758780282980319240) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 92369916461096) (lf 134154512400466) (lf 33537050976269)) (node (lf 138001260109995) (lf 864776898415689756) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1062924286098661384) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 7969759128750899150860) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 8117459186528457113620) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 864791194952532022) (lf 8117477227315245695044) (lf 56628540203047)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 14764728412) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3457393) (lf 1098987168514752548) (lf 11610988683)) (node (lf 59926403915789) (lf 119854821228611) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 1008911876090232884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 1062964968028889170) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237127) (lf 774704902311346204) (lf 101167015591986) (lf 1237127)) (node (lf 93091568025198314593222676) (lf 981863891657768976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407855771) (lf 9298239982621621616704) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 134149546344456) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572181645) (lf 927836092177694764) (lf 1098976173398392882) (lf 121506572181645)) (node (lf 68723570860061) (lf 8264916056523206393896) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1062926485121916940) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 972854491232043020) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 91263491948580) (lf 13221601413)) (node (lf 1384489) (lf 878307492936286266) (lf 8117513257211776352326) (lf 1384489)) (node (lf 14832722117) (lf 8265069181109560524844) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091621) (lf 1062954527366152242) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956871) (lf 3391869) (lf 107763280150566) (lf 9731956871)) (node (lf 11142328850567594819598) (lf 6198808649475800924176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852466197) (lf 119854821228596) (lf 7852466197) (lf 7852466197)) (node (lf 138554908754148) (lf 1099005865245966440) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14563942549) (lf 981874339434151964) (lf 134152767569976) (lf 14563942549)) (node (lf 7010591510958326464662) (lf 756690507358601244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 1008923972329013334) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 7969876220142187741192) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 819750800632234030) (lf 1098979471933276216) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 92367030222888) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 972858889748545556) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 8707908114877520871436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3342675) (lf 14764703780) (lf 1122313)) (node (lf 128105521160329) (lf 963877535526600768) (lf 9003002010946742485066) (lf 128105521160329)) (node (lf 61028197556295) (lf 1135001672419835948) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 891820491177246788) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 13087211555) (lf 1062940778772791334) (lf 9731956877)) (node (lf 102816619585683) (lf 8855193839290336739344) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 7600923351756606799930) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 92363473453096) (lf 111063962566726) (lf 3959660571)) (node (lf 11511056563710617616424) (lf 864776894657495068) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778319) (lf 747672311309844488) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 7969660049559096819724) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 1135002774548742190) (lf 9002983986652628320312) (lf 2214830097)) (node (lf 1597507) (lf 9298023796645367906344) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 127556167467044) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 101165002326036) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 9002839851673342902292) (lf 1204357)) (node (lf 1368227) (lf 131948912074804) (lf 1098997064119550012) (lf 1368227)) (node (lf 5973270597) (lf 819749693805723692) (lf 5973270597) (lf 5973270597)) (node (lf 7315742795) (lf 13154902084) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3195235) (lf 120952453562404) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 981902379597906006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 1080963973643681844) (lf 6107619411) (lf 6107619411)) (node (lf 16175194349) (lf 945866978798223434) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 963877532305375248) (lf 129753781469226) (lf 1220629)) (node (lf 33538930286613) (lf 1080943082922737680) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 8265105220901695832128) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 7305676339897124077576) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 1135014319756378152) (lf 134154915053656) (lf 85835946946058649289785356)) (node (lf 1126004372998078618) (lf 8265069172313467502620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 860280996711710732) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 108861046964236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 8117513229723985657876) (lf 2483101701)) (node (lf 96218610196615) (lf 963877534855512118) (lf 8560235113882099269700) (lf 96218610196615)) (node (lf 12175328519691862294538) (lf 8043618180232095678508) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 15839256684) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537279629) (lf 3277173) (lf 1044953867785797668) (lf 10537279629)) (node (lf 130303739125901) (lf 1080987066810892384) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973368853) (lf 963883575726948404) (lf 5973368853) (lf 5973368853)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 89620667072540) (lf 120958225186866) (lf 14429642899)) (node (lf 65424633258023) (lf 1080943083460100112) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 8855401038958056620110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 8560090965708674318344) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 981879287706239020) (lf 7969885250431186681906) (lf 990879889489084556)) (node (lf 35738221912093) (lf 783718697629237288) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 12819005460) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 7305793435686459179020) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 1098969576328445988) (lf 4764803079)) (node (lf 31338833174537) (lf 963877535123947578) (lf 8560262136579375169606) (lf 31338833174537)) (node (lf 1810629) (lf 8265105209906579554348) (lf 1810629) (lf 1810629)) (node (lf 16175177901) (lf 972878680957845560) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892706443) (lf 3539325) (lf 129753513033766) (lf 13892706443)) (node (lf 131403384938639) (lf 6715317483540607893520) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852302357) (lf 1135030259721961524) (lf 7852302357) (lf 7852302357)) (node (lf 138554908754148) (lf 6272523563778688778248) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12416458889) (lf 1008913529384468508) (lf 14764703804) (lf 12416458889)) (node (lf 9076653868811560468630) (lf 6715389547731715719196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1008926171352268890) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 8117459179931387346952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 864786796906020910) (lf 8117450199120411656248) (lf 1564833)) (node (lf 1581121) (lf 8264961092519480180776) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1062930883168428052) (lf 7047274567) (lf 7047274567)) (node (lf 3227925) (lf 801722100888141844) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9731907717) (lf 3408215) (lf 828760191729549348) (lf 9731907717)) (node (lf 1044936279962468488) (lf 1080969474624847936) (lf 8560262143176444936274) (lf 1044936279962468488)) (node (lf 13893198023) (lf 1008901980485484590) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 945863680263340100) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 756694357259911184) (lf 8707745999584586399782) (lf 10805715081)) (node (lf 837769598262853778) (lf 6715389541134645952528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 8855301948771138011194) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 828737101985251336) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361547) (lf 837761900606865448) (lf 127556637229126) (lf 10537361547)) (node (lf 12953526441) (lf 1008892084880834588) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 860288693024784392) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 801717702841630732) (lf 909407) (lf 909407))) (node (node (lf 6509830161) (lf 102265520603188) (lf 9003056044246666379320) (lf 6509830161)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 945847187588923430) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 115458653700116) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1098959680723976212) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 8053612596) (lf 1062977062656868412) (lf 88253503491431971867082756)) (node (lf 5973270537) (lf 963864884029063212) (lf 5973270537) (lf 5973270537)) (node (lf 7181262891) (lf 13288333382) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652990688889487364) (lf 3178861) (lf 972885277557686308) (lf 9887652990688889487364)) (node (lf 33538124898341) (lf 117660831383638) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 981886979388424244) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952557) (lf 1062960569982378058) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182836931262867980292) (lf 1080971122617221136) (lf 972870983906459690) (lf 10182836931262867980292)) (node (lf 64325255864341) (lf 819734305072136208) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694859) (lf 8265123235300205346880) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266875) (lf 107761266884616) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663780156267462668) (lf 94562496708652) (lf 129757942218856) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 9298167905236374257692) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 801717705861644300) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 120955675049996) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 8560262109091584475156) (lf 4630618117)) (node (lf 100617059360903) (lf 1008913531129298998) (lf 9002983993249698086980) (lf 100617059360903)) (node (lf 13893197963) (lf 7600923344060025405484) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314407980) (lf 860288695843356722) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11610988677) (lf 3424633) (lf 1098999263142838308) (lf 11610988677)) (node (lf 129753983303820) (lf 1135030262339436640) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852417093) (lf 1135020364117164084) (lf 7852417093) (lf 7852417093)) (node (lf 8121131123) (lf 1062968266563772504) (lf 8121131123) (lf 8121131123))) (node (node (lf 10134659209) (lf 837759151358033948) (lf 107764488110136) (lf 10134659209)) (node (lf 93696104730989123407855654) (lf 6420223628153316507676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 981897976518230094) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 7969822176946659196936) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 1080958479508570156) (lf 8560262125584258891826) (lf 270359)) (node (lf 68723570810925) (lf 819747494782468136) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 828743701672427540) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7969885229540465754124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11945787428) (lf 11208302727)) (node (lf 57728185999397) (lf 1008913531397734458) (lf 9003056051943247773766) (lf 57728185999397)) (node (lf 1810573) (lf 8265123224305089069100) (lf 1810573) (lf 1810573)) (node (lf 16980484269) (lf 1098983324787834936) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 828753594928267302) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 702640714760290320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 8265006136212335362102) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 7231754255613330292744) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302433935496) (lf 1134996726765027356) (lf 108864805060676) (lf 828750302433935496)) (node (lf 66524279136309) (lf 7895981168451274506268) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 9298240000213807661152) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606910172) (lf 8117540244724680163336) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1564827) (lf 981880387217866798) (lf 7969903268128231079992) (lf 1564827)) (node (lf 11806492703664705601568) (lf 7084387486198430908456) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 778276) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 1044916484390027284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138699) (lf 3391835) (lf 972875381952888868) (lf 1138699)) (node (lf 32438747504683) (lf 1135012670153392192) (lf 9003056058540317540434) (lf 32438747504683)) (node (lf 13893165199) (lf 7084369475098456277038) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 990899676335603775) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 878297594512916496) (lf 9002983976757023670310) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8043555114444149587984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288983) (lf 8265069188806141919290) (lf 6510288983) (lf 6510288983)) (node (lf 66528305946681) (lf 990866690986508296) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 927848736896958504) (lf 118760812511306) (lf 14698111123)) (node (lf 32439015923739) (lf 7084369465202851627036) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 1004410478170505224) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 990868890009763852) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 105557613084724) (lf 990899676335603772) (lf 12953329821)) (node (lf 1728707) (lf 981877085797302312) (lf 1728707) (lf 1728707)) (node (lf 8121032745) (lf 860285396771553322) (lf 8121032745) (lf 8121032745)) (node (lf 3424553) (lf 129752305074196) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335435) (lf 3211577) (lf 7969876226739257507860) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 138546787147828) (lf 8117459212916736180292) (lf 88255274414894044026257412)) (node (lf 7046995977) (lf 94566053478444) (lf 7046995977) (lf 7046995977)) (node (lf 16040943819) (lf 14497079384) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3285391) (lf 1098986069003108388) (lf 95117487743115)) (node (lf 59927477723179) (lf 1008926176385433690) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113218) (lf 1135009369000722484) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 1004421478253002834) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 756694358065217564) (lf 8560181056392919564330) (lf 1237015)) (node (lf 64324987297813) (lf 7896134284241535614992) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 8855446067257749012544) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 118756383326216) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 837764099630121004) (lf 9002839868166017318962) (lf 121506572230797)) (node (lf 33539064504349) (lf 6862963506918730334248) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 972854491702034444) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 7969822179145682452492) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9003056024455457079316) (lf 9463472261)) (node (lf 8486322024707362447522) (lf 107214598504502) (lf 9003056050843736145988) (lf 8486322024707362447522)) (node (lf 1663173) (lf 8855301941074556616748) (lf 1663173) (lf 1663173)) (node (lf 16175177963) (lf 972882534818578482) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154255887) (lf 3539321) (lf 765703200144965670) (lf 3154255887)) (node (lf 25841409253391) (lf 1135039058432458864) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499033) (lf 117655797940276) (lf 7852499033) (lf 7852499033)) (node (lf 8121131109) (lf 1062970465587028060) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563860617) (lf 927831143905607708) (lf 118759604551736) (lf 14563860617)) (node (lf 135802102669491) (lf 7084306414808068325404) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 9298239990318203011150) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 972852292208787464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 1135001675037114412) (lf 9003056040948131495986) (lf 221199)) (node (lf 532543) (lf 963862685005807656) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 891794096455729172) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 8560262104693537964044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 13288128548) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 107214866939962) (lf 8117540281008563880010) (lf 10920940896786378424328)) (node (lf 15906414733) (lf 1008900882584829996) (lf 15906414733) (lf 15906414733)) (node (lf 7584211047) (lf 122609640030268) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 107214866432035) (lf 882796790993616934) (lf 1224988445433233416)) (node (lf 63225878454323) (lf 6715371526736136437776) (lf 63225878454323) (lf 63225878454323)) (node (lf 119311441748167) (lf 8855401025763917086774) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 8559919828922833928200) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320429704) (lf 783718705078321192) (lf 120959433146436) (lf 972878685320429704)) (node (lf 35737953542185) (lf 9297933718055750565916) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 630578720997998600) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 9003001974662858768392) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 1080959579020197934) (lf 8117513249515194957880) (lf 1564815)) (node (lf 140750441922744) (lf 7600923341861002149928) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 115455096930340) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 7748380189865518874644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597722763) (lf 3375457) (lf 101159096746020) (lf 9597722763)) (node (lf 96218878664843) (lf 981897981551394894) (lf 9003002018643323879512) (lf 96218878664843)) (node (lf 1695889) (lf 864786794020339758) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 1099000917779185732) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 101166478721066) (lf 12013707411)) (node (lf 64325255864371) (lf 9297933711458680799248) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769431) (lf 9298140900131284402234) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 6789149491433807593480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 118761349382226) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 8264979100320919928860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821465) (lf 945830694914506760) (lf 17248821465) (lf 17248821465)) (node (lf 2056431) (lf 6789149493632830849036) (lf 2056431) (lf 2056431))) (node (node (lf 1843361) (lf 117658683621428) (lf 990900775847247932) (lf 1843361)) (node (lf 1630279) (lf 1080956277599633448) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 990896932791222314) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309867) (lf 7305712375291212873748) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 7748461254658811691028) (lf 77978150488493595035746308)) (node (lf 319523) (lf 123158389325876) (lf 1098993765584617532) (lf 319523)) (node (lf 963883583311200390) (lf 8264925065921484406828) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1564732) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3514795) (lf 1062950674377408548) (lf 13624270987)) (node (lf 102816082649227) (lf 1135020366734786638) (lf 9003074085033454960744) (lf 102816082649227)) (node (lf 1974417) (lf 864791188308672564) (lf 1974417) (lf 1974417)) (node (lf 1657395039200723048) (lf 990900776048754758) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 118758665027626) (lf 14161240211)) (node (lf 64324987412517) (lf 927820693310439440) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967257) (lf 927847084408291392) (lf 8120967257) (lf 8120967257)) (node (lf 8389615731) (lf 93467615510536) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237020685) (lf 92367030345768) (lf 120960775323736) (lf 51129237020685)) (node (lf 138001260044443) (lf 9298023790048298139676) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 860268902083624972) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 101164465455116) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3178813) (lf 9002902902068126203924) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 9002920942854914785348) (lf 88858040197222780681601030)) (node (lf 12175328519692063694914) (lf 8855256905078282829868) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 14967079004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 3482023) (lf 990907372917112868) (lf 95117487743109)) (node (lf 59927477723149) (lf 119859854639194) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241853523) (lf 1080969471201902644) (lf 6241853523) (lf 6241853523)) (node (lf 16577880275) (lf 1062972121699680338) (lf 16577880275) (lf 16577880275))) (node (node (lf 1499287) (lf 878296495806578716) (lf 11945869362) (lf 1499287)) (node (lf 1499191) (lf 8855446040869469945872) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1135012667536113728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 7305712368694143107080) (lf 16846250171) (lf 16846250171))) (node (node (lf 720662262378037388) (lf 927848737165393964) (lf 7748515314347014651954) (lf 720662262378037388)) (node (lf 35738221977645) (lf 8855211866882985787432) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990819) (lf 81370236092436) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 990868890009960460) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 882796790993436708) (lf 13221666949)) (node (lf 31338833174565) (lf 927843788759089210) (lf 8560235114981610897478) (lf 31338833174565)) (node (lf 13624713357) (lf 8855364991469339918380) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 1098983324385181746) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745239183) (lf 3416479) (lf 118758396592166) (lf 11745239183)) (node (lf 91277957943849737030778894) (lf 6346382602065745772560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852499013) (lf 1135026961187029044) (lf 7852499013) (lf 7852499013)) (node (lf 138554908754148) (lf 1099008064269221996) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12416360585) (lf 981891931620196380) (lf 13153894460) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 9297915703657241051164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 9298167937122211463254) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 8117450172732132589576) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 878301994572759086) (lf 7305793459875714990136) (lf 1319067)) (node (lf 1564859) (lf 1134999473396023336) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 990873288258060308) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 9003056020057410568204) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2751602697) (lf 3391829) (lf 15570108452) (lf 2751602697)) (node (lf 101166412513416) (lf 981890282822516800) (lf 9003056054142271029322) (lf 101166412513416)) (node (lf 43435743043599) (lf 819750793317351470) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 891820484734795844) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956873) (lf 138551552344099) (lf 1098969576328626214) (lf 9731956873)) (node (lf 133603213631667) (lf 756683910288834576) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 7896071256936496496698) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 747672307484622856) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 107213658423336) (lf 115462009143366) (lf 6107144219)) (node (lf 106115288719529) (lf 927827290380206108) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 12818907144) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 8559955859918876213260) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 1135014320159031342) (lf 8560280143281303289912) (lf 4362346525)) (node (lf 565315) (lf 8855364989270316662824) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 127550328922148) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 9932603412) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 882786895388966932) (lf 1335429)) (node (lf 1400995) (lf 131954482479156) (lf 1044956066809086012) (lf 1400995)) (node (lf 7047012421) (lf 837764092583641132) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 13154115652) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 127550328635428) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 1008923977362178134) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7718264915) (lf 1135007169977434164) (lf 7718264915) (lf 7718264915)) (node (lf 16175194345) (lf 972888576562495562) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004465171) (lf 981891930814890000) (lf 134151828045866) (lf 29139004465171)) (node (lf 64325524332597) (lf 79172890689552) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 8855401031261475225664) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 8560054936911655288840) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127537679366701088780) (lf 783720904101576748) (lf 127558113624156) (lf 85837127537679366701088780)) (node (lf 1126004372998013082) (lf 8265123215508996046876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 12818939916) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 111060070252556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8560235087493820203028) (lf 4630585349)) (node (lf 127005338443943) (lf 981884785264377910) (lf 9002956971651933814852) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 8264979109117012951084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 15838576735) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611021453) (lf 3252619) (lf 1062968266563715108) (lf 11611021453)) (node (lf 11611226252) (lf 1080987068958376032) (lf 11611226252) (lf 11611226252)) (node (lf 6241804357) (lf 981897974504865844) (lf 6241804357) (lf 6241804357)) (node (lf 16309182643) (lf 990910671653404760) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 107212853116956) (lf 127555295051826) (lf 12282159239)) (node (lf 65424633258007) (lf 9298239956233342550032) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 963883578008715342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 9002812823478508863496) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990878240020267148) (lf 981891932693938220) (lf 8560181060790966075442) (lf 990878240020267148)) (node (lf 68723839311917) (lf 7084333443002902364200) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 9932890132) (lf 7852597349) (lf 7852597349)) (node (lf 1157563658807279808) (lf 7748515293456293724172) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 11408850980) (lf 4765048839)) (node (lf 57728185999399) (lf 981886984287633466) (lf 9002983994349209714758) (lf 57728185999399)) (node (lf 1941701) (lf 8855401020266358947884) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 990893079467360312) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222791) (lf 3359103) (lf 134151559610406) (lf 11745222791)) (node (lf 855780147877691534) (lf 6862891436130552741904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262711205908) (lf 131949449314356) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16913440996) (lf 76974940848136) (lf 16913440996) (lf 16913440996))) (node (node (lf 14563942537) (lf 1080971123422527516) (lf 15570108476) (lf 14563942537)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 9298167939321234718810) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 9002902895471056437256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826977) (lf 878307492130979886) (lf 8560172056890246201400) (lf 1826977)) (node (lf 11806208975238779568160) (lf 8855256902879259574312) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 1098983322371915796) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 882786895388770324) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11342520453) (lf 3424599) (lf 97860561813540) (lf 11342520453)) (node (lf 1044936279962468488) (lf 1080971125838446656) (lf 9002984000946279481426) (lf 1044936279962468488)) (node (lf 16040714443) (lf 1080959575597154350) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 1004418178778546244) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 878294295977984016) (lf 9002893904764476096550) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 7084324422609508073488) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 864793391090106426) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122617) (lf 882780298319003656) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550643867) (lf 878304193193394216) (lf 129755660517446) (lf 12550643867)) (node (lf 105565532897448) (lf 1080949679992504348) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 828737104602660872) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 76969840771084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6510092321) (lf 107214866432052) (lf 891820483057057852) (lf 6510092321)) (node (lf 1614019) (lf 963862687287787560) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 972868785353195558) (lf 8121098345) (lf 8121098345)) (node (lf 3162407) (lf 118757188632596) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 7305793440084505690132) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 13087211572) (lf 1099005860212703292) (lf 88255274414894044227608610)) (node (lf 7047012361) (lf 981879282806980652) (lf 7047012361) (lf 7047012361)) (node (lf 16040960235) (lf 13557555274) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997286160605194) (lf 3244397) (lf 990899676335603748) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 1135024764781297750) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 1008908577555300404) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952553) (lf 1062972121162809418) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312403) (lf 107212048367632) (lf 1098971775351881770) (lf 10537312403)) (node (lf 33538661720085) (lf 8265006115321614434320) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 8855419045659984740416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 108860778528776) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736230924) (lf 107213926858796) (lf 134155988795496) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 1134992876326813724) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 882810539720867852) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 127552744914956) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 9002983966861419020308) (lf 2483200005)) (node (lf 127005875364007) (lf 1080963977066709046) (lf 8560280149878373056580) (lf 127005875364007)) (node (lf 15772377291) (lf 7896071249239915102252) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 882803389875388466) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11611119757) (lf 3449251) (lf 1062977062656868388) (lf 11611119757)) (node (lf 129753983303820) (lf 1135030264486920288) (lf 129753983303820) (lf 129753983303820)) (node (lf 5570600981) (lf 981902372551442484) (lf 5570600981) (lf 5570600981)) (node (lf 66528306159669) (lf 1098997064119550015) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12416376981) (lf 878304192388087836) (lf 108863999754296) (lf 12416376981)) (node (lf 93696104730989123407855638) (lf 756690502795198492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1008919574282502222) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 8560117987306438590472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 1080971124496269356) (lf 9002983983354093436978) (lf 270351)) (node (lf 68723570810909) (lf 837761893560385576) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 81370236289044) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 8560181039900245147660) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 12348489764) (lf 13355786375)) (node (lf 57727112224777) (lf 1080966176089964602) (lf 9003074066341757288518) (lf 57727112224777)) (node (lf 1941645) (lf 8855419034664868462636) (lf 1941645) (lf 1941645)) (node (lf 9298240007368016167084) (lf 107758515421244) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 3506559) (lf 7231952430489609371686) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9297861653864642740240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 8855301946572114755638) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490509791368) (lf 1135014318951071772) (lf 111063828348996) (lf 972865490509791368)) (node (lf 35737953558569) (lf 8264916049926136627228) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 1135030259722158176) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054703836) (lf 8560262102494514708488) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826971) (lf 981891932828155950) (lf 8560199078488010473528) (lf 1826971)) (node (lf 11806492703664705568800) (lf 8264979106917989695528) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 105015708942372) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 1098959680723779604) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 990889780730806308) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1135014321366990912) (lf 9003074072938827055186) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 819750797746552878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 990899676537126980) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 89619861766160) (lf 8707854085975643488294) (lf 5570453523)) (node (lf 33538930286643) (lf 8264916043329066860560) (lf 33538930286643) (lf 33538930286643)) (node (lf 729175) (lf 9298086856935755857978) (lf 729175) (lf 729175)) (node (lf 66527500640313) (lf 1044909887320260616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 981877088682983464) (lf 120959835799626) (lf 12550627467)) (node (lf 67623924949035) (lf 819740902141902876) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 891787499385962504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1044912086343516172) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 107215269134388) (lf 1044942872669356092) (lf 15100813469)) (node (lf 1613893) (lf 8855446054063609479208) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 882798991828877354) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506473) (lf 134150351650836) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 8117450179329202356244) (lf 1597579)) (node (lf 1368103) (lf 138551552344116) (lf 8560181070686570725444) (lf 1368103)) (node (lf 7047159817) (lf 1135001672419278892) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 14496292952) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3375473) (lf 972886377069330468) (lf 9731940491)) (node (lf 59926403964941) (lf 1080983768276009050) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 927847081589604404) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 990907373118521426) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175955) (lf 878294296783290396) (lf 8117540263416377835562) (lf 3691175955)) (node (lf 93089501971846011145191444) (lf 8265069165716397735952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510733439131) (lf 1008911877701107776) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 120955406614536) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 878304193461829676) (lf 945853783786094642) (lf 88521223348365)) (node (lf 68723570860085) (lf 7084324435803647606824) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 990868890211549196) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 8560117989505461846028) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 765703198936973348) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 9003074065242245660740) (lf 8486285992611741450374)) (node (lf 1810635) (lf 864785694508711980) (lf 1810635) (lf 1810635)) (node (lf 16980484331) (lf 972875382422962226) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301739535) (lf 3187075) (lf 8707628905994274553894) (lf 5301739535)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241853461) (lf 1135024762163740724) (lf 6241853461) (lf 6241853461)) (node (lf 8121131061) (lf 1098999263142838335) (lf 8121131061) (lf 8121131061))) (node (node (lf 14564139159) (lf 927848736091652124) (lf 120958627840056) (lf 14564139159)) (node (lf 101717107859607) (lf 8043537106642709839900) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 1135020364117508174) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 990866690986704904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 1135014320024813612) (lf 972878680487854136) (lf 778267)) (node (lf 516155) (lf 981877083783725096) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 909808494965243924) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 9002983962463372509196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 13556596772) (lf 13355901063)) (node (lf 101716168335497) (lf 1135009371618508858) (lf 8560262138778398425162) (lf 101716168335497)) (node (lf 15906611341) (lf 9298167914032467279916) (lf 15906611341) (lf 15906611341)) (node (lf 7584211023) (lf 118753631862844) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971784716) (lf 107215269134371) (lf 909818389160493094) (lf 1224996691971784716)) (node (lf 63225878470707) (lf 6862945479326081286160) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415315) (lf 1008906380142968886) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 666607514057605128) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320413320) (lf 878297596123529256) (lf 127556503011396) (lf 972878685320413320)) (node (lf 66524816023605) (lf 783712100559470620) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 666607518017028104) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 8707908112678497615880) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 1080971124630487086) (lf 9002956965054864048184) (lf 1826959)) (node (lf 1153027620231119008) (lf 8265006128515753967656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 122609640030244) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 8560036929110215540756) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10403029131) (lf 3408225) (lf 882806686598234148) (lf 10403029131)) (node (lf 129204361732267) (lf 1008919577168183374) (lf 9003056061838852423768) (lf 129204361732267)) (node (lf 16175079631) (lf 9298023799943902789678) (lf 16175079631) (lf 16175079631)) (node (lf 62129856946281) (lf 909835982755938374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 837759150552727568) (lf 11408998442) (lf 14161191059)) (node (lf 33538661834789) (lf 783705503489703952) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901719) (lf 9298167921729048674362) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 747672308961034248) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 120960372670546) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9297996768450533867548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272225) (lf 972852292678778888) (lf 15101272225) (lf 15101272225)) (node (lf 2056415) (lf 8560036924712169029644) (lf 2056415) (lf 2056415))) (node (node (lf 12953329809) (lf 117660831105076) (lf 1044943972181000252) (lf 12953329809)) (node (lf 5839118407) (lf 9298239969427482083368) (lf 5839118407) (lf 5839118407)) (node (lf 1080992019110461608) (lf 1062954526829281322) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326251) (lf 7969795161945964691476) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p38060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e0f38397278b05940c853c3897248aa9e0c4cd097248b29dfc179018607829dec7990ac64ed4246887310ea2344463887d10da1ff40da84d8a777170430053b98f32140c2a093a5276f07a444481910fb320e43ec539783de4e5a9dac1690e2e123428b53b383f205529d8c71f0715343628184f91a1915e62af857887f701041fd53af8ad6159c28553ad8bb21802334c66b0cd216aa9d5c3c9024e0d129d4c55f0f321ff437c93a7910222d645b88b4a74b157c0f485410ae94e8e05581ae9a1f343c2468d16a74317642fe539fa07648e425b9272a73b1dcc3bd874e89431abc250539b82da02840d350f38f46192c3a850ef8ad64aac9c286e309dd3f867f090f3096e43ba903d015240e12dc8fc5399a2c63fdc25b91848943042425053978abe1e842ba9395a6320f529c9c3f30c4a16aa9c8c59b003209021c6c3c707194e3e0e381d102a91ffe30780770b1609dc449882b0ffd4e369be938b83e207440d5538981fe128a9c3d381270b015412053838ad215ac24e53818bc217743c5537f84f60e2a170c20b05c14df60f88154a6f70a9c7b5537987ea03fc25053778e3e0e32853c4c9096e429a986c7a326190f7e3d383dea6eb0fd4250537383f205729b8c12706954dbe1f885d708114b3610685d90479201e9668806a6db02f4162536b83e6156c9b3438f878e0e3a9b4c3c70e3e0e3a9b3c16f03594d96312808d051d4d8e3c786bb0e790b561e582d4a6c30f140fa83daa6bf0b449aec6770ce616aa9adc20900ee09e2926d24d2466105c90d524d883a1044926446f88de10ea9acc7910e794d5e09484eca58f0fac30a92c726a14d560e381d102ad4d4e1e386a10d4a0e2a9a8c20900f609e27aec1c703a205723e7c87b0f9d3d4e7a98f5d096a3d1a955c5e325554d3e0898190911f176499347fd8a0615d23fdc3c50f5a08041ef47c78ac6214c42b88d1114e1f0c43880df036a136a3dbc7a70ea9047e0f6879d0abe19841e180bd06e221f444188d1114e1f6c40388cf0f8e22949a482c501be0384342868704e6173c02580770052183c2d682790ffa1fec43d88af0f6e223c3f980070b1608a408f86d9038a1dbc0b08705071d4d363d6934b84020f829a4c661078602f41615347918a231c45053458f4e0f829a1c6610c5e1a129a0c79507a54cfe2af879d0aed4cf60ff83e090c316d4430533ba5921f8a405c8bf1015057e0af85bd0b7248fa0afd09b0b6a42720adc15b0392057a19bc3c1066d4c5e1de931685d3009495982e906914ce62b592b5004a05ac0f05337905a4cd64688806831f157c2bb818f266721fc998c8c70fa54cbe0fd932d82520572995c79d0abe197c23593298d0e4b3442953278e361c642d5423f841a08fa955c20d25550f8e1e283e2a64b170c2fe53238e3a154c3aa532182ce146298fc6610d0d4c76330822105894c6e2af81ef262e15dc98cc835110b221c442531783de0f5a98ac04301f20092989c12703f60da40ae53118e2e05a41be530f878e1c9c986c6690f154c2e2b483c70e521e2a984c6af02120bc2983c0c703fe03ba0d8c69f0d9506be0d781c703614bd62c592f50c6d4c162d9821aa60702242ce859b0b2e0a440b98024a60303a403952ff8e3e1e2a97ec7a30e9d4bee44b87e6a5f31cc431b52f78b26163420452f5912a22fc44552f3840a00cc152821ca5e3183431952ef8c1e0a7c31952ed83e20562975c0b90332067c0f04897915e225a974c6e702660d22423c847117e1f8a973c141026a0782972c6ad0e520bca971c5bd063a0872970c6e7026613b296fc847117e1eea96ec1cb03920b543c1834aa5b719bc16a52d98e3a14aa96bc081017118e62ec8261067e017412046358c72161c31a52d5828604dc0f052d38c1a18da968c5ab0cf61a843c540f981f603e40f052c187960b4a3acc56d0cf211da3abc7570ee21d62951c21125451fe696087f8a59f1dbc34388cf259b234444f52cb917e211a964c8bf0ff121863998636907704a40f047b58f6a21823d9c7b31075217e42588af10bd4b1e21587b90ff94b1631b92c3908e4b0645f8894a57f11448a3484f8f221a1a3f8c8c10fe10b3e1e582ce8f731ee442747ef917e1fba95ec3ef07f5203e40788af0ff54aee07f811aa573220c95bc8a70f8d4ad6096813100494ace097812b00494ac6092812300490f861e283e0a55f1c740b8852aa55b02f407052ab80c20902954c1f507c1336640f88d111850f561de83d48d9f03f417846c98d9e16443644bd199b20d7c1a8835d17a133669548cd906a62f8a954c35506c22f22953cf81054a4432952cf6b20d233a614f904e985f0a947cd4c2d99d20e9c1c98c2d0a6630ba674cce9073630e42998c3a99d333ac2998ce8a54703f435282f0a54307240e881aca53f07c4093815ca53b072c0e981aca10747ac18c9082a33b131c25791de9e97103c20e84191e9508661028218a0df08342cc82e7048541b6836919d20de424417c91a4a0db41b418782f7061641ea94cd299061e0c2c835529b8ef21dc40b7838ca0df0bf4189906ea52f41641839126a33b4a5c836d19d06060c64836519da1120bfc8ce5299a0ae0c648a25297a0fa466c18391c4a52b1de43bb929380b201740f0529186d6049c0ad528f8086046a946c2a7053a3e02945c29d0546413a944c1ef07a5) (ReplayFast.packedGroup 6 0x10aaa29c5d9047d51460b8852ca89f197c234544d80ce0382a25c70b0a31512666594478a824e52a22c5b9054a4bcca21d2fb0c6d509e0f49426a88314fc9ca5429a85211a221ac435011d50fe2428b0f03ca019ca01543d83ca11e4a018cb30f92197c4548686a877054c1f15439886250de0bd94358e5214b2344c78309dd1a0e344875f0d0550ce0f394318f3e0f52a0cc06701c202fca0c540188fa5002a17c7c9106950b606392c0a8571e841ea5429884a1182a13d3e1284b4ccc0c95423910a20229cac7a1272950860ad812706dd507e05f8468a83b170c300541b914a1a1aa0cc47b1965505e38e852ca82b11e42418cb3199e02fca09c65f28230ffc235540f906e22aaa06d3fb0af1502e41a888508554e569ca842aa8130ffc211540780a601caa02c1670e16123428b540381c202fc23c8cb2a80332cc9ffc5f30cbe1a1a9fec42b27f7221445447cb8f9603829fcc8530f854fde33792c0a7eb19e496053f38cce0b129f8c5c50bae18029f7cfdd27314fb607087cb0d0d4fae95b87d4a7d31c2c28b5347a68e1cfa9f3c1d902b94f9639f93e3915a21fa9dfd3e1277b4ae407053b584a2419a9d4c88d10f94e1e0b88cc480a7014402981e0a6ff17042fe537b838a224a9b8c0df0d0a1f2e3e588aaa6db02fc070535fa0b616ec83553438f26150c2ba5341896a3fa2990c8a50d094c6e33782d0904b2094444530d82121abc17953058012005408d53018e7a16d439f411f878e047a166c3cb05994bae02192ea8fff08243ff446f87e611ba174c3c905d10b4e10682d2a5f31b549de52e38a064ea296ec3c926e14b1e1e5935ea51308349c3418f83d2063a877c20d21dd1ff63cc87fc91b31e449a148d78b6a4be246ac3bd2635234e2b493be91a315849da48c78e364c32462c07b258d2306151937a917f0f0c9b648b787964dfa457c3bd2681229e2b09320910f073496e487b806e4b8a43bc205260920e601e9300842b081410a43d7877a0f5a161c3c3058509e6104827884ef082413b442f87d610ba2bbc1eb255910ae2af857686730f0419c4229840e08a2113c207044d0b161e182c486f70fac215433587820cd2199c3c106650b8e1df837a858f0f0c16342c187860b0210dc2050435085e1028216843b081410e420b84160b8a249c3bd25110f4e1de83d287a30ef41e843cf877a0f3a200c3e908010fb61f684928a33158428c44698aca11a23edc8390fb520de41c8836904b20e441247cb90721f2a0e2c88703891f5e44387d690b3221c42c4845910e21da3e4c8870f9120ae44388448fdb20ac3f647c190561f023dfc87b0f7d218e43d8862914b229c4524857914e215a421c8a710852016453880490d322dc4344813916e204a437c8b710dd210645b8840915b231c4624875918e21d2433c8c710cd208646388209007231c401488d91a222323d8c8d10f6121ce468887290d72344435485391a2214a40fc8d1103d20564688814913b22744564879913a21e2414c89d1051212e457884a8f7b22bc3de481d91822072445c8bf1115001e45f800690b722fc42d476f91b21dba467c8d30edd224e46b876e912323543b7488d919e1dba2c5c88d0b15222e445858a8fc3224c2c547df9122162a0e2c7df03891f763ee81c48fb71f840e247b18fb60712003c7b1000d1f4e0f4855f0aee21fc46387d302ca0644462870d0e7a21f4468881f06120df21c0c3bf07010de61df837886fb0efc1be437f877e0dfa28bc5610a2d13662b184d889af158c26b44db8ac6136a235c56508d510a61f58428885b0fac216442787d6109a2bac55f0ae915c62af85708ae7157c2b953cf83de4f3a9d8c3c727610fee1f783faa5b315a496c43df878a0f7a9c2c20d27094d5e2b59356a727083c9c95377878e4dda9b5c0ad26d54e261fa9388a7c307b499f53178f424c5a9a8c61526a14bce2dc92f2a5ef015c97b52e584224b92988c3bf26214b6e1e592daa723171495e52af8aa64aba168c3cb05a10b5e1e582d688ef15b423b4289841e0a22146c20f05190a2e107828a8a4f15a4293443b87e610ea367c2110d9d0d1e1e4834686970f241a5434d87920d3224ec3f509390e461e3839087170f1c1c54389878e0e22120c20d048108f6106823c84870834121428f841e0a3a176c21105d90bc610882f0894b0fd4252449f87ea127a11dc20d0475102e1f8840a89e315ac27844ef8ad613ba276c56b09d90d161e4834486930f241a452a9878e4aa217ac21105e90bbe10882ee85e708441794291841e0a42204c3f1081110161f88404880f0fc420344a387ea128a274c56b09d113ae2b584ea87bb0f141ee43db878a0f6a2c1c5670b0514be2b4852e8a5715a429545298ad214a2296c5690a594e0e1fa9382a6cb083c9b245a98b524e429efc1f526894b862b592e0a613084498452e987924ba231cc20d0c714f762e186c685a708ec12085dd05a54f6e2cc86c68feb22dc3fa4817916e205a9ecc66f0d313f860b781a69fb73f6c7f053d783ea0f829eac1fb07c10b363c582cd03c14f4e06780cb00494f462cd8019047d4f3e2af87a10ae94f367f8914d030a3e527eecfdd09561314260901aa1d30e5c9e44fdd9fba12e425a901c9fbb40ac266922889430fd42504fdb9fb63f7426690e89fb712e425a8fdaa7970eb49e4c541272d)) (q (ReplayFast.packedGroup 6 0x7d49c38f9508a63e6436487331f350e065879371199e332ca0a8381183a533466993df0ab632a4a6794d3193605bc38f94d729b20a8483484410a5a14cc66254d98f3a50ac8a888351066113c44288a5228e15e420c8682a9af0a941539058a9a730743ce8395285620d44198885114a15e4a6991510d06113ca6ac419228d534e1529058a9a30a7c34254cfa72a0a8483254cd870230746658b0f26e253346549441875e5102a66c381183a333c3178b0f0122332ca0a81f526c24e1c9f08883114a1a0c2f994c786da2f121c0c09119962c3c9b888d9282a0e0465494b9a8ae5266669947f8caa0ae2a2bc7b9253a284464d83992881285641a88850af128460b794b88f7314c42299395056a0e64248c27b19350e060488ccf0f3a2c3c9b888d9282a285450881f527be0f846698775298e4e1c64d93e10e1a21f443f8883103e21cc45688a5092206b494e816102e24b0466282730a2e14641c0869d00f2515c34287390d06196c32f865d0b5e0dec3dc87dea8af18a415c449190e6207c669870d077e0a4c048879d0abe05fc50a8a1108a6154422682b5198a1b2413981690a2e1464a2b83810922123c03c947f0e7212d48b0547f8c5618b4399947f22c61eec01a8098a6e307ac0f68ca9269a332a46ccb0f18e202f466788d9269a32a43cf9499183a531406f937128ee1f0c14e9335269153163cf941503ee2c3c04894030aae0f54a5bd367072a326aa4ccccf18e223649a68ca90f3e505458780bd2932037c9b887c30c524cd49a48273016e0ad2a4cd41518e223640fb80912932334c3d28559035a4d9c0b68655056a1d543118290a933333c46c934d19524cde3cf941503ee2c3ca01855707aa4d9c1cc8c9a91b3333c58780bd282a332c3ce88d919524cdc06f937128ee1f0c99a9349053a307405b9498a66f2364654879d0cc20244a4c8c1d266e1a1444f88ab266a20dc9a4829b28554cde153829f28564cdc9a4549991b232a43ce80bd29324f842bc8531254214fc66994b7269209cca60c655056952de2798809266a1f2441680e1262e01941a781f102b923663ce93df19a6236404893710c5e02dc60e48d9a7be334c0fa879d270e4f844419499114a236460e53878a6214d49c381aca933198443e8883266a22949a4868504e618a415a54638e3a152c3aa5449800e1f8c10e5371817a19849b8543f82ca0e5c0c9543d87621e541ea4665874a1992a0cc0bd01bd50565878b7128c62f14a0c84832982333c65485f300ce1eb4100943f287a1f0c3c8885319a650542aa8cbd0a12160aa0ccccb16e2518c58781e52892506495b888328da334c3d18649298a10ac3d094cb195151b62a1879308555066a0c8bc4a893332c5b89463178a2c3c0f28ccf0f3a52dc66994cb195251241d68397183a326ca5e871f18e202f433094c327c214c40c5853701be33143e1817b28da14b442994991965532e3d393d4a96f1e745e281e50a8652242158ca910fa4cd440f94b7229a0ee41d28c1d1936530c63894c9a7aa531e13d87710eea0e3c0e99472a987220c45292b710fa4cd405e8661263e22fc12880e0a8c72c3ca3194c1269a32a2a60c483199e07943cf940328620eb41cb83b1183a326c669948f8caa1c7c3d285550ea952261d89488a8c7332c58794bb19521e8412281e528c6334ca60847b0f46192465980bf298a10ac440887d1106530c4348853256e326c38f87510d6614049ca80df01c24f2c0c28c1d09a252f4208948ea98b14c429b87550e3a3312a61c39703ca222441b942aa983332c58781e5142a28446679449075a0e5c60e8c9b297a31c405e811f27c2062c29b80df198a1f0c0bd9335297f4da41399348a97b1c7c32a827b26d20ad40e9845528e61dd43aa546383ca0ec4a3154bb83f652caa5cc27b28e61df41c754b788aa114ca5b83b9074a307464d82b504f609cc9a48c70a96f522c60e82b504e64d24638827b19360594a5ac70d06fd52ce1b683daa963186c14554af8b964af241dc56b107552b63ca94ab87aa1cfca54c8ad105d210e4218882a94f046408b8024a94b09d41bf54a390b2224aa50c86f09b5527e284932ca80720cc452883510b21f24a01540da81a1a12a4ed3d32581526e3ce93e527c152662128468a8e31e7ca384673859e0b54339828ea92f4ae42bc5495a66a1f0aa49c1d902a952460fe8582a91f11ac3338c70a91b0d3c0aa547d818211aaa01d47d280551260f39448a917150c34d548983ce518aa43c7ab111551a6394852e911707eca34416382c6064234dc1e901264f84a138883037a4adc06f46658e1a05941df85430f2607a42af887d10fe207c99888ad06fe0df40c881930e7e1cf498080770c1e1a6c0798633112a4b24405888b04ee0b8436d866511195216038948383f203baa40c127069151fe405888b05c21b6c32e888ca83f197ca0f547d88f232cc32f947b817e11ac20b8686a8f31eb41009468a8ef02f4a3ac3d5285e037a175c72302e60bac1c8547384f64b02a38d43328df503c342546d886251ae0bd852ca8d30db41f154678fb22332a32c1690e2e0dfa9f5d3eb01bd518e2a19394a8c305a428c545f85ca0d12a2ec2910565516e0e581d902ad515e2989456a8b3015411f54578e1a1e4c2a88cc502d20dfc411881f110a211446185750a2e12ac39e5455a7ca) (q (ReplayFast.packedGroup 6 0x7b42bc556185aa19cc3ba92a8aabf150c0c9555d8fda1f82aadd16d0822457aaacc25320cd4f8e9f18740aaaf3c448a0825720ad55564408883116a229438087690d011f5645287d4a62b02041079314a84b07a40b38537284a15d2aa9cf97054a419aaa8c5ef17ed3d960c4818b1ec9553e831918b054a3e4aaa6c13309e1552e3859454985f41ac6179198aa931b5437e554782d6069a081c10702060782aa2c5f30845550e0d6936702da0a3aaa0c53d085954fe1e3816f03c154f60b7838eaa7705c421b852caa730a5c6e9443582da033421a5537a0b23e2414b90fea8cb0e5413a9464aa6b17ec1365533a9fe41b2a98c0812857186c146480583de50aa400c71728c10aae13a839505562004402933510660b0c3af83d4aa5f156c3aa552d82de4dda58ac351162954ae35286caaa5315640fb9366aa4f024c7b5540382ce14ec9a74605911a500a301c6030b1a1812a92c0bf03ca548ea369521a572037aa8fc0cf046a0b523eec7dd01bd547601e80b8aa1f543c0ba82ecaa37171c3635519809608a2a77c67929dd545e167951583b20d32a87d3092a1e0bbaa89c70b0e7d5446a61811eaa1f1ab429552e58ef64b941a453598a7e4d62a86c12b0689542e234950990ae220aa83c0b726cd54161a286e105e5540e05b81a6aa030b6c98854ff81fa0bb2a7ec13309dd4d669ac93e327c153ee09484eea9f315d4a7bd3e30e7951563c99454a9eb4f4c16a54f387ea0fcc29454f185b6449aa77c0d305a953b60b781aaa9d310e4a6dc1790a59528632f87c30f92214c45494da90ab528442a54e582ea0782a71c15500ca0382a6bc70d0e1633eaa69c36707c652d63b9877529695346a338192a64318bc3c993e12936220c3b29320a98f010c05c47d38a861f4aa5cc27d258152de16c8348a96b08ac16a81d9069552662f1806108154fd613d816381a64fd2087c10f02c551ae032821f0bca09baa23c5c32579500601f805300494e8e9f18574a70f170c365532b82e215340d64cd383de4e52667c58f0b3e1b2a665c28d05121894a3542e585020b9265ec87510fd32ce1b487fa99530f540c98c9b8fae20d2638c0bf01bd30763d593d4978b1df4a39438183960f820f1c381090e078a172c2e500492dc63d5933c83c70e0424281e28f7305943dc4a178cc24c74509c8070d0912460b5816d0049078e6658ccf092206dc0f181e903de2dc46548381015a11f4659879d26c24f7c1f0836d19a61dcc5e293870be6500499588a907fa0ffc4428cbd0ae204a427984ee8923124466547b9874a52d2248c38108fa32cc66787b901760304638849116e20e0405681f3142632a450b8c1d29ca4d9c64d94d3072a3e2250bcca9070202b4a5c4a13870202b40f980ef0f3a4d849ef83e119a61dd49c382d50856097c4418bc5114a5002248cccf142632a424894471839124666787b9070211f465980c118e2284c65480af0922538ca4c4491870202bc2988453272a0ad41cb84909427535c1c047b9999e53441c080ad03e611f465994e90f3a531c654942b0f723074a7294b68f730e0405681f3142e284c3dc93a3253a06b4077816b02da00fca75c06900491ee61c080ad08fa32cc298855b08a610ac66982b510fa1ee4139933511b231c2a63c381015a07cc3ce936127be334c9c394c7085553a632f879d106a20cc4428859114a15e4a6dc46b08261a1aa68cccf29a22dc41c094db183a53a466993451952511e1d69446a68b07fc9a254e98a860ee48a654db999e53445b894db1952538c6698381015e51faa71c54307624532a6dc38116e2535e3ce933d03fe1e9c1ed8cd328da531e44188a52802531aa68c38108fa32cc32f879d0a621134215887d1106214c452846b0d0e50042078417178a01c478a54c582e206b2a0ac51709561ce23eed2b70fb9500e44f8684a7db17cc03393eca6e305bc9b453378cc202f443e8883266a4adc452934929a2037a587c7730ef61d52447c7c111350e061c08483111e30741c0934d195250545879371199e531499b85570f3e500c22b9431072a0ebc64d8cd328831e9438f8754a66f4d3465481f71f120e541d78c9b19a615649b3488f8702120ca0a80b707024d346548ccf161e4dc499b949887032c3ca0a8ccb0702223ca6d8c1d29c6533c65487a126e21144a2094d6a9c7533c65493711f125106a20839519a6326c38f87a329ca19243aa54dba82a02dca6d488fa82a0e04a678ca919962c3c9b88a1714260244a718c1d29ca4a74a208cd30f4619243ab87550efa1c6c38f86991936170c1ca94e9111e4b6aa74cc9b183a31c414594e784ea43faa72c5310ab64e541d78cd2a9c70244a6d54e18dbe1e2aa6fc66708d15376354878aa9b70e04a6cc64d0571533e0fa8cc4a86b4af42304cc58f560f8246cc66705850e066658ccf0702236460e879d282a2c3ca1a8cd327be156c65494cf0886115c22894d7072a326c0b7871f0a5a3314a6c82a30a664642a6cccc50a664192a6bd3712856451c41a88850f9215e420d80e2a99f505460e943519a64f7c654855b1f120e5464d81f126cd50d631794cf08aa110c22b919122a214d41d18cc5193605c4a1a54cf9f123e641d783a308a632a464d94cd83ea4d9a46cc8d919a65054a2bc0b728fd23661c08ccb161e4dc446c94150e5a02dc7c494571952) (ReplayFast.packedGroup 6 0x1924244554d83d24bfc21555198c921a62a55c79f0cbe07aca0dcedf07ad4d6e3ce93e125ff4fec34352c5815e5212775c79f07a13b7ea0d88329d8f52a439e4eb98ad615a47514eab8d464e0a751c0ff093d3a6618e821a9c8f015c20347418f261d022acc7a50ab255a2722c72902f60e3a721c7950e1652aa720c20d04d138f62af853f0d721ff471dd3a70df938063d192fe9bff0dac1a54dfb82064dd26fcc5d91ad137d66fa830706123b7a6facee3063a3baa6e7c319054208726d9c71d0a4d36ae1468597047d368e03c80949b2f054409f81e09b2705c42974d8d80f218341bd4d878c1e0a7c9ad4d6986760902654c5cf2a31202e373954c8fcb00ec10e47e180f21834962837a841700cc0168ed4840f03dc17f820b040e0872112c7f10fc9088e3cd83d32c2a1bf2103c80b0fc5060e0f38ca880eb381c6e98eab039a07540c18d971b26361c0d3803b0b7e0bfc6b4821d0fc61fac3f687cf01e60f9cb048da31b5601d41b982251b1901d61f38d5b040e0f1c1e58c690446001c03a9600844b356c10383c707960f1416f839718d6089411187e1000e181c03a82909b5703cc08a4da3878e0f146078c11072e2d2a6b4c293052a0a8c6c695c51b45060e6e98eab1c1a060c6d984b7099a130c71d8e471c7a1a8c6d58e350d96054c2e18d69083a390a6d5cdb3099a391c25b84c91c820c5c2df803b1ab6091c10d87e7112e36ac14a86c90e5a1d347228dcb8c1e18da6d5ce471c761a8c6fa8dfb2b8e4bec72282930c0e163cb0686cc83070bfc0c18dab096e13342648dfb0b7e00ec6fc8dcf054608743f388971b9537f61cc8c109bf73ae47008dfb1bfa171cad64dcf9d8e3a8c6ff86a31b9e4bea6e5c60d1b9537e66fc95e325f6333c74c4df99bfa112c6fc4dcf8b1e1b2a6e5c6370e5a372c3648e009b9718dc39692fb0b1e167c3668e309b5716fc01d8dab2b8e3ae497d82931b96181c2c7859f043a1f9c44b88610c6e56e46e7418385fe16fc01d8295043a1fac3e78dad06e60f1c1e48c851ab60cb419480f3098613341e383c5192204540f181830f361bf41eb9615906e22f2b09c79b07ad58461d88c32ac1f18a4158560d8e5a18dab05c0ff251d58261e383c9078a3214643839716c13aae70695411d5636b2b03c60f0c6557e62e095f8ac0b0f1c1e495c0aa830f1c1e494fea5f70f1c1e595e8a59b356c10f82669d571334ae483c7079212dcae08eaa9d730f1c1e5861b2bd1399615282189bd3085c6b8d2fb0c65356e75c84511ab639946e98de9048a095cb024d5b9cca35c46ad8dd30b6608643f187eb0fce4b2c3df8897259a35c475c8d5b1ba639942d98d8f087a113470b8e2325a61834aa052cd9c5a113c75c4d719d720fdc6e98de92c0e35c496656079bd20a4cafb8dd3052e37cab02d5931acd3ae67068e651bd23ae4af2c40f1c254b366f482932bee374c6c682992c0935c622e84472bca58126adcde91ba600ec01383c90796356c02a82430b1a4af47064d5b9ba600b4019803b1cca35c46ad400386e6000a732d2cd1c5135c66f48eb908a235c23ddc7bb25960dea6b8cd71082e3992b02cde9052657dc7068e2d1be6117414b8d8eabf71a8c9ba52cd879237a41e592cd04c6359cb028de91d7257ec70656059bd20f241e585d9048600249c8560383b607340ae5601878e0f2caffc2b92bfb0abc30d8290abf7104470955f98d2617eaafbc3c707920f2caedc28b2bb60a22afac3c7079257ce07e82f4abe31bcc0f155ef8b3e1b1aaf6c6a326f157ae1e483c506dd57a60408290abcf01dc04a55e58f020f1c3c483c907960a4caf285970c4e090c0098288abcb0f1c1e5829305320a2c6f955e3878e0f2caf0c625011a0a42aefc02d060e21daaeec61506f53b1643187ea9d730f241e58eb18bc601841214e4b9c963b1475c86f31d613b1637b86f51d89392e7258e510de23952aedc5970026090aaecc5b9043a4bec969554180f2550404c55d79936064244ec0791139575626e95d380ae102aae8c07b0c2a10b2ae7c079013122763f587bf01311b0e3f4889d0d8557360d3845b0355572e35186c4ab930f1c1e481090d5e0bd2407c0472721000e000800304f2203c10555c7878e0f2cad355c5878e0f2ca58548d83b60734a4655c383b607340aa55c18d4a0bbaadfc397193956f64478098ab7701dc04c55b98e5a1b32adbc7bd0fcd56d602394aeab671a8c9c355b1834a4a3aad7c74d0d9156b6351874d0d9956ae5b28b6307322dcaad4c6f103c5569e0408288ab4b17bc0f155a389ba4de2ad0c4dd2b3f175c205559d808e4af2acdc5cb07f556662e283faab2f1a8c9c45595a572558aac9c3c90796564602a823aab1f0eac457558d877e1c3444655038396074ca81558b8f3e51d60f59474ab13083c10682d08933126427854dd8d5a5372ac3c70d0e7d52e601293d32971085601b8214ab0b07f409485830ee613baac1c6d509fe1be2a6fc0c129bd56060948156aaff1dcc3c18698aafb14d4385879303d251b41db94f6aa1707b405f950b0af155ee05681f3035955e60fd83daaaef05ec394852aa9f31e4ca7c55758186031401254eb80da53aaab9d42f07ad55c60b2870d06f955be32a8754aadb1b941a6556b8f2614d4215556983ee160aab3c7a12ac54a563ba929505a955960f68c70aac7)))) (q (q (ReplayFast.packedGroup 6 0x5c5e042828cae2b030442ac12110a9519e39e946703215c4e36081e2a7474e8cac3485587fe1b7442a571187622d5a2a9c55328a15c3e3cc8578ae1b04cc1a64741a7461d029f1c12109b14ede2a1946d076e4f8a999d3b7085546f61158268a0f34ccc2ba4ffd8f322ff277cd1bd1ffa41e485c4847908e3be2b85c8ad0e8141e6184831d20f13cb677b83071e595c263c9853f0ae9215642a846aae0f07f4b82c4530b055c0e2a183b12d795c060e8834cadff14b4293817526e9502e3d0940b09255bf63ce8578adf71e742b84ffda37a3f527e8cffd1fa15be62f796f8a49b07042354f45a49a3d12849c41d082e424ab7cc5072def1e743408578adeb0ea4b5e56f38ba21002b78c17b02e6128ab77c13306955bb62e58460add700ec10d4339902a0ce2a14c88510b215c42bc8531036e50a2af3c1e72b6f0ec445754d190ea20ba797c0332bce3b96adb82189beb059ca689512908f37d477283051e5d065e423842c832b06540d98196add300dc10c53b982264ee23e9c7930fa55b9e20480cf059d5a76b6f80612d392c4e5898355160942965f08359179d41ce02e82409fa342947e8830920e55b96986834cadc71e64b5a56e18a9e1d3ab6fc061047d5b3e02e96ce9df337d477c56dd87a658543804e3b8d7638ec2bc4f578dae38f27a2cf571e963d127a4cf4f1ec2103c7a456db80be139420556d99a2e14e469256d785b65a02b6ad021236240f2b69c78f0d761bf2ad6c0092b595b26b648c2906a230fab68c36d0c055b3e19f824090d721acb678eef081a3bc2b67c4150836424ab5dc1ef2d7550262398061081120fe36a84ff107d425628494fa90d73bcc84a8411213d20fe1ff940909b621ac41f56cbad962e82421c8430af15b3645888bd102a20dc19c81b507a55b2e1ff8ba2ad930d541af8c20ad8f07bcb5a56c587fe136ab61c6d70df95b060f785072d755afe0ec80eead7b4f3c98c8492ad771e8450a8492ad7315ec24453a98e2e4ea2b5bc01b01715ad628396010af15ace1158dfe8fe70edc60d47bd8f7a1fca04dc6d70e01025e04d8001012d5ac602b936ead5f05bc1c656ad916a228ab55c0c7059d5aa61d58c1a8d03220c4528680ad4f1aec1af91c498675a9c1d5839318655a9e615839f18815a4eb498ba6ad4b1b0435f8c64ad47071c0e980eead4307cc0d3569f80ae1022b4ec6792cd95a6e1b68c3cad3311ccb36569797ca0ee459e56958af61572b49c5ef17515a460f980eea973004c1464de98b7237a2103c69d040d37ee7558dfa8fff5624a5c461d853e1ffa237c61d08dd0ba62d282e8ac9314ccb24563380ee58ca71ec78f1c79552e29a954aaaa7554c8ca555f83d2557aa3bc1eb28ed4be627e92f88fa70e7c3e95289ab264a22b38c5d32ce1598e0829662acb707a4b2d565583da5952a1fc537287d58e62d996389ccb00cc7325641806e5902700c3c71c015a3e2db92d2a52b033c94a541983d65062a45c3b929154e560f69394a80b14eca0247fd8abe1ff298ec3c326395a2614f9688ad0b098cb4256678f560f8a097c12f2ccd5a361d69432995309446544dff824e37fa105c03b0415126636f8498ab0b1424ac25571874a55c2a9dc5512a7550f60f3943ca65707dc995546d83d251b2a4fc1fd293d21ee102887a89271e842495531855a54c2957c569255d5a2eb45968d14be0e5c4aa568d87320ec449a568b948629d41d28938ad1301dc3078276ad0f03e408d54fd8dce53f2b42c5c327595a0e2e985d50f15526e2a1949a9c7b140c71e56818dae0cdab3fc27b1c8959f6040807d25815426215950908d5497e92f92790a1e49b2b3dc1710a5559e62cd85930bf559ce3909672acef017c203567583a207240d4567382e212542a8852aace3185c2e085aaacdf1544251566d8bb61022b35c7890f0615ac09884ef2cd3016c0f0566784620d2aaacc2592ab146c626384cd20713ff67fe8307060a409a7fecffd063a46c28ded667237a0c748005667860e0c1481e4e519ab6092c1238e50accb356c1248d66acc7075c0ea9661a9ba0bcab2fc56d01920782b2ec20d07e2178c993565b8a6e15d2b22c4fd2c8959661c9839716d9595e16d8320a8f7197c05f883510661f2442c88a528f60382338c6710b55595605e952127c123563d088d4aca718bc3c88684aca302fc32f846a840308043d68582ac57363430684632c5618cab27c081051d59363ba877d0e9d53960fc88d329d615a4a72564b83ea0f8a256c4ad098a130c73e8eab1cdd50fe0b3943eac9313d44688cbd0ae5591e0f6956aa87f07a40c953eb83ce024c05f93eb287d59163cc9548ac871a943634db1ab3a36c2b20c311043558fe25f84b31d3958f607e811aac7708743e7c7eb0f9e0452af8c3152be158e612b821aabbf095caef563784be4e12b1ac08105193a9e209840f1ce53a5e74b850f1d4d58ce14d818b013158c60bf872d0ab958be30d828eac5b07bc3d083d726324f3ab15c67d09114e0e2b58569270558a605f81ed292f525c07056279d7239bab12c0472c47172495e5621895e3842b0fc61b0cad58769fd8684ac371a94b0cc0fd05e51f962df87e4ac2f1be445a8890ac1b156c0d55601a74e1c029c1c49f270600342c892bc894b167c25255e3811a189421d55b98d4a0bcaad6c0130171236606088d8aad3) (q (ReplayFast.packedGroup 6 0x42e277ed005201a12d48034c2186c60d6c6104efb84a63bea776c5bd23313b9e8218efd1dee3b9c1278eec9dfb3bf412a82471e013bf677e8f36a087410c12c824d04a64122821d0d92086094484250d984ae092486c50b78b6e16c485b58358b6616e42df923ab06746642668ff49dfb092c77e535fa6be16f42df9162a3bf60cc26684b723bd60ce8e884b923913ca607980f51e5160c68838299231560be8c684cd1fdd60a68b1915b098a3fa29dad3b51e4260a477453b5b05e4ed4820582f84ae0924865582d9e420954774582ba73212e42669158b053095c1258efab04f3c8cc12cee905323c1ac11cf1d218e09248315821a2d2456c2088f1cb03f141427b8a94b03b17c4bee581ba2d23c7420b9188b0332f641cb8b42aab7556c7908f17081e3c52aadd55b082e10748aa58178a16605609484f0a14b42945fe4bef92f62614281897b12e22474874896c97d72fbc27f850717d55de61659778b0274ac40ae5811854a510abdec6af2f79603e2dc821ab01b16dc0af580ba26a44dc2088f10b01345848b784111e45601e1cb8a54afff5ffcc03916d081a457ac03c41308324552bffd16922b6103c8c4510da21a5ffa7a5cf451e966016790841b22bd600ec0190669e97107c7a58f14b007442c14c9194b003440414c905aa517417414c9102a21b4a2c886829520d15ffe87f915105324162a19c79d25fd3b7e3cf8edf28655d3eba781549f533ea4152908eafbb1e6cbee83d6affb09d446c57fbadfa17bc97f57f98bde1a1a816d02d096a407abfbc79f07ad5fd67cb86f31f350cd636b8334afe71e7c3425341a6823fb29fdd3fb0d055fc650a9316afdf44f48c486f323193ede2088fb6a81b1e74a0657ed83de1e842bc931910095faea0794309e5f0a5c7975753a7625d4c9bb57e984f60ac2412d46d104a1ee2bf3c3931a055f960378270af3f171cb214e3b8f3238ea7d8c01502f91e1e2088fb08c3f1e243c3861f05225e7c04281e0ad035a04bf1c1bb06f95f8635c85030a7e53e2befc4f114c95f76b0a86feafb75854b6957d9841e0ababebcb1b076e2c12bead30d10155f4e0278228afa357841594ced875633b266cccd90f715f3e1ce839f170d51462a6945099df0eac1cf8ceeaf5f1e6cbd757cd876e33fabe5c1c907c15f2635d878f03d60d7cac79285ac2a5522940d2810af64a12be3ccab06aa336a5c0c53517015f160f78578af8710242784ced873e33b2be0c6510b555efe138826900d6090a3dbc6550f6d5ef608484a298ef0d7c1ac8c66962b0d4463b4b13962a2c4c58c4b15962a0d7c1ac8b00962b2c540f157bba49a13c2b63c6d706b25b1ab6ec6d706b25b72b79c04f2de55ee60f696e2ad8f1e6cb6357b7af6e0eac1d88acaaf6f2b5c1d48b10ab07158cac157b58822493abd8c1e72f615ece345978aaf630ea4b6e57af8f1e34829d1c5432745560e36a86bb2b1a22c4ac1408f8502023abcfc0892f3d210e4218422af5b1e6c1e957ab8d961d3abd4c6a505e15e9e3cc879b1a395b763cd96dc99bb1b5436b8cdc9eab48c47aa841124955e96bd28419083e3ce2bd2d1f708363d02bd1c3b71a4d5e8690591f3083a3cf2bcfc61f05215e762e19742af371714ba1579983e602ac07757978bb61012b5fc1c92d7d5e565c385371a355e4e09782e88e075cdc381579193ee29cc35d8a76af1f0e4c1d483ab16fd5e3610782b2aee713dcbb94d119a3e13ec688578b8b825d0abc4ccd107622dbabc3cf5716c15a9e1d596a6aebf079c1d4975f19360632bc2c3a907562e5a639cb5f076231cabb8c7890efa1e1c3ba9770af0748e4941840f24a55e062f78f5b24a2104491b577f80fe01f40f0577d808a02e2bbdc0090235493602d840889b71b541ff924d09b55de630f828c97df2fe427d8beeaeef02240f05775a7f65beabb9c5051a215dc69c08242ae8f29dc5318a65127629143c786b90aca1b54ba3576f85e60d32bb6c6f324f9336666c9586aed704741a653a98abe4ea4b2d50798a8641e4aaf576983da3d5abb3d6ad0dfd5d9600980cf0ce5545e107820d0422545aa01c3a9280550262ed9408aec7005c204576180e2049c1b59372aebf079c1d483d2ae9f5d3c0ad575d841a099abadc5e52e615bd61af96f4aeb3079c1d888af2c2a5cfababc5990b3e19eabaad66d09e159362ad86492c992d3e5a78b4b072e303a5a7c3a907262d3aba9c17705195c0eb818afcaea3047427854678a8a519ab8cc78f2e315d3e094850aae3307a4b8c574d82ca0e749a7574b8c2e195a1a3c20d04220d1aba4d3a70dfd5c661db85430d765c642ba5747ab1a1c341d288c30e795d162b194050e1621d44675009a01215ec80557438ba617ea338c6750ce15d065ac83b118c55cfe3c786b90df95cf61db8b50ae7708b403157398d7a4bd2098c4ed09d204c4204573787ea0fc427454d384220fd435785aa86cf0d9ca69822b110d5cd60db846aae6726e44dd85aa936726c44d985aaae630d6404d572f863642c283ac30920e95cb638b81690a2d3146b968c5d09f63142b96c50709fe3132b95c4f70a0a3142b94d0a108224262b93c5ef0bea2e9ab92c20f041a5aaa381d2b509dd1bfe381875d0dfd5c8e0b881a8ae431ae439e571f81aa0782b8ec54f0a595c6e3608113099d5c66440887f116a22b437e876326c5) (ReplayFast.packedGroup 6 0x2442b3941118ca2cc469383a70f3e381ca3a80bb25d550463e3903d303e34ec41f814b22ce51e405694110d7e2c6c1af9144a8232cb42f787970f8e40f4c0f8d3b107e052c8b394790a12024423c94110cbe02fc34388a90f92216406f941303d6344aa08d8511a111f1e596903d1a7620fc28484f3015a02440f19411162232fc36a87c708f232d23e3c0bf0f8d50462ab94112326454c39b84572331504635c81e2965b40f469d848330d62cb435f86b919a134ee2ab84570ead2cb6241883f22ce51e481e8509016e02b40488d23165a31840f18d3b074e5042c35c83f303e052c81e916728f202dc2419153310261ac63083a703c5620694c8ca6b0d740f441f981f0296451471884830a12159c69d835f08c632ecc4883ff22e161461af86bf228960be2cc86cab053170c2fd8599270d40f62419167107e40f4c0fc451303d40f60a5814904e2099c2e1976289b7216426d4d3d8b8e57bc32b4d3b907e155c241847908ae114469d903d02961d5c65896a71a79504605f81eb28ea037c3af879b0f8635244299410b03f20fc28481f70aae159cc4081aaaf4b1a7c9c3577384ce5d8e2ec85faa94716642fd54518bde1c0281ec55731191f1e1ff87c6986f40f491e483fa2ce028c0598557090607dc2b382010b0615643b8877908f2115c228844328a220fc1f88af5186e391c02b9339294e074c0d54c39b0a260bcc144c3787e2028c0598af52562623c61c805b294d2bd62ce9762907f1dcca7d87790ee21e3457a80b7188620fc2ce85950bf63d14bd2972b2ee60e9c1d78a1a907f02dc05680a301660244958981302ae30e41b5811703324f4ca51838f221a30dcb958c3323e647ec208883ea9470a24b8b838d1d07167c3674c43acf2607c7a24c39814661ac0ab4c3783c6264c6088c1315d6306c4cb98130bde0d3ca554af58ef202b4051989915e91f1e3e3941295eb6254c4d989695e71b5427f96c4907f2bd40e0883f017e310c61a8c4b189213fcbe4483f95e22be457d8af30bde20fa57acc37077a51d45788af915f62bd45798afd0aca197ca09870b0daa528a61bcc37187a30d461c8c41187e158c36a83ff09fe197ca09870b1d06528ac4cc77500d6076406a95893132626e13297feb1330564a5396792ffd625e0e8819902b1625697381aaa2cf155c24181f70ace459c2c187730ee21de423c84510886514430197ff015a02ccc3f988f033262449ab883b2712624e2cc924cb123028cb3b840700b661aac47d5812cee055ac46d84b22ba464c2668ff0b10307440e9817102d6127cc3d98811fda622e2649158b11316342cb8656b0ab4504c2a9056ad5b5ab4343588789923fcac41c5390d724e7a6fecc33181e37f460f587f80ae01ca8b3c4830c06142405680b30aae159c23c8451088615f48b3955b2cee10142038599002a016c9ba987f31066204c42d15d083a3c7ac41cf1b083a4562c40c0a3095e12cc706986b1fd161fe8c0915f095e463a8b3c6030a1207dc0a980731c8e05241f18015226e6174c40849f30fa61fc8b3840f22b2143c8ab5167a2ca143c8b355e59c1a5794714588183ee159c0b894510f02501ac3fd87f1a2e35441b18bf2b0ff17bc2f98bf4b0fb46048af84b71fe560761b1981cb0f745748bf84b71fe161e632a8756b0db07941dc80931be95f8eb27986d051d0cde418882d102e207cbf18336b0ef1df43b88698aff71e5cbfd56e5826653f497096df2dc961d605b81aeb0e757a41584a158f3607bc98b8507142961c6093834cb0df17dc2fc9326a8df1e7ca3783d0b0db02240d6586b816e02b4975586984c2180aaa6c79d2a99619e93f8417249d469e07a80f3234d61960c3818b1fcd614e1f89852b0c72cf45f283a517a961863ce87931a49617e5f88bfb0a7a2d0259fc541167d61768c7916b081e4572c2dc5f30d0561667cb829722155ab6b5686f8a5f314cc97c50b78b7e42dac06c62930195ebe3cc97aeaf4f1e5cbd3547d8cce51f2b1cc02d2c7139962dc8e648aa71c742a956ef8dce5bbab6fc5e32dbd12660968498aa771c94a9d4a178786285a89bd141226a103c89b5433a8665bf2c2bd0cb048e419ab4ec5dd2d39615612590c0b0a7176c2d558458f3215d286dd0db04964222953d7ef0dea1bdc8cb52a5a54a611495382971f316146c1484c109863fda946c0e905713e0e12d87f510613dbe549848d154133a69468ce91ede0a647c14ce9854a33a2c27c0572cd9613609d81e0b057418c8c4824b218d40fe2f996f69ed33da414d903ea07b49d425b903ca733485c873824b21214d06c15934127316126c24914eb097612c7fb84c71fd1612e26584c922c5612682c824b218560eec1d835706c6337ab0ec79d2c3a5beac23c0c701dd08f62ee823ca7fb1e749fe8684b0331e74340842aa1f360645f04ecb9dba093c7654f5f973e2ea41ac8b9a9e0743e47af824f1e0543e612c824d21f161169528299254d610e8ca8f2304ae41a2c20d6bf26e519ee2ed84730cf560febd297a0b07b5afc0ab583b9a3e0d6c66a583997be2f341ac8bf8abbb07bcaee583797be079c5a055dd83d22cf29d9d141226a10747884ed79dae103c76e5115883a104492a50d980f657727bdc2a1052a3dea824cfa521160a5c88a4ecd852a3b3259fc533167d410e10782b0a00f4ac49d94f018b76))) (q (ReplayFast.packedGroup 6 0x8042c1855907e207540b8816d0ee611e42768af528ba49d41a793391a8604649c485990b2217ec95e930d2939560e8c691930976458aa4ed49d2a67601420f84191e294ce61f8805700de4ce293ad49f00de49d2a2ec1f70aae036428485830ee608042b38d35025254fcac284850cee5b941b7949f02b20464c3f532bb0aa615c12a824f20812ef60a997fe81b311e43e38d350cee07dc2ab84830ace03642ac87a52a522ef40d752d1880a5e5c69fc5df0f153396b4185fa992b163c2cf8d3e977b13cc0a4813902962ef40f083c929fe356c10f82670c064ed46e98e031c0a0be46724bbd82e205b45de844f0caa193c0ea8c950ea61df4b31906d2ee609c467293b522cf5b7caad4c958c9e18fc3a186cb2e7616642d3869f25a12ef63aa87570e361c6421d96ed0d95036606c8773269a120c2ab87c728ba459c23c8d35090a2ef4ac1816f02e206bc08c8149028e1b2493a860300e6015496e953303c64a9c64a527580d612442ce85950bf639025ded34d08f21f1c69a867703ee155c241856724ea05bca9f96a70352049c0929677026e04645de932b1e965dcebb98602aecf1764133532b8b1a090c13386031e9549d606c945d08f21f1c33b81f70aae06b40d7816d02320a242be9275257a113c2c685c5254a1014b95981aa4eb03642ab87c708f24cac0fb81ad02da15f493a858d0b1e101421d97ff0b82118293ac4830aae03643e38479269a517499581f7035a05b42be84850cee49d41a78c9505125d9cc4484050bf65ffabb3c461254a10ec619972b0b2e17ecbd040d9a69a120c2ab87c708f234d4242867703ee159c2c180d92d4f05bca9f813903515176a2e95fd8f5a4f5aa2ec55703ee541c3e38d350cee159ca2e96a70b06350c3bc9275026e57f40f04bbda57a16342e297bf04864ed4bb381e3177a13fc67257678d922f448a28d0b8d7e342ab53d45d0aae07dca8384790f8e34d4241856709e61b24b5381a9022e052c09c81e10792356c176821f04ce180c9da8ce517a2375c72a83071c69339667281e2ad4f155c0fb95070f8e19dcafec16d2bfd51762ab81f72a0e1f1c69a86772b0605b4a2e95fd2fa21182a2ec041257a17242c7945cab0707dc2b381a925ce05243bc8582a4eb07dc93a549d8d923254bd0918d060644aa6a1d355035132be3e3855703ee06a433b8509195d34d62ab87c72539343e91a97b51eb132de2089162988713fc26d46778aae1f1c94e8d0f1886052c09c850903ee155c33b820f023234d41e587c70906159ca9f81e102da350c9e0883f19ee018c11a94ff05721954364906d1886142465b8cf7a9320b5433c9796996f343c0fb81e30d92159c62181390cee083c2418d35278220fc28484f308f233dc3018d03196e1ae48cb53c187e25272621c1f70aae19dc1078d0f1a6a1f1c24185670402160c3b98775253a310c93ad2a102b9310e16a8137188620fca8f822d06dd19de3e382af0ced2c8e25784c724e920fe08c811707964f4c0f0816d294d19de68793c102961fec28481630232045c69a87c70aae120c0fb85672b0619dcbcb84851646165441f85ff257a556a591c1170232560c0b197970efa1dd409c83cb2d4e54fc0f082cf02da5ceca53822d0c06556c227875516455cee2c985a522ce5b663658752ad4f52749e95583ab124b0416893d3293252761f796792ab54f066878119022e1f1c2ab848303ee160c2ac877522ce5624a4e52738be23be26a1d365051e163c30d94349a7f1c6cbd54d0383c617d46814d35879607dc2b38d0f026a34d40b680cb03c134d60fb85571a1e052423c85830eea1dcc08c81170906345cb9b8e472cf20fbcbff4d17ab1200949e9805505a9343e3e38557035d30de61b93c12da9342e0f186c11801340e2f78bc29a03083416b4cf98bde5d9ca9a4cf780d65cea673c3f307de1182591c6c907de13cc1e58117027204640a592bd0b2216549bc82f327a607840b8906d164533965de8bbb09b62f0a591c6c903c62c8c65b4cc38b1a4af2657c1f70aae121423c85830ef21dc43b9883b212a4d5c926805b0b320354a749388992b1b240f18c9519a22c446558caf1969325628286b91986483465183991929330e35c85050a7249f2621c3f107de5cdc6214caf8bde52aa649c1eb07a9036628484f303ee4cac0d681af02d6052c0a4849f0d9203646498caf196f32d465f84db19a132be6578cc3072632da661cd0119f2136c67b4caf995e32de6878d0909b6344a657c35f0d7e4712649c1e31a062cc46938d3f1ab20e4c63cc1eb195d03663648c7903c633bc3608c931f563d0c68c8d351aa22c9406c8caf8f3e51ec1ea4c938d82330a63cc6c90d722c8cb538d0f18f2324c6854c798bde1e3c26d8ce518f21984ac14c9399ce14e41cf921296471ae4591853924e6484c2468c9307323282591cb23195e136c65b4cc38a72484a591cd171a862c8cbe48cc2858b198416288072a69499e93392830a1e49d2a9ac7972ff1504624683ff2489459e1f983ef0b42164c32b846089b7197c3cb85ef0d0e228c454886f09b540f6ab980de9a77049c0aa4d0f9a1e3494b6c86b924e51f3e01b87cf04352cb691b84b3245920fe106859d0b2a54d23e3c83f303e052c81e87c7165a1b0494c9152965b1f1c596903d303e34ec41f813922ce51e405b80ad0146) (q (ReplayFast.packedGroup 6 0x34c3ac5941a5364f5ac9fcb9f17520d7c5cc593d83e254fac64d8c925815e3e1d895aaab7f56acbc795beb27707ec3d5993986d20f8ab91c1f12e4564de23d9118b26b14042828bf8b0bf0e64bf0507b8a0a347a7ebcfd70632400a7ebd07b1fae0c0c7e6507b86020c6c83d4b3f967e617ab36d4ef2cda0b52c99c78b0a4264c635384a2b25f0d2cc96c5df0dce574ac95c36927550ce636b8338811f05dc04748438f3a17bc2838842a66707a429b9332a8ab150c0f49454b25311f4723570b88a60aca8d5c66d309d3f3e7e791aaab6f150cadb83b12e1620ba30bc6170c321e2ab8fd77f2e3d649e2e395ca9fff40dc7e983071ffd6496189830b2419648e32986430b5564863b983e2b06b4d742d5861b25811ac63b886b099b31e4c2a18cd8a16f1a8c251509bb06a42dc84d85ad2131647e0f8883f02b164761db8cf0b22f408c25e901eb213186cc8b50898b3e6422842d0850de2422256ecae106b22b72c8dcbdf06b22f32c8cc2b901020ac2c8bd62f0516021416a5915a61a4ba2c89c0c705a9644630d82ad2c9d643e1ad8c86aa8b5bf444088412a895c3e0f6970eb21b19243d193d8b217049c83948c1918241a41508f98ae1b1b9cb8651aba3564272c84c27f258d641e2369118b20b16648d2c5910bf5146e28d84a29ff30c1c18c831d1ff1400e8018305062e4692801d01505fe400ac81d213099a47d2c80c54111a950bea1780dca8a31b5427f94508ff30a7431b87f926a1064e0b283a5032537d629e8df4afab5f54974552f8f4e54baaf7c58f2bdd56aead5978f2f9e2deab04c0b70359510ea21821885ef0ca417b9608a87707eca1d54e18ad6538240bc60127b10cce2cc85910c010b8e16d888110fa205c40f837d05c606ec1398333043e0b42c7fd06d03c5557e1d481e28db75d340f146d9903e150c38681650f720e94ac695872602557c36c86db0c39373e2de8dceafc74a8494e81f12a7e5f8ac4ad0fd224a0dcc89940e3807e625206ec0dd036e038a69ac797106220cc45a88a51a6a1c02433c57509a2219c43f41838f2a059c29e8182ab1702fcac555298e3e1e94a9498fd88ae1d5228cc42b197a1462c7dc2131dd10f763d583dcb1f34464a7e58f7861241aa9bfd88926fd4f6e2c693dab1eb0ed499053fba7f64f82c79c453057163c61cf8810aeef0a240429776b1df0d8c98b50c1848e09247884efb9df64302c76c66125ff1e7497f9274a3bf1e7499b92749dfb477c77e58eb8d722f1ac74d7bd10150b8607b82e0b1cf197c42a58e58ef613c2b2bc59d0b2a17ea8d5cfcf23560c1481152878b6e16c42dd92869e0316c4780521bacae486ac71c59b0b2617f2c70c59d0b2a17f2c6fc5970b1e17ea680c20f1a016376a7e96df2ddd636e1e587a90cde1e2ac6cc491034d635e23696b0b1ab00c40c28098b1a716e46b88e64b1a303a47cc5715807e5a1c0cd92e6ad6b199cb8a43398a0e1e642fa835b0442026cb5a88b1036a0ce2320c6410ea1633e1f187ab0c056196c328f6303123e22104c88f2b75001e1048077000d5a062b5856d31891d063c98740acaf493c25a924290230d5416d86d70e1a1e3c35d9681102222c446196572da612fc39e58cd83fa0562c65c7ab0d315a0640a881f2d016326b6f80d32231631e2a181e929f1234693a93192fed1d7629c88d08eb71d743ad848d09b2145c43ac87510d963162eb8404b15b05e4c564e6183e2055a6dbce611cae13246db58c3895e3a82c60c1ff07b55eb62e185faa9531cf4a5497acb17f1e8c36458bda9520f52c5dc3592eb159ee35086a32cf562e60bd8729071962de75284b71cf562d62eb95d2b167585437d58b19cf6566c6c258af8d464d5ac56c1750049125624a86df026151a60bd9468b157153c29358a98e421c942d558a79a9a1afc66058a58baa1b7c2d54615898e3aba022c045257910be26e8e7e80f715942b0807b0c2a10bac51c7e10d824bcaa21c60f2885625e2b28561312d62860a48dc8b13f05246dc589d802a4dd2c4dc1491b79109e2b285610c1a109ac4cc2552c81625e03c8428b12b03fc01242e18d3a0b82c48c55b30f1623e3d383dcb103147c251849f0dbe53eac35c06926e5615e306842cb0ab197c2a0954cae531ae4364927ea81707bca055293843e0b5288dc79f195d44660309854a1274a4c1214fcf9f9e0c741838ffa9e17446488d84171e153bde77b90932e5161562f18408b0a34cec10e4ef79dee3bbc2078ef0b03f3be42098fd0a0e31b8c2774fcf9f9e0c2483857d18cde4b6cbe882d0b00b165c2c78600aff3103478b57138d562b0c35f8a1e8d571ae4b8946a78d561a9c3c557f18dbe1e2c35584f0afa3032c14757c1a6de175c926806125b55ed6350869f0f155e8613093aca50b07ac3cd928507ad5e5e0f283b90126064ab9dc70b0a721ce2b76c1eb075e0f52b72c1eb072a0f52b53c7930a7e1b0438694f7a9ee15c29f9c0c127e5598e2e085faaae71e7ca4ec1ef2fe1190632097c0a63b07ac98e545d8dce1424b7253399b464b7c6c6531daae6038293ac79d2ac5201e2f88797017a4c7c403931c9a871e5cab18881110622d445286f91a6b1da4343449b893614ba657c661017a4fb23e3c045272107dea998f1d231210748ad40d98aae120c0fb85670f8e34d424280d902521424ac28caf2a7e) (ReplayFast.packedGroup 6 0x2434ac284888b530fbc1f883f524a2487c257924683bf19dc0ef85a8a5534aa4559879d15754aa63cb8799155d3b4e05b82b899b307b4a06481783ea0f7a0efccd9102e65140fa85a50032007c2d0859b27be65b433787ab25520f8c147872b2fa25b3c960824103a6077ccb54cd983ea52ca40bd4bb016e4f5c3ba81f507b600642cd929d05aa0da412045a98cee16a400f8011017252ec9a6924b0912164c2cd87ab0c9a205a4bcc9331016250a2d4c0190b2616841f7801107e2658c673996f12f2255c2d486570d2601ccaad45a9a49624fc314864d129e197c3c88685115222142d4894d03da620c21545a98c9a247c00c85930b3600443fd836900e617fc2d493b492f365bc673996303ca33644c689790c9a26043c894c912de1c341d2816532ae259a4bcc98d0c52164c2d083f307ea195c4ad8483077225f4aa5945512f21c142934cd999ce658c00c859b002233643498073276a64ec1204cd9b2de339c314924b0b26168432b94c9269a3b4c0f282af04e63362769c3f307ea53cc29381c70ee20f8266cd95b19b23b4c55f8a0f0fa62962769c65f1da533665248a89074a3362cadcab7140e656c1db914c9da74ff42a1853715553b367698ecd1d9165be673864932db492c9a68488b2d70d04166596787e60fd46d959658126084c7b5596387de0fcc2309965290e164c2d09962b2cb65941b394c932ce339c3268a3914b22afc50798f1157565a6a3687d30cc9659e32a8ce6b2cb492c33e94790911658e32b995f8f4e222acadd95b0a7a150c54e595b929a14d44a358838a8a14fc4a657fb84f60ad2bc8c12909d5544e1f883f50dae1b54513880b14c9209613988248cef19dc482924b14c60fbc1f983f5090629ac0f6995f2a261184048995b134602dc49d97fb14ee620c2a1887f2662064cbc857fb8a020fcc1fa986d0a6e5feacadc677090629ac1f983ef32be24149258a632a2614042308091003e004414980b9328a29a4299986d83da656c2b9551383da18a43268649134629dc3c9988310fe22b4c36893b328a29a429a9512b0db150cc365883a8da55acc415961b28a29a2cafc9050cee120c53581ed0a62657c314864d0c92268c53b8793085621fc456986d127615445349513aa260ed44fb586d83da1e4c215887f26620fcc1fa83b92f2e61b4a2a816114d21c14297595fb2be19dc2ad8a77090629ac48281ed2496298c2a88a692ad6220c95b887f115a1c2c3c98a730d725f84b9d845532c2268c15a827b13ee0e7c5225961854e5592cafc5a50046164c1f7801107ea046c3659340b2bb14c42808572af232914a348a6913ee5e44abe595b91064adcab2595980ce3b3acabc1130d82519a61bc5a50046164c1f7801107ea046c3658c36aff736cc534454d8a9a6512a50ca732783141cbfd46778cee01949e044db83fa0fc43d285550b0656142798a6509b629ca33bca6f120a52843ce867714d5528648294a114dd6556a098a64a943492c53180bf0cee29ac0f680e1256e220ca5092748cef492c531865f017e19dc07087c9115254d45395587874a561aca9d8ab14d119de0f28677127562ae1f983f50e3a62aaca8c5513289492e33c924ab2932914385946914d1620e53499451275492e1f883f301a611da8fec7550efa1a62890c4832496533c8fe99490b4a164c89098830d8a142c935c3ef07ea49aa80fc3ef07ea409491584b9203d40961f883f5329a103c92284b72049653693884b72071620e8909949310549ae9359231096a49f2c41c5a50b261b141f883f507de04a427598832e264e7ac41c5a50b261b141f783f107ea05247a9971324a6104491c5205a3fa4484ca499450b4a164c1f783f107ea2a745358ab7240a2a3c4058a350d8a2accc4183590d7249f40a591eaa40b0fc41fa848d248a0ffc23d8a80a3fb14042828ab2a24319243d187550e3e007c2d09949161e47f42809205051e6514243995124125cdc8559121329965461f883f5302d653e1f783f524d648c425b9032a2430a541519120b29b26bc479899f135607b4b24594b816e11828feca6b23fa481605b8ce6a3fb29542d285930b420fbc2cd83f513660e548fa920523fa12a425b92090292404aca4d9450b4a164c2d083ef0b360fc41f983f532922a742b08539156e1e8c3248461161e1d5404880ad016e11ec38f891113662a0452a80bf077e05a49ef8a6b03d60e5406f87dd28ea1f0c08e875f10a613c423583ff151d6526ca283ef07e6140429f853315561e8c32484610eaa02b405b871f121e26bc528994927be29a2ca4c7a12ace4c64b72524b89060fcc1fa894d249614fc29989571b66251a925c483129a14041f783f107ea652c23d893f329249ac9258f55096e0ffc8198943026a13aaca4d94b0906253424388eb03da14042b98883256e21f4011801107e20fd4ca49245096e046c812594988f624fc05f894d03da0fbc1f883f307ea103c20883ff01b6250c048880b08c224cc34983c124e26524931594b8906253424388eb03da14042b9887d07de0fc41f983f5246248ac90e92251cea652423d893eb29325342af83f107e60fd41ff84651286202c4998953302e1e6436b877b111a149c28a8946b28f1decc0b594582e253ca7a3c3ef07e248dc7a38417243947f61f783f123ea47f42088f3eb2875594a4a88d88eb3))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc433989f68db329bc4b985f30d0d19ce1d9934e85bf077c49d8a6b03d2064c1f783f32fd2291405784610a62657443f93312e9a27da0efc19303be13540ef865505bd077e0c981df2496298c53b881114de197cca88a690db218a42428a6b0a6a19ca36cc19303be0b7c05580c71422291453b881114de1e449258a630cbe1c341df856507de121453586778a0250a444982e3aa2629ca16fc193090e064c0ef89a305c629dc537862f2496298c32f85930b42195c16f85310aae29ac339c5012c390b8e0c981df07e20fd4171880b14ca492c53180c7003e1b64408936b0ce608ac33b89729023121c0c946d989aa064a33bca6f0cbe18a42428a6b0f3a1a1445485f30a020ffc42c97352ded0b8e0c9848705c6064c06383cb0032007c2d080ad26d60a3c339948505a513561f783f3015a156c23042e38326077c1718193018e02b4a4242e3934629bc53b862f0b26168432b80190b3625cc12090cd20d2454412482a131a23c8a16fc0ad19cd077e2d28023003e16840ef82df05e20b8a16fc367018e007c0ef956103e600642d0859b05bd077e2cd936106d2077a16fc2df285a0a3cca08d6907b50b8eca0828f285a0b7e3ba93d683bf031c99e979926c21dd4b1b82d4832719dc0ef819305be135440886d905c6283c29885a50b2616849ef8a1f0d8e078c36b8823132e195c31797132331208e3c8924b13f6197c2b294c92bfa27bc503958d10fa4f82171c6d90a620fcc1fa88230aae22f4a64936127be4f5c1a787710eea364c17188cda9762632171c2e331e252ec4b742e395762acc52e94d727c20e7c17148bd8b4a0c9c01182f1117a4f7c4df89bb31e265044cf48bd8ab6164c2d285a10cae1b341f783f5117a06949a048bd91825c4c8a9482380320c9c2cd82450482164c2d2802305e2208c9b098e3276a051c9ef86c71ff2400a411c5930b4a156c366971320d5204626a94bb2996255c48f894f125e16942c9895331c61b1c2f886bb232d135619384d5299e521c48f44d58032166c122824125b6072c66242df832619dc0ef86d90a620b7c26a881126c120661a082409023206440883690b4a164c52089eb076a0db43638a3d12d61aec10990909033169401194c905e62064afe94cf117a208c1b48a38917b0da451a4823a7c221fc45683691482288c51e870d073e4d8a40cc7d913d520461b4899a89ab169401183f107ea24cc49781fb10160d9c1b496671286247c26a94c905e61f6226ac94f12ae14c42c985a107e20fd44938657076a084c3179321214642a44a684d50af642ba16fc7a727be24cc0fd9938832719dc0ef88fd122a532436c924b032602fc5448a4905be27ecc788a8483272454a6486d90a62064c16fc1e50b4a008c17982df0fb228f452089eb14461e3c38683a532ad1f660fd8369024e64841a442df80460fcc1fa816102ce05945288a230a5e0da409392e48327492c16f94c907e60fd40c9816102ce0594528852f0ee24f5216fc3f107ea157c2b18565150229e4284979083270c9ca6481e50032166c3ec8889117a064c08e812105be20444ba8241134d20469a683a510322044a368a06903351b455942df87e20fd453089ef14ba29341aa86d72da613cc275419387821ec40e287d11032208c0c98a6113de0edc9a741938326287c56183552dad064e46683c124960aec1f2870d074a064c3dc957105b60b7c4fd81e30f1e1b5cac393010ede198c30e47d9878253240f287d90fb60474090895b00320c9c2cd82410b26004400c859b00e618049da896f2e9a259a4d3c0190b26166c008898d00e618049da497d87e20fd428484ea92b725d44ad83f107ea51e4445897d151d25d61f883f5153225f4445495b87e20fd4445877309e227fc3e98a4c922b1b640f2924b0b4a164c2d0859b07e20fd448a89a7137e159405f895b06ce266c1e09479136651b443e89750f620474090888b135625f63b984f092eb0fcc1fa816702ca26bca34899e92b71b649258915134e02fc4df81e50b4a164c2d0859b12b625d44ad924b134e02fc0f2946d11064adca2649759366120c4db865f0f224fb248ac17f003e004405c86d924962454241921f12ea25f4a938213140d25d6049817f003e004405c801900e625d4767809300ce54944c64975b2b225d290fd487122b1b64049817f003e004405c81e50a62492c2c985a10cae245490f8f990c5e2a2405f80df256e220c9f09479156d487e0498a83157e4d34a928aae922b1b640bf801f002202e42c985a10cae024c48a8f6b1f3218bc4c68213143d24564c09965141d23f6a65867691f328d44058a8e91e71b4444646d98db24d3448846d98db2307448a46d98db2245a477c8fd1016243236cc8f312020efc3ce8531243e23ac0f4924b121210ac43f88ad2662221443e865f0aca0aec1f293b911de0d9c47e86d90dae246c449854f0e2e243a479d21f11d6532447c88f2a77317c4aa648f987ea0fcca34890f02ce23e41d993b8a43f492c48485650a620fcc1fa921f11fa0f0448b87990dae533c48a865f24a221f444687051b26243c385855b123549463cc85070ae1487e48b88f907e20fd4405890d0daa13f43cc836711de0d84c9d89150be258042b841df8cee077c60e921ea4670fbc1fa927924da12bc919521fa496245cb3c89150bde24241f885a907fe) (ReplayFast.packedGroup 6 0x166c0088073090e17fa48fc3ef07e20fd490d840f24da12d493f49158ac615841f64205840a00cc03c9448920b08142dc860d2aba087247ec3ef22b5237e1f783f12ffd233e18c8317206d22f6bc795be914f00b42dc8d71043122863c9907890470fbc1f8982090430dac178476f8b7e086233bc6610cbe2a14332d24b13c515d62e897d28a2b0fbc1fa8fdd246a40dc25b926e89b71dec3a844698bca1a62215ca4110162a62171c29f0cc907fe1e083c3138d06ce2b781b30912036ca43864901b6164c2cd8601319507cea43895e8367036c3d38193090e06cc4ef89e30cbe4f020d9c57310fa214ca3e83ff03e606cc2f985ef111626220f9c3f107ea2aec549880b14720ce444589808367199caa640db8326273c0ff8a630cce07cc53581b3127607a406d8487294229ba0ffc47d01b506ce06d81ff036629dc06d82e326d62912171c193139e030433381b314ee07cc53580db090e135453786290caa1e744d1827514260b0a0f9c48501b706cc53b8193139e0f0c48280bd01b629bc0f9809105c6659c5348561085629ac234893b03ca059c23c80df0fba298c3e1891f10a66552234c42b01b229aa215c1b314ee0b8ccb38a6903e602440c980db14de273c48280bd003e16840f6965501be14dc3e1893b266a02dc9a4828d134609d421542e383e6024406d8a6f120a064c4e7853105c6595453541f383e629ac06d8a6f036629dc23c84db14c50b8e0d9855514ed07ce06d8a6f120a064c4e782e30a6259540d98a7703e6153c53441f3920a064c06d8a6f03da273c330853127fa07cc3ce93e1266e06cc9ad85ad0fc221f499a88bf0b9e4d24307887314ee237c1f2855b25ea24ec38788a688574dc452242e3920a07b40c989cf01b629bc3308ce70c521404a0641f3920a07b406d8a6f0f3a064c4e78661017a14c40dad3e126b6542444192b7082e038206dc193139e241405e81b314ee0f0c1f883f5104619240da855b0a9e155449d8a6914d607940b3856103e611ec531995d10fa220c44288530f624adc2358469023a0ffc53284f10da229cc3cc88930a2a036c04982b91345036e1f783f501b610447d741f388aa06d60d98a770c92208c0c989cf120a02f41e183f107ea659c673848314d229ac23d856103da14cc53181b50a0224ec2b9816710fa214c3d88b0f08d604741ff97de836b024448281b314ee064c4e7801f0b4202dc14689a326e2650c13a8a44836706cc2ba8a6b036a24ec298853532c106ce2ba8a6b0f2606cc48281ed085621f42ba8a6b0326273c3c9855f117a0f0c41182e3111906ce0d986290aea29ac3c9855f117a064c4e783c307de07cc2438a6f0cc211f433b8a628db307b4a90842a83e706d4056893a836706d40f981b3224229ba0f9c57514d61e4c45e85310db214c4411857514d61e4c2af88bd0326273c1e188cb1186221444685710da213cc27a973714c906ce2ba8a6b03e614c40c989cf0cc21e4c0da893b117a1544534868527fa587445488a10366211445694148db31ce436089f683e719f42ba8a6b036a24ecca28a690a6a1b6439681b5127615d4535994514d214d40f98793117a164c2d083ef07e602b423086572a0e140452289f70ae20e7c9f246d98326273c330890503da4ff22bac1b501b224ea0dac57514d606d40f28485120906d60da8a730f1e22f44118193139e0f0ca89857514d623f446788212ae20b643b781650db20fcc1fa87db023a247c5328121144e245453485490a4e1deca40834d06d64f4248ac193139e0f0c53995130f1e22f4411857514d623f43b781b502ca1b643ed8915123e0dc40bf872d0a7a5d1a48ac57508f229aa47ec56511f906d62ba8a6b036a2994448c12912f906d649381b5122a29cc3c788230326273c1e188bd2a260fd41f98a4528d229a42b0889110de2bca493c8bd07ea0fcc522946914d2059c539878f2a26064c4e783c3104615843b7857514d61b643ed891f2e8a299248fc11d12f924562ba8a6b11fb11e453148bd87e60fd438699488aeb208c539878f2a26064c4e783c307e60fd42af81e90a8614042ba887d110a224cac699489047064c4e786610cce29bc23d8a628db3064c4e780bd018224140ffc47d14c5077e2a181e90f2613d4a028cbd0ae9064e0c981ff03be27da16fc0af055d077e0c981df05be07fc49d83f507e61b64a348a6902ce29dc385882314d61e4c1db81e932ad1b660c984850326077c16f81ff148a29dc49d87d314d5119e49b895731e224ca0ffc1ff290e0db4038967904e107fe23380c705aa07fc00c859b04820da41ed446783fe1dd41f042df83264d14ca981df1276208c53581e905be18a49258a630326031c23385010c9229bc32f903f12e6117ca42446783be24ec4118a6b05be492c531819302ce14dc0f486290aca0fbc1f883f50a0215cc43e88831112229445e864914de197c3ce96f70db223f49158e75243a145423383ff111a1f6c53286d12ea123f629b83f1083a103c0388f4c917b14dc0f485010ae621f4439862907de0fc41f992252482229c207876524c65bdc3498a6e904712140c942df8326121416f48118a96659a16fc2df14d6077c49d8541032629ac1f783f107ea03a422a85011eaa19ce587981685bf29ac0ef893b0a820b7c4d181e90326339c243854f14de29a499f816710fe)) (q (ReplayFast.packedGroup 6 0x25bc93a887d03da1b5c44686610b9a064c1ac88d08b9b1b5c0f685ef25c61afc4e144d18cbe199c4ef42e387e20fd436a86d714890a7651e8f531566157c4b783f107ea0b8c55d92a90cee26ec43e85cd111a1b4433289e3053a245c7c284d0853b19944f189bb1106229443e93350f722a9c1718abb0cee3d4c9548ab312de11f4542868511b218a4387862f053a0a7c561942509aa254a332cf5313760b8c9548abb0cee220c452868505c62aec4dd8889106e064c387862f15861994b4689528ccb156c332470f9ea62acc2af89bb10fa0b8c9548abb0cee28f42e6888d0da225bc1f883f509a117364dd8883114a4adc43e88531ea62acc3dc8aa70a660b8c55d867711ca0f9438587130e1e1fe49258193150a297448b97f32aca4e54b28935b054e17342d692f494bb1fe40c987b9154e1c5c52e870b158626ec444883705c62aec2d285930b42166c9b589532d1a52f4b9947f98f722a9c38b8a5d0e261c2c4dd8883114a21f442993351ea62acc29982e3157619dc95488e512de278c67380db03de4e5c4d9940d0b5a2a5448b847d150a537c3fc88d899cf278c3dc8aa70e2e29743858ac313760b8c55d8f5325522acc4728a95268a245a54ac96f07ca07b47c29510947b0ef41e1819313c526ee7a98ab30f722a9c29982e3255223ce4b785708ccb3d4c55987b9154e14cc17192a912de15c43328883114a18a41718abb0cee3d4c95486848ccb3d4c55987b9154e14cc1718abb12de0fbc1f98461012202b4b7d8917110607b495b80df2aca19923dcc7b932a2254a3dccf53156662ac56183f507e651a452e870d077e0b8c55d86772552157c4b783f103d24e941d2887d2746223431786d109a3605c02742e39ea62acc472896f07ca0fcc1fa867d09a251a4c558a5d15861c343c988f30aa2254c0f493a5074a059443e93a332ae41e440f82e30f7123ce7a98ab309a262ac561853f0b4a164c36283f507e625bc1f88527328e49aa268c47b150a26ec0c989e30cce0f0c5538a3d15861c2c7a98ab30f261344299896f0b4a164c362926b0abe0fc41fa8571302e23cc43e49bb947a2b0c7a98ab312de2a544dd8ce7090e245a54acf5315662a9c299896f279e21fc9988a3d158613441f783f30c9a118404880b712a60ec4a1f4a3d89a23d4c5598aa70a6611ec542896f07de0fcc3248461090e0244c36891689a316942c984d10ab61b2c7a9896f09ae145432487a307e20fd4ca3875089af008c008811a89a33d4c5598aa70a6611ec542896f0b4a164c3628ac30aba1c2c243891709a2591c54a888110fa123443788730a2e06ec1ff84d689a30fc41fa880b147a1c2c7a98ab30a66245cb23888110fa21a443984d10a2e058480b8455204f07c40d3501792de043435584ce89a33d4c5599647110221a443e83c10e161e4c299901703423d4c55981ed12de134425a94f9198a036c80fc3ab03c51346086896f0d56134280bc47b150a3d4c559855f12de0fbc1f883f307ea145480b84b9096e489c9118465111a40663689816a02f25bc28a847b150a3d4c559855f07de0fc41f983f5202e605c368888d08ca406425a9028a02f0fbc1f89027096a405a7a9c4830b4a164cb3c921d0d8a2b0c8ef8aa70a9a254c2a285491e8f25bc1f783f107ea5e0c935901f02923d4c7a3841d082216a290ec811154e477e23c8a8512de0fc41fa8891152a0ffc24692430af6491429d80d912a543361ac8a14a15f17d41ad97b8a15325bc37e86ff0dae29a2851c0e92a9d268e48889a301b61e6ca3a50538c52195432489b7207f17bc34150378f32596a815c3bf0786272a7eec40f1fd110ae1f883f50daa10aa7d7d0fd20ae0a648a14f8583da477a7b9c3692af13d561d5835f09253d361f983f5111a563438589ce9ceb0fcc1fa870d0e1627bca348a02924f0fc41fa86d50dae249a4cbc01f0b4239d40c9828d01b61694011899707460ee44f7892f02de54f41c4877105e20da4b254e7587560ebc4cb4d6983da4ef2673c7932dda4c64ab14cbd87e60fd4446958d0e16272ca3489d694ef23e44fb896f134e17bcb0b48f987e20fd436a86d711f1199648b8a85017a1992539c5630ac22a324d1c0bf017a268a537c3a5278928ae1f883f51456202c53c48ef87e20fd44774a6b8f3225bc1f883f50dfa5914215c6d7085529a62f78a3894cb0fc41fa89c71016274a4bcc3f107ea1b5436b897894c725bc4af804e948b2a344058a30944f4f7c06d4a13b00e2532508c1d102b1283e3ca931c93ef0ef41e1819313b5273e54e946914a926ce3cf8686934f197c33089a39502492c4ed498d83d2268a4b7c4f712de26324d1c65f303126362828a949313156c4a64981abae324a4b7c4f312dd25f63308a8292eb2934a348a8c92e71c2c3ca873c92df0fc41fa979092d7013c4b582a1052a3e124b5c04f1ee60a6c829495b92b6418a4afd83120c5256e88382971f2524ee0eb878a924f27ac40589fe901b208c0a383ef07ea2034ca784b3099248a2406c3ef07ea407481584af20651fc62df96ea85c30ca4170880d0fe215d247ec16f071117468fd840f2415013e41185a50b26013c0a386cb0a29013e89e83ef07e25ffc47e88230b4a008c1f8906322d216fc01d8927048a098c10c90c70fc6013c2e887ef04520c9c19482f12255249e41180190b26) (q (ReplayFast.packedGroup 6 0x12d4932448f8f3215c2234c96f07e649942bd926088cf1c7c879442b8b4a008c178952c877f0a349b842f5877e036417a43bf88560a7426b86b90b4a164c23486c500460fbc00883f5023624bc1cf920685eb10ac26b846906e20a742d2802305ea253430880db05e624bc3ec846685eb10ac247994505ea2a7429c85cc85eb123cca2829d08561e3c38685a50b2611a4362837112de008c00f85a10d7214fc30883bf03260bd414891bb22460dcca7b448f8a621544247829d08560fc41fa85cd0cc61b44c0a46638a62198c2af878f0e1a1bb2331c61101b6064c298878f12de0fc41f983f50cb2198c3ae847703b215c427888810ee622d4b9f834f2c951d76268897d13a1198e30894cf01b5184638681ef30bd1736215829d077e28d4c788a06891f0efc215829d12de123c54788f9153a28d428bc66510ea1d72247c42b053a0efc2478a2d31e227fa1dfc3f107ea202c539829d08561e3c38685a50b2611a436283bf07e61ae428b8a8f11f22a743ae848d108a496c924889308ca269c540847b155d145e215829d0d720fc41fa880b064e1e3c386848f151a05a428b83a32fc21cf40f788c30326207ca528a648a2f25bc285804e891f29cc215829d25f2123c1cf8a02891f4be436a86b90f1e1c34bf0873d03da07bc461890f0326563423e89d70cce29f2215c4d708d20a741f883f512ae10ac4058a9901b22adc97c9951155510ae23484d712ae238440684691482135c4ab87db053a10ac1df855f0f32238c55581690a661fe443e8873111a518428b848f1512492c2e6448f891e184429987f9110222d447383e507de0fc4333865f0cc611944f38abf03260e541ac89bf14d6193435e84b525ea4882406c46909ae255cca8880c91c711a426b995112ad203623484d712ae2034470c0d9156d20362348aab0ac2290426b89570fb60a7421583bf0f3214cc3fc887d111222342e6883703260d6424945cd8b9a279a3fcc79911e51f6e1f983f50e0a1c5c6c98aaa8f73202c28545cd8cce1984544847b157d135e2d2859308d21b141f783f5268205fc26b4469b15611a22d4c9c313d608844b3446988d217342d4855509061c4629d96790b4a164c3658f468b531c44234829d0aaa120cb3c87b901b2253c4a185ef07fe16a23dcc89108d11c561f783f30caa652a388c4690e2211e4389c0d9127d1c462e68469053a25bc1f783f107e60fd4388853b0aaa120c54196790bde5e0492f923702924092388c47908d11c3e2468a788b9b0a742e68aa108d2155423c967914fa17bc2d483ff11222a322e6c48308d30a744b785cd0f4611a454e87990e1e013c4d7864b090e243c0f68579110222d43888c1d01b51c4614e8a9d0f3225bc1f883f5302e142c3c1880b0d325d6c518470f8f3211ec53e870f090e243a387c96f2ac621f44449335106e5b940c997fd13ad19de7bd8f6888d317341b880230032007c2d0864908f6121c234819301b60a4406a83c50e1e298c0be850b03f620ea234c677090e244423d8a810c921e8c1b8829d12de0fbc1f883f307ea07ac38884610a6226249f58397009e142cc0b880b0f0628d423496dc8e23121c1e68455240a024414e83cd1426268a0d9c1e912de007c2d083f107ea064c0d982910f06605c53146778c920dc42d28593003e16841f783f107e60fd429986770ab6118405b828f0e22605c365939c8e2325bc027911f21560a6493d470f8ab625bc1f883f52a5e205c3bd9817101919de299829d25f21e6423d86490e2e15843d183bf12de0fc41fa870f12f224fc4a1880b12661c440c9892b0cce19da388c799279e220443e88b5111a5cc432c84688e1f25bc38790e903251c3e29981e912de0a7481b887f26625d3497c847b13860a743cc83bf12de1c3c5158667124e4ea2387c96f0f320efc36b93a90cce27ea2e6c29d12de0fc41f983f5255217345578aa125f214cc549880b14721c3c32c8571110222d4388819301b6277c3d3866715060e0423b47118dae25bc1ac96bd0dfa0e541cb86b3136e62444a7470f87e20fd497c8a93101628e436b87170abe14cc376c3bf12de19da2e6d2a90e5a0efc14e896f07ca17344718a9d05c6157c3768a7d249611f44eb890f0cc207b493a8f8531da21f4a0685e70bda2234388871525e91bb62af82e3077e25bc32f86ed111a1c4438a870f128e07a42a093a510fe4cc4ba68a028e1f197c471872d144e25bcbe28889106e220c45281ef07ca0f54a068687072a179c2f692f48ddb25bc43e93a52f8a289c4a345cd8e2e17342b092a9053a29dc369c6bf140d199624693e28b9b4aa414e896f0b9a199423e86d30cbe19844e892f90a66064c51583592c591b4e95485cd0cca1c5c2b083bf12de14cc2b8887d111a1b4414e896f07e20fd4b3c98171046013c074954f0bde114c9194677911a21f42b846658e2e15841df829d25f214cc47786d70cca223443e92508ccb197c3308909249623d22e6c1690e2e0efc0f69649053a25bc93a887d10e607b42b0872d0a66146428b848f0b9a238433286d7111a197c3308a792496274a332c96f24ea220c452887d03da0f9433b888d0d0a4d6c369860d0bda1bb497a88d11f0a064c53245cd92de49d4444887d03da0fc41fa85cd0cee223436884f1023a1f6c05e80bf0cc919de32f86610ccb28ac9258a648b9b) (ReplayFast.packedGroup 6 0x24dc38f829d004625343cc897912de1d4435986f90bca17bc34c894e85c7008c4a6829d12de5c3c44188a500320bd449b871f0b4a164c1f883f5009e414cc0b877303fd0b1e011894d11d60a744b7970f1106229400c83f107ea0b1c02790530ce50b1e011894d11d60a744b7970f1106229400c801f07de00441f98293017211843148649207e253a0f9c023003225bc00f801103e6142c027829301720b1c324954e858f008c163924b09110b1e00f801112de013c14980b90b420a344b5904883e700642d2859307e20fd409484f10ee61dec0f9845303ff1b2c3a841f387e20fd409484f10ef61dcc00c85a50b2607cc32497aa83e70064c5580230912492c388802305ea0a744b78a9d13ae14543ed8aa08327008c17a829d12de295452c89010fb6272a011c8910046064c00c8811053a0fd423c855509061c4c53e8a832cf214ec2f792708327008c00c881108f21c3c53e402380322044011855509063dbcb3c80d9053a17bc61b402380320bd414e801f0022008c1ff8193149a523c2428555090626ac48695292cf22a4c4a180b90bde14ec0498fc080470fd41f8896f248615ec922801910220a7424180d92cf2491c2f78aa10a76253a00cc2f5053a0fc41f983f50b9a07cc00c8a61156e51a45558023153212342418abf2cf217bc1ff9246804700640f98891156d006617a81ff004615142a6801903fe008c2a280d9128d008e00c81ff053a1ae42d285930d8a0ef4448848e80330a742e685650f1e1c2c4b785a50b261b1435c81ff0a720f9400c973b11860ef42348465111a1b5c01182e324fa0b1c26842e3853a25bc2d285930d8a1ae40ff85390032114c94041ff80320a7435c878f03e617342b285a50b261b1417a83f107e60fd452a89f711f251a454e85392e7607fc4618f4d08ca135c2299268803307cc17a83f307ea006429c89cf003214e43978545053a1ae43c785cd0aca16942c986c505ea25bc24196790a9a0b8c550865f0bde3b0cb0b454d87e60fd4a34854d126d14561f983f5121e51a448040198032008a268c29d07e60fd4241857b2cf229a4933448f8b9a0bd41ff819387e60fd44ba402383260a7435c802287cb3adc2bd8ebe804716942c986c512de008c1f7801107ea036408d85150af64e7a1dec96f07de0fc41fa921b06cb15ec9294193853a1ae43c781f30b9a159417a896f07e60fd452a89f711f251a454e870b0e7a232446188b51e9a5cfc33389db03260d7c5034019853a1ae42d285930d8a1f6400c81f306ca036c1d58a0686cb07cc1fa829d11f227dc3c785cd0aca25bc1f883cd03f6064c4ed86671e9a22c4b9f834f07c61dccc0b40198b4a164c362829d0d721f64163802300320fbc2cd83f506ca064c06d82430ff60db40a582f11fb63f5c2d442c7858e0d9465980da86cb0eac1d880d9125d0b1e1f883f50f7107fe929845324ad07ce0f981930dda25bc14e86630a7e123c43f88ad2e261e6417a89ef1cea1cf439c83b1132e18a4406892e83e71bb44b7829d0cc614fc247887d0f3217342b281f3077a07fc73a89c30cce22320f9c6ed12de0a74331853f091e220445a81f3124e5cfa0f9c3f50dda25bc14e86630a7e123c44088b52e261e642d285930d8a0fbc0ff86f903e64f444b38259049e3c1487a81491fb507ce37681ff01b60914a4381f283ff249c14e41f383e60c9c3768365053a1e644b786630a7e123c44088b52e261be42e684630eba07cc193887d10a64cd444285650b4a164c36283f307ea206c40e87ef259607fca3483e5197a224c06094df28fa1c2cae88575058d0f961fa83c31d52275c2468a6483ff0bd414e83e511ba40ac52c88930bda179c38487070b1507ce37682f513de1bb44b7829d0cc614fc2478881116a22143cc85cd0aca07fc1e086d72e7e0d641ad819301b607cc73a889283e7199c0f984d083ff0fd41f9946912de0a74331853f091e21fc45697130f3228c4385973b0e7a18a40ff819307620ebc499899b101b02dcbfd41ff8b4a164c3629713053a1e64331896f0a7e123c43f88ad2e761c2c39e87d9110a15bc2e6856507e20fd40ff89c70cce406444946ed92de0a74331853f091e222441b8881116a5c4c17a85a500460fcc1fa8f5501b61bb417887f9144651a4518957d328224ca3fcc6d706aa5cfa376c96f053a198c29f848f111220dc7aa8f7301b5198eb8982f5053a25bc1f983f514c251a45558533091e220445a8a6b143e0d7c1b088cd01b5173614e85cd0cc61ae454487f9156d198e2e682f5053a0fcc1fa86630dda29544fb88f9156e11eca34878f155e2a744d385ef0ac21c2c96746ed8cc617342d285930d8a0a744b783ef0f321fe429f848f110222d423d86ed2cf2247c91a47f9a4960a744b789e708fa11ec48d8abf0fb717bcc7647d992de013c15190b08ddb0a744b783f107e60fd4c0b850b0da21dcc3c1880b0df25cfc23b8a69069e0d640e583e301b5198e2e682f5053a25bc1f983f515122924540878f28d2157c29f848f14fa220443e887f110a1c2c43788b510e622b4b9d866314561b54246867f89b206ec9f446638f1e25bc1e086d70df2224cb9f867f069e0d6454183dd01b517362d285930d8a0bd414e896f07e60fd42418479150659e45448a490bde1ae4a34927f14fa15ec93344d787de0fcc1fa922524b2)))) (q (q (ReplayFast.packedGroup 6 0x634556881d8526007400794cf103702e41e9418d852616542d1867d0c5e195c8a84131831a083410796ab026120469d58968901b17c434347db8fb620344ce83b3126920361cd839d12451f6e4c989ed074224b23dcc7b9132627b41d18a1a8f731ee41cf83b513391ee64de839b14bd0e063ba838086f308349da4131831a0de409887b909111f661bb832b065a4dea3dcc20d041e4c6a3aec6d106991d6e48188ff072e23a239fc39913390fd60f5879f07e91cbe3978923072e2672397c395075a24d2340c0bf0d011bb64d08a750746290a369c9b514da0e5452b452b86c617c4232451780ce1a021e0c39919250de606986791a0104c606c818d2b12083c10682cf0396074c3be877529de169c010801d0b4604c421d85490a56160c284937482630634b929589041a53bc107931b059e02ec0e587832a2e07640e9877d0eea169c01080170262160c29684f309460de41e08907122623ecc73890a87830634ac48775041e083416781cb0262005ca77877d03a65a642c184f30a5a02ec3c1951704220e4432c85170ac61b4c0f286ed1452291c53d83c10dba04840b2853b0e2e1d6c9bd46ed8b4e00842518855145e14eca0846d3927a21544984517831a562410694ef041e4c6c16781cb0f06545c2ca800f0eea04c43be81d3257a005c0ec85830b4e008429684a306f213cc10883910cb22504545853b0da6145c23086551352024c7ca46d3831a083cb92801d001e02e422b82b082630634ac4820d29de083c16780bb0f06545c32c857b0261145e36986ed126224d44a2851712a91bb63768a4f1442295c52f83c10dba1e44ba246ed8b2a168c10786ed055e195a376c20f254a5e344d689bd1332145e36e85168da72a5c525894115222a2c38583a50f2205940f2995713f90de63c19754826311542d380210b3a083c2298549254a5e342518131133226944d484f710a906361bc818d131e184e10783d308ae44321e9c20f2a6d0de60c6898f0dda27341d389c0831b083c17a818c863f083c15882af0c5202446fa4277816e1934bc6418d8e2a063413b9891125109de4e081130dda27344e083a903ce27743cf86d307a620cc452882d103e20c4409818d0e7e27240b2872d05261cbcbaf837d063e0c841bc87650c2616f403b8277259222546e597f28e7f084410793b08e5f1bb44e689c10752079c4ee879f0da60f4c41a87d7278e0b6c4e28211041a14c40c687150caa049c9ce834c89271c743a9418d8e2a1bb44e689e5092624a40f383b113821cbc41a882d0fae207c39f89d509a22724ab8818d021a0c24388473f8dda27340f3872f105e22b41d8853d0e164d8c4f0418d8dda27341d881e702ca063404897d88927124c4e086d38dda27341af89e0892702dc249882f115a27944e0872913921c3437689cd073227743cf978d0c521b4c39d449393ca1bb44e6872913920e6424980d913b11ce605b97d88e5f1bb44e683ab04220834457834f06a24eac4e247298422083c47e47158b4e1654365471381565f62387c20f0caa0ac2376c211041a1bb4c9589c48ddb1c3c37689c90422278438989c105b60d548cd471383f60db44e08713198a2772389c6ed1392278416d895d0e1e084433e85f131c2468a387c6ed139227041ce839f0e1e279216fc20f05bd1c3e9ef89288ddb084410788fd1252169c2ca89c127620e241c589e5038e1dc41db83e30dda1c3c36387118422400c848470f93ca1bb449489c1076e169c2ca820d028e0db4363895d21ce42441248f428ddb2704369c6bb13c113460bd84d08d031e6c98e40238046559a332c7990135198e2ec82632709173626e94988b531a3434a97b48b4b64b496e45a1808201ca2cdc7951d8e0f422c9d29722a5162e4c580671231153629d85450a82353a28ad8652799135e1d28caa89ab07a40f381e5162d1346108820f0e520e42247c5430e7d11a600881d9019a03440ae80e302b111963cf941a885710ac79c841723ed10ae208840f1e810fd6a3d97f687e7105c8e343f18f4252721f7cf33081e3cda1f2c411083a474a1dfd5b1055d0ef60a4827085eb193415842e38dba1992163c09105710a76349955a83ff11540d341f388ee12220d9c5412e99064e8608efa81b71df43a9404f883a4472011d2b90aed007e35f835f250900660fd836907bd0046008801f0046006414e848725522abc4d385ef0d0e0a7401188f912de228c45a86d30df1006600c804f0c9259e446f802307e20fd4c0b8019009e064c9a283f107ea008c285880b0ee61b4400c8649053a1e6438f896f01b65f1444088b503661acc2298752836725bc85481f30df1013e0c9802307e20fd402798170ee606ca0f9c35914d106ce00c871f0b4a164c0ff404f92de208c851804e832711f400c802305ea0a744b78a55126e29242a081e9032606ccb7a89ee83270bd40118a5500320a74314864914b2197cb7c401f8022008c00c82f5053a25bc1f9855308fa4dac26a848714aa294452c8a490c524aa429996fb0bde197c3404011804625bc1f883f50022007c027850b1016006417a855b0e2a10ac4cf401f852605fc00c855b2242008c00c801f0b42122492583bf0325004600f801103e623ac16382e3052602e42298023129a0b8c14e896f2e1e220445a83f107ea0ef4c0b954e877b1e0c3b9801905ea) (q (ReplayFast.packedGroup 6 0xc7e10790ff063e0d3c0c68a7502620844107838902de25540f383cf105a13445548561112628fc1c5870507860834560879b0dae223415f90c2863f005c098818d14ea0844107833104ea297c2688389112605bc5548161147e25542b081e714360d4418f8835079d0cc6108820d041e42f4888911306524eac51f432f9066229441a87c90262083cbf9880728310c7e09883c304220834107835123364354889832b057a0712103c82d266a20d41e180bd03d622fc19881c4802f0634108820f040e005c4de831f0e7e0ec41c4816f12450c7e00b85a70b2a0cbc4c94017840e005c18f8e41041e0ac42ca859d0c9a17ea18fc5a70b2a0c7c50d873912aa0ea4197c32f0d8e454a18fd7d9016e0c7a197c211252d0c7e3ca834f041e0ac431497d901220f041bc81e72bce0c7c41788ad065e280426889ed0e1a123c50280af0c9a11e447b8a0b2b1627e2197c20f05625f6410892972bce20bc45681e70f2a18a4adb832f0e750de61e0892d0b4e1654363837912a10f061d583b112590cbe0488211041e1c14386838b14a602bc326847911fe295cac58a46840f081c0c689f314ea169c2ca8a710d8e0de2110c211224d081e0c689a108be063453a872912720edc4f94017831a081c1108a751342290c00b839f13e5005ebec818d12e202bc00b422187820b7c098832f040e06342d382110b2a168c106859d041e26f44ce873f0f2a430c704905921fe088415f824713320f44b86882d1352563436a973287830cbc103818d078226f44ce88f10e7e1e540f58c931c121c421e0c18d2fb2005c05b968a802f005c106800f2186416412480731e250cbe103813107860844106820f131625644b6858b0f2a0b7c47690c31c1243fc89380bd03d60f0415f8375106a20b40e2958d023a0cbc368834d12d11cfe39f89a08bff17fcc244711906a20b409883c30422083410790c321fe449c11082bf057a0dd44cc958d038a166e368976a8b17262c1cc896c88bf1ce4b454449816e24d21a9c0b7055d081e103898b112628fc108820f071205bc4aa81310442063453a820d21860ea450d42078422083c1c4816f031a0d4c1038939075624b21b8c0352b75081e098818d0422083c1c4816f06a61124449858b044213441d883b71342299c29e8207055e08341b8845f21910dc61b8820d041e412c85f90f7089643c49a892c90fc6116c3f290ec840f06341d889a1041e583a001c69d0006081a2c5ca25076224c2224c971076224721a9c18d026211241a982210e222562224c211041e0e240b7838b0e0a224c2688a25133228bc49881e70a7a166a1a9c20d208a0844868820f217a0e240b7838b0e0a224c2688371031a162c388844906a60dbc86a47118422083c1c4816f09a225c44bb891d0f2a079c18f459b8306201ca564449831a0dc42688211041e0e240b7820d217a05840988449127225143ca835707a220d44168845266a4fcc29c88c5289511261069045041e42f41b8859b21ca1514870844908b2437c86e935126761f922cdc20d031a0dc42688211041e0e2c382838902de42f486890452c1e162e4d08959135a248c1ab853d03ce060c2cd8e4300660c1c2de98511b0d0636108820f031a0b7ca5d88af12b21c441c587710b151c460c682df115e04c438894bb12b20884108820d133a1ee44c982db21a11c462ca85a3031a2dc416f865710aa1c42457c5950b4606345b882df0cae21d2449c211041a083c1c583890ef65c02448c0ad07a521d6107910c8e23083c8868998831b52ec0c643798d76454a0c6c3790e22063417a820d31c24ed240ec16532ad080e0fa94c4831b0de417a8293269a0634098820f11da25fc4c581ed0cc2080c4b6881d123a07d443a9655100e4ff243ac5310a6a25dc0b89608903b1c3410783a50a860594a4d9427100f18a404882b68407236c09882110406083c47e811f28da2472388c37905ea169c108859510aa63843638807131626144b186bb10ea41b40a38710900f16542d386c70422201c836881d028e2b049398abc900f201c47b481d82620844106906d028e3f5c9cc86bb1ff2207451d48078262282c0f1880713d10de69a6818d026216542d1820d041e0de432b910d12b226f447889b50f2607b4a6193e128da55ac2988923135a07d49b0817131c206ac0a393b490ab0844106992a903b0884822458b8262169c1088595041a26f40fd83e313721b1c4c983690d76266411090d321ce0bfc826437991220de42c5806712b1162e2c5889106f2019c42a881c86f3003c00b80730b2a1674476860106f122469a6818d0b161e4c007801700e6084400e820f115e224444980b91d9a23241c481c71989232649a809311fd22be09885a70b2a168c2ce88f1017a07b407092b71106558c28397329127084410788fd001e005c039889112da63ec4f648918262083c1d182751e11162e007801700e604c49a6818d0422083c48c89bd0b1607b495687c3266a224447e8a5f04ea236423d8a86912326f448c801d041e003c05c895501263b3242ac211041e25641dc83a310a921d6108820f073e0edc42ac96d11fa24720c6cab5031a2814108820f073e0edc52988fd129506364bd820d031a26c417a8aad10aa2ac4c7085f121c521564bd813104220834110992b1465208e1248f1285eb083c17a418d956a) (ReplayFast.packedGroup 6 0x844106855b04ee192418f82c3161e15840b482ab11e202f40f6800f012200744d286672aca1f743e1811d266a207c1a688bf26220cac4cc401d88f60882007c01702ca08843d18649264600742d1800f08f610ea007c221002e192400742ab890e08860e2818d02ca088415e871305560afc16d89a113320b7c4d88805105a207cabd8171135a54044c942df890a088216dc18d044222440b242bf82ca156c00b42ab8442059405682ab042208340b280170ab64a841e042ab8442059438982ab031a1654106859d0bfe256215ec3790443059400b93df041e0afc0c682210556071409883c30422083410788f1136a268405e866103d61e7ca1890ff21863824416837506ee1ec43ec888d023a1d744cc42ab838a0634098820f29cd07160c68211041e005c9d88131057a23fc1c5899d0556295c0e28a4307a61e7c048947685570844107801727620aaa15ec1650422083c00b93b1015a0af4a60899c857b059405683d3031b0af416d82df0422083c00b93b1133a05940c6855b2af605c44d68717090a26c43ce855f015a4a8409886610786169c010801d0b4611f44d28af50876030400786290d0a181445486d110b2504c4d484a309e1003e0b280170ab61654007943485bf0b7c0988275031a059410780ad05ea0a847c042f5841e413a16fc13105b619840c681650422083c00b93b10786083405684850ab655ec674867714a605c423e855f0f3a293c5238685018222a444f8859266a537ca0988d914960a5414d970d1eda3dd45108513065a181216dc2bd031a0844107801727620b6c9a286d285b7121c0c642bd85be06360c682bd05b60e541c982f513250c7e00b87a302ca09dc324932313590b6e0e282bd031a0bd44d0839b13e50b0e0b28277090626c215ec211041e005c9d8818d05570aac4ce864922190ade7c082951ed50aae0b2817f0422083c00b93b10c96112415b418d82ca005c9ef818c838b005c9ef8164831b005c0c68211041e4ec409881c5031a04c4108820d072a0e4c47b8993141607ac330832f2fee0d3c10393ab13d1081e1ac81e2838b23fc52b89ed03d619841d3899d065e5fdc1af8a5a831b0594108820f002e4ec452189f307361ce44d04165831a12140e28165003a003c1c5881b12450716108820f002e4ec40b28935031a1e944968393269624e20b2c38b02ca084410780172762007400782db038a23c43ad881a838b12140c64165831a4d3418f80d70422083c00b93b1003a003c1c580b9040e05941c582bd06620c7c0c682ab02ce15840f28211041e005c9d881c50a1a0844106811d058626641a2834f079e20d43eb940313250b0e08e85a7004204844d48509094611fc57a84ea8557035c00e800f052602e415542bd82ca0cc418f80d7031a0074007838b0172005c15e82ab135a192422f42ab83ca04c405e820f012633a415542bd802e084410793b1040f0f4c4ce41c5826202f41e187b1038a20b44048c930ebe1e6c1618a5b04ea26e20b2c331063e005c0c687a5040e0cdc0b28a9f0e3a152c38a875282cb0844106970d0262079405e8017041e4ec41e185a700421e7ca188831105a382445a933526920af43d8816102ca293c2a5937525b10af6098866104220834b86820f002e4ec41e1811d068a0d341a786d1111a0af4247433784220834103970d02620cc418f81e5017a005c10793b1078615840b383370cc21e7ca188831106a20b445a81c5023a0d141a6834f0da2223438b848f94b651445254337866e324c3cd8ab8866f084410780172762295c098882d103e51941c589b4840f04c4198831f03ca02f40c68211041e005c9d883c3041a13442b08167040e295c51b8ab90e2e1e6c1ac86d7192620d419b81c50656430a103c1670ac2143409881e5017a0844107801727620f0c2d380210cc21e7ca188835105a071499a88bf091e162c5108207065622348d085110946467a2c5c1310cc250c44169335117e4d2440f879f0ac202f41e1946526221f64197899889a30cc418f818d002e134470485550262079418f9431105a4cd49a4879f0cc2005c0c687a50422083c9d883c30b162a8c5278a2f0dae09d444689ad0e0a55ba2c5c017031a1e942d385950e3a5b62268c0170f4a28dc55c8a9f0f360d6436b871d0a96324c3a988310d6622d437e84f32921123e2aa801688bf1e94a31433181ae0e2c108820f002e4ec4521801d001e02e419889a0863f0b6c18f839707420e2c4d0431f8422083c00b93b105b6290c1c5872e85b74d340c642bf8562195400b42bd86ee08820c6c18d002e1954821818d831a08441078017276204c4106831f133a248c4d8816503d2123c11090c306ee0afc15e82db1332117ca6589a085b70b6c4c9448f8422083c00b93b10fb5117e2af81310786084410687a1100a20d441681c50b36223218fc211041e005c9d887db0c25063600b94cb031a0c7a1e0c36b06890c7e108820f002e4ec41c5831f13410e2e387801686f34d1400b418d85260844107801727621f6c0c6433187420f4a18fc72f21fd063610790fe802f063422b8875002d06360c683d3002d063618f801705260634108820f075e0ee437688fd12710c7e00b818d0422083c53a831f072a0eb452f88fd12a90c7e00b81310b4e08442ca820f14360c7c52f82752222414418386c7222d))) (q (ReplayFast.packedGroup 6 0x25f60fc80c703c125ee39c870286f310141bc95e292f31e942a5858292ef1e942aa85828adb15142b642d7857a0b5a4bac05d00b207824b8d69d31925b7a4b7c92712db06640f0496b92d625b481884c7203525b625784b1204525ae816903a92d31c7c3a94967918244ca4aec08903c1256638683a5318d255e05f865f27d925568358953a32e095c7924951a32a458420e840f1e46613c8b7494f8d8a252c4a6c69f0d421a3c34b878a9297528c36248bd97a22ed40f183591771073e0e788bc8bb7073c2ed48ed839e23b244cc1cf11311f0e0e787c28b53073c2d44947839e5c7a30bc1cf0c2d25160e799329287073cc984941839e64f2008c1cf002124fe0e78d96927b073cbbb493b839e5f8a49cc1cf2e2924de0e797f0926b073cb304933839e3392387c1cf0e1d24c60e7977e8d4f073c353492f839e5ed2496c1cf25a124ae0e790929253073ca034927839e5a1a491c1cf25cd247e0e79682923b073c700491b839e537248cc1cf2a7d17fe0e785fe8207073c08145a7839e169a029c1cf00a50b360e782cc922f073c97548c7839e231a489c1cf270124460e79288921f073c9874909839e4b5207cc1cf01f11e2e0e7878a83c3073c0f04901aab260b22b6c78f2e4115ae0f8967502b115a61b185032c59159e0e788bd081112b60e7820d0e861d1c31f93810935073e0e785670ad6142c71041cf920210340e78e2b083224020e7c1cf0ada5ac448083f7095a12a42b44901920238422fec5990bf915a67558e80839f4ebc71081cf1c4e24242b4844d1ae915a61fb840d0ad124360b393328bfb16442fe44ad895a243473e8dd109523ae4756490d895a130425596271b75242e32f954c9213073c7138415089a15a2481cca107fe327a480c1cf089a389a2b4c5691c565a046bc841b1cd115a620c856891ff09846fc477f807e046a3bbcca3194a14d4655474f8b865e82001c37300051296252843a8ad33a9c2b5856d1ce639a420f8e471ae9075e2e183330d95073e0e785690b96075c2598db08ad358840ebc1cf1d56075c73784bb275e3a720ebc1cf1d56172c0eb959d1b85075e0e78eab275e58fa0e7c7770efe14c40e781d70e9d073e0e785670ad2153447f85330a722e5247fc5690ace15345c8853f171d075e48188ff1d72240426581d6920337442648900920712c42578901889e39f247fcead098e113c73741d79ba212c42638dc3270636ea0e7c531039e075c2b481ad016e23fc4808903120f14fc2998c589207075c29881cf035a06ac47f8901120614fc2998777039e15a466383a707c2346a481ceb912123972480c1d70a62073c0d680b71206241c480890988a212bc72c49078ace15ac2b48c4d091a3152480c8ff120624041da85390ace15a4660490391fe14c40e781d703563ae40d680b70ace3974481844308ae3a5c39b8c5f0546377a481c5670ad231546a783b5198124062b3856b0ad2351c2468d4e91ff14c40e781d7035a1dfc3bb98fc91fb004c03948fb97f61aec5fc48f98a064e9247bc6c10a8a1cf2224ce51089123d62d5875a91e70e64b5e48f1977a44da477c63d0c8e126a476c089029a6132403c807025a13aa475c5c32c8523a6984946891cf024ca9148e5a782078a471c1ed0f32141c2bc88e191064adc95648df8e3a5b82408c211041a204246ec1ed01bd236e3ce8686901302f4404481b8a7a206a46ccff71fc60c1c7e548d1a6625e5a466c31303c523262888156918b170432b48bd80be59a2457c35f03d61192450c09328e922662d381a891270234312828c912307c40d5488d83e24e3c0d3487585e641b242ac0d1004921160f697e0903b1c3440e483f815a5a8240dc16727d25344af3451982ce07a428c480983da4efa403c4e929fa1b7c17847ff8b3a165430047dd8b3a17642eb806300491f6e43188988fb331ac64f8c872d6a328200ec79b003a0d6436b96cc889755dc22594688f975f5488c96ee8f87126c46385fa8f731f2ca9a45db8bb634fa3d8c3b526c51dbe1af97db2b1d0046008991e8ebf0044c1a475d8022648a3adc01129e91cfe008908881c7004407146418022190239dc01131511ce600898a48e5f0044c56472980226362389c0111a2d124600884908e230044c37470f802220fa382c01130251bb6008900685cb00441724671802219c2369c01129c91a1600896708cef0044a75466980221ffa309c0112ae9181600894a68bff004498a45ab80224d722d3c0112801168e00886688b370044963458b80224c9a289c0112565144600892b089a3004495a40258022009224dc0110b5512563988634891f63dc82a44499ab637941278dd687a7075449d42ab83d20aaa1e7c1e9114106ce0f481b2878719844d943c18dae42ba1c5c3cd1179060e1d8818286f3166424a437783de23421bac1eb223507162d381c4866f13ecb5a41698b4e05a2198c03b0edd0cbe3d097c4865b59946e9432b8e3a5c7218fc0331b9d0bd62df8f0085d316ccc4c42df824a61aa16dc1eb2fed0b0e2b398da82eb05d424d42bf8f42618215ec011057604c49e942ab8f264e8a13bc34f254d08861af97b0838b1b84bc941938f264eda0c6c6a31bf505a637082e882cb0e4cbe7401d8f365cc200bc1932082415c1268ee8801f04c4107818d038a539c11081c5031a059400b81310786) (q (ReplayFast.packedGroup 6 0x3f626fcc1e707ad23e63cc86bf2e9223e26fac3a51855379649793869bbf14042828c5c9ba30d741b181e29b9f2d6c1d88c649b870e5cb084dbb87622d2a6d8c3f118b9368e3be87549b2f5c4462f4d9387560ea45ae4d799af23d0412690e29af309641278efe99d333a483e9045049e423a674cce904aa091c8714d75899a12e48f84d6d8f360f42535c77b14d5358608184a29aab05cc33b49cf89e6273a614cd5b1aaa09341238d609843308461f8357185135566ad8d6d0492375a6a3d6df325d34fe27984fd31ba2e8a489cd5b1225345eb3b8d169a3730641f88c109a2f5b7cab68404920b0fac4824d138a723152684d1f71e72094486e4d01a20210747834ce9a1aa092c8e14ce7801e06b40d7803f0921272e0ea89ca99cb5774c1b4c7f856e2d941d78b7287430e845b24b63872a0eb45b143379a12336c689833718fd316662c918e997b107c78b4cb98a8214fc5a349019202555a649c4f3265a2faa62ccf1f082e45aa626c93720e2126a61bd0d720fe092c8e74bd3849e09548234bd1848e43ea5decf9b20d60a5c88748bd97a222f25c8cf8b20b60a5c8804b878086249a5c0cb4516720d6459e4b7f8a662e425b8c08b0e5e10ea53eca7d0e092bb6288802501f20562559c62305152ac65588ab316f60e8c5c34ac38c461e2a560d13320ae0a8c8a14abfa28e106c7894abd9b1e38b41528dd2870f0f2409986e703c20e1c3c54abbb1f25c32292c1d109e2149425148bd917a078c1b1990e95732f4c5f2835918012ade20e8f22956b453c789841d228d271e4e3980930021044c1242999be638b414c8dd295670e541d78b7e95630eb41dc83a119e12abe7068d67083a38a2556c7a30ea12aae7cb8f8b081e3e32554cfe7063a454a553d18b0546418a551cee920ba104482d4aa1a0ce4174207905a953f37cc14a8dd2856f0e9c1d983b5170d0a6ea9b82b705420a6c8274a998526571454c48c1918241647c482a522a12a767f98fdd1fd52a666f995391b1d16c62d885ad22c12a5e01c8fca952b16e47764a938dc20d22548c6e129012a3e4c78bc6950f05245434a8d83b218e416a4a8baa2a4b6a544c1f52ccd139e273878a8c4f189c24d4a878296099a542ca7104cd2a0e044828e95034eb4ab64a7d8086056a380c7970e0129ee3cc878f1aa91bb6054809f0dd929e62dd85bf301a42ea53bc5c30d8f24bc3634a75944a40ea539c08308ed211e7e88fcf0822211a538c5d9125529b626390048f0f3b643c38fb4921f175c8384723878e1e2c487872294d7189c39c4a698f465462533c5431701299630b86568d9b1e8c34c45a98b8e16a43664a638c9e18fc3704a61925e546a52fd2e929312976353937494b7329435d8d1e94b307340ee80ee94af16344954a55b22a4b82529cfbd0de63efa528c1cf0815293e00d80d4949b25d411d4a4b8dae62ea523d5f70396291a075c0eb01ca0782524d6ff0939291eb8b859712552916370878a8e27004c3894a3f947e3b5c20e8fb69487102c7a2420188a60802520c913048128fe7d68fb3082e3b52403d309100d28f6264896a947725ac266939e8c331864391c72309351c4e00487128dc75384371849a93ab275468f4a398dae0d5471d4a379df23f3c20c89a39ffe268c83a90b0946b167c1474a3383da21143b18e3c8e4f14e468a43918a6614fc68d42eb85d60e44393849a946307ec4934a2fa6ca1182516c10326e928ae7ce86f11f3d28a651484c909964742514d1cd099a47aa513c4c72015289626184c5097e48e2372c5db08111b8637286e10935288e397852c82630aec09882c9050e27aa510d90905a1287e30d849a94370224b174a1388f61022505c7110ea9281e04280d489cb101cb4f84e526060782501ca03140e485c37a920a940f1bcc37b920c940b28148fb841323dd2816206841923fd013e7858a05009e3c32502c40f08223c3a4f7c139028a0782215c42b13de47ba501d1c523861bc48df4a01ad465a8240cc771071917862f0881893ff087c6ad891b0686185c24d4713802a1c4a4fec1d3039606aa0d1c1a3033a07824fdc26127410176040805d298d27e602b91192cd927deb4b83ad075e2d1a4f9c5c12ec501760408917033e01742ff49efa3fe107479d49ed83e220ea4f5c511128127a63a3892e93cf053409d893091db50ac04288ec93cb053409d81e093c7053c09e81e093c312440f049df81fa00924e4c7310e6e454a247c9c9091d27764ee8f790b5a3dda4eec5b30b723f124edc311062a41aa4ecc73b0c41275e28892ec93ab0d5466a49d3ad9230341038c1093a32bbc576835915f5273ea7d8c50939b1cec29349cb8f0214b24e4c31d2005271e945916e938b16f401b8e98938700cc77289c18066368a4dfc2a50c1a634a4d3c9a703c5065e3068196937b022c04389229377417488182971f1926e618e920c936f246c17849b5a5ba175430046218c4210ea4d9c52507a526c639b8634935f3e0c1eb49ad8e7614b24d5c387052126a62418602934f141c27f8cb8934b0c5c18c8ff693473ffc18e8305236d267e4cf90591343415c1868fca933f266c4ced133062e3f924cdc30b05f2449a4ccc1030049265e0bb8173004913ee27d8ca093273cf420891fa931f2f04bb48bb493171984a9a4989871644ca4c2c1cb292525fe1e4812703c1) (ReplayFast.packedGroup 6 0x2ea45cf90cd1735405e4e3900a9a7f4a7c4f68d3ea01711440fb48a1817e22827ffc12929fa41c41204ff9881633dca5c4fc18bae11da7d7cba5173e2ccca448baa938f180c34989c69a7f2fac45e913c938f180c7ff8feb185219f49fb89c71f5e4a945d28ba91a7e441c8c5906320163e4a7d7cfff1fd64fdc4e398dd253e121c0ad8c292b5a3f0496e85d5081611445f59820938f3fe47ff867d18523ebc4e392a517522e7c5cd83592286415c7c390fd2017183c75f4faf9f5e2e945d48b9f200f2e6c5d1835909fa44f27d7c8bd1f5d271e7ff8c2902524cb448781f10c02171412c89c730422e942838ba89fff3ffc3015003841e3fac0ad948326e6010c04085109fff1a4c0ad8feb090e245c7fc85e518523ffc94f900317d6553c5d48b9f17462ccc36a822184422e62801d8dd29fa11ecbe04fff82b63fac24389171ff217946148fd9174a2ea45cf96c71735245e10780430102571c28889169ff307ecc674feb83964f9a56ecadd15cd3f762eb8a5098532404614815b0c063df400b85d932164eec0ae81cb03e23f0434786971fba230462892e90dce4b84c6e878b261a0e149fb4fdd8c06056c00b85d9321605740e581f11f8207ec9dd8f7d1bbe3f6645e89669f83121cad6805d27ee514a704cdd11c1230427dbd2991f6e3f048a94f9f85fa078a7bfc92f0d953df67ec913c9de72e945d38ba130aa2cca713ce2703c13b2e48f849a94275bbc20296770bbe0d2a12cc4872b5a284a128cef3082e427a126c2511d9609641268f7e9da350dcbde42519f3e3b441288f7c9f470e0c0be4a2b94563e8a7edc31320c53f6678e825320c53f5e330940c871f04141c74fd1b24a422c18790b09f830c4c82c4fbda10246fc18c91e49f7728ec1794fb7a53244ca5bfc54d0a7e2dfa53acc9707323332512ca7514493ea67d492149e17167c7854fb5aaa22fe27d9cceb073e34827d6d09724720c1c8d4481b96da3304652881b19993e7632f95089f071d1c3a18a44839307440e44f818e5e14ba175c17305d53db618b87e49ea7276c73acf0503c528f67b68fca9477040473a496b947625ac2658a3c85572edc1558bc09df33be47a94f7b8b8e185c3a186569ef32ee41f88bc08c431d1438e862108c13dde7f484af1fd93dd616996aa9c4f26cc71349db93b6415c7f2831d22890c267f29145061244927a6c317060a449a776d6d51e9a3bb27b9d0571fca0c148924f6faeae24ba799c2931e653bfe77f8039006a3d8a155cbc705562cda4edc9db1f960c4c7fb4f6d863641aa46cc8d920cd092e12590ce931b2cdc5dd8bc3131a2f02554caa920b13da61dc83ad1955313618e95a891b33fcc18e9196891f123c46c46898d12313277cc5f51df2348a7a9cef917c13d36b6a91b109924a0a522c3c914893d1e7dd818520653d0e9ba93ee9db309fc76c4f4182c64d943ac4efb80763bea141c28302f93cf68a98fe7099a451a799c89325493c5e8a28fe5099a44d2787c5c907f53c36ac18f0d22b6131c8c34f0d898212f48ae4f0b8b22195a772cee522bd3c260c5925c9e033c045994f0584ee5fbc8a086f122893c065d28bab05562e722d5c5ab05a93bfe7c580311fd13bee01a8f6a9df317cc2f78be29ddb48f426592369dcb4314125905a85a7564c02a9591018e0b4a76cc23709353b5e9069011099648220e4c1c9034d0de62cc837880bb57dc02e44ad8c9e12b2450c3ad1141146629b85189b271514b8d4b63824e5dba40ec39f1039007e27c801e91ef0edc47b4469839611a23afc00f0ebd1ca600787288e1f07c43874b4f96c62d3a15bc2b71b252d8e1d38b62948f0b24523475bab121d6a39fc58f0e7d3b363cf93fe8b37003c2cd4bcd979a381253dc79714f53b1e0f4934292fb0f2c4be412b8256517a477c7a712d11c8600788ee82eb1c840ba46458c8a18ec4c0c00f0935244e10f891287d707944c0420587d60812761c7972aa93afe15298d29d73041cc404eb7873e5a9a172c21105c93ab6974823729a52a9e553914a9d57373c61f4ea981aa078274bd05b22c20a947c54a75897629d2512ce97144a645a74bd231246a132c80e4627801e189a53ac4c114e923f600588fc9d033a0474b83ab07622db2753c319060641da72cce5907520edc2838d269d3b1a3c34b83d286935ebc3c98d26868f0d241a385129527003c3029026868b2a4c106834495032a043004e99af462e1251ec4b3147a48ba74bcca5076e2e0a740cb951a420ea466646af8d5e5bc49864a5b94b6348273ec78f29511dbe36b876e9ceb04140f04bcd9ab6091c6e9435b970a0d6c5ba4bc9917a2f34b5d8be317922f545f298f1177139ce09494fb0f0a31325ebcbd71ce632941ce8cea9ce759641d48c9697af2e0cb2c8b7c979b2f345fd8bc117f263c45eb4c9b99360652737c78f0d761bea734cf250836458a72ecbc117f60edc5a044d789ae32420b2c1653239396628397851709394626884ec8c4f168c3134e4381120a42720cf1f219209248324a3ba73e28ec9e1896a9c7b0e2cc314e2b89a213740314e278206250a710c3ab175503b607680e703c11b8e371878a9b77307c6dd8c10891f04342474d939b265cf462042ab874a0aaa708c7a30ea9208e82c88232185365e6cb8c3a9c130d846e88c3e9c0353f41b7423f92ea08fa6fdcfcb0496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55fc96e8a7d049a05a21abc35b06c60d5c5bb4b839706365a4fbc9f714f92b7653e8add01262e0266fc6f50dee3f1a5c1ccdf1a420ee45c14cdf875e0eb45ca48e783da239a0b4c48702d22e0456e9019157213cc1dc8093079d0936781824d054e35e2645c4571793060c13783dd174755fc96e88bd1427060c9d944d5aafe4b7445e43cf97022b74c1c84d511ce06f41e74221aa7659cc24d41838d2608847698267030524de4ea81e3194a0d6464546738a1644f2233c129126d112e13d931a83071a4c0b484f304420f74347869708ce0ae402192bb0906115423d8ba30ce60ae4c0282b125f6005c1998a77030609ecb0c8e3d27562f220c1c2b90122005c509844b1f6e060a5d1d30526dd119e349980504421a3c4c292db1746119c2ea891d1425119ec02941d08ce284a5d1c98525b61a4cc02822119be4eac09382b905622e8caf48063016a0b9266fc3dd117a337c7d7c8bd3015337eae1868f0d2e29dc349816919be137477e4d11a2ba3c7c208916a84430f7434985e5090e088400b826702d20ccc27993871a225bbc7984d118d9e22f4892914320ae451418381e317322ed45dc8adb05463442110c221271e570c4c289ed1e62056a110c3dd0d26121c1108faf002e099c0b488bd027205141e483f3118264fa7d7c15b04423ebc1ee826711793ebeb778d3b03fa142a7bed63522193d7e61d8c5d06b230927a2c1fd1a753cde78991470822452279ac58b0ea108861ee86930bca121c00b826702d213cc79a8139028a3cdc1e492dd07e623043688b9f175208845994f37890e38141f989670906406279ac69304ce05a47f29135096e44ecc0584dd19bf11ecc624567839e07842b380cd004927564ea835106be337a798c4830a15282e3d18a0a977f1b8496e418397722f1c59b8183177d028605880a11db314449be4e598a8258b24aec08512b9388600696b69ae302cc05185109a7f04e41f9c931298d0fbe07e893487cb0fcc1f283ee9a2307acb6e4a0b801e282a610c71125f9251626f8944966b2f7c1d58bfa95ef19045cc8e21173d07fe0ff81aa95bf31041f88c5e938f0e144e34ad1a2a64544398914c95873e5c20e8ece94e701f453948f395c62b8457488f315bd290e57096bb15c5289ebdb97d715a127665149005144e40324c7d5c71586593a3d4caef07e22bda1f9d1cf07e63cc2322c9e90e86176c32246418c822f941d38bc684eb2cd413a8b3a8c830ed41d78bb88587189404689d90dc505a616181692afe190452194991e890b0e0b498772afe190410f8d5b1eba0b0c0b4957f0c82290c4808bea85871ea40fe82c3131d290ec9b94fa8c8305a4abf83dd25ba22f40b4864123c63cd420e91ca8c8319048e7841f1e61190620c841b1e6d05a624181688bff16e46b8821c86bb1a9c24e41698bfe1764c85815d03e20f747f5815b001e0d149829453048219bca3981690b22170c2e2961925d25204a4c87730ef6290c1ae8f7d0c8238f44c94a438bfe17640ad990b02ba07c4982824128a60d147f581690b8a290a0b4d3f704fa30840b480430571326e2e293ac9853269c72c8e809843003c76c93f68bff0f7461485c5184217fc45e4c21984244f2614cc2107ba44f445e8ba33041308600b99349327264c8f94ba388f6245a509d873057126d6337875a8bff4eb44da435d934e2fac1b0835d1a210d162ff8a1312020d143fd8b9f1752527c7ae8feb03fa25fc5d18b9b09fe0d6489e4ad9a3ae1bc48ed4a7d98423d7a532c5f318c1290e7889135083644f22ffc5ff1486113c0fb4a438bfe257e34986028bff0d143fd8f5d1fd607f44bf8fd9068a07f40ae81251fd6056cb0185ff12be609c509841f3005284e4d48344938f188c395498f922608fa48bd11914251ba651d82f0868b290c6148345174a2e7c5d486e926e6049c09490068dd330a41a28ba914862e7c5d28ad9122e1ba4599491798520d145d48a43173e580c7f58f5d13da2e8c00f8b988dd3140c2a096f517310d16614834526e604a45f590032296441c14a9062868b290cb018feb18523d7469f86e91486245c4e38c29131e049c53e85c72a5618fc1a2498f9486271c6148a7d001e1ba452189172c0630a43a387430b8e1d3431f868917d644f48c398390a822e02344c1290dc61a243c198af30a51ba65218917138e580c614898f090e0b7c9b98f0b31121ebc09381290dd22fac532840b0b923d124c7ca43122e271cb018feb1852056c0868f5d19364a7c4f688bd17d61b247de81e3178e263c56d4c9b93ee326c50185c72b961b1434f935717d6452a64dc9f717f22d145738be31802024c2a18c9b1009290e0fd83df1485324e023892694870f7448b81fb02ba049499789c71852324c22798891485245e0078fd11f5e3facb018f5d13da4a7c6148beb117a245c80bcba507e22e7a7e8c00f1f5e205c7f596031eba27b461486c917d6245c5cc8fd11f79245e88689172a9d3ebe6148f5d2af2405c8868ba517522ccc5cf8faf26d22e7428190e8a02f55e40079017138e30a40ad810d122e23045d28ba916665774bd38f050d66140c2a088672312107478e4a7d9e0a2fe45738be3168a15041d69394922f3fac0ad8917010207e453e501788f6271cabf83dd202e30a480e911929f62facaa7901aa03b4b747ec9018a0375b2c8b45019974a) (ReplayFast.packedGroup 6 0x5d2a768d14705423e2a761cc0507e2301a3afd8891e161d7a72ec49103592dee1d98b4f07362dea678cc1f1696150c60c438f874e0e6c1da8cf085df0bc41c782ee9c7746748e84e2796a22d5c5ac8377158d365e30d97532961152e6088c1932022d2a082c2f105de04149b4418389be060a1d0cb4f19220e8460844938f4a152c2494d3b86d634ea410c48f1042276a6a4d6190d9e049c4a04d1786064152687c22b2ddd33de6a983f11a4532de846831324252b763b98adc985307b45824bc9a106470259cd2cb08512b6656c91d4965f47ac8f086f123cd2b5e8a2831b1fc926e651d82ec919f26e4467972f1fa5135e26b81e2937340444dc908a95ab3b449864ad388b2025a2d0c0550b4108ee955875904752b0e2278096940b45fc7f884b9232527eec338f58921f08b482546698cd2090a435d01506dd174650285d123e5206e2be87ae8c3f187c23b47878996403a17ad00705ea42742d7909889c3138426f8e268d8b0f1c17640978caa025c0a384530ccb1b24c4642178d86085a085d171196e3c9204bc10b0caa025a0c9cac31f15042e0fb814b027e064c22b81f903ee556c52c96a301de073cb2f86550ca64934203859909ba1b149a04097801e17044fd85e50326035c1498629069e180cc6f85fb2f66114c22b9913055e12142208a592d7e5a8cabd96d129060dac9ed87af018624cc1488385286e025c279814b0092123c30981e302165e9c245881b1dce19942b840978b8217ec9ed85d70b32243c04b8c291e05025e43587871326025c3df87eb063e546c687409793823c2404b4acf836e3ac253dc5d72cc5285ec108a1708365fe250bcf15082a455239cd70d1a2d064e32a81930b8217ec22993db1e1a052cc464193832607dc2bd823d0caa40fa0dbc163036d186667b80cf01a6101a0c9c453032661d42cdc14b03ed0aae116870e8327064c22b82ae847b62148c741b78b3644642c696e683272ad431482ad0caa1ce456786530c32285c9da84531cba07dca9982ab047a0da41558a7b069e064c0a581ed0a2a06dc5a34a1786d2285a30cc61b001e1ebcaad861906de2ad41e481270dc20d340b283851a912b3e39c86530caa09ac1b68619aab61ebc567861b0cf6186239ccad315aa0da439c4ad586da2b4e13d8655159f059455a47398912285ca774249a0d6433c1248f2487031ce4a7d42cf859e0e04168490f921e598a474c8e905dd2b3602d80d4929717044a5466591023b0c45a866519192b263a187471265285e95584892086110411d41b7ae3238ec36b8b3883272b5c5978193036e07a456a8ac5159a2b4cc788a17159e532456441938af2064c5e48ad283271aac0c94bc995aa365c5624b2fa09e078a56bcae916622b5c5978d9727490aae1558bc8a09f2b6c5868d97209d0aaea6482aaa09f2b2c9d28b0aa0970b2c3344b7796ee0e74be6504998022fe42a18b448dfb1e6437e4a4fa60a249c527811a89cf1a9c2734e43835a4d9c7215047a2b2458c258915ca08b61ec259988aa0871224820c4410eb1186630d820f0bc63ac430c8a44a07f1b240a5984aa0770c047a690549edf1d1c7b786caa06f52649708eb0a06309ac1b58eb096770e4c59d50158dc23372754c975067e3aa22cdc1632232166cc4982cea01f131c8074ca9a02a13248fc47bd995200a43de95baa05b074c0e581a6a0570af49605029a0ca463c12b8f1e9e934d5c3c28f48a04b184ca414e99a6a6546a26bd7851d3108f660083b71689059626b95ab0716059211dd6df047608f402c847689af0e2c26b95aaa04717bc6a14a7b94f61e4c3ce8d5890ab033442a4d498c2e19ec3c540db8eea036a66ed87106dd1b7666e8ce10dba35226a2c5010a0a13dc6a2501d8cc251ba80dc1a102ad05d60ba82ec834306840cd81e089cf4e2428e84e7200940662de86c304393f4628181e29e073f447814651801e19442c587528d5b53fc36786ad2a79404e177848ea00f0bd42de85b32479401635393789e7f3cfc8fa841d241d2c8e591922d096248f2801d283246e12d49384fd98a6614fc6634cfd872633f253aca751f673ecc1d5839319fd2e8e5d197f69fa33f4425d84bd23f13f4690684c723e53f1e0f88cd89f7b4b841b74f49825213b46bcc7731af129d653a8ca49e07482490984c123e93b9e77385410a7e19545b94ee796da151432a8ccc9d4f640c8094e3d8be21a0a393c7271a4138265ca8539171d07ce22081f29b2f17c47614d798ef61e0c3714c8b99165ef266cc1af26ce5862645ce4526192f265e18bc115b62eb43308cd89747503c3414b818caa1b225bbcb95073e2df25a0cea7216a0bfc8dd4add8ef61e0c3c286e29427176c24d4235846a284a544ce09327d284e093870f26f9205e5db8b37072e2ee2050c0a1111917fe7a491152446105c91e435b819e1812137c60d0bfd060e39d852e82d3060c0b4826f07ba0d6a26acd0b31d6078a0b4ca890c9205a45448817030613545094a8982d2060c773826d15122bdc55a44d584de135255cd7c71a4d27de3d191fc86af0d5c5c04647922e22f20b4c1690c922f2231ec3dd11790f3eabf92dc82d3060c13783dd02d20d6e3268ba2849b15145a041698906060c137834509e60f74243800f276605a4323863d177e29f47738add13ee0f3c55c416983060f749d9826f1916)) (q (ReplayFast.packedGroup 6 0x35c2438a6506de0244228807501d6180c242847d0a1602a4357987c81af013c1b7801d027e052c048845100ea03ac243860301ca07e4242845708fa142c0548383221902a6b8691192ab5013e0278267043e356c00e80e52eba07e45c386ec809f121400e81f9090e013cc8293872cae04fc3e3814b012201d449882610a160074072809100ea07e4054845512d638ac4cc404f84e2121409f826b06da013c116897d003a11440fc821f1ab624c410680a908aa115c23e80252232041cc0b8b0f18fe10aa027c01d20621144aad401d890a1264243801d0c065afc0fc80ef02aa0324063804f2e2e165c2c7924d2b3a556a027c1f90a161264243801d0c065afc07780c5018624040aa80c9018e02ec52c80d71042211c7b7845305ea0a6c532804f09ba2892423c48701ae4a9484d804f174a2e845998ba707fa15040f4879d1f39208630195b5089a113c02392a51aaa277c5328ba51666150483b4499890e007430181f901de031c24c97170b2e0d3c064924d11e207e407780c9018e1264b8b8597249a121c00e8603018a030c6d593b50b3e163c365942b1126083cb51844d257a26b400684a3302e4e7459f8c588933121c00e8603053612641a7801d03f203bc0648487214623c44b893b48933142c0a5834f003a5afc243844d089e4a945328339212e126219cc48714ca0d3c0fc80ef018e0da483a8a3506724ed45d288f91751126646c854a803b07e407780c7090e0074b8b85970b1e17ec13881f901de007406397170b2e121c2c785fb06d6291c135401d890a00740fc80ef018a142c06480c72d462964138826726de29c49748c8b10150bbe35596a5183d041685a85410a7e2d7200ec36d06d6052c1a781f90a1603bc06480c7018a5afc52c848714f20a6c00e8f6f089e01247bd955b108e1264c6f8105118900761a7836d14f20dac0a5801d320a637c9c38821108e4c24ca382ee908f42cc423907e90434e1c22685c50eae4af463f800d104241fa00ec34f06da13cc53c836b029609acaad821f04861134847858d0b321d5c95e8c7f001a007441096bb182129e69b7903082bf29e40af50b398fe123c85950bb841a018401250b598be15145ab50b3a7620e82858cbb9272e2f02857cbf717c24f245a150ab8a820d5a854c3a118322d2c9e48c10a1472e845d28b33174e2994c2a50a1adde142a84fc58d305d30d61ac8c34984b17bc512401d984a30ec62e801d213b316c2f78c5c99e331fc60c8cf1272e30427b7c6c9090e171c23e8f6ea0ab340c7764a3583c641545cc438381120e0c51a8fbaa12f113c23e908ea1272b74278508f8b961b2495e86cb161e00242cc86a32f8516be94385af247a16d491d45af8b5a16bc91f508b9fe610747704c7f856e31fa801d0031731422650b959f03ed027e04f80a90a2141fe83f81e2957f2afc8a55083ad32556a670c35106be3382103c207191942060948158a0ff3064b608c109b77567c30c90309b2f365cb0f4c7f98fe36ea51fc3170741013e77b8a3f1e5e013a532ca652d2541f612390ea94cb5c9c53242979dee013c14b8a3ea0f30f9477b83130bfd3e8e1a788f086732d245998b5716b60ce45a64c2b98560e745a84f7b801e40927a7c26b041a4092796c3ad16d9129608384a49e571dec3b88f7a96f72dec1d04dcf9dee28fc150842a894b022c29184a494770f244bf8a3b1f4527ee37b976c84a327ec1284b979b9e0ebc1d68b969e4f3c8420a916c93f73c9c79684151e9d09464fd825120f242b2128c251060e3cac20b91ac8007183c0014fa381123e8a392d57726ca0a3c39285269e5b3cb47b04f4fa142495418391ae9e4f104c20f82511e4e0c1c7a75079860e46d283bd0b325060c1c8dc5075878a5a8c9838a4ca0ab300c6068339183135b65fc8bdf17ee35b47dac5ef1a6933de2fa85f319ed3bc61f88fb484a3094420f84131de13556681980317311ba66818d5485df1ba4b8b82ee9aab49b493f84b920690b4e0389591270a0b4c4be8597150505de0bb8d54a0a7113c15c505191823142827d45b08a25212825d30b067a62e2754c00f0a263aa41a64a6794ce5e527f1d85920cd201ea7e8806953f2a7c7034f6985fe3f8a7a6c22b29dd31fe7b48c7e936f3f9c7a690588d8b1b144db4a138c2e284a821c4c7095e4612578cc112c5a3062060c0bd01822bc281fc07d01a94056b5d8c18a0072e745d58b9b31e22ea2695c6bf1aad2fee2af85630aca34aa5e4cbc9177d093665c824d17f53f662278cc18c9a025a65bc913048530ce8a38fe70992453259acb35178130a66148ca4979327fc5484b23a2fe12d48c94abd8592281a512cb23200514e622984410a510c3e5e48cb7061e0c2c85a42959fb2333429c8cc080070a5400145ab89e62892175c00f0b55008601082ea871f0e3c6194435814610d254cca991579291e0e98a468e7f003c39f49df8422277a50fc20f143d139602b84e4a01f1e74a884e2b801238aa535c78314d514963bd852491db571447649ff842227fa4b7c04312dd253e2e1894e91e323c4aad400385fe000a803c72d2e513ab675696ee91f3140c47c4e09b07660e2518c3c514612dfe5bf8e088a6f2fd429b8bf8838b0714119875c91df52c4477961e9da33b4482d4ff1a86e1c74a74962e9fa7276c367906c9eb31ae45ae4f0981b6) (q (ReplayFast.packedGroup 6 0x1e2a053d08b1fd101c66fa8c4080db16d42d6919680d3173c114401d890e007403480a700da02ac0388147029202bc70e84490d921564c9a40ab80da01a41e383c9014e53fc1e284870156051c0a48603117a392c71a8e5503c60c1c6eb40ab80d22964036801d014e045c03487810ef20f1405595b10ea60cb457b8e0680db0074056806c814f01a40ea883f003901c600e80ad14b201a600e80ad090e01a4301806d803a01c4b4880c3018a5a8c5494069803a02b40538069003a07e4073806d1272339a036c0a700d207e400e806d0e51029e053801d01ca046408b80c92b3a165481240c981920074072811702321c5481240c9803a039408b811901de0074b4890250192167492640ef82ee03bc00e80e5022e0464812820d04224ed4128896282ef0074072811702323d3a091c50503c503be00e80e5022e04640a5847d2d22184c7a7820d15ea4cac83c896281db305c2998c1881cb280400e40d78eea1df43a840a7815a007204fc505149502762dc98111cc9007600e81f9090e02741e481db1ab6027c06b80e500e203a42fe8a99014e05647028bcd2bea2e6c1948e02814f029c072c01d013a027c70e83c70f121de43c28a59131e115c24282991bbd035e04f809d090e035c03880e91c522a6453240d7803a027470e8d67083e38a2054cd5b043e09aa04fc4870152027c0388602815f427c99240a9803a027470e809f00e202a42248485326902a604f80a780e257ac04e409f813a02bc52c409d890e027c0388603013e039c036809d003a07e405381290151029e04f9929014d02a64938158814f027c073807100da007404e82df03f2029c094883b0cee3ffca7d979102b203ec99586df094628c406b40a7813e039c038806d013a00740fc8487124e05640918127014e4af4242858d0b22172c8398a2d05e24cacc9a80e4814f0074bff409f813a0074054834503f20574053975d013d02a605780a7813a0074c20409d803a07e404e80a72b321714228959d3079029e04e8383003a07e424380a701ce051c09d83fb03c211f424285910b2a172c97b80a902ee3eecbc880e5303e269a072c9a30dd1029e04e81f9014e114429b804701ca03bc22880c705e9039604e8383014e114423e84850a6e0ce41a7801d03f256742c695b5008e324cb1e854b249a0942053c09d014e039482940a7815e520a04ec383090e180c053813b01da051c07380e9013a0e0c00e81f909020da4007934d27aa532c0bb87750d9226e416986d3146e644c51a44818706027405380e9027603b400781770da6051c073801d090e0dbc53287011bbe5cac240945d13f253f2380d0ad241628fc81a46d39182286c14d46afa6de285a053c4870706180c0534677ab0a3ae4bc841038bb6102a053c01d03ed02761c184870c060274243809701d25e3407381f9027607840a3801d0566022433b8103014e211c9f740a7813a121c04b80e92f1a039c0fc813b03c20acc044867702060e0c00e8fbd32525ffa04ec01d03f21abc072809d014e2e1c464958126aa16745288a168d5f121c24c453783f20074c1e43838706114400e838303f203945c3807102ae56040928dbb142d0e0e29b81f900e2611c00e97612d46413c40783832b3914de23e801d00e207e4a429847018a29e450b438394ae09aa11fc537168904269d38700809f1afcc75401d803a013c35780af08fa121428583830252121c30181f9047e1b4c1e490a1122e4ba4405820d01d60424469867712011b4e00e804f0d5e02bc23e84850a160e0c11f84870c061b4cac8932a8da7013c35784870c0624021c1c12903f20f2cc2380c7001e1b4c4fc80eb1eea09f433b810309e21dcc3bd87831222644a11fc4850a1604a4357804f047e039c1c183270792351c40886d301d50e0e11f804f003a1abc0a4838308a64a321c1d8c1090a02bc24384f3118a51fc30188bd0d9241547768ad707052316227928c847f1214285847d003a02bc243804f0c061abc0fc96a301de2964ba780c3018a2314850891725d208fc4ef909f008e0ae483c86291dce340c4c648c5803a231405798f2918b013c00e86af318202bc24284870c06414ca3f93b3047a32e470443d381120f4c31189aa908f4d14364482180f2615a376cef919ee3bc2357c01d090e2b0c00e80af05710e0e67b90af1df255cc6b6404f8706031c0ee81d903a6007403881f9090e1abc0aa84850a1609c4133804f0bb24ba4b3180fd251e0ae2357c383090e039400e84e5a0a6126604b82b887074b1400e43578bde1bfa17ad623257a4a942c79716815307e43698d60803b007403884870c06121400e815300e202a417a83c52b260d5a17ac47d05e90d5e2438a65214229f48a042f5803a121c03880a914ca142c09e815306ae03b407382f486af121c9958ef2815300740a998c108fa02a206bc0710da605ec5f740a9803a01b4074813d153203b4054850b01ce054c03881f9090e035c17ac20d223205dc36982d301d763a497440d782a613cc99590a101ae23c485283571c124f2c2a08bdd1df2242a06bca9913f2139414d40a9889e2302027ca8504e10076054804f003a03943fd81f92e9e010c518404f803a1144243804f0c0602a4242845508fa4eccaad823d122e42ac70440a9803a02a40a5845108aa6234a6586c88153052c00e804f027e) (ReplayFast.packedGroup 6 0x2c8eae294b10e3e247cb3146ed8dda450257bc92717ca2f1c1d48b4685d741bc24d823305e1031e06382ea8bbf13b427585df08112bd683e909895af565446e4ad18a160562564c46d2d3d065e03c8e65032e183415285950a7a0272563c35f18352ade389807291d310fc3ac4175a61223a4a34817493772e447f1840f13752aa613489132f7d2a4e4ad8fe30de22ef23dec1af0f792a166d684b71c3529f60e981cb035129e697489ff2ddd29b660889d3202929660d780de939702b45d54789ae863f042fd452d8c920312057c025039e1344b35852c815b2b4405780ac8ef31de471d91ea8ef31de48ee84b523991de68ce84b1239106962768fbd0ee64f52054c77908a238340548e31096a386c0d2960a8ef3114470680a91c62131c71141dd865a051c5e640a981521de40ee8e048ef302a41e483c5117907761e492a31ab6087c3c283c519b902a63c281dd0296387405495b330524d5c2ce40a983ba051c05441dd9ab6087c13492cd08aa07343bc81490b06387400e844313960774acb84892d625e442ce41dd82921e240ee8785139611dcacb93573169295e8328f95054a4642483c9071a26317a528d8b902ca15440d74a4783c6323c1ac8caa947f08cc5df4a3d8b8e18ec56445a38b8262242fd43afaf3a170c35185a2872b593c54181a6871f0e3c1d78cab183e0e5464e43af8e5a37f41d183af192128e60b7960c946f003c6b84a35a5e228c603c95bc89cb02dc2724a2d801e169c3824a25803a3fac04284808d5b05bc356838894372f4c61b4a01ab72276a45bcbc5116d27e635c8c1e93d31ad4b9c49c98f32141c0339496885b4bcc3f587bf0fc64b2c019860d00f210b4a2280990a1a58c2274cd7909d1271e0e581d902b10b5e00d800b050e0b5a4d5c5cb0089269e84f8408934b180c9d681688d8700cc18982550d861624a2249a38b7a00b418982530435266600e987e931f175c8d295a2931b098c4bec055107125c602a8072929b05144a64963803a045c710494d803a34fa045c08b13c5249e49383b707622ee2493cb3707562cf2081c6e3020524961b7880b261a5c32490caa9134a28f2362c5370d8924462e1874927b9242ea1782da900332444008ca29023508c9a444db8ee6136a3a4c7490e8a24bc76546fb8f361bea340ca891826078c5758c1110221a02074c03d01d224a247cca29201229b480648d388f2578a462d04720862c8a44ec91710151656019889d0b29223e019802d1d9d1b0e2de83130d86086a423d5bb111e372a41fc7ab27b12046575806717311ef614d851501bd14b627784eb0ee61dec29689428f0300fc0ac46f7a10a1bdc37a90b88edf036424445c98b92171c3a7c4531e191a2e1388344853306bc14c80de8c771e8c2e187430c761a2c4f48eca8d8f170c3c587110d8d1be698495772a1d1adea7797c08bc309842f040df81be2d5c35b848316b11ade37c8b5b0f2e17bc35b46f981be2d5c32f874e8d6f037c5ab81fd0d6e00745638687114622a442c8b5b0a0a1dbc5a980bf28262d5428486f912ee3d623b7c0df08f22d5a37cc841116a108c37c83fd0da2425239cc21f29dd1ade032801d158e037c5ab86b716b2019c5998b5b0a0a1ce45aa949f069e0db439a8b508e731adc5ac8b5b01be1ce45ab474f88f22d4a39cc47918862d4a39acfb505b51ade5ad801d158e019c599948716a2019435b8b5d0e6a2d5400f8b4a8e6b037c5ab871583fa14244bb46b7803a2b1ca438b5103d6037c5ab86b7293e0dac5ad8b4d169614143b746b796b62d5427b948716a2007456397c91695037e28080df16b21c5435b993b16a11c565a687151666007456383c116b51c5606f8b59290e2d4435bc3f10d6e2d6a06fcb5b003a19f42b780df16a2389c35bc35f1695037e35b995f01bd1ade06f872d16b6007456381ed2dfa220c452892512422ccc71e85f12866350c32d865d0b6a4bd435b8b4a81bf2d6c00e8ac703da5bf4444883716ba1cd45a68b4b0d763d545a880df06ce2ccc2f88d4281bf007456381ed2dfa1cd444192b710fa4cd45a487150cc24d2405e98ed117e1ef406f473596ba2d6c00e8ac703da28e45a54715a55a2d22380c7010f3a3ff2380cbf70f2e2fe2374d7eb0785085e2de821681af5e7406b46b1a26a44fc26391448cef1dd46d14613a572037228dc013001601ce00e807289cf139c0a381f689cf051c8ad90631c3a184c19887e7142e225c2eb8677231a3c3425a917d09ce387433b918d096a45f407f95f92316641428d91750d565a3a273c6970d1e139a33bd829129a4e1a309d15b1c3a0914c11874f231a3c3425a8a1722fa5a7427386970c05173e0358f5c8b3b120c6a245958066086202ec2c900b915661078511051e0a3415e89408a97156c0d74537801a0054039448180a2035222ed83322c111262f98d5887735b7c39c43a1a2c63c9420e91968707156c3ab43398ee61ac2183cab722c10a2614682890c465aba17ac66119f10b7e311828c85a74a849b3893c85330a647b28f46853340447d28187241109463b496e28453117422d875684233cb465241f9972e349c1dc8b8482ef36c461f40ef9e4e104c65e40e7ae8230f2072c32b311226b2064cc390af66232062c4550ead030e5a78b7b18560e82057c73513924662056d1910e66464a055c91b138e)))) (q (q (ReplayFast.packedGroup 6 0x682527c007149d2516003894487df001c1f74467800e119a1aec00706b92abe0038de48c8b001c32241a3800e068a2b3c0070acd0b0e00382c2953f001c5ab4689800e1a2252ec00714b92a660038fba950b001c7ee4a71800e3caa2d4c0070b511b8e00386e294c3001c5304a59800e29c24f7c00713dd278e00389e28dcb001c3724a41800e29024f6c00713d925d60038974929f001c4a741cf800e073a2edc0070bb5226600388988f87001c3e14947800e251a30bc0070c2d250e0038942927f001c49f493d800e24f249cc007127124d600389349267001c4994931800e24c2353c0070d4d24be003892e925b001c496492b800e24aa494c007125120ee003883a9247001c491491f800e247a48dc0071235169e00385a680a7001c02948c7800e231a484c007121103e600380f88f17001c3c541e1800e0782526c0070f461c7448f4a2f80ae20e24f0c54d16fd264e0f18c1b1826310c60a48b78b72510a430d64f145d13c6003884709e207847d88408908f0764bdd4829800e25741484393a21a2e7c5ce8b9917360e4ca7844ad800e12b218dc03f2c7901c65588070860710c43ac407181be370c0384301860244c418d8ffb1dc61074800430186020c0c7fb48278b1e17043f4cf7d118109469e085ef04a11f56003895d15d91f1e00381f113c11e1605d92928e6f049c008461f800e17dc349800f0f46231c5aa43e99182145452c43c79832150429980df255e305a0c6c00709ba0632125c3c7276a4cac0a9982b07d21314835824b232d16f6020899887d34ed4acd83c7276a4cac0a9982b09863b921e5cc7318d50f260b281db18fd0f1e9da932b028e37ec7f943c5abc2187a1ddd5e108860ad21b9c9192ec90a9e60e836e84f30a9c430400186e60bfc2dc87370c1e0eec413882925921fa413c800104390e267e3963c865b264c1968415081a3ce2196d1ef08363cea18ec59506621f8c29d8b3885ef001c5a6420580d605520eec1dd040a321c1d88c8e840b0edc1d48cda83bb2dd45b083ab16f100ce01985b9108d076e13d838903a622da0eac06b00de265a0e6c5b90b664652054c6f31fed01d6ace85912b45001e0038e3100ea566c0e680a91c0a001c71896051ab6087c3c283c5040907360038e3100ea511c3e3800b1532363c0ed8075078e07340ea83cb2b9a57fc673400783ba386cae48d5b000e0bdc70e80a91c0a087c3c283c502a608161358cdc83bb076c25c8dac800f076c6d680071c0657240ee400783b636b4079800703bb12e470d40079ab60bdc70e80a91c0a054c6b3804b1ba6076c6d681dd138a1f8c03a85c5063a16f401b83c707961f1c95e8d8f1532002410295a11c2e384caf083e9000e37ca17bc1db098a36b20eec0752b320cb20edc1dd03b638c20eed5b500e9076e0548e0500ea052c70e84bd089a388a054c0a91c5207741a7807503b60734acc815483bb203c03a40a9878e0f240ee8e032b8207747019541015236b20eec07503ba56d471886f31f3d07766d6948d0152566c03a40a9abe238c203ace0d00ea356c0ee8e05049e179410f83c91ba609a420c8e1d015205246d68311096e386cae48e0306522ed20eec0a9028e01d42f280a91c1a57946d684cd150a2e8471881a7a13e5752054c0750bca2aba04ec6bf0dae1bf204cc01d091101d60d38e0d078e07340ea83cb1c0e37ccaf08e1700ea52c4ae3828b1c5a363c30385b7054e33dc15383c7078a07746e98595013a0ec46fa407587960f1caf08e171c1a0a4c03a80a91b1e00d403c82f702fe02643df87eb1c1a077465e42f780ea02a417b8cc105710bde70380751ab63814aa082f71c0501d63ea8cc1058e01d23eac2930faa293403a47d587960f1caf08e171c1a01d46e98bcd0b7e16520d3c7d504e607340ea8075153e02440d382af19cd1f563ea82731c1a02a40ee8a9f1c0e374c77d8d8f1c5a0cc43f587bf2c66114c71147d599f202a408681dd0c5209cc9528e0d1ba61f546c74cf98c5209cc0e681d5056201d4886809119ef069c673c0df149b29346d64ccb80d601bc0124cbd8662374a3eac5bf006a08643f587e7112e1efc3f192c91e5e1f541b84a6f803a2c4a3eac1e525de5a246c383711b9615143c88a6f0faa4c7a65cc6a32b45324e26e95fa99171e7c6fc4c2b95ba39425f7c01d15b52f9625b927697bb1a5c3478a7697a713f4c2241898312484a01cc03100712f16230847b2bc500e601580391da92ef66ba9206831306240c28fc297573b5c26284bf24252e8670684c31c392e1ec3f85d0949b0614703433f867e2932406d6530c5e1e449a343258f2e2032191c32506460d3ca5b4b55941617e43a48b5492e301044b84b858936162c30b875496f700540068072800716e4001496f815225ba0cbc5b9032d2536054894c96bb16dc9784b5b85262dea393c6550e4d282e3498a0a85bf0b7c6654abd80b22af24b6c0430172067c054896c96b307b480742c3841e0b0a4a2c94514b92d5e2e58f7e8c431d0c31047278a9e3fc21c8c3910e4d1946328875687e702a41f946458f4619125aac00f1e692d4e2e38f828407154405b820296a31554c3c4b4f922e53f25a6c95d05192d2e00781f11cb903be077981a96930ccc9ee4b4785160a3c546895c9667011c95d49f3af1657143d28b2313e6598c48f871f1441) (q (ReplayFast.packedGroup 6 0x364430a86b30ece15940df81b90ec2157c37281910fa21f5c40f88cb0e7a34e467f847d06fe2cac13980932e16317a372c5230aa2153c21c855f16ee325c21c85230aa2157c2a78b77074a3332291c4390ac2157c2b28d330c2a1acc3b6876b0ec2353429184f308f6352c34cc5ef2d59148e21c855f0ac2158c6a086152b2e353406a8d9125c24a8c2828e8f1d3638fcc4b852190be03da21cc6150aca15842b181fd08f210e4694850912ee1b2221cc61503fa10e435193790a1225e4364443981aa11e4086854928d203646d985270a421dec284935681ab035423c84388a43185435987670aca06fc0dc87610ac62e2469887c119e510e606a843f0c2a15942b182cd134e0074ac28b1d195a34bc241934d0a0a34b4682835f0e690b3606c930481ab2a6c00e848901aa15842af85651a6612fc1fb86150d92641c3d1871d0bb61b949268ac9260a05a40b8890881ab03542af8a9b0aca1584699843710f212fc1fb8bfb029600740a481690911035630a844110f22a6c2af85650ac234cc21c843717f6007409c814509121a64c0b85210a4627bc4ba80d5317e0b3234cc5610abe1594699843714fe21e430a87730f062b742e1869897f715942af8a7f0c2a53ec69b8add0a0a170c74285471d652ac688c880a9537185454d84312b2d2a6e23688792f2210c4236843f10f212fc2b0855f08f610cc6a598170ac2157c54d83f70c2a2b746a681490b8617bcc61978090f315842b1855f17f610c46a047c1874a519a1c4c6a50711151e20784bf9b22383c2a38615087a113c43c959b0c2a56d425f8dbf1b9a1f046d344bf889a18542e592bd001a12fc7488de30f823af225fc615097e12cc5588cdb0d464dd467384dd18e6105cc5887c11af5339e74787c11d69336e74687c11d4931ce74587c11cfd2ac630a8d631bc2377420b86a326ea13746ed48799d263b043e08de68a8f383c21e8e0f1b22386430a844d2b6a113c71786150aca15842af8d8d0f8221346d38de310f2061c2a3872d129d040e2e387470c7e1d0c08149c18b861a5c48f86008f8315946c692cb112a21443f687c10eda06e40e187610b720a9473289c127da4bc24d1d89725be573a48ad5b50c2903de34e80f7122918565588615134631cc2268d9e98e72ac44d18c731b12132c7194c738c2a2ac44d18e331b1631cc6ae844d1b3e12f40a48d9c98e72ac44d18615101e36840238cdb1b4a38cc2b0855f087a11346cd8d9f084e1cc4428884d0fda21e4aef85471b2a05fcb1e49a388a218565588cdb1c6631cc67386151b3239ec73b84bd099639c46dc8dd919f21f8c4d1814b1c9133e69658443197b109c735461599ce31cc66d8e33098e12d465e86151d7a3a7c6f18cf90fc64b2c20884271d0e12947484cf99346052c7274ce799ce35cc6398e771c6612f4265989f1ce1339e6398e33098e32f4673861480f7020c040807a98e72ac422a8d9095632ac4719856519f2344c63986151cee10f46f18d3f1d2131ce6898ab11c6631cc2268d47087e39aa6a3c5651bb234fe6c688510fda16d415298a298e71db42b281b903861d8401a84c11a7e10fc7478d8d267231cc42893ed0fda0cc46f04d3f854a3782695c5650ac65bca689cd131a7e38cc2bd855f1a8e153c6958ccc9a8f15842af98a69a7f33e471246c38de61b0a689c6ab1c6533e67198ab10b6a159439884c70962132c69f8cf91cda10f46ee8d131d1934fe25e84c70e6216d42b28e71087a37846898e8e99f32ac471987310a6216d4048856519f2351c6aa8da7087a34fa6aac565087a56742c895a31bb6344c73f4d4799b6399c252846099f31cc42da8e0f087a159467c8da71a7f36fc689c2a50fc133e64078dd50aca0a943f08e930292105c6bd4ab199b638ba252c4dd08da101c5fd84a50afe073a03dcdf700f639aa28ec6a715624e2426f851d0f1533de73c84171ae51856260861499cf05246c04cdb9c66114c2278e25098e383a65ec4c7099a371a639cd8d25862d72045c087011530de3c4956897572eac7f34c13a84239825eec829056523260f8800f273623225e6c0372c752e7e0f5903c84fb003c15e827d173d0f163ac83c4833b00f40ce89289777003c0048013024a06844eb4bb5801e046409a87c69743003c037806b0f8d2e7e28881e0973b04a400781f11cc22ce408b81190336016c42a85670bbe16649c44781825207c43e3878126592e6e0e7936e970b197ca384b7f8f462aba3ffc5c516ea56d4a3f8a3d16fe6014300860327e21ffc33585d50e9223044e7829896ff28f42268b7e947b003c51e4b7fa8fe56d42e28b75161e230450582990bf6175c4e74b7596fe2dd42aa87a5089e1b2c33b892e96af28145ab8fed09623fda5bfc555089e1d5a5bcc0df03ce07945774b758c9e15542e5875696af281425984cb23092bd663c8bba943730dc50d8af493cf1acc3ab4007800e279a19fc007067d2d1e0038b4696ab001c5c24b4d800e2f724f2c00713c902be00380ae94ef001c53b4a2d800e28b251ec007147926f600389bc8117001c045495d800e25723a4c0070e91040e003810281d3001c0744911800e244231dc0070c7513a600384e88d8f001c36342d3800e0b4a055c00701552ce6003901a9373001c4dc4a13800e284a576c0071d51138600384e09563001c80241a1800e) (ReplayFast.packedGroup 6 0x11c4707407f81aa039421980e501aa01fc0cf808300364a3c06a408381aa067c0218615003a05040fe8143001e06fc01280ff2b6a020a0dfc6152b6a11f40308615010605a435193790806122203fc0e508fa0354007807f037e06640e78604837f039400e800f01aa010c279807f0a2211f430a83f30526100448a8dd90106110c21c84570d464de4acb80ff082639ac9658e7b015e009444a85b925a6100c0df408381aa010c7368439109a1ed407b963d1c6d01fe06a861500fa020c03f897f10764a8caf684a708b601ec73685211c6d129e2b285610ac6157c2948d2908f2350223ec04d01aa062e2288e6681cb03940c58dae88270354021800f01fe0b34012418b81aa03fc209818b033e4a3a209c0d5001e03fc021804d00fa009402d84bb03731154743418b81aa062c0e8896e83171854351883b26f1017e02f8015008606640cf856681cb035425484bb08aa3a7a026c18b01ca01340dc840f1d650cae22b8eb4837310340c5c0e5009a11c473c84131ce10396026847101aa0394738843910921ecc6958deb082a26346b940e581aa110c0c5804d01ca20f4425840d1d6a109c74740e58bca01342088d2b081a0392026c615009a1a8c9c380d50372115c238832a837311f423881b9074739e40a98e491bb205246dc82e90fc64b2c21c41b981aa11f4253840f0b6e3a4c213885110921fb43d983a31a5637c402a81531072394c0dc8de688fb11f420784111b0511f62388cf686570cac73d404d88e2013406a86151cda103c2088ea11afa062cb428ea51bda34ac41e884b084e11f2253c44301a911f62218e8c8873035422b8443197a39ea1fcc07d00fe278a026c0d508a20fe406a804d087212cc23e440188aa0352026c4a707f239c424583fd01aa115425f80f710ca21743f687b30aca158c0a4814b1ae639246ec804d04a60be401684010b0a086a25fc0d5008618542b085630abe38dc951961b2c7a202cabb80d91a81129e1fc80d5094e114423ec4551ced11c622880d488730354219c4511b710fe620680d5095e0fe422a8eae87f312bc25b8411086603540a483f88867035422a8d8087f311546e343a3881e34ac30a83a331425a140a48da8874734ac2088d651abe0e8c2078d82874718542e1818b275a052ca958d851ac609146b78d6b00760be4c0741b9848a59020c5c45701a9039606a8d7f1bde263475940d581ca10fc25f818b01aa132425b8eaf1d3e0e8c74381b90a8e3aea0dcc4bf01aa132425b8e9f2b66185206ac18b01aa12fc6e38dc5095e37041d18dbd0a8e06e46e443a3894a03920dcc61501aa12fc6e384af2b6637020c5c0d5037212fa072c0d5097e062c07281b9898612ec6e340e5831603940dc4297947a252a072c0e50afe062c06a84bf0c2a0a5c6e384af1b820e8c6e4841d1abe103c0c68dbc8747062c25f83f70746185214bc18b097e0fdc30a84c9096e3a7c14b8ebb0747253c51e8460852f03942bf818b097e185420e8d81081e3a1c0c6c4dd1c8e11d40c641b981aa12fc75784c91b89062e0728549031603942b2856108f2155c5c5418b81ca15ec06a84bf0c2a062c6e284a91b8211e435184a30832103400a8dc926de36f20c5c4bf1b2206142618e5e81cb035425f8d910aca15842af81b901ca34cc5c783f908fa2c84049818b052e114c2ae872d074606146df87e11b990e8e2b28e630fc2396a14bc18b0abe158407281b9171e36442b28d33097e11f4590809318aa0fdc23086550a9a38920c5c0e50ac2157c25f843f01aa0fdc0dc8b8f031636da072c0e50a9e1b2430a40e5897e0fdc072856508f6157c0dc8b8d031603546db40e5897e0fdc30a829705260e8c2188461001e171c53880e50a4e074c351867108ee34f4217c5c70e8e18fc2ed849a87470a5c0dc8d910aca157c5c68093003a2c7a14bc01d03720e8c06f818b052d0e8e24484bf07ee10c423086550c2a546cc9386a10a4d0a5e06a84bf07ee36da0c5c0d51b2206140c58dc6837306e406a81c388a606ba0dcc29708f605fc25f83f70c2a15842b1855f037210fc2a8855b1a82352c6a783a3098612dc0e1894f085e3b04c5b840f09ba3a2a217cd91097e00d431789a31d263a342a3842e8387364425f80351d6a070c74743a381aa364425f80351b7e37340e1c62f134506e614b847d001e11ec06a84bf07ee18543b685610372070c3b0855f2cea1184238846d086221e42198d4b16424fb45f883a309de2b742e18ba11e950e8e2b082970abe10c423d8d4b0c2a1acc3b6876b0ec213cc34c8d4c8657103c7604297852e15842af85651a66035421f9722852f15842af85651a6605c425f83f70c2a154c2a882970a51035630a80d50d910a5ec938460837f157c2b286150d461acc3b381bf03721d840b896f1171a1f0467a40d58c2a0e8c35193790a4610e406a84bf07ee15942af871d0656153c0e884610b8e1d1c32a863f0e4e003c56e849b0dc6284c48f90710ce2052414b8c4487cf27b408c88548747035429184bf07ee18541d18db30a4e1184350951a8747148c06a94690872364425f80350eda1d9c2b2855f0a62114c2a785510dca25245c68b9516fa11ec5c983e713460e8c40643e7897e0fe430a852301aa51a4b0d83e71d1a3a5471c80f70d3a18ac43187df129e17a474946e58a46153c2988439021a))) (q (ReplayFast.packedGroup 6 0x4ae493a4001800607c404280010d4a00cc9b88a990ab627f2019c033000607c4a2b8085199e28e4b2740018066515c042952d0362000c07b800128ae4f7c06c835b0f4608b4886932318322a247e880ec86b7000c07b800128ae00749ef80d9045a44345448aeb1822306460d8fd106ed06c6667964e8067152c001c55b28ae04640f880f7010a4f7c06c817f03620e24a9681ad02e2565c0018ccf2a85000e460872d00060f1c616915120b23e2401990fe8363515c00081a501ee2c3c0d841a5826e06920d8c1990232045c0f880f70002515c042800f27be24c44b786050b4e0af44ba81b126e2333c1c141b1ab4e56e41a6839319ba005a07bc45701ed069609a8139068903de0f880850e9a0004a2b93df01b206bc95081ad26ce05c40b682292c3658bc54480f7312a44fc8998c2d181d03deacb874d029606942054003a0ca45fc8c89109229a000c8964001872a021400085c703620214000874d035e100c9b884010b8e1d0c3a39457001e4f7c06c80f70d4659ec209835b0675104e9ab840b98a205aa07bc08500021d0c3a3878b0c2e1d342e3800f09361a142ee80f688070214000874d28ae186c49d4401810a00043a69457072a06bc950929d045207c40f043bda71a4e2c1d1c9fd17410e5622b800086b718ec4994237826e1c3a07bc0f704d1013602692ce81db08b4076823682d7461c8a58c2d078d055e0ab8a9720b5055e01d80371fd10006042855b00022c3c0ab867702d660a40cc8119022e02140f8909f06b60dac04180f7057a24aa1adc33b145a09c409a89308677052c1de416b8c3e1b320abc55b161e19dc042945703e203640d589fd271605c40b7816b17424e340ab90b7199e0e549609817067640c2000c55b035e156c33b9457022e04641ad8137010a333c1c192a50296051c2ad838903e203640bf83a30ee606b40b8959726ae3144831914b220e462c8958001230d0e8e5578a9f03ed0e0e0f8895d0ab10d6e08c855b010a2d2c03582710677282cc14423795e208b64db903b1ed23f2a07bc26b0276051c4fe80f6820f02dc2a540f7974209aa042d8910ab6041c07b8757010a115c19f41078eae036c116833b296208dc07b808508ae4a7421a844108ee041c08b8119217609a219dc22d26e254c430d81f11c8508de00e876f010a003c3d182372c9a546211bc693184108b6a2b855b046e08b43ab423783e2156c007816f26e20a1c4b481ab252a1812116c33b046e08b219fc1f1035259d40e98ba1271d08b60f8855b010a003c51092c1045a074c0ec870f03550cee0f8855b0c366444aa141bfacea07c40ab81a903a62e8207bc0f70a960e0c2ad801d037e021400780d901b6115c2209569254211dc0a3810704d60184195c1190f8d041e3248a7a810b041c1c18085037f007400780d9022e046442a9568810b041c0428383026e052c0d096251e190216042945727be2a249ef9457228a021408380d903e206fc1a2913d127212f489f41bf89e63edc68d40858706515c0838229037e115c007829b0c3602141ad9716845306640b786d2837f08a40839457124606fa114c229046f156c06d4229803a515c083838303e204dc31f864f27be0dbc11b874b0452550c14d4229820e0e0c0a3814b045208e64af81f6846f046408b81f1001e2914370855b0e321c7c2c58b630472178c11b8b4b0c0a1244539894685d3003c531425794624b4a0dfc9ef068906e6247833b13b506364ba82408317078c5448c19142a3042083d45727be041c544810728ae0e0c31493df01b224846088b9918324c5c41988a50c92616c60d4107a8ae0e0c0f880f703920a6c7f0861b12ba0a3a07bc457070503968228f7730f5035663f80d50f0e32a206acc7f1d4d020e09b814312dd01fe19f8975128d01ee2e1892f0935013603f8e1f0802013407286150b86175c2fd8107009a003c07285d70c2a170c06a85650ac2157c221848308f62734699404d809a035403d818b009a01ec0dc8e8880f7020c03d840101ee630c75d40f7837201ea041c07b031a01fc20e81071d6501ee041818d00ca18542b181bf08e2100473c8dd91c9239dc12b807b1cda137464985cd094209b46f5950d1c6e0ca45e5407b88e239e40c68dd9010639242598db900f603f471b82f901ee3b14b1c407b88e2020c7248dd900f60c2c72b407b88e236e406a80431cf206346ec8257010601942af96390fc64b2c42d807b01ee42ec71b826d2c7a03645e0408385d2020a083c4010c2a1a8c26e8c93094a127400a8107282e4f6c20542e9831a01fc174841d1d650ba6200814b0372100c75d41b9883a063603f83a3031a06e46bf8401029636042648d5e837301fc0a98e1e831b0e8c03f818d1c9a35bc2008e4f029213246da418d874601fc0268615031a35fc6bb84011b0212bc2648d7d1972357a0c6c3a3082601fc0c68de104aa06e442887ed0fe20c2c72f41b980fe03542218e8f084e0caa0c6c413074601340c6989b082601341d1818d01aa13240dc418d81aa185420084430292053c22b818d08660ba485344339b8e12bc6e042e985d21f8c96584c91d22109c75e4413874601fc7598d8308023aec0a48403899237221d1c615037e100cacd83a28807035430a89ab1ae50fce52f8ace837f01fc06a84511ce101fe03f84c3010503960268e148107) (q (ReplayFast.packedGroup 6 0x271c96d866325d23d0a16ac0210cde170c9d689c705a90d0e010866f12360d0c1f783451fd6056ca3995f287df008433784870d890d0e3378021090e0fbc55b81270a6e00fc0ac81cb110e4fdc1a1878b070a24d21f7c021068a1a4c33797e907de056a205d4d522950826104960684af16e41528594806300c4acd914480631acc228844f12ce10f4228844f228a3f9412b8fa123b200c422691e9030e573c3df87eb10f6421a12bc44d228a16d42288fe51f0e44fc89c8031030e1cc412b43c792e2092a1d7c8e92d710e4eacc815a86f3003c2c68597147d0dc6bd68021283907d60fa94ec863b01ec4e085d90e3e5f4201ac3191a2d00be01a802f00763b22119d6ef046629e217cd49526d90bae16c98b885c307b412842c3843e092a0e3c1c714210a2e86d91ec8513093c82642398f4a5242005c00b0c3650ac044971713de0a2411c861b05161c7c170400b88a6002a144c6930511002ea1580130016083c30d828b0e3e224c511801b089e0b0a170d42b0016006c009861b0516083c2e4868b00e609a455482eb15210b0ec4690b701c90a262e0861b2e2e224c00e8b230f4a30da11cd42b0c365c5c044890904721d2c3a3844f311908e630d97172856022449f85c904722794484929105161c7c0098cb7050a085449942398c3650ac044971711da24fc2278238850b50ac044861b2e2e09a44f2826a84c316fc03c831c844316dc3f587e70f7e225c1b885451b950856010826a836307ec1f187a70d92276a0a2c8e9091103e6bba88da81c7316cbf68c3c811b184cb87405980b240fa03ec02104e1017e3cc8ad6808b01f40414021811a00848318021011a017c4078fef0d260084046805f0bf20114407843d01c6553c33e8245119e08543f3889723162a54978917481c71ffc364405f80be0234010800f1fde456c61c84b701f245f202fc48300bd0236046848308a2113434982b900be0fa2046c4831a8a17e40108693001e017c04687110f461d446678688811b1b2461c405f80be02342ce8021078e099c3498aa7101e139a046c05f00420f1c34985f7048a003c13295d30b3a462c83190c7227a45a4046860d22ea26f4035803f13be038c895917d05f20b82046c67d2316418c553913d1bd20c2c8a5405f80420f1c2fc8693048a003c33e805f2316418c2dc8aa7011a229c6f486331e3a226c13287ed227a0cc4189915b2b6a4632046c6070c1a183c8ba9107011a0514133959d09cd051601f897b1856015c071405f8bee05140d880210bf21a4c007847b2d6210240048015257a5dec1108b9d00be11820d8c129028a00842fc8693001e13bc5358add0362020414288c11bbd06c6349802109de17e4275959d01fe1b7c007814514d60f1c2fb81b1001223d413082212cde2f1405b880705110986007802109d617e4ace81b101fe5dea0d8c0e3142d05162218021078e1a4c0d886b71e66051401085f90bee4e4c2368378836300842fc800f036218941c041b18d264a940a2c2b31bbd03e61d78392804303e40a281b1004262320a2c021028a2a1a0c1c4670a1504ce1519146804315ec0d881330586102c4a7818302d2008478b41838586253c22a868f0d2e142c09481b1026617e42fb800f04c2052c02484130e76060c3c581d30e5e138c031441382a2052c285855d082640b4270441383624d02205c2c30a1604a40d88133069e05a4010937d271e15740c1c00f0bee17e439d86970d1e10fc0c1878a8587003c38887a30d261a3c16184db0f150b0e3478b7e84ff1f6c31941b1836204cc122867d04fe1134228843d05863bd476d89bf1ea10b0e3498a57048a19f48bb860d114e4192141cf190c1a3b3c75f8ee884ff113434991910363203c2fc92bd001a03e429885f90bee003c34b868f0362251452e8943135a137c4d941b18a622d5a099c265090e04cc037814903620fe422a83bd017106c67988149290e04cc347869703ae098c13284f30bf21a4c2fb800f2dde14240d886a709be126c3e1878b0e46404c311838f254a29b20d8c1492b32075c9a041338362053c79882630292075cacc868f0d2e17e42fb8487001e0fe413f86a709c2126c39f813284ff11544b541b18d260ae2099c47b0901008634783c7028a11ec88c8021290e04e440785f92f42098c34985f7048a121c007867d0d2e15ec28e850b087e605c849889d14d62af40d088c10c0e06c4099980a836309fc9828242828b11ec88c8021078e521c40785f92f42098c34985f7048a1a5c347848301f21184007867d0a16119c161849b05664a9430384370d6203ac099d6c9036103e63478392804317e4bd083c7028a120c2858133090e102c05b81391262010c34985f7001e1a5c3478455088611ec88c8467093600844f780f909c214944e682830c4d008600781d300b22af44d6866913be29ac010938909e1102e09c81451262003c4a6896d00b21812099c043046204cc974893113bd100e0fe897e880325d426889df004a078497480ff1256034c2ef43c7901e098c1ced937142d075e0eb84830d925e942fb800f0b861e8c3e186c70d4646acc0b439595d630644718c0287271a5c5574389af3a637cc82891086b701e42ca95cf0b0e1eea14cc0812a3906c6c048de9154503b640b80ed167a0e745ea40ed87522cea042d54f053100ce4f197fe8007) (ReplayFast.packedGroup 6 0xece59684c932990eb602a814912fa1d0c3a38a411226003c3a685c702a60e7c50f87bc873f167c3528a90872f2f4485c411f823e2fe49a68be3023e2fe406c8b4503ce0e7c5fe879f072e0ecc1ea4397823e2fe424280d9168a2f8c1d683971752523c5ed4485873e047c5fc80d90b0d0ece5f1839f17fa1e7c08f8bf9090a11e4573947b17d10e7e08f848317f1047e08f83b3175108fe473946d037a234443f411f873e047c6008b45047e2f6c3e981e2847f0e7c2b7811f209230045a2823f1306261c1cf856f023e4124149858517660074573854b183a2ff22c2c11f18020e7c2b79049168a532411fc58b17c5047e2b7858517c616441d98ba9073e047cb3f823f168a557c669411f8b1a16441d9801d17fa2b9c1cf8b45130e260c5d9811f0a824f822c2c01d15ce16441d98ba90e3e16345fe8987130653245d9811f27c214c43db43b38b2215bc2c68bfd073e2d141d98531047e50dca1c842517d21614049941f27f255921d9c58d17fa0e7c5a2801d15ce0ecc34d4591873e2d140f4854117b616345fe801d15ce4f8443f93310db516362b79935073e2d1460e8be303c60ea49e443b38766078a1cfc39f0b1a2ff21cfc597073e2ea400e8ae70a7e63d40f1439f873e2f8c0008c010b2214fc669439f8b1a2ff40008c0126c2007457381ed073e2ecc05b82031fb22fd415a956b04e620421cfc1e30b1a2ff40008c0129922f6c386839f003a2b9c6008d0b26b116462c88be28b1b533c5f18001180215bc29f858d0b29165e0008c008b2b120c5fc853f326a4e5a2c6c58d0b23407c600458d8b1a0004aaf8b448b1b334c5fc458b8762334a2c3cc01168a161c00e8bfd17c60ec45738c7908f22fa22c3cb4517c63004a448bf88b0b007457345678e7226ba2b2c0812ef9158e1a2803d001e155a2b0caaf09b5157e2e5952a8ab30c441858fe68aaf02dc05189d703e206644b18a2c8aa71014215454b823e4f82103c2070a9515362a68c77162a078a2a6cc7518d60d5463e454b99ae329c1aa8d22840f3384103454783ce07ac565452780860ae429385468a93427c1b881f68a8f010c15c8027807e011c0138525004e170401f807d2ee5009e023803f004e0d6e82d8ee9083a419a013c64d004e011c01f829304e2240402193b30326556c220801d0a8e1224231854902fe0d6c8ab8f19083a45e22a4c03f008e556c13889012766151c229823d0caa09322a3c7fb08f2191a293c047198114962e089a48a473074b68420b803a082a107c0fb0719082e10580810086531cca080fd06d23a0c2ac420b8086083c05b93052c7a265c40c93d4805f40cc93e84cd246100a6017820b1dde00a47b845218d46292228fcc7f00811476442956a8a371e54c5e8972831311646604111a42242341528fa680e71144226843480830074020815300e6566c2268baa80831144acd959900e6276c0f180412c46062428d85a119d2044228dd5992b360104b11807313b6078c0c4824502230ae40884189985e259c3798fa88223276c7f3819f13f2307c7d592192122044412b80df240611140d74111822215140c4419f889a1d5a0c4d2190312485c84884450bd617bc6f492030b122412039c0412b36566403981470292280c08d80fd31fd01ce0078073033e066405180530c0901ceacd8041257a1644acc851d00e6014428d451d808201ac2268b4a8a37051c0a48d49140663fa278c1d70c0507e60fc8507170513ae15c9050872b0e540f144e98b86427c1f744e78bae57e202dc4dd1d46147cad0805b13dd138e1b88b49216e293430144e1804260a226fd88f0d9113461b885d70baa4f6c5ba9816897f175c1f7416b8c325c5c7fc400ba99611043ac847900021d1c3a6864f0c7e003c00584bf0d3e1a8c9a998171b6613a40b544bf8c9e1b2a0b5d8171a8a05ac5ad914a896724bc256425384a63c4a200cc7f2265050602a83fb0b1a00c42268041227a11444b38135028210041598ddf2e5611e488c9584880308344ae87d503a60b2451284790802351222dc45b2cc50c0e1818488894f170c2ec83ee894b165c2c783ee893b128424e8a2707963a04c769788893b5fb424e8b6d03ca2c2a250cb05194e31acc768ca4893b5fb463686e91991126e6018c1915d663b460d447dacea4df2238c44f08a20ae4407844f089a11441f44467923e0fba22dd7670c0510e63cd87951ab110de5b28b5f16de07ac374443585720fa2219c7ed2dd110be30c95e8884f29c43a3892f085d07e60fc8eaa88275c0c57743ef8c0200842fd439381762e7a1c3c75713950d0ea4c8266865b265c54142d585aa00843378693156e00f415c42d585aa62d40ae8021183a19bc38981470d26121c00786970a3620e4c02832d06860a3cbe88f41254a1764340807b03710d0e0ae832d05aa008460e8147069e121c1a181e3070e1a0460a847f09fe346a1c3c0210cde1c4c41c869311810d0e010980506862d3449043438d2e0084337800f123a0c7419e848e865b0084153815c85ab05740108c1d300a380434b8021029a19bc389936f31ae06dc35b80d304760e1c5a3415d8d2e008433782d502ba00fc55b415d80420b541c98feb25b61764c85815d03e21a4c64d8345183a0d0c23d9119057214b41e4832c8727170cada89a485ab0d0c1c982d502b6008424383330a6e))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc4aa9002834303040a3814b0112045c08c80d9003a003c09b890910aa068422c8489039f1a4c0fb41a188ae4a7209bc001033605bc0b8838f010503060f883db01120164544800122660e3c74c82ef2289022622b829a80b3045c08c8089026e01640d082bd0336051c1b580c103e2073c1358cc31255073e0448117023204dc02c81a1057a051c0a580c105fa3d2a0c4c1890571020e364835080b302241b681470182045c08c81f1003a003c00081d1046e073c169808304d6215402c42d38d924d9c169838f254a0bbc8a941cf8112073c0e882370002051c0a580c101b2007422b85c9253a5d2c17e81f2846f08dc0e8c08909ca073e000847b0112051c0a580c1022e04640f8801d03a224240d682bd207e11440e78f4a83a300740f880d90112052c1b6837303320ae40b8816f02da06640448137028e0dac0a580c10232036400782152afe074475895db0e060d221b9c47b2ad2115c326844f0b524d9c1c78f0286a30bbc4839212846f022409b8117023207c400782bd046e07441b943498d920acc9528c51120e0bbc93e4089aaf2022219bc42b1dee0c2c1f2432b994e0e6464c42439256173c121431d8d564512187c1ef03da2c6217aca4715720d441af8ce2851311b42304277a93204a413b4089811203041384277822e046400780612232215419540898292036400e80c1000201ac0078bb5026a1c3c08b811910aa022448b94fd1a8a44f4364918d04ee3f6c0f14089817604d4032810d0512177c2458089227a0aac28285011aae283c59442ab8a0241ea044cb13126e153428080890046558c440886915721aac29f84ce851301943648d451c8e44f458989370a9a008c04481ed0fb20cdc360853f249e49fc207886683a3003c155415f801e215424440c1818207c400e800f022e046406c8021091221540f083e713de049449193912111030600081d303a22e840b7816d033204649c8802103e2003c0af80c10e0a0db424c838e82bf05c40b78199033603648a6815f0512241a0afc19902e204649c8819b02de05b408b815f08c20ad423783bb121e1d6a0afc1d303a22e8408c811702da1f74afc40c1823205c40b7819b00424e4406c9829029613ccabc8a75057e030414a857110fa21cc0af86ab2325057e6638c9d2e5a122c46240c1829655e453a80c10a660e4429f8cfc8183052cc14830e81131e841a4407387520e9c06f4029894a054c1a7807308e20084349802901121fa40af867d09e6030406b8ee91e463c547928f1306321f9439987e7112e18c45ae860f1e32224c78340c1890e15ec9a6847f0eae02b41c38c0b18ca2bf462080c10a2d0226014807300420ccc34984710d1e003c2528153069e13cc0a58911086a58d488680891352035a044cf151e3e1324770402980e6008434b868f001e1294014831d14ed00a603980210d2611c42438153069e13cc044847b2f8200a422a821104df602455182a31e6d08460568757070e312c62f8c6515fa02fc063c1ed139100a633e88c10052035c78a8f25018e10fc2638d1081af121c60e87a900ce405a063cee91e463c947898f19063209ba044c48300e761a400e80732f66168c04494ef05a227cc244408980e6168c2298457018e0074279814b000217042f289210a2a0c5456580df16be2dbc4f988ef31da084421b4073894a035c0399717051a022449f4073818e0074c3494ef091215ec0a580733119031ec8282cf018e4f72167ca3d0b45031e06b990530d2003c25282cf0b86052c1c483e92c6a593ca7780c728821222167d8690c0600743ab84550af6230424494ef0965035ec3482cf0a96035c16842cfa21a6414301834f059e5a6c63184f307e2316c2bd93dd01590b3e88698690c0617941a784f305ea31943c882cf1812198434388ab106e0db461f81771dd603645cb42cfad5653bc1678afb189252ac61f42f5a21a61a427982f52d5653bc16782d109125e742bd856e85eb443430184f306da206c17a857b0ade5e7453b456f869e00740568afd0e6a310217ac5e5069e3b0c56f82f50d76126e00e849a8a97443430184b386da13cc1a785e50002037c2a5856f187e301425986610d6600743ab8b790af650cc61d456f9916079c69a84650cc230222a5c00101be180c2f2834f09e631841b68c3d07e2079c62d97dd0af6279a259c00101be1bfc3cb8d35117622e46458885114a4e943438661180a4d3460344858eae02b460f4035806a4a5a21cc7470965088614f822087ab0a4c4134205824a08121d6c79f08710de61b58378868f2bb41a343978b5623e218ac2af0f790bf681882708517170c3a4428985261b4a11ac1f1167108361068234848f093c12384cd1435095617e83151f99093e145839704aa0a22123cfe5048e09541278fc8848f3f541238fde85f73fdc89882fb0611040e227814902060906229988c820709040a4801d11fa040c02883ad25b6114c22b864d28561ef21d6c01d0a6e0524acd83ad0b8e007400784890206015c02881f30ce21a8c22981492b360392081c00f07aa121432a800b08e6040a242c4530292171cacd95cb01c90f561cf801d0a6e0524acd8489075b1424afd845301c90e7e32485a884830e7c2e3805502a609041d6951a873f19542e3805502a6546c120c20d0b320e7c12043b3876640e481084af205d) (q (ReplayFast.packedGroup 6 0x3860398c4f003e037c06c8c5b09ea007457c8c610daa5c3c440887d10de21cc070855118ae043c2ad8c62821f123427a853f0cfd038663080d918b6005c0398c4f03ea04dc618817125f2315a00fc01d15f201cc62780e118c6043c9a68c3d18c2007c60d410f803a2be40f28073189e316c2a084f50ae6220445a810f03f6306c00c83df0dba0d3c0dc8c60821f01cc6278c5b09ea05fc0cd80e281c3007457c81e500e6313c08e8c5b28da2204441888910de4adc41b943d187a318408781c10242038461380650a164c4a087c073189e316c0ef8c5709ea1b5435c84d912b2122c61894690862043a08ecc610fe601cc62784f7023a007457c86d508f2311cb6280bf07fe21b443888ad10ae15b43b2846a823b07f400e8af900e6313c0e0811d037604846138c610daa13e40d28cb3187906963c7854503ca0ec4a1e975907d620d41a7810d0f92538a087caf3188d039e0488065011901ce0398c5b269a318461e801d15f2036406f81e50e2a318c0738545287a1ae4418851b1026315c0d28c1b02260d7c175832080e706b406f8541021e30f40398ac718c1043e630810f003a2be400c995f184e0f045d341b98d7e1bf20d6c001021f318c29f8c63035a037c00e8af909a6140460d879303da15e443f88ad2662220443483b711ee044c3608d93021e1d0448687070e12219c1f685b704fd06b600e8af903da06b41a78073187a0da46308f57184d06b60f88017003a2be40f6812902b24df427980652e12220c95b80e1017625046188eb71835069606f8c63187a1e540f38c31103a306a039cc1b281601cc1d581a18002318a0cdcc3d00e6306a0ccc5c12759062618482fb062609520afc5410a8a333209cc3630be214ac1eb8769316504de00b8890824b3d747f5840281672a2480b40b195120b6a050c0170141028e06c8ca5000202c406c8a5b01460aac8c640a38162005c06c8a5b027230ec69083b50146054c8e289d503724282058c0010d91028e06c815f17be347c09b801d162e005c0f8800f1a76335436b80a304e602040598c3b0162232476c800109e60d3c6908ca531e25b4c67588b104f64cd440a8c7b0d924d242478d1d05b2085410f83348167000406c8d21014609cc0f8815f17be005c69d8cd51a3e04dc0488189194a1fe405988b3115a0492059cd1f1a421ae466a87f90d9222cc7fb88030165062627995811a1902ce65283b505520c1489885510df1028e06c8d1f03e2057c5ef80171a76335436b80a3130a516c1a784f3194a02cc9b88d212da622cc456813918763914092cd211a2a0e4438587b0816703640af8bdf002e32940f88d3b19aa347c67598f10249028e06c81f102be2f7c00b8d3b19aa04dc00780b7014602cc6b88c3b13d6013c6758ca5073653c20afc0d91a3e17d400e8b1700ce04dc0488245027203743e2815f0ac613cc45a80011a3e329452d83610dfd057e00e80d9162e04dc048813900ce03743e287f51a3e17d461d834f04ba084c6524139816e04de06c8ca50002005c8138171035e14c40f88fe101b23ecc68a8ceb002e348438b8d1f0d924d8c461881f26220b6424741258002348208cc1e319de078cbf38d26822f33b4195411180fa0d12060c24b1e0a047a057c4fd2a924e9c5e9407f845a23ac49040598be228d2027c91913710116769801703e23314c3a8ad326c1005e02280170c9a02ba00bc1170232036400e815f015e016413b80d9003a005c03f82cb03e5005e02280b7002e07c402782ae815f3b4c022405980fe045c08c80d9003a01644da8089a9de122202cc045016e07c402280170572013e156861b1c85005e00b804500b2045c08c81f1003a066c02784591252022430d827d105204e40928129211102260228117077d013e02281172b620ae200bc16f002e01140f8804f031206b2027c0b70089005e9b0816f008a016408b811901b207c400e800f00021b2400b96231252149448084d500fe0a043028a2d12ea013a03fc3530089005e02282b100021b24022816f00b2045c08c80d903e2003c14086050b4e28b44ba801709aa013e8a290a11179011602c8117023207c400e800f034a0224022800100fe05bc4a086c910aa55e4056910d12ba2af42d380170c82047c0279152815b1b241778a892289020ea8292dc80ff01640d281f1022e046403f81e1057a24f40008045011255e41c79133221a2a2203fc0452af205c40cd8001008a016406c838f00fe2a2448391c080ff05c40cc819b000201140448059034a045c08c80d9254a0e0c2cf95ef10ea0a540884045822e0114ad88089118200040a580d90d9202ba022c0010296022402c81a5022e046406c81f1008a0da4364807f057a242448c8171045202b404194ff120e2d0460f407f800201fc88680af85de377c8c6407f927a082ca66404580021b2400e800f022e046402c81a503e2036409b81e110aa0af40a3814b01120304022910d154e25744498abd015e2fac12484bd1c81011608b811900b206940f880d9026e07840a3814b011200740078855057a00041c3929d015a011403f844718be02bcc1184f518a504de11481368183052c0a381f7001e045c08c8059034a07c40f08855028e052c5cd8a168113022402c81a5022e046430d83828113022406081a106d21ab41b4814700b23074000937f1a7a) (ReplayFast.packedGroup 6 0xdb404b8555311a077e0a58238836707443a940c9812631c204bc09731120364afc8c7f08f2032428481530aa503262e8969f307d01ce0d9807303fa15545ba8977088214240a580c90e86148407241b383be06cc03980d908a6113c0fa8201029603220facc7f228e45342639152836706cc69e41df83662b0a039cfd903be06cc00e800f0912114c2278441047607d40b186790c3601cc78681df003a06cc220848903ea1d6411d81630c36003c33c8073089e114c2e688c483eb077c227895f2dbe073a0efc1b312be007422984891fb2113c22b94ef03be07dc0a388ed0629077e0d9895f003a3f641258019091253bc22b844f069e18a4279810303ea405c0c9835b0542290c0ef83f11f0a2eba0fac01d03661224a77845708a64f541ec81f502960c520facfd90c3604fc17b41e7958a2b8c2a18ae883673074326895f0366054c0a38649089e06ec63f81e18816453a0efcbdf203a2ec20e8c0c30e3e31fa0e7d55b02065ffa0e1c5c5097d070600b81f1040a22340378728836719240d98c1d0d2631fc0dc41b3836606ee22b81c28373113c55a41b3889e052c0e7405f97822b6c02f8bac835b3f8c20c8b9082a330740a841a5801611cc2134151a99655e47ec9579003a08040a88d3d06da0da4244844f08ae11042e4823b2c3e092c08f8a9303ee5c9c5cc814711b10656b6f92ab29323ab497041518d26168a0a7c14f12ba332a094d8b50685044e0108296815f03c43e7409d802e1dfa00cc019168603645fb80af17e60074572809d17c2044c5ff870b023e21141d58bc2822700640a8409d80322d0c06c8bf7015e2fcc299801d15ca07b408f87fd0a06220445a811317fe623c1a78369178602745e7411380322d0c06c8bf7015e2fcc299801d15ca07b408f87fd10fe22b4022801f0e161ec45e140af80322d0c0b88551026d006600e8ae503ca047c00c8bd9015e2fdc2a087fd10fe4cc40d98bc2815f047c9a68be1034a047c9a68be102fe006487c812917da1b5427c801d15ca079411186bf178500660948bed023e1b5427c801d15ca07945e186bf00324d345f083a906be088a00cc11f17861afc089812917da13e400e8ae503ca2fdc38085410ffa5bd4057888110fe2f841aa8869115a2f3c2678019091612345ff8bf311ee51a43b284250862542c5f3412982524d345f0811f032a06961af8bc2832b007457281e502524d345f0819517fe151435c83b11cfa1d8c2828222832b1c54094c01d15ca07945fb854102522ffc5e18195023e1c043fe86bf2dea22045f088b50f4e07ec00c83e3179e0d3cb61412982522f0a0cac50117ed04a65fb8129023e1b0408983b70a82007457281e514661ff4bf0850306aa220443f87090e822f3c40993310dce0c8c75f81948343005c2b541998a8608fa0a8c0011685050e007813d029e01bc035893d132e281c4f1411b984630d462440d78cbe1e74a85405d85620172031c021054e035c0a18483023611ec1dc806281af008415380d7094a0174c8c82b109060cf403f811b05221a5c347904b0155050e252800f00421704348819915025f2c435405f817a017a031c14300ba0ae4228807f00420ccc9ee82b102361294af49919001e02d428981510ef60d0419e838d03a6265c031815318710546243800f00ba646415c80b50a261a3c158811b094a57a434b904b08a201fc1e980ab069a0d1c4c681510739050e02e811b090e005c293847b0286293a08dcc1d03421a4c02e82b9056209ec03f802108f65f0405a811b00ba1a4c158827b00420ccc252866f001e0b2449f836f2a3e0d04397872b1d39068602e86930572114416a847b02635f0450b411b924a142a06bc64d00b901fe02e864b0bca0ae408d852c80bb0d3c010867d00521a4c0d0848300ba1cb40d28ddf20c6462c06b86351e3a226c0a395990fda3fbc7b6915a80bb120c03f80290d26068402e8131034b377c8a5413180420d3c60e80df090e2de45c181f9090e104c06b8adf1d8623847634007800e547203fc001002e01fc06c86930342533c1a780cf9822078c50a8c1880bb19bc546802905aa0174038c0171cc1017660e805d00520b5434982bb00e23c4c8a890591f12033c19381311046430c732804b044a089a098c02905aa008464d8abe819f00841b7407180420dbc06786970cde04c4038833d0f16188c1c297d080e304c496d81d30d261794545877b071a046c5568070826300a416a802119360e72067c02905aa19bc01082d12582058c64d80cf0d5d01760988163094a0172098c693034219bc09885d90d2e121c0078021300a120c22a807b042104c6337802105a2601402ec69300420174a7792db2f82033c41c802908a2285a02ec2c9090e017404097790bb218e40d0800f2c9e04c447f85e1045a24740d28565035a1eac03d8455090906b625383c91e7906960d1929b00f61212098c487001204c4ad641a19182443414984a52c6a00a416a845108f65f04137411b8b86046c5a687a303421d1423341a18f4619dc557411b873e046a0cdc64514c1046e2278097059e113c8af95af231e046c0a584bb23110486021811d803a4b5a08dd18f310e457a087c405080e1664c4e40e38baa57e2070c0fd002e046a039c5c716a6195a00fc01f01be068400f80df01b2316c0398c4f09ea038461e96a901c5))) (q (ReplayFast.packedGroup 6 0x25f447e803d001e14440418c1d0906000445e824b326a3de43bf8f7280ff08640ae81050cee384403f871f2bd21b34082800d0562044212cc1050e3e384210cc06304f505763d1810527b20034031815c82af008408286cd004211ec122872d020a19f4228800112a2426c12c82930c6a226c3f681572232613c10a4157aab65ffc550814902ae086212cc66b0042121c00795ad1c42096484197ff07f2332a142c1052afd03ae3b480ea8477110411d427f8092005c1de8103271909f6a1b82df1566536a12ed14f083a3c4a123c5b710a2226c10841d783d6075a0cec0ff0139062600e8b86820f078c1ac8c8481d311ec88c825c809f013c035800f00de12440f8801703fd014e0109136809f07c400b8487009e014c0b78fe1007a24a2027c0e900a2013c2418107183a22f405b92e90a160682074c04f03e2005c24180e9183a22f409392e915a1041e1ee8a8881d3005c0f88487033a3f84029c4870a6e07c400b8483261a0bb4093808302b211ec558850a809f014c08380e90ab6154423d813d090e14dc0f8801709061b2410981892f7a2274178804f0b321aa442340e9820e121c29b88fd03e2005c12380e902de09f2123c47b002e00c40f8800f020a22640c1846102de10ec2cf82f31ee5041e00b8285020e00c44ec41078906014402984f30aa214c4142801704fe041c0f880b71fc230742438537006211ec77e849f09461f2c2cc833303c64e141238a8f11e50a1600b848300a2014c279827f020e1b2213fcc1907e20f746084053802e07c4241800f038e271c89e80530f02351213eca01133d0146028827d0c7a09da028c14300a209a213ec14300a204141e7427b820a27da0a1c293090e003c02a827b007a20e413e92d7146e155c5d0847b0592050a13ec10522190146028827b820a2302028c487004214dc47e82770526003c01e898d107202e428883dd00a2250404188bc84ef0414560426f8eae147a12ec02104d102be0bf80ae804730fc57d8c5d0046302212ac70d0ad9092601093d8845f39cc6a2419b802e11f20c1c0172e45041623d8105089e066c34997fe820b092432686930092040c134848708ae113c0cd8183045e09544dd810483071a54346819b0906060c390410588a6040c22b844f020a0972130c4c915390416024864909060694082425d8d26066cc2e42558286040a124c44f03360a7211fc04906f22f220cdc23f0336040c23d80492232113c0b4417382e6278a0cdc19b047f64dc11f419b83360124326834483371a543468999007e066c34980491ea508fe024869304d1030613480c0846f01244cf95b5045301248364227808e0382112c1f113da2a12111c455286d084e6a2867284230074b15420b854a10b2100cbbd1fcd07e6024845a83eb31fc0b7838e838b01240e241dfabe2464a0ebd7eb0d0504b62f785f3023d005600a812d0bbd013637586ef0de601320ddc52713bd06e62ae843f1f0105de0bb825118765fdc7da8176835b05942e841a5802e0cfa0cfc19715b105f629b892911fa05f20bcc6ab231903ae37d96152c250036270800c80bb197c994944e801b003402e84f1001e170c1b884a50c060ccc4d293ad0ba6244402493db149a067c5e2405d89e2170c30189a50092017203fcb0f118d0036a5784d1001a138a03dc4870f460084347869300f611c40758179090611ec46f807f02d214dcb58894309b6605a0bcc47102f1067e238852d02f3075c03f816881d701ec0bc80290bb20dc423886930f46120c23d88df2232008428580eb183a198c7d741798d260ae42ec83710a5901ee031807b08a2129400086930d1e121c010815d02f205a447e951d033e175448e9872833f121c000802111fa1154a8e87a306e219420bcc07b08a20574010897d2dbe285a03dc6930042018c0ae807b0bb251640bc407b833e018c0ae807b094a1a4c010848702d223f415c8c1d051a4a94544913d226a13048a2407b80c61e8c34784a5001e01ec2eb85d50042170c9d6828b0d26623c11c8e7325ba22f4275913c833f1a4c226819f2b6a10d20cfc693033d05e615c834482d74fd4244410f833265a2024c049002e06ea039c13b17410126024864d00921924039836d089e01242d4804918fe01cc010914f0372102c0a48f3c81a3005c599409789ba043a024c04902a601cc0248097003a122412f94ef04ca3f642318441089e115c229828504ca091406881ad1bbd03468ad8f9322ea461c831895b04c1012604b801d0882113c2448fd900921704014878909ce038c0ec80d109de422203cc72502f214e2024c097003a3f6424481a5089e114c0ef844f08ae064c0fa92cb003a025c7ec8049311212242318441089e114c0fc955b03ee08f420e917900f243641bd84292216181c287816b09ba46020fcc01d012e3f6402498890912118c220844f08a6455c8ae807921b20dec214955b03ee4404303850f02d613748ac41f5803a025c7ec8489034a113c22b84530fc607d40fc9163228e0c7c82d41f9883a465c263918e83eb3e5c20e8f8a8093113c024955a83bf3c9478f84c71e290126039826b012e007424484750c7e3f642278457001e01840ef816303ee052c49f80490659077e17e8072834b003c0d28d3c812f025c5c081f516ea155404b85c703be1b2c35180e483eb34f404bc44f00e6) (q (ReplayFast.packedGroup 6 0x124afc80c10016022406182f10b320124afc82ed03fa03341388243070601bc143902b0eea5c12066d3851eba0632061c0fd02020124c66800a815701243fd408980165c1c0248581024a0364093831b02b101e66b4927480c328ac66f8a52801f2cbc4fd92830dea49e2005c00f020a002cc4495f90112018400781050016622423a924c80c30224007800b020a01e403081510f5e01241348105281217243af81d280c3003c005844f020a622404496db009201e413485cd00c2526488c8453088202ac0a4987b174201bc0ab89e08157012413880798112003c005810500920264061801d02c6186433c875f04761b9c97485c90206173422980790156206c10681fb1475030e007808900925b7c125811f01860d142d282128187003c005810501125b7c12584570882114c00c844f0132012431484f30206066c096823d03262cfc0f3827d2872442c780809304e9022622781cf00920224229845703490226044845708a6113cbff985d2ab605241308ed08113115c00780df08a6113cbff985d2ab62aac0c381491539002e0448001001e0414024863f00166414afc80e309ce5ecc089988f0bb2026400e81f303b25c5c066834b01860bec7e9829b13a6033a061c10503f2002e024808904d2002c229863f0c9e000400781050132030c820817900ca3c247db81f32e2e033417d829b06f5030e024808904d2002c229863f0c9e003ca4c85e32cba0cd44c080c30f16065419c906d0b9a39d20cac63f0c9e012404482690016178ca69844f08a623120bcc04904e20222061c1051e11002e327800f020a012425684390d4a026433c800b1b2e0fca044c105001e18fc3278099000201243018089049608ec174844f039e11cc0ca85e32cba1e2c081831513021e9c17380c3156902260828603001e026400c844f08a6041409681cf22be463c239835f098e465a007c0890092137c0074089889e114c024800f26c202242938135a5762312044c44f0481003e08286550f5e02640448453089e003c00e90410cf2173453088c4801f0414329864301320224024800f0f0619d433d8135062a534cc0b4135809205e40828653001e5d0c3be86550f5e2aa2007c105089e115c22986550f5e194c3218179011213cc0248a61001e08cc0f181a506e217940e9813511e108ce082844f08a60224279862904660c144ea82070a9a0c3c7eb430580921ac2119c6bf011213cc0828049228a27545379023040d074e024826904663ac20bcc0890206041430180490132190c32986550f5e113c0bc88bd2ab60cac18a84730bc627fa0bcc1050c06022427980490dd90226044810502f2180c0e9824b023e084e08281d3049600640a8804908a6115c22781a119ca07dc0e785ef00ca0ff48a088433235074e082823b013105e6329804903a609a427384a5067e044c0a897b30112195408287af0092084c117817905e9074e0448105009219540a887af060a0e6482081d30efa5d0c55441d3820a19540a887af01120c14024904103e6074c0e58feb14b20fecbff43058c864464a4c80610bc60cf41ca86a706090e5633c9770811f3c14480811e81130e6c04486530092190c227832b032a5ffa044c39b020a012413491bd2fca0de4329809908a6110422b844f0c8619540a88089034a0c54066808f072a06b2119c04904d208cca4c439b820a57e41bc8602872b0e5481b4399820a02621cac64329a50e46082883e871f23ec5e04389820a01ec36640a981523f921c3cbb717822f1c3088bb886c30d842f883250ed239ba175c65b25e908fe30882ea838b08743f192cb038a1cc429e910f2ba245ea0e2c21d0fce225caec8dcb2209003e007823e8113003c0e2401d803a0222117c00f045d008e00e80228373003c0dc417d803a05f20a7c00f029d07ce00e81f2870b00745664383801e332a02fc01d00bd05ae00e816a83cf00740f3430f803a0c3a003c01d000d0e0600e854686f700741ca4373803a12821b8c01d09390d8e00e83ae86bf003c2134145803a0512181c01d06050a6600e829886ab00745bc40a1801e02821a9c00f0e6d075600781d486a3003c5aa434d801e265a1a4c01d09010d1e00e8c288687003c5114341803a2af219fc00f07010cf60078f48866b003c56e432d803a290a195c00f177d0c8e00e8a26864300744e8431f801e2dc218ac00f15210c2600784688023003c0084305801e1d7217ec00f0e090bee00e951c85ef0074a6342f3801e1442175c01d16050b7e00e8b1085b3007458242d5803a2c02169c01d16110b4600e8b0a859f007457042cb803a2baa15ec01d15f50abe00e8afe855b007459442ab803a2c9a154c01d160d0a7600e8b0c852f0074571428b803a2b2a13dc01d1661098e00e8b1884b300745954221803a2c6a10cc01d1649074663f81d10ea9083eada803082bb463c8af9067232a442c7cb82210661055e09e800f0e5e278c23a8855092e639429741358bde081a05cc01d07f202e2041c0410ba1015e07497fe804b175c1b898b50bae5ac402b84f3003a020c01f8135028e61fc00b95790042098ca7796ef033a13b425284e707de64143bd84db07aa003c3678111057264641588025041e57a2088c9d30801020e0e184f3187101fe22a810500fe4bf403d987680ff01ec0ab848700fe14dc10c82592b72) (ReplayFast.packedGroup 6 0x1e45b281991822024c15c40bb89060b640008b6503ca1e8c65280f900f60e240f180d50cb219b42838c6b193e58a405e80650a8254241fe955b089a3162049c091194a0b6405b8b650126329c03f847b1956549464f4093816e2d9422180910cfa024c04c80030eb1024e65282d918d61504b2a4079994a024c03c80650189024e039801703e213cc84084fa80f3024c6538073194a03e400b834705b215e403c8881110602ec05e886f256e31ac06e809101ee06840e38bbb06a615444f68c8719460b8c65040f781260b6465280f9068e15e407e8c9f194e01e405e8c6b0cf221f443980bb018a278c09e816f02e22e845dc954507fa11dc212880100021dda062c073002e03da049c073002e013c23d815b193e13cc07e400396ca024c6538ca5068e078c9e0865f193e0ff428385ef06e653bcc83800281272d946538cab01262d946528cab28da220c452898b03c5024e6358ca7194a0b64a458c1102d606dc4128c90800732943ce82d9068e27c44fa872d03c6141c9e085ef0af2196c32e8d431102220c42088a508421a0c2dd800301261ad497a4003994a0b64359800b000606f406283f7194a1e7400584610a6213340c740fd994a03e4b1482d881f31e640f140f783e20364ba740c38f06030a05cc03d017103d61d2825481e704f40a740eb802e0ef2071ca370531012602482b881b752d406740d5820a4f62067c105049103360829876819303dc3d3932281871dcc2b040c1853e0822051c44f0281020e0828bc480e701cc01c8603002e01c4039826526aa516c1128a17089a0322039c073010601c400b844d08a206fa039c08300e200e406c97ff013207dc23a80728107000403880170182304c125897d0146020a038c001002e01c40618451035d03260e180392f36036400b809908a210f453e8476818701c409f803901b2002c0f880c330d2129404c802929de541c05b8bdc818701c400b81af01b200e40a98099069e02dc4788475127e07d455a40a380720d3c06c81f1002e030c051407188aa054c00b9027089a01c40fa80291569030e15f8fe1035e04642988a150a0e03242b88117110217bc12880f9116a0d1c3b496d2814700e41a780d903e2005c0518a7502de3f841d681ab012203341c980c2819b0b441d582588107030401c834f01b2020c05183ad07a220c441988b5114a03342fa80cf05a20aac1b08258819f028c03381eb058626ba066c3ad07a220cc4528d53055a04b41ba8ecd00ce07ac64085671a6d020e1b780c100720d3c15f80cd061e020c06784491ab2349c13d837508ca019c98e8c830cb21e144d740cf861e07c40678ef91a46098c657806712ae31f468394ef01a6087c4bf825b02e21fdc28e8d18819f0c3c0f181f1002e4c5c1f888d5106a20b427985310a6a1f2440f8c130352060c032816102de354410c8aa50aee535c67d812d08ca2e8c485837d06fe197431682dd0c39020e01c834f002e033c1f884f3182628bc04140cf9df2453a066c0c10bea453a064cd2505c20882060c039069e000406c80ab023e006406080c9023e0364051838f052e2f0445781eb01d50326283825103da0cb2060cb3504a228540f682ce815704b400c403981560d3c01c8063089a23c201cc0ab08aa00e415380ab0ab61b2400b81f1204e551c7f08071089a02ac2ad8017183a07d42a88201261a127c26e847b157501c606c800b057100e6055855b0d92005c33e80d9001607c40bf802106d664dc0388293273602dca8195471fc2072415a844d08f64b6c1c182ed046a0a4404b80c10c0e029c01c8f29234e03cc07a841d236500e62d78039022a1f3444b863322c213345f240718156307422a855b0d9203640f88017204e551c0e4816d03ea0e0c038850b09ba113410040c3946e068a060c30104ba3f3a055c017035e01fc0319875183a02ac0fa81368157005c0d789fd271602ac0a9803d174201040c440ab802e06bc8a78f13083a4afa001c00311b9022601384790015009e0558089020a012401380c108ae3c2cbcf845300161fec2bf8cd9020a02242d1844f08a6622406740c18016009c05580c10d4a171c36540c181b21e94044857b00921fec24980db0ea606cc22797bd12361c7cb0c8200804f02ac01384530882113c32986552c862b544b540278156012401380e08157002c055808901860034082844f0882002c2be845708a603040f18509170229c4496827f1326033429085ef1b9e05241d940c3820a113c044800b0afa15fc22980c10092030c06486530caa190c1f180d5062a081c17a81e30112038c2f786ab1dda05242ff40e3811204140248917012e309410340d580920224227845301aa025c3bc40d5889e012400580890186114c1f28149072d032600580490ff6030c082844f0112002c22980c10192622406c80cf98fe03540a482cd081210aa064c1050112002c2be84530c5203640d981e3019a17bc06440cd803e2dbc653829d19621e6c45040c981920a2c16c8b850551032634188a90f92075c5b28c9f1822079406440c38112113c22980c302926232061c10503f1030611480c10092267a060c089001a002c11b804902920b344d3833681130224060810503f256643a7408981820224024906d0182012473a408f84e2023a060c6c90e9a08e400540898112030c17885992f52)))) (q (q (ReplayFast.packedGroup 6 0xbc27981530292025401189b513b6078c010805e805f11440038015145e01fc0178b4d2ffd00be22884551e1900560178451006611ec098801508f6110c01784550066114400382a7142e63141dc8ad525c100ce00a814b005e115422884e9311900be00a8c1d069e01fc003900b09e611440178455090611ec01980071e26453c2158f3f083a4464684824c8067115457b816509ae0c8c74080bf0bea0fc40338a671eb500be01c8014804701fc36440219ba2024a00ac02102b6114400a800d08aa623200ac007002a11448b381688043005c0218c1d00fe001c36480e1251e41b407f80fb03c6024c2418021131237441c3402180fe0e34c5c80cd0aba203c4624015983a01fc003866f2cfa1b2400a8043002e038417b8483079241b40f181db20b244cc1298386802b01fc364866f183a001c4c2815b09e6276c049802128e602844c4838b117a37447a280148043307403f86c9000e26144ed809302b613cc96d80ad04ee22f46e8820d1e8a190400ac24d2161001e00380a30042001c134802308a201fc066807d090600f402a80e908aa110c1a189e130b9001e01c8023009e051c01e8023009e001c052844308a2115423d848300fe00840668033290e01ac1c1815306861b2402989e11c8e00bc00a841902465ef47d6404f80461144010804e80a7097c011807f004204ec0a6803908a224c403981ad08f6112c1a4404f80a6556a011c083009e008423d955b223209a4011990d25b649349ed861903ee13740a5934080a3455c20e8f18809f014401c804e80a3014404194d900ad01460118021321a0e4406d805129b20442041c023019e1e34010839109060a1408283f70106036c074847b04d20214032814300c20ae47af89cf064258a408d408580fa020e010808500a6020c042c10505720212041c033048a19f404185ad087a021c20b8282810f3e3482e82a51cca1f9c44b92f1087a4592041c033020a030479140238066041401180831e46021c060c41722dd020e06080330106008c122867d018a034c20b9165137e4172069cf19137e3ba2062c023010d030601180331d9e105c7c68087b26e0852041c43d0046034c06a80212ab6021c0828033060e07dc0c9843f047a16c4062867d029624fc0538eff030e030468080832bc10356010846d2ab5034e011802103ee041423080c50906034c0118021290e0dac01c814b0aba05d45288ab481a7008c069838928120852069c0230042556a062c02300f9020e0bd843f0105014ec9b826a80475364011805300af521c0198021069e00e40a988f1235629a463f840a80a7008401194d900ca120c074805100a6015c5508149153a0c441bd4023a9b2008c042d487020a00e4acd844d04dd008e06294d9290e01942418021050a04140748051139e008c78295b5089a0212062d4d9020a11340a483e8817f110c1114033818a00840829195004219f412280bf0066453c30685b905464bc44538de911360c2c3f6833100c100ce0698033004209140829803087e10f4221815c806702fc010862500fa09a423d843d00aa641c1a0806f063e00ca069c02122f102fe05f8451020a008433e8245018a034c06a89bf2329035605f8021087a45e2069c0bf0042034c21e8fb881a7031401080d31dba04147e282450cfa1834aa988a681a70314010810513ba3f1405f82450cfa554c21e8fb925e2051c44d84331ecd03160109066817f02fc06981050042031484d824501aa453c06e889b0fda0cc483340dd8cfa4bc44d884550042110c93140d58042419c01082a3229d034e010915e818b041406280d30cfa0084122919522f2183475f906681a700847cb40c5804210fc8af918f018a051cc4340c58042556cc838214817f0084082919480e701cc4f281d50359028e027807c800b0a840c298d5000a2f32043c08707090256788803d1332025403083f7226d02564d48f110c061a3c34b847b2d620254252800d0b8608bc89e409580c20fdc78891451e2e13040a4913c80ef01dc3f187eb25924b2c3df96891b1a025433382f9117d0186007913480630914acc83c6801f3c4401881491e2202fc051959904d25664107913d089a114421e80c5023e1bdc030819f001d0316acc80a3049502fe7888f0f2285009e23c802680f339a48c6405d8a125242001c0bf00ba32ac16c807916ca07940498ca70006197c23180c5109e228c45488b50f9221649b6965100ca0ff44818415212a527c36881e3069e5cfa062c0932b4a329a05fc07916ca017465585450126329c3c882d903ca000c32f80bf036a329202ec07916ca000c0498ca703c617bc02e98551949017616c80c503c6000c0498ca70f2e17bc0488463004e02fc5ba855508c2109402e40c58006024c65380d501a615540f182390a120312069ccab01ba03540f186c90d561414069850924fa11547df40dd81aa01e45b2800308c6009c29d85451946117c65540d580f22d9416c8093194e000c05f8ca50f3a150436c40d38006024c65380c598863282001cc9f03c60354062876500f22d9406986790126329c3cb8479194a000c18184771946109428c40c585b201e45b281e50126031465340d583c6024c65382d918d6198403c8b6503ca03169e08479194902ee2f892ff2dfa1da4084407981b201e2049c483017632ac08282d9194a) (q (ReplayFast.packedGroup 6 0x4434040807d052601fc07182fb007a110c0f880d908aa07fc4fe83a302de00ac4cc83c480ff01fc04488c108a2152403e807f011223042288c3880ff022488688c1000a0a4c228807f00020a6422a8757001a2ad4151835a80ff0224460845501122304228866500fb005c044829311820484886406b861a0c4482c401385be019c5e340098012004c03582fc800f087c003407b9e9a00aa03bc5e5043e09a2023d5b5008e4e44007407583e2005c0ac40739772522459b401d825a0062003c007003900660038018803f001c00f406d800e081a034c0070935018e003836280bf001c0a2405b800e263a02cc0072139015e0038a6480ab001c6814053800e2dba028c0071919013e0038c98809b001c637404b800e32c2020c007053900e60038cba806f001c6644035800e3342019c007141100be0038a0c803756d4274802e801f1144226804d0072006c7828065001e233401c80311e1e00140268f9b2326065c01a401b807205244ed804b003602a40f1401b88a2006c025804d007200c4787800500ca003c01b80f3023e1bccbfa8c2f006500de003801b009a00e47878a95006201940079641009605244ed8005254a0acc53282690706087c045844d034a037c01b81c51f2a44248bb818100ed006e0268037009600e40a489db00623c3c54a800500ca003c07887cf0082006c226843d038a077a00dc45100722dec1348f0f07f6163c15c801b051a0a3c164817280833c3c00282a30081012e02680390292276c0188f0f152a3fcc027804b0526554cc0180b9015e03ca025c04d007200c48cb81491fe627143f388971e1e2a5400284cb231e1aac222804a809f00e40189197009a05247f989c50fc61fbc032800f12e216f4865916d0aea0ca4193912f09724c248c04039809a023c01c804f089e0012027d1970c5211442268021231e132c7f94039809a023c228844d0072113c0028021009e1bcc05484cb227d013e026808f0072113422886290042013c7ca84cb1ec5013e02685b31202023c228888f0c5200844ed821b0fce225c3f192cb00721134152804f18b2281421e809722ee11e4108404f854a1cc446b8589042d00e6026890108a211347cd9193089e10f401c8004809b41ac026804f20c212ac831404f81a20134831906b098a3f2a026d06720d61134832804d20c2013c2658fca809f01d40a4905d082e3ba2026c44d20ca12c4835404b8c6e18348bc4039832e45ea01ac43d22f500ce01b919700da10f4226917b2326065c0c38058805f051c2cd402d800e180a015c0070131008e01a859305fe44c2010c02b0042008c359802d044e052c836402d805a00ac01080230626052c9d9402d8056008401183130296001c4079135096a602c4c7913a80570084002802b005a00bc1d08007006609143014033800e00bc8b18e650fda042c4c788c50af610fc123917a805f203c4a9843d089a45ec0cb9192805b052cada8005001a240473287ed004200b478a8f212ab632e478d84af1e3e15ec21f824700a100b6002800d120239943f68021005a1074aad8cb9230212bc8c7857b087e091c8bc402d800a39943f388970fc64b2c2dc802d22ae183412b8197104218dc0bf915d0a1a1cb4b4a402d801a457c89a87ef082e4554c83846d122e4314951804b00d20ca4894402b9f360034ada8192804700144478015101e043421e844d00461cc4aec8f8f22f21b0c0a59138804716d4447821d0fce225c3f192cb1e3e40a48c791771f2a095c4e189bf0c1a20846c6827903ca059c0c887d110a6105cb284015800a005478a802d00464574398802b22ae04ccaec402b800a0054011915d0e623c540168e0b08863e2c74b92f3288a1f9c2c4860b0c12225c80c8495009a052c89a4023802a001422a8f8b005e10fc8ab4015802a115400a8005096a008c0178033087e00ac8b94033887e3c62017c57b041500ae20e84110af6082c8b2805b22f1008e7c88ecf0822064c02d8f8c802b1acc26388c5000e3c7c0a5841122d6568c26e823d025217f2002c0151e4600140a49069000a0054791918b00564584acc9195004646643788147119a450a011d18b0056008c8b0402b802a3c8c00284a9033a460a011d5b500090086460801700860a4c08e910c802b001400a91612b6a4664010918b101e465420b916f089a01d48c884b1230500560038065000a0fdc20d841d3012462c8ca800d131e466425a9182800b001400a919509d2117200ac005002a0c1a002cff520d2001418b9150800b00bc8cc801520d2008cc218ff51e4600ac8ca88770fd61efc0e689ab1f3200148a8402f800e005401198431fea3c8c8ca841722de107c8c584b92306173413580aa8047008c226919080473fd427484cb2331008620d841f082a45848ca81c322dd005601091611fea0054261918a802b0054010cff52b32465401091432b3657c48cc4021a0d256648ca81532316566c6269198802b45847fa84cd233200348ca841d1e4612dc2079183034e45ba003c0230042120c00a8007020a230415c824b023e2e942838c1d0165008e0108483002a001c082828511820ae423d9119004625c422680ef086a0344c0b4023800e307454488f08043001c199807b27ba120c00a8007020a230415c806307ba3edc0c54015800e005460e848312fa2dec01e80650122) (ReplayFast.packedGroup 6 0x46000801103c6010401382df28f22fbc2f8802d0d921aac282802fa50615ec80340118006078c000802705be001c14583810d921aac017801106d6027c16a401183c6000401382df0d560042017c0030082000401382df0f2204e45f7401180060e04000802706460a2c02082df0a0a17bcc0e8a4b0dd22fbc16a82af1e9a343c154891705a60ffc900400781b20006017803d000e00dc00082cb27c2222441b8011006202c40014031807a00040088b99000e0b2c0f6802f03c6140c2f88d43009e0122008c0112976000a008c007006e00bc01e800105964f8444488370066300c01880df079a0b6c1a789d3002e07c410281271a1e142c0084001806e00cc01780070076000c0f7933f111220dc02281e30a06000415782db31de0d3c5d680a101ce0702000c00b2fd2011400081e30076000c003804d047e0b7a026c045009a00040f18037000e00bc01d800303de4cfc444883705b60d6403d8c8f0c22041a026c00703c6140c022803b000600dc00588d50ad20d3c5f780a100ca0b1c0464045806200ec0018007006e00bc145803316be07bc99f8889106e0b6c0f18dd106b22cdc03d8b60807700c40038045051607b4a6581e316e655e41a783692f0d00de01880070a6214fc299804d006e018c02f8b72806f013402e80070a6614fc2988033006200bc0058003006e0a2c5af8b7316d65fb41bb834f2cfe2c3c0f18dd101da0d6401d4037800e00bc005800105be0a5405b8037084a10c406b8cb4809b001c29f8031007a037c0008c1e806700c401e8007006614c4299804d00c2018c06f80c9182d018e3db871d00022daa030c04d000e00cc29f8031007a2dcc60f805f84060a5202ec501000d00ce019804d800e000c0f7802f0cc22392019c2bb000e078c2818033005e078c00385032df621f499a803100160114145934904e60ac2018c1e3000e07a40178541267e222441b80690006201428190e92912018402f805d009a0d3c0188883114a21f499a817f00160ac4139806300da19841e18077058101b6158834f18ce31a4140806d09d209a4bf28231069a0b949bb406d89b61d5c09794810a9e11340dd807c80c700bc00382df00c60f2a034d4bb00bd018e330880931da51ac45f406180be0174026834f0062001c0f4802f0a824cfc43f88ad00c6000cc47806080c7017402f804d00f6001c281800b21d25fa4083406186ce532464780f51909017e026834f000e150402f8bef0ad255e4001405f800e00bc2a080630a06017c03085ed0d7a350a031c5e70cba553202fc00703d200bc2a0933f009a017402f896512c221fc456817f007a03d40398bb729922d645d64061800e07a40178541267e013402f896512c2140c01e806100aa350a030c5410d6a1bcc9fd82eb2a99017e1a780070a06222441b8883114a00bc01e98ef0be238f419280031a86197432d86b90d6a1af402f92f5311e286202fd88f143901760268031000e140c0f4802f0a824cfc44188a502fe00f416589951322303402e8b990be238f41928d430cba196c35c89e880bb00f41a7800b00660d9c1158cf1215237fc095878305ae030c1c1826c809b001c01781e904a10126017803d000e0b2c05d8b988063001c28181e9005e150499f8881116a1e74024804d0062026a027c34f311e0bba026c5ef005d0126003850300060d6472c4033805e00f42f78068805f012400194bb000e078c00c8041007a007c0248003005e013405e80c6805f01140298033005e0104a6494cb009e043c01a404983c6001c3d083cd008207b401e801f001601244418889256e20dcc7783d7003201b403d804d058e5062024c1e30a0e0cba01dd6b301d62d8201bc55102e206bc29480d108c1001e01d80070092078c49b807b00ba0b4463680bd006e001c1a782c5043e428202ec2d1006e001c1a7803b009224dc03d8c6d017a198409381e3000607ac03a898b0bde1ee444f86e900ca4cd45eb8e811eba52fa024c03b0006001c6e88bc08077001c018c34f2af1001e02e8049007604ec5e08153000e00c4001852306d2092cbff90ef2931012602e805f007600dc5e085f31e42001c2918002800f00dc01d8bc10be60b4402f879f03d60dd44d7800718d900ee01d805f00ba00dc16880610006242c048804880c30db402e405f80ba00dc168806717820db402f81e280bb018c168803700060174030815b09e61cd40f14063b11e3334364831c80c30b4402e8f11002e4c140338bc100c22db401e988f1116306466686c902be1dc429386ab257606e48f5406183c60b4401b805f8006048c39a405d824644f4032806107ee13cc01b81e30bde05247f284c9099a0d5c45d88b910562294211898b07fa31b402e800d00c628a202ec05f23cd00ee01e8c18804f155401387a501b24d345ba865516a2523c22f87550cee2c3c38d82390afe01741ae82b111a6118405280b5085e00ec006833b01c900ee0068fa302fa0bcc00681552c7a520445e88f0804f009c3d280d90eae1d5433b8b0f2882325484f871906a2172c01d934d03a211e443092c10396032c2c18621129a30ca01dc7a50eaa510455987570e322c3c84f83510b9601fc12280d90e5a00f49a681d120b243fc8a38005007622da03fc7a501b208e42bf802d007a0f8400f802703a204b48a7407daf7a4d0201ec0891182))) (q (ReplayFast.packedGroup 5 0x4e00180568023000c15b400d8006377a005c0050019000e0018005002e004423880190836103400980250015004600180890572006c00280170832114400c4003802213a400140118112004400e845105710046001959b0022006c00c841902a6005a008c001002a01ac008400d801a276a003c00713410076003835a8037001c8334019800e416a00bc00720c500560038fca8027001c7744011800e415a005c00720b9002682c8007800e0024023800a801f007c2f78c3f057a31e4bf68c4908f20162004c0010012002c00d8022801700041168009800e157c0008007044e2482003c001001213a44908005000e2afc18c80788013001c004800503ed00260008007156a0c5c0534007801213a400580092b6a0024005801b000a001c00081e113360bfc8924007800e002e005959b0011002e005800909d2003c000400b82a6002a007c1e1001e0c5c7f9400f8002078418b8fe908323fba005c0010ab22672004c0030002051c7db4007807e0382002c149000a052c4808271003a05240038005231e052c00495b522be556c2578cb9230100260079197098e457a003c57b001605240028455089a00841ad4005807a203c0068007029215ec005802b08aa10fc002846300424d7c82f905b20d63dac25a87e120c21b0402d8008800f022440780110292004c00380211545004e407800d002e010c09a40118292052c008800d101e2a8c085980b06260022008c14b029211e4016911904cd0026006880f02160054551400780160a240154003924200060008009000651e400080090006078c28280190bde1eb4013802d000e4624009943b1e41001e008800103c6141400c85ef0d56001c01386c9166e00b42a2802e802300040f18505003217bc35580270d9200441228067005a401c7b0857b02a62dec04e8eed12e2093a00cc00900060004afe80530002009c01a85450d561b240f191930af614148c6400983c600cc01b801900620f34008800101b200e4004892715e900e61e680110002009c01c83f518f20d640ee40399912027c5b340098002036400c80330bde00dc004803918862d9c1d8943d1dbe20bc3b288ad0ad900e60088cad16d20ec463c4033806e004400c8031079a00040138bc7196a0fd462182f5001232fa00cc1e3006200640008027006a0364029803306f2002401c84ff006e012c20283ff004e1b24355854506ca493a01bc479000100261b581fd0a124b84a4f8b4f14aa0024184806f069a25fa019c001004e00d406c805303c6027c02840319ba2004412281eb03c600b402a961310621fd403382c304b50046000802705be004406c85450515) (q (ReplayFast.packedGroup 2 0xc00f80088007000c00281b0801752ec00140098026006a001c003004e036400440038006002a004c00100220022005c03d000f003400b4003807a000c1a784f3003a00840388018800700f4000800b000a13cc00d80070006003a010c00302ed007e0018028803b000c00f401980060d5200ac00305dd) (ReplayFast.packedGroup 0 0x58001007a00b400986c9002a465a000c027007a001c01e80010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38060 : (runProg 6 (evenMask 217) (s38060,get4 s38060 0) p38060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38060 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7104,(R u1 Z4 1)⟩,⟨(R u79 Z794 79),(R Z4402 u90 90),(R Z7704 u94 94),(R u79 Z794 79)⟩,⟨Z1791,(R Z5312 u124 124),Z1791,Z1791⟩,⟨(R (R Z2697 u100 100) u124 124),Z6346,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R Z7233 u82 82),(R u65 Z226 65)⟩,⟨Z1057,Z4636,Z7848,Z1057⟩,⟨(R u104 Z2065 104),(R Z5504 u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),Z6580,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,(R (R Z7401 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1294,(R Z4813 u90 90),Z1294,Z1294⟩,⟨(R u42 (R u36 Z2253 36) 42),Z5706,(R u42 (R u36 Z2253 36) 42),(R u42 (R u36 Z2253 36) 42)⟩,⟨Z3096,Z6776,Z3096,Z3096⟩⟩,⟨⟨Z682,Z4244,(R (R Z7554 u24 24) u88 88),Z682⟩,⟨Z1473,Z5143,Z1473,Z1473⟩,⟨(R u104 Z2500 104),Z6015,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3256 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7134,(R u65 Z31 65)⟩,⟨Z922,Z4422,Z7739,Z922⟩,⟨(R (R u36 Z1839 36) u40 40),Z5341,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z281,Z3827,(R Z7262 u82 82),Z281⟩,⟨Z1093,Z4700,Z1093,Z1093⟩,⟨(R Z2133 u106 106),(R Z5536 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),Z6663,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4125,Z7484,(R u15 Z531 15)⟩,⟨Z1311,Z4894,Z1311,Z1311⟩,⟨Z2338,Z5749,Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,Z4270,(R Z7584 u94 94),Z710⟩,⟨Z1508,Z5200,Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),Z6980,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z65 65)⟩,⟨Z967,Z4468,Z7772,Z967⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5372,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2788,Z6434,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R (R Z7308 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1151 u24 24),(R Z4730 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2150 42),(R Z5577 u90 90),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u42 Z2984 42),Z6703,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u76 Z602 76),Z4166,(R (R Z7509 u24 24) u88 88),(R u76 Z602 76)⟩,⟨Z1376,Z5069,Z1376,Z1376⟩,⟨(R u42 Z2361 42),Z5853,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3203,(R Z6836 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),(R Z4314 u90 90),(R Z7639 u94 94),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5231 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6147,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,Z7031,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z130 65)⟩,⟨Z1005,Z4512,Z7811,Z1005⟩,⟨(R u102 Z1975 102),(R Z5415 u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2815 63),(R Z6519 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3950,(R Z7349 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1259,Z4773,Z1259,Z1259⟩,⟨Z2219,(R Z5650 u124 124),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R Z4197 u90 90),(R (R Z7529 u24 24) u88 88),Z618⟩,⟨Z1409,(R Z5102 u90 90),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6882,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4362 u124 124),Z7678,(R u79 Z757 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5265,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2635 113),(R Z6215 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,Z7067,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z7113,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4409 u90 90),(R Z7723 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5325 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z7237 u82 82),(R u65 Z237 65)⟩,⟨Z1070,Z4648,Z1070,Z1070⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5513 u90 90),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6591,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z4020,(R (R Z7407 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1298,(R Z4820 u90 90),Z1298,Z1298⟩,⟨(R u76 Z2275 76),Z5731,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3126 63),(R Z6782 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z690,(R Z4248 u124 124),(R (R Z7558 u24 24) u88 88),Z690⟩,⟨(R Z1494 u94 94),Z5166,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),Z6031,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,Z7151,(R u1 Z36 1)⟩,⟨Z941,Z4438,Z7754,Z941⟩,⟨(R Z1893 u38 38),(R Z5350 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R (R Z6390 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z286 102),Z3831,(R Z7281 u82 82),(R u102 Z286 102)⟩,⟨(R Z1097 u24 24),Z4706,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u42 Z2138 42),(R (R Z5540 u90 90) u124 124),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2953 113),Z6669,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4130,(R (R Z7491 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1343,(R Z4899 u124 124),Z1343,Z1343⟩,⟨Z2343,Z5823,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6812,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,Z4290,Z7593,Z719⟩,⟨Z1512,(R Z5206 u124 124),Z1512,Z1512⟩,⟨(R u113 Z2539 113),Z6107,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),(R Z6989 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3663,(R Z7185 u82 82),(R Z87 u82 82)⟩,⟨Z973,Z4484,Z7786,Z973⟩,⟨(R u102 Z1958 102),(R Z5395 u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z6455,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3876,(R (R Z7316 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1167,Z4753,Z1167,Z1167⟩,⟨(R u42 Z2154 42),(R Z5581 u90 90),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6714 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z606 76),Z4173,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u76 Z606 76)⟩,⟨Z1390,Z5073,Z1390,Z1390⟩,⟨(R u102 Z2376 102),(R Z5860 u124 124),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3215,Z6847,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4322,Z7646,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5236,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6159,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R Z7037 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3710,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u76 Z172 76)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4536,Z7817,(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2001 u40 40),(R Z5419 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6536,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3978,Z7356,(R u104 Z392 104)⟩,⟨Z1277,Z4783,Z1277,Z1277⟩,⟨Z2236,Z5658,Z2236,Z2236⟩,⟨(R Z3068 u124 124),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4202,(R (R Z7534 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u76 Z1426 76),(R Z5109 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5978,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6901 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4370 u90 90),Z7683,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5290 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2653 36),(R (R Z6238 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3493,(R (R Z7085 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R Z7123 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4413 u90 90) u124 124),(R Z7728 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1822 36),(R Z5329 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2712 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z247,Z3773,(R (R Z7247 u82 82) u94 94),Z247⟩,⟨Z1075,Z4682,Z1075,Z1075⟩,⟨(R u42 Z2090 42),(R Z5521 u90 90),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z2896,Z6615,Z2896,Z2896⟩⟩,⟨⟨(R u42 Z477 42),Z4036,(R Z7412 u94 94),(R u42 Z477 42)⟩,⟨Z1302,(R Z4825 u90 90),Z1302,Z1302⟩,⟨Z2301,(R Z5741 u124 124),Z2301,Z2301⟩,⟨(R u63 Z3137 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z694,(R Z4257 u90 90),(R (R Z7562 u24 24) u88 88),Z694⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7162,(R u1 Z40 1)⟩,⟨Z951,Z4452,Z7759,Z951⟩,⟨(R u102 Z1899 102),Z5360,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2775,(R (R Z6398 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z290,Z3858,(R Z7286 u82 82),Z290⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4714 u124 124),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u42 Z2142 42),(R Z5563 u90 90),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2961,Z6678,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),Z4138,(R (R Z7500 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1361,(R Z4903 u124 124),Z1361,Z1361⟩,⟨Z2348,Z5827,Z2348,Z2348⟩,⟨Z3194,Z6819,Z3194,Z3194⟩⟩,⟨⟨(R Z723 u94 94),Z4298,Z7604,(R Z723 u94 94)⟩,⟨Z1516,Z5218,Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z6996,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R (R Z7191 u82 82) u94 94),(R u65 Z115 65)⟩,⟨Z980,Z4496,Z7791,Z980⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5406 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2797,Z6482,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7321 u94 94),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),Z4757,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2162 42),(R Z5585 u90 90),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z610 76),(R Z4182 u124 124),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u76 Z610 76)⟩,⟨Z1395,Z5077,Z1395,Z1395⟩,⟨(R u102 Z2383 102),(R Z5866 u124 124),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3225 u94 94),Z6859,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),Z4340,Z7651,(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R Z5245 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7044 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3721,(R Z7217 u82 82),(R u76 Z184 76)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4546 u124 124),Z7837,(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 Z2007 104),(R (R Z5429 u90 90) u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6551,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3986,Z7375,Z406⟩,⟨(R Z1285 u90 90),Z4791,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z5662,Z2241,Z2241⟩,⟨Z3085,(R Z6755 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4210,(R (R Z7538 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1447,(R (R Z5113 u90 90) u124 124),Z1447,Z1447⟩,⟨(R Z2475 u40 40),Z5990,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6907 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4377 u90 90),(R Z7691 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5303,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6283,Z2665,Z2665⟩,⟨Z3500,(R (R Z7091 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,Z7129,(R u65 Z27 65)⟩,⟨Z887,(R Z4417 u90 90),(R Z7732 u94 94),Z887⟩,⟨(R u36 Z1832 36),(R Z5336 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2731 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3816,(R Z7254 u82 82),(R Z272 u38 38)⟩,⟨Z1083,Z4692,Z1083,Z1083⟩,⟨Z2125,(R Z5529 u90 90),Z2125,Z2125⟩,⟨(R Z2907 u88 88),Z6626,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 Z496 76),Z4046,Z7444,(R u76 Z496 76)⟩,⟨Z1306,(R Z4857 u124 124),Z1306,Z1306⟩,⟨Z2319,(R Z5745 u124 124),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z4262,(R (R Z7566 u24 24) u88 88),Z702⟩,⟨Z1504,(R Z5194 u90 90),Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6063,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7167,(R u1 Z44 1)⟩,⟨Z963,Z4460,Z7765,Z963⟩,⟨(R u102 Z1906 102),Z5368,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),Z6419,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z294,Z3862,(R Z7291 u82 82),Z294⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4722 u124 124),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u42 Z2146 42),(R Z5573 u90 90),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2977 42),Z6686,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u76 Z595 76),Z4146,(R (R Z7504 u24 24) u88 88),(R u76 Z595 76)⟩,⟨Z1366,Z5060,Z1366,Z1366⟩,⟨(R u42 Z2354 42),Z5834,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3198,(R Z6829 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),(R Z4306 u124 124),Z7627,(R u15 Z730 15)⟩,⟨Z1520,(R Z5224 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2548 49),Z6131,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7013,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u65 Z126 65)⟩,⟨Z990,Z4504,Z7804,Z990⟩,⟨(R u102 Z1967 102),Z5411,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2806,(R Z6496 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z364,Z3886,Z7340,Z364⟩,⟨Z1235,Z4768,Z1235,Z1235⟩,⟨Z2212,(R Z5606 u124 124),Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z6726,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4190,(R (R Z7525 u24 24) u88 88),(R u76 Z614 76)⟩,⟨Z1401,Z5085,Z1401,Z1401⟩,⟨Z2390,(R Z5872 u124 124),Z2390,Z2390⟩,⟨(R Z3229 u94 94),Z6877,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4354,Z7665,(R u79 Z751 79)⟩,⟨Z1651,Z5255,Z1651,Z1651⟩,⟨(R u113 Z2624 113),(R Z6195 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R Z7054 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3746,(R Z7224 u82 82),(R u1 Z201 1)⟩,⟨Z1048,Z4628,Z7843,Z1048⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5456,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2852 127),Z6559,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3996 u90 90),Z7395,(R u65 Z434 65)⟩,⟨Z1290,Z4796,Z1290,Z1290⟩,⟨(R u42 Z2245 42),Z5697,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3092,(R Z6763 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R (R Z7543 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1468,Z5126,Z1468,Z1468⟩,⟨(R Z2479 u40 40),Z5996,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6915 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4390 u90 90),(R Z7696 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u42 (R u36 Z1726 36) 42),(R Z5308 u124 124),(R u42 (R u36 Z1726 36) 42),(R u42 (R u36 Z1726 36) 42)⟩,⟨Z2686,Z6318,Z2686,Z2686⟩,⟨Z3517,(R Z7096 u94 94),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,Z7106,(R u1 Z5 1)⟩,⟨Z811,(R Z4404 u90 90),(R Z7711 u94 94),Z811⟩,⟨Z1809,(R Z5313 u90 90),Z1809,Z1809⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6350 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7234 u82 82),(R u65 Z227 65)⟩,⟨Z1058,Z4640,Z7850,Z1058⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5508 u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6581,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R (R Z7402 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1295,(R Z4814 u90 90),Z1295,Z1295⟩,⟨(R u42 Z2254 42),(R Z5707 u124 124),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3097,Z6777,Z3097,Z3097⟩⟩,⟨⟨Z683,(R Z4245 u124 124),(R (R Z7555 u24 24) u88 88),Z683⟩,⟨Z1490,Z5144,Z1490,Z1490⟩,⟨Z2503,Z6019,Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z6935 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7136,(R u65 Z32 65)⟩,⟨Z934,Z4424,Z7740,Z934⟩,⟨(R (R u36 Z1843 36) u40 40),Z5344,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3828,(R Z7263 u82 82),(R u102 Z282 102)⟩,⟨Z1094,(R Z4702 u124 124),Z1094,Z1094⟩,⟨(R Z2134 u106 106),(R Z5537 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),Z6666,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4126,Z7485,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1313,Z4895,Z1313,Z1313⟩,⟨Z2339,(R Z5750 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z4272,(R Z7585 u94 94),Z712⟩,⟨Z1509,Z5202,Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z6094,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),Z6981,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R Z7176 u82 82),(R u65 Z66 65)⟩,⟨Z969,Z4470,Z7782,Z969⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5391,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2789 102),Z6438,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3873,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u79 Z328 79)⟩,⟨(R Z1153 u24 24),(R Z4732 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2151 42),(R Z5578 u90 90),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2987,Z6705,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z603 76),Z4168,(R (R Z7510 u24 24) u88 88),(R u76 Z603 76)⟩,⟨Z1382,Z5070,Z1382,Z1382⟩,⟨Z2364,Z5854,Z2364,Z2364⟩,⟨Z3208,(R Z6838 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z739 15),(R Z4316 u90 90),(R Z7640 u94 94),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5232 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6148,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7033,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3704,(R (R (R Z7210 u24 24) u82 82) u88 88),Z139⟩,⟨Z1006,Z4524,Z7812,Z1006⟩,⟨Z1977,Z5416,Z1977,Z1977⟩,⟨(R u63 Z2823 63),(R Z6527 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3954,(R Z7350 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1260,Z4780,Z1260,Z1260⟩,⟨Z2223,(R Z5652 u124 124),Z2223,Z2223⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4198 u90 90),(R (R Z7530 u24 24) u88 88),(R u15 Z619 15)⟩,⟨Z1412,(R Z5103 u90 90),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,(R Z4364 u124 124),Z7679,Z758⟩,⟨(R Z1657 u88 88),(R Z5266 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6219 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R (R Z7082 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7114,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4410 u90 90),(R Z7724 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),Z5326,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R (R Z7243 u82 82) u94 94),(R u65 Z238 65)⟩,⟨Z1071,Z4674,Z1071,Z1071⟩,⟨Z2083,(R Z5517 u90 90),Z2083,Z2083⟩,⟨Z2886,Z6595,Z2886,Z2886⟩⟩,⟨⟨Z455,Z4026,(R (R Z7408 u24 24) u88 88),Z455⟩,⟨Z1299,(R Z4822 u90 90),Z1299,Z1299⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z5738,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u63 Z3127 63),Z6783,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,Z4250,(R (R Z7559 u24 24) u88 88),Z691⟩,⟨(R Z1495 u94 94),Z5167,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2524 49),(R Z6035 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7158,(R u1 Z37 1)⟩,⟨Z948,Z4440,Z7755,Z948⟩,⟨(R Z1894 u38 38),Z5352,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,(R (R Z6392 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z287,Z3832,(R Z7283 u82 82),Z287⟩,⟨(R Z1100 u24 24),Z4708,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u42 Z2139 42),(R Z5541 u90 90),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2955 113),Z6670,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4132,(R (R Z7496 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1355,Z4900,Z1355,Z1355⟩,⟨Z2344,Z5824,Z2344,Z2344⟩,⟨Z3175,Z6813,Z3175,Z3175⟩⟩,⟨⟨(R Z720 u94 94),Z4292,Z7596,(R Z720 u94 94)⟩,⟨Z1513,Z5207,Z1513,Z1513⟩,⟨(R u113 Z2540 113),Z6110,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z6991 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z7186 u82 82),(R u1 Z91 1)⟩,⟨Z974,Z4490,Z7787,Z974⟩,⟨(R u102 Z1959 102),Z5396,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2794,Z6474,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R (R Z7317 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1168,(R Z4754 u90 90),Z1168,Z1168⟩,⟨(R u42 Z2155 42),(R (R Z5582 u90 90) u124 124),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6715,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4174,(R (R (R Z7517 u24 24) u88 88) u94 94),(R u76 Z607 76)⟩,⟨Z1392,(R Z5074 u90 90),Z1392,Z1392⟩,⟨Z2377,Z5863,Z2377,Z2377⟩,⟨Z3217,Z6851,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z744 79),Z4324,Z7647,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5241,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6162,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3716,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u76 Z175 76)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4540,Z7833,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2002 u40 40),(R Z5420 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6539,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3980,Z7359,(R u104 Z394 104)⟩,⟨Z1280,(R Z4785 u90 90),Z1280,Z1280⟩,⟨Z2237,Z5659,Z2237,Z2237⟩,⟨Z3075,(R Z6751 u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z645 79),Z4204,(R (R Z7535 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u76 Z1428 76),(R Z5110 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5979,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4372 u90 90),Z7684,(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5299,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2655 36),Z6255,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3495,(R (R Z7086 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7124 u94 94),(R u65 Z24 65)⟩,⟨Z875,(R (R Z4414 u90 90) u124 124),(R Z7729 u94 94),Z875⟩,⟨(R u36 Z1826 36),(R Z5332 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2718 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z261,Z3774,(R Z7248 u82 82),Z261⟩,⟨Z1076,Z4684,Z1076,Z1076⟩,⟨Z2109,(R Z5526 u90 90),Z2109,Z2109⟩,⟨(R u104 Z2897 104),Z6619,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u42 Z478 42),Z4038,(R Z7423 u94 94),(R u42 Z478 42)⟩,⟨Z1303,Z4827,Z1303,Z1303⟩,⟨Z2303,Z5742,Z2303,Z2303⟩,⟨(R u63 Z3138 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z695,(R Z4258 u90 90),(R (R Z7563 u24 24) u88 88),Z695⟩,⟨Z1501,Z5187,Z1501,Z1501⟩,⟨(R u113 Z2528 113),Z6050,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z7163,(R u1 Z41 1)⟩,⟨Z952,Z4454,Z7760,Z952⟩,⟨(R u102 Z1900 102),Z5362,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2776 u38 38),(R (R Z6399 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3859,(R Z7287 u82 82),(R u102 Z291 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4716 u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u42 Z2143 42),(R (R Z5564 u90 90) u124 124),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2965,Z6679,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u79 Z557 79)⟩,⟨Z1362,Z5057,Z1362,Z1362⟩,⟨(R u42 Z2349 42),Z5828,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3195,Z6820,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),Z4300,Z7620,(R u15 Z726 15)⟩,⟨Z1517,(R Z5220 u124 124),Z1517,Z1517⟩,⟨(R u49 Z2545 49),Z6118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z6998,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z7197 u82 82),(R u65 Z116 65)⟩,⟨Z984,Z4498,Z7793,Z984⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5407,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2798 102),Z6483,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,Z7331,(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z4765,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R (R Z5586 u90 90) u124 124),Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R Z6720 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4184 u124 124),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u76 Z611 76)⟩,⟨Z1396,Z5080,Z1396,Z1396⟩,⟨Z2384,(R Z5869 u124 124),Z2384,Z2384⟩,⟨(R Z3226 u94 94),Z6870,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4348,Z7657,(R u79 Z748 79)⟩,⟨Z1629,Z5246,Z1629,Z1629⟩,⟨(R u113 Z2621 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7048 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3733,(R Z7218 u82 82),(R Z190 u100 100)⟩,⟨Z1023,(R Z4548 u124 124),Z7839,Z1023⟩,⟨(R u104 Z2009 104),(R Z5430 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6552,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3988,Z7387,(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),Z4793,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2242,Z5681,Z2242,Z2242⟩,⟨Z3086,(R Z6759 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4212,(R (R Z7540 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1452,(R Z5114 u90 90),Z1452,Z1452⟩,⟨(R Z2476 u40 40),Z5991,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6912 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4378 u90 90),(R Z7692 u94 94),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5304,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2666 36),(R (R Z6294 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3501,(R (R Z7092 u24 24) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,Z7131,(R u65 Z28 65)⟩,⟨Z888,(R Z4418 u90 90),Z7736,Z888⟩,⟨(R u36 Z1833 36),(R Z5337 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2733 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3817,(R Z7255 u82 82),(R Z273 u38 38)⟩,⟨Z1084,Z4694,Z1084,Z1084⟩,⟨Z2128,(R (R Z5530 u90 90) u124 124),Z2128,Z2128⟩,⟨(R u49 Z2921 49),Z6655,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4048,Z7450,(R (R Z510 u90 90) u106 106)⟩,⟨Z1307,Z4858,Z1307,Z1307⟩,⟨Z2326,Z5746,Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,Z4264,(R Z7567 u94 94),Z704⟩,⟨Z1505,Z5195,Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z6071,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7169,(R u1 Z45 1)⟩,⟨Z964,(R Z4462 u124 124),Z7766,Z964⟩,⟨Z1923,Z5369,Z1923,Z1923⟩,⟨Z2781,Z6426,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3863,(R Z7292 u82 82),Z300⟩,⟨Z1129,(R Z4724 u124 124),Z1129,Z1129⟩,⟨(R u42 Z2147 42),(R Z5574 u90 90),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2978,Z6691,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z599 76),Z4148,(R (R Z7506 u24 24) u88 88),(R u76 Z599 76)⟩,⟨Z1369,Z5061,Z1369,Z1369⟩,⟨(R u42 Z2355 42),(R Z5835 u124 124),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3199,(R Z6830 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R Z4308 u124 124),Z7629,(R u15 Z731 15)⟩,⟨Z1525,(R Z5227 u90 90),Z1525,Z1525⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,Z7027,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z127 65)⟩,⟨(R Z995 u24 24),(R Z4506 u124 124),Z7807,(R Z995 u24 24)⟩,⟨(R u102 Z1968 102),Z5412,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2808 63),(R Z6503 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3907,Z7342,(R Z375 u40 40)⟩,⟨Z1236,(R Z4770 u90 90),Z1236,Z1236⟩,⟨Z2214,Z5607,Z2214,Z2214⟩,⟨(R u63 Z3036 63),Z6727,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4192,(R (R Z7526 u24 24) u88 88),(R u76 Z615 76)⟩,⟨Z1403,(R Z5086 u124 124),Z1403,Z1403⟩,⟨(R u102 Z2394 102),Z5954,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),Z6878,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4356,Z7666,(R u79 Z752 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5256 u124 124),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2632 113),(R Z6199 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7058,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3756,(R Z7226 u82 82),(R u1 Z213 1)⟩,⟨Z1051,Z4630,Z7844,Z1051⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5460,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2855,Z6563,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3998,Z7396,(R u65 Z437 65)⟩,⟨Z1291,(R Z4797 u124 124),Z1291,Z1291⟩,⟨(R u36 Z2247 36),(R Z5700 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3093,(R (R Z6765 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),Z4238,(R (R Z7545 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1469,Z5127,Z1469,Z1469⟩,⟨(R u104 Z2491 104),Z5999,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3253 127),Z6917,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4392 u90 90),(R Z7700 u94 94),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5309,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6326,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3521,Z7097,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7108,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4406 u90 90),(R Z7719 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),Z5316,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6354 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7235 u82 82),(R u65 Z232 65)⟩,⟨Z1059,(R Z4644 u124 124),Z7851,Z1059⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5509 u90 90),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6583,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z4008,(R (R Z7403 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1296,(R Z4815 u90 90),Z1296,Z1296⟩,⟨(R u42 (R u36 Z2256 36) 42),Z5726,(R u42 (R u36 Z2256 36) 42),(R u42 (R u36 Z2256 36) 42)⟩,⟨Z3124,Z6778,Z3124,Z3124⟩⟩,⟨⟨Z688,(R Z4246 u124 124),(R (R Z7556 u24 24) u88 88),Z688⟩,⟨Z1491,(R Z5146 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6023,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z6941,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7141,(R u65 Z34 65)⟩,⟨Z935,Z4426,Z7744,Z935⟩,⟨Z1871,Z5348,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3829,(R Z7264 u82 82),(R u102 Z283 102)⟩,⟨Z1095,(R Z4703 u124 124),Z1095,Z1095⟩,⟨Z2135,(R Z5538 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6667,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4127,(R (R Z7489 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1314,(R Z4896 u124 124),Z1314,Z1314⟩,⟨Z2340,Z5751,Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z715,Z4282,(R Z7587 u94 94),Z715⟩,⟨Z1510,Z5204,Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6095,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z6987 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R (R Z7177 u82 82) u94 94),(R u65 Z68 65)⟩,⟨Z970,Z4472,Z7783,Z970⟩,⟨(R u102 Z1955 102),Z5393,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2790,Z6442,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R (R Z7310 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1154 u24 24),Z4751,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2152 42),(R (R Z5579 u90 90) u124 124),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6706,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z604 76),Z4170,(R (R Z7511 u24 24) u88 88),(R u76 Z604 76)⟩,⟨Z1388,(R Z5071 u124 124),Z1388,Z1388⟩,⟨(R u42 Z2367 42),(R Z5858 u124 124),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3209,Z6843,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),Z4318,(R Z7642 u94 94),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5233 u90 90) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6151,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,Z7034,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3706,(R (R (R Z7211 u24 24) u82 82) u88 88),Z141⟩,⟨Z1016,Z4532,Z7814,Z1016⟩,⟨Z1989,(R Z5417 u124 124),Z1989,Z1989⟩,⟨(R u63 Z2824 63),Z6534,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3966 u124 124),(R Z7351 u94 94),(R u104 Z383 104)⟩,⟨Z1273,Z4781,Z1273,Z1273⟩,⟨Z2224,Z5655,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4199 u90 90),(R (R Z7531 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R Z1415 u12 12),(R Z5104 u90 90),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5967,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z6896,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4366,Z7681,(R u15 Z760 15)⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨Z2647,(R Z6222 u82 82),Z2647,Z2647⟩,⟨Z3489,(R (R Z7083 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z7117,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4411 u90 90),(R Z7726 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1820 36),(R Z5327 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2706 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R (R Z7244 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1072,Z4676,Z1072,Z1072⟩,⟨(R u42 Z2084 42),(R Z5518 u90 90),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u104 Z2888 104),Z6607,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z459,Z4028,(R (R Z7409 u24 24) u88 88),Z459⟩,⟨Z1300,(R Z4823 u90 90),Z1300,Z1300⟩,⟨Z2295,Z5739,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6784,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,Z4252,(R (R Z7560 u24 24) u88 88),Z692⟩,⟨(R Z1496 u94 94),Z5168,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),Z6042,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z6950 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7159,(R u1 Z38 1)⟩,⟨Z949,Z4448,Z7756,Z949⟩,⟨(R Z1896 u38 38),Z5358,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R (R Z6394 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z288 102),Z3847,(R Z7284 u82 82),(R u102 Z288 102)⟩,⟨Z1112,Z4710,Z1112,Z1112⟩,⟨(R u42 Z2140 42),(R Z5560 u90 90),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4134 u90 90),(R (R Z7497 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1356,(R Z4901 u124 124),Z1356,Z1356⟩,⟨Z2345,Z5825,Z2345,Z2345⟩,⟨Z3177,Z6815,Z3177,Z3177⟩⟩,⟨⟨(R Z721 u94 94),Z4294,Z7600,(R Z721 u94 94)⟩,⟨Z1514,(R Z5208 u90 90),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),Z6992,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R Z7187 u82 82),(R u1 Z92 1)⟩,⟨Z978,Z4492,Z7788,Z978⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5404,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2795 102),Z6475,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R (R Z7318 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1174,Z4755,Z1174,Z1174⟩,⟨(R u42 Z2156 42),(R Z5583 u90 90),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6716,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z608 76),Z4176,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u76 Z608 76)⟩,⟨Z1393,Z5075,Z1393,Z1393⟩,⟨Z2378,(R Z5864 u124 124),Z2378,Z2378⟩,⟨Z3220,Z6852,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),Z4326,Z7648,(R u79 Z745 79)⟩,⟨Z1606,Z5243,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6163,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3415,(R Z7040 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3718,(R Z7215 u82 82),(R u76 Z178 76)⟩,⟨(R Z1020 u82 82),Z4542,Z7834,(R Z1020 u82 82)⟩,⟨(R u104 Z2004 104),(R Z5427 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6547,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3982,Z7360,(R u104 Z397 104)⟩,⟨(R Z1282 u90 90),Z4786,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,Z5660,Z2238,Z2238⟩,⟨Z3080,(R Z6752 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z646 79),Z4206,(R (R Z7536 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R u76 Z1437 76),(R Z5111 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5982,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6904 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4374 u90 90),Z7686,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,Z6271,Z2658,Z2658⟩,⟨Z3496,(R (R Z7089 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7127 u94 94),(R u65 Z25 65)⟩,⟨Z885,(R (R Z4415 u90 90) u124 124),(R Z7730 u94 94),Z885⟩,⟨(R u36 Z1827 36),(R Z5334 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2719 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3810,(R Z7252 u82 82),(R Z270 u38 38)⟩,⟨Z1081,(R Z4688 u124 124),Z1081,Z1081⟩,⟨Z2121,(R Z5527 u90 90),Z2121,Z2121⟩,⟨(R u104 Z2899 104),Z6623,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z480 u12 12),Z4040,(R Z7439 u94 94),(R Z480 u12 12)⟩,⟨Z1304,(R Z4836 u124 124),Z1304,Z1304⟩,⟨Z2312,Z5743,Z2312,Z2312⟩,⟨(R u63 Z3139 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z696,(R Z4259 u90 90),(R (R Z7564 u24 24) u88 88),Z696⟩,⟨Z1502,Z5189,Z1502,Z1502⟩,⟨(R u113 Z2529 113),Z6051,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7164,(R u1 Z42 1)⟩,⟨Z960,Z4456,Z7762,Z960⟩,⟨(R u102 Z1901 102),Z5365,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2777 u38 38),Z6402,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3860,(R Z7289 u82 82),(R u102 Z292 102)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4718,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u42 Z2144 42),(R Z5565 u90 90),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2968 42),Z6683,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u76 Z593 76),Z4142,(R (R Z7502 u24 24) u88 88),(R u76 Z593 76)⟩,⟨Z1363,Z5058,Z1363,Z1363⟩,⟨Z2351,(R Z5830 u124 124),Z2351,Z2351⟩,⟨Z3196,Z6824,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),Z4302,Z7624,(R u15 Z727 15)⟩,⟨Z1518,(R Z5222 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2546 49),Z6123,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7004,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨Z985,Z4500,Z7795,Z985⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5408,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2799 102),Z6490,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z349,Z3883,(R Z7332 u94 94),Z349⟩,⟨(R Z1180 u88 88),(R Z4766 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,Z5604,Z2191,Z2191⟩,⟨(R u63 Z3024 63),Z6721,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4186,(R (R Z7522 u24 24) u88 88),(R u76 Z612 76)⟩,⟨Z1398,Z5082,Z1398,Z1398⟩,⟨(R u102 Z2388 102),Z5870,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3227 u94 94),Z6874,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4350,Z7662,(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),Z5247,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7050 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R Z7222 u82 82),Z194⟩,⟨Z1025,Z4550,Z7841,Z1025⟩,⟨(R u104 Z2010 104),Z5432,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6553,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3992,Z7391,(R u1 Z415 1)⟩,⟨Z1287,Z4794,Z1287,Z1287⟩,⟨(R u42 Z2243 42),Z5683,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3087,(R Z6760 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4224,(R (R Z7541 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1464,Z5116,Z1464,Z1464⟩,⟨Z2477,Z5992,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z6913 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4379 u90 90),(R Z7693 u94 94),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5305 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2667 36),Z6298,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3510,(R (R Z7093 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3582,Z7132,(R u65 Z29 65)⟩,⟨Z889,(R Z4419 u90 90),Z7737,Z889⟩,⟨(R u36 Z1834 36),(R (R Z5338 u90 90) u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2738 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z276,Z3823,(R Z7256 u82 82),Z276⟩,⟨Z1085,Z4696,Z1085,Z1085⟩,⟨(R Z2130 u106 106),(R Z5531 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6656,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z4122,Z7458,Z512⟩,⟨Z1308,Z4877,Z1308,Z1308⟩,⟨Z2327,Z5747,Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4266,Z7577,Z706⟩,⟨Z1506,Z5196,Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6083,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z6977,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7171,(R u65 Z62 65)⟩,⟨Z965,(R Z4464 u124 124),Z7767,Z965⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5370,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2782 102),Z6430,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,(R Z7296 u94 94),(R u15 Z308 15)⟩,⟨Z1141,Z4726,Z1141,Z1141⟩,⟨(R u42 Z2148 42),(R (R Z5575 u90 90) u124 124),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u42 Z2979 42),Z6695,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u76 Z600 76),Z4158,(R (R Z7507 u24 24) u88 88),(R u76 Z600 76)⟩,⟨Z1371,Z5062,Z1371,Z1371⟩,⟨Z2358,Z5836,Z2358,Z2358⟩,⟨Z3200,(R Z6834 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z4310,Z7631,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5229 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6135,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7028,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R Z996 u24 24),(R Z4508 u124 124),Z7808,(R Z996 u24 24)⟩,⟨(R u102 Z1969 102),(R Z5413 u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2811 63),(R Z6512 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3926,(R Z7343 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1242,Z4771,Z1242,Z1242⟩,⟨Z2217,Z5640,Z2217,Z2217⟩,⟨(R u63 Z3037 63),Z6728,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4194,(R (R Z7527 u24 24) u88 88),(R u76 Z616 76)⟩,⟨Z1405,Z5087,Z1405,Z1405⟩,⟨(R Z2397 u106 106),Z5955,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3233 63),Z6880,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4358,Z7674,(R u79 Z754 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5260,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),(R Z6211 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7062,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3758,(R (R Z7227 u82 82) u94 94),(R u65 Z221 65)⟩,⟨Z1052,Z4632,Z7845,Z1052⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5462 u124 124),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2859,Z6568,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z4000,(R (R Z7399 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1292,Z4798,Z1292,Z1292⟩,⟨Z2248,Z5701,Z2248,Z2248⟩,⟨Z3094,Z6767,Z3094,Z3094⟩⟩,⟨⟨Z669,Z4240,(R (R Z7552 u24 24) u88 88),Z669⟩,⟨Z1470,Z5134,Z1470,Z1470⟩,⟨(R u104 Z2497 104),Z6007,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3254 127),Z6920,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4398 u90 90),(R Z7701 u94 94),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,(R Z5310 u124 124),Z1765,Z1765⟩,⟨(R Z2695 u124 124),Z6334,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3524,Z7098,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7112,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4408 u90 90),(R Z7722 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),Z5323,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7236 u82 82),(R u65 Z233 65)⟩,⟨Z1063,Z4646,Z7852,Z1063⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5510 u90 90),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6587,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z4018,(R (R Z7406 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1297,(R Z4818 u90 90),Z1297,Z1297⟩,⟨(R u36 Z2259 36),(R Z5730 u124 124),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3125 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z689,(R Z4247 u124 124),(R (R Z7557 u24 24) u88 88),Z689⟩,⟨Z1493,Z5147,Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z6030,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3598,Z7144,Z35⟩,⟨Z938,Z4428,Z7747,Z938⟩,⟨(R Z1892 u38 38),Z5349,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,(R (R Z6388 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z285,Z3830,(R Z7279 u82 82),Z285⟩,⟨Z1096,(R Z4704 u124 124),Z1096,Z1096⟩,⟨(R u42 Z2137 42),(R Z5539 u90 90),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2952 113),Z6668,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4128,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1341,Z4898,Z1341,Z1341⟩,⟨Z2342,(R Z5752 u124 124),Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6809,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4284,Z7591,(R Z718 u94 94)⟩,⟨Z1511,Z5205,Z1511,Z1511⟩,⟨(R u113 Z2538 113),(R Z6103 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),(R Z6988 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R Z7178 u82 82),(R u65 Z70 65)⟩,⟨Z972,Z4482,Z7784,Z972⟩,⟨(R u102 Z1957 102),Z5394,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),Z6446,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R (R Z7315 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1155,Z4752,Z1155,Z1155⟩,⟨(R u42 Z2153 42),(R Z5580 u90 90),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6710,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4172,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u76 Z605 76)⟩,⟨Z1389,Z5072,Z1389,Z1389⟩,⟨(R Z2372 u38 38),Z5859,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3214,Z6844,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),Z4320,Z7643,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5234 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z6155,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7035,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3708,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u36 Z160 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4534,Z7816,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1990,(R Z5418 u90 90),Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6535,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3970,(R Z7352 u94 94),(R u104 Z386 104)⟩,⟨Z1274,(R Z4782 u124 124),Z1274,Z1274⟩,⟨Z2229,Z5657,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6748 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4200 u90 90),(R (R Z7533 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1425,(R Z5107 u90 90),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5974 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z6898,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4368,Z7682,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5289,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R Z6223 u82 82),Z2652,Z2652⟩,⟨Z3491,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R Z7118 u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4412 u90 90),(R Z7727 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1821 36),(R Z5328 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3769,(R (R Z7245 u82 82) u94 94),Z244⟩,⟨Z1074,Z4680,Z1074,Z1074⟩,⟨(R u42 Z2089 42),(R Z5520 u90 90),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u104 Z2891 104),Z6611,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z465,Z4032,(R (R Z7410 u24 24) u88 88),Z465⟩,⟨Z1301,(R (R Z4824 u90 90) u124 124),Z1301,Z1301⟩,⟨Z2300,Z5740,Z2300,Z2300⟩,⟨(R u63 Z3136 63),Z6790,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z693,Z4254,(R (R Z7561 u24 24) u88 88),Z693⟩,⟨(R Z1497 u94 94),Z5183,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7160,(R u1 Z39 1)⟩,⟨Z950,Z4450,Z7758,Z950⟩,⟨Z1897,Z5359,Z1897,Z1897⟩,⟨Z2768,(R (R Z6395 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z289 102),Z3854,(R Z7285 u82 82),(R u102 Z289 102)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4712,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u42 Z2141 42),(R Z5561 u90 90),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2958 113),Z6675,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4136 u90 90),(R (R Z7498 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1357,Z4902,Z1357,Z1357⟩,⟨Z2347,(R Z5826 u124 124),Z2347,Z2347⟩,⟨Z3185,Z6817,Z3185,Z3185⟩⟩,⟨⟨(R Z722 u94 94),Z4296,Z7602,(R Z722 u94 94)⟩,⟨Z1515,Z5211,Z1515,Z1515⟩,⟨(R u49 Z2543 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u124 124),Z6995,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z104 1)⟩,⟨Z979,Z4494,Z7790,Z979⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5405,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2796 102),Z6479,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R (R Z7319 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z4756,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2159 42),(R (R Z5584 u90 90) u124 124),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z6717 u24 24) u88 88),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z609 76),Z4180,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u76 Z609 76)⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨(R u102 Z2382 102),Z5865,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,Z6855,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z746 79),Z4328,Z7649,(R u79 Z746 79)⟩,⟨(R Z1627 u24 24),Z5244,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6166,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7043 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3719,(R (R Z7216 u82 82) u94 94),(R u76 Z181 76)⟩,⟨(R Z1021 u88 88),Z4544,Z7836,(R Z1021 u88 88)⟩,⟨(R u104 Z2006 104),(R Z5428 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6548,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3984,Z7361,(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),Z4788,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,(R Z5661 u124 124),Z2240,Z2240⟩,⟨Z3084,(R Z6754 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z647 79),Z4208,(R (R Z7537 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5112 u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2454,Z5983,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4376 u90 90),(R Z7688 u94 94),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5301 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2664 36),Z6275,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3498,(R (R Z7090 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7128,(R u65 Z26 65)⟩,⟨Z886,(R (R Z4416 u90 90) u124 124),(R Z7731 u94 94),Z886⟩,⟨(R u36 Z1828 36),(R Z5335 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2727 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3813,(R Z7253 u82 82),(R Z271 u38 38)⟩,⟨Z1082,Z4690,Z1082,Z1082⟩,⟨Z2122,(R Z5528 u90 90),Z2122,Z2122⟩,⟨(R u104 Z2902 104),Z6624,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4044 u124 124),(R Z7443 u94 94),(R u76 Z486 76)⟩,⟨Z1305,Z4855,Z1305,Z1305⟩,⟨Z2318,Z5744,Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z697,(R Z4260 u90 90),(R (R Z7565 u24 24) u88 88),Z697⟩,⟨Z1503,(R Z5192 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6062,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7166,(R u1 Z43 1)⟩,⟨Z961,Z4458,Z7763,Z961⟩,⟨(R u102 Z1905 102),Z5367,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),Z6411,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3861,(R Z7290 u82 82),(R u102 Z293 102)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4720,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u42 Z2145 42),(R Z5572 u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2969,Z6685,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z594 76),Z4144,(R (R Z7503 u24 24) u88 88),(R u76 Z594 76)⟩,⟨Z1364,(R Z5059 u90 90),Z1364,Z1364⟩,⟨Z2352,(R Z5833 u124 124),Z2352,Z2352⟩,⟨Z3197,Z6826,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4304,Z7626,(R u15 Z728 15)⟩,⟨Z1519,(R Z5223 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2547 49),(R Z6127 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7006,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z986,Z4502,Z7796,Z986⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5409,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2801,(R Z6495 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z353,Z3885,Z7333,Z353⟩,⟨Z1181,Z4767,Z1181,Z1181⟩,⟨Z2211,Z5605,Z2211,Z2211⟩,⟨(R u63 Z3025 63),Z6722,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4188,(R (R Z7523 u24 24) u88 88),(R u76 Z613 76)⟩,⟨Z1399,Z5084,Z1399,Z1399⟩,⟨(R u102 Z2389 102),(R Z5871 u124 124),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3228 u94 94),Z6875,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4352,Z7664,(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),Z5254,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6186 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7052 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,(R Z7223 u82 82),(R u1 Z200 1)⟩,⟨Z1046,Z4552,Z7842,Z1046⟩,⟨Z2029,(R Z5441 u124 124),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6555,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3994 u90 90),Z7393,(R u1 Z426 1)⟩,⟨Z1289,Z4795,Z1289,Z1289⟩,⟨(R u42 (R u36 Z2244 36) 42),Z5686,(R u42 (R u36 Z2244 36) 42),(R u42 (R u36 Z2244 36) 42)⟩,⟨Z3091,(R Z6761 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),Z4234,(R (R Z7542 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1465,(R Z5125 u124 124),Z1465,Z1465⟩,⟨(R Z2478 u40 40),Z5995,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R Z6914 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4380 u90 90),(R Z7694 u94 94),(R u79 Z788 79)⟩,⟨Z1712,Z5307,Z1712,Z1712⟩,⟨Z2680,Z6311,Z2680,Z2680⟩,⟨Z3514,(R (R Z7094 u24 24) u88 88),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,Z7133,(R u65 Z30 65)⟩,⟨Z917,(R Z4420 u90 90),Z7738,Z917⟩,⟨(R u36 Z1838 36),(R Z5339 u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2739 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3826,(R Z7260 u82 82),(R u102 Z277 102)⟩,⟨Z1086,Z4698,Z1086,Z1086⟩,⟨(R Z2131 u106 106),(R Z5534 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),Z6659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4124,Z7479,(R u15 Z524 15)⟩,⟨Z1309,Z4879,Z1309,Z1309⟩,⟨Z2328,(R Z5748 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4268,(R Z7582 u94 94),Z708⟩,⟨Z1507,Z5197,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6087,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z6979,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R Z7173 u82 82),(R u65 Z63 65)⟩,⟨Z966,Z4466,Z7768,Z966⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5371 u124 124),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2787 102),Z6431,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z7305,(R u15 Z309 15)⟩,⟨Z1142,Z4728,Z1142,Z1142⟩,⟨(R u42 Z2149 42),(R Z5576 u90 90),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u42 Z2981 42),Z6697,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u76 Z601 76),Z4160,(R (R Z7508 u24 24) u88 88),(R u76 Z601 76)⟩,⟨Z1375,Z5068,Z1375,Z1375⟩,⟨(R u42 Z2360 42),(R Z5837 u124 124),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3201,(R Z6835 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),Z4312,(R Z7638 u94 94),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5230 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6139,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7030,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z1004,Z4510,Z7809,Z1004⟩,⟨(R u102 Z1970 102),Z5414,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2814 63),(R Z6515 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3930,(R Z7345 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1248,Z4772,Z1248,Z1248⟩,⟨Z2218,(R Z5648 u124 124),Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z6731 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4196,(R (R Z7528 u24 24) u88 88),(R u76 Z617 76)⟩,⟨Z1407,(R Z5088 u90 90),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5959,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6881,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4360,Z7677,(R u79 Z755 79)⟩,⟨(R Z1655 u94 94),Z5264,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6212 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7065,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3759,(R Z7228 u82 82),(R u65 Z225 65)⟩,⟨Z1053,Z4634,Z7847,Z1053⟩,⟨(R u104 Z2064 104),Z5463,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2860,Z6571,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z4002,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z441 65)⟩,⟨Z1293,(R Z4799 u90 90),Z1293,Z1293⟩,⟨(R u36 Z2250 36),Z5704,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3095,(R Z6768 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z671,Z4242,(R (R Z7553 u24 24) u88 88),Z671⟩,⟨Z1471,Z5137,Z1471,Z1471⟩,⟨(R u104 Z2498 104),Z6011,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3255 127),Z6929,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4400 u90 90),(R Z7702 u94 94),(R u79 Z792 79)⟩,⟨(R u36 Z1770 36),Z5311,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2696 u100 100),Z6342,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3525,Z7102,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38060 ok38060)
