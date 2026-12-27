import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 319523) (lf 1080976068271767592) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 1004418177033715754) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676543674628493180980) (lf 120959433146436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187977) (lf 1080962877555081268) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 6789068426640514777096) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056887) (lf 7231952437086679138354) (lf 1056887) (lf 1056887))) (node (node (lf 1204243) (lf 702640709391581200) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 981896874993303628) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 8560036924712169029644) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 909834884116725828) (lf 3375389) (lf 3375389))) (node (node (lf 14698127515) (lf 819740902141902876) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 882782499154460684) (lf 614467) (lf 614467)) (node (lf 1126030764498567338) (lf 81371108868116) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127))) (node (node (node (lf 1204359) (lf 864780749122306076) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 819754091852234796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 909834883244310596) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 14093533264) (lf 16577781943) (lf 16577781943))) (node (node (lf 24740957921293) (lf 927848738104918074) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 981883680853770292) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 115457848393736) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 8560172056890246201400) (lf 2056415) (lf 2056415))) (node (node (lf 46732801187861) (lf 98965710602256) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 131955220676686) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 8117450174931155845132) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 990902974870585418) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663780156267462668) (lf 981870486714220572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026932878448541828) (lf 1004411578487455764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449731119) (lf 120957419880486) (lf 7449731119) (lf 7449731119)) (lf 3539287))) (node (node (node (lf 10000343173) (lf 327715) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 12482723884) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717199) (lf 1004423676739420234) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255135803) (lf 765703200144965670) (lf 8255135803) (lf 8255135803))) (node (node (lf 702640716170477700) (lf 1080976073842098252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025301) (lf 12214796342) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 74772159889416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 9003002001051137835064) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237139) (lf 9664380944) (lf 1237139) (lf 1237139)) (node (lf 68723570860077) (lf 16107110512) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 101165002326036) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 9003002015344788996178) (lf 3506487) (lf 3506487))) (node (node (lf 270359) (lf 119852807585832) (lf 270359) (lf 270359)) (node (lf 1613961) (lf 14966734898) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242088) (lf 11945869362) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 131954482479148) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 14630469676) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 1044956066809110620) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329366077) (lf 1044926379995037734) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222791) (lf 1335382) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 918839885153534016) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733389981) (lf 91268860657676) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293449) (lf 7248412732) (lf 3293449) (lf 3293449))) (node (node (lf 1515669) (lf 810733698323677212) (lf 1515669) (lf 1515669)) (node (lf 1581247) (lf 891787499385962504) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 828743700665794580) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661)) (node (node (lf 1826971) (lf 12214255656) (lf 1826971) (lf 1826971)) (node (lf 120410282221707) (lf 778320) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 127555697705016) (lf 16846332147) (lf 16846332147)) (lf 3277173)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 688168) (lf 1400995) (lf 1400995)) (node (lf 51132727140421) (lf 1004411580903374904) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135041812513980596) (lf 13288210502) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5033517067) (lf 864791194952532022) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319406406267060242) (lf 9298023803242437673012) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135158293) (lf 8117233999950018412552) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007727) (lf 945853783786258482) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 85771570872336) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 8855419052257054507084) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 828739302619283468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1098986069003206724) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 102265050841116) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 990868890211549196) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 9003001981259928535060) (lf 68727060930605) (lf 68727060930605)) (lf 3260753))) (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 98961684070444) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 990899676537126980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926621122665) (lf 16375513168) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 80999653353768227677749252) (lf 1080966176089964602) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538661834773) (lf 12080578612) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 134149546344456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 909828285167910968) (lf 2023615) (lf 2023615))) (node (node (lf 10182981059645083369476) (lf 105562780467216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004372998078634) (lf 704596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 8117477196528920117260) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 990902975944425546) (lf 3457327) (lf 3457327))) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736546106338197510) (lf 1004418175557320724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 101166478721066) (lf 16175194287) (lf 16175194287)) (lf 3473755))) (node (node (node (lf 13221666949) (lf 138549404860456) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 105561169854508) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 1099000918181838922) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980598971) (lf 7231952430489609371686) (lf 16980598971) (lf 16980598971))) (node (node (lf 918820095354028164) (lf 113262784593998) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134152566751380) (lf 105565599039546) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398294557) (lf 7748515291257270468616) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 909834881834975292) (lf 3187075) (lf 3187075))) (node (node (lf 12282159239) (lf 9664659472) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 1826879) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 9932767252) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1044956067077619804) (lf 3375425) (lf 3375425))) (node (node (lf 221199) (lf 138546786959400) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 778300) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188991568) (lf 11946033202) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3178861))) (node (node (node (lf 1122313) (lf 138551552344108) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 138546787581996) (lf 131403384971431) (lf 131403384971431)) (node (lf 63227757748243) (lf 1099000919389798492) (lf 63227757748243) (lf 63227757748243)) (node (lf 114852675792889672658419772) (lf 7231952432688632627242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1187857) (lf 14631329882) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 1135012667535818816) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510666272924) (lf 9395732492) (lf 121510666272924) (lf 121510666272924)) (node (lf 3244301) (lf 115455969345596) (lf 3244301) (lf 3244301))) (node (node (lf 1515657) (lf 85767544471580) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 945830694914506760) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 9002839851673342902292) (lf 131957033582820) (lf 131957033582820)) (lf 3260743)) (node (node (lf 1564815) (lf 918836583665713192) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 14966997074) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 13288128572) (lf 16577880243) (lf 16577880243)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 10939924496) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 107758515421244) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554908639412) (lf 13288439878) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 9298077846437966217268) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 93467615510536) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138689183988937637950) (lf 990893079265771576) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161191059) (lf 918813493921382416) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1135019264605880396) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 882782497342455820) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 8560280149878373056580) (lf 3490079) (lf 3490079))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128261) (lf 12819005460) (lf 46734412128261) (lf 46734412128261)) (node (lf 110016824881924623630630956) (lf 97867675353126) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3227987))) (node (node (node (lf 1089541) (lf 10939105320) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 837769590141796396) (lf 1400875) (lf 1400875)) (node (lf 120960037978252) (lf 1099000917779185732) (lf 120960037978252) (lf 120960037978252)) (node (lf 13872528070710259515448) (lf 134154512400466) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 81000834017453136398098436) (lf 1135014320964337722) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325524332597) (lf 7527136373262611120182) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 828737102253850632) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 990893079265935416) (lf 2105473) (lf 2105473))) (node (node (lf 12147925139) (lf 9298077826646756917264) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026805) (lf 983124) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 76973062357004) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 1098989367538319434) (lf 3326259) (lf 3326259))) (node (node (lf 121506572181645) (lf 95660598984744) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 81371108990996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 111062083518506) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 4764803079) (lf 102265520603180) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 112158239719468) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 134155384815696) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250171) (lf 9002839861568947552294) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301739535) (lf 1080977167783411747) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 12482936890) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556749) (lf 1044909887589253128) (lf 68725718556749) (lf 68725718556749)) (node (lf 3285391) (lf 1044942872669356092) (lf 3285391) (lf 3285391))) (node (node (lf 12416376969) (lf 819740897712603164) (lf 12416376969) (lf 12416376969)) (node (lf 33538661785629) (lf 630578720997998600) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 9932996628) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 1319067) (lf 864790088797028392) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 14966882372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 134152364916786) (lf 1990771) (lf 1990771)) (lf 3342701))) (node (node (node (lf 9740061023700435124228) (lf 819754099167117364) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174817455) (lf 11677630510) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020455122562727954) (lf 76974940848136) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141304224719069) (lf 990885382684377130) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10035172900632860393480) (lf 16107724912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 12885884992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 9395896332) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 127550597431356) (lf 3408145) (lf 3408145))) (node (node (lf 1946378251) (lf 7084360458003596869660) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601568) (lf 1044909887320743944) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 81371108704276) (lf 7315742763) (lf 7315742763)) (lf 3195211)) (node (node (lf 4362346525) (lf 1135009369000722472) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 15571083368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 14764703804) (lf 2007157) (lf 2007157)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 810737553593761820) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 1135039055815114792) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 7248535612) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 120959835799626) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 1135007172595253302) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 981883680853753908) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 47834326425623) (lf 107761266884616) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105567) (lf 7453367412465659838520) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 918813493921415184) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 13825130574) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 76973062193164) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 8117513257211776352326) (lf 3326247) (lf 3326247))) (node (node (lf 51131384569869) (lf 9298077833243826683932) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 1004400583371014164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623227781164) (lf 108862791794726) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 105564055535656) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 12214255660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 1044943972181205062) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056315) (lf 15570141288) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720901) (lf 112163272949836) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716799950966136852) (lf 100061330178102) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029675210) (lf 8117396129536604045320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 945857084065988664) (lf 8658034801) (lf 8658034801))) (node (node (lf 12147925125) (lf 113259361976336) (lf 12147925125) (lf 12147925125)) (node (lf 33539064504365) (lf 983126) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 1098955282677858316) (lf 15638241477) (lf 15638241477)) (node (lf 3506485) (lf 1044956066809086032) (lf 3506485) (lf 3506485))) (node (node (lf 990879889489084556) (lf 105557411594280) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1908935) (lf 14966636582) (lf 1908935) (lf 1908935)) (node (lf 62129856946281) (lf 127554758180906) (lf 62129856946281) (lf 62129856946281)) (lf 3195235))) (node (node (node (lf 10134560903) (lf 113262784528428) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 688172) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 115455969452114) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 68727732019261) (lf 7748515307749944885286) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745239183) (lf 1597524) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 131953878499386) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492372788973043788) (lf 7231790286609372577804) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3350935) (lf 990902974870536252) (lf 3350935) (lf 3350935))) (node (node (lf 12416458901) (lf 85767544438812) (lf 12416458901) (lf 12416458901)) (node (lf 532543) (lf 9127583752) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 7748380189865518874644) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 1826977) (lf 1080962874132037672) (lf 1826977) (lf 1826977)) (node (lf 120410416455883) (lf 13556768842) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332435) (lf 111063023042616) (lf 8255332435) (lf 8255332435)) (lf 3482023))) (node (node (node (lf 9731907719) (lf 107214463991860) (lf 9731907719) (lf 9731907719)) (node (lf 16107700398) (lf 100067638165556) (lf 16107700398) (lf 16107700398)) (node (lf 133055068520594) (lf 8117197971152999383048) (lf 133055068520594) (lf 133055068520594)) (node (lf 140754468946140) (lf 9002956957358282653738) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9731956877) (lf 16913031292) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 13690896460) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 9396125708) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 909834882237677636) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 8855247889082935050268) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 666609717040283660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787)) (lf 3440973)) (node (node (lf 12953329821) (lf 105561169854504) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162635) (lf 16376127604) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528305913909) (lf 108864805060676) (lf 66528305913909) (lf 66528305913909)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 352291) (lf 112158239719464) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 882803389875388466) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104664576181) (lf 127556503011396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1138699) (lf 1135006073083625524) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 7527136372163099492404) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 666607515668217864) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056879) (lf 97861904072754) (lf 1056879) (lf 1056879))) (node (node (lf 1543675923) (lf 6641530507245635469328) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 13690912844) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 765688907835981836) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 9002920942854914785348) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 7084387479601361141788) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1004410478438940684) (lf 680003) (lf 680003)) (node (lf 62129722712109) (lf 1098959680724140052) (lf 62129722712109) (lf 62129722712109)) (lf 3178833))) (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 837768490630152236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 1004413780731969604) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805928259766) (lf 14764703824) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 42333143965709) (lf 981891933633462330) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286643) (lf 12080300084) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 120955406614536) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 882806689282687032) (lf 2056383) (lf 2056383))) (node (node (lf 10182836931262867980292) (lf 100065222246416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 13825409102) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 882782500026875916) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 111057922818122) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736230924) (lf 10469670940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 909808494965243924) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 127554489745446) (lf 16175194347) (lf 16175194347)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 1335336) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 918839882200645676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 1044946171204460618) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599027) (lf 6789203551122010554406) (lf 16980599027) (lf 16980599027))) (node (node (lf 7526974222789667537028) (lf 112163273244748) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101167217918100) (lf 138550679928886) (lf 101167217918100) (lf 101167217918100)) (node (lf 1810525) (lf 945830694041911304) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 1044936275868319800) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237127) (lf 119856431841296) (lf 1237127) (lf 1237127)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 9932603412) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 1044950569519480914) (lf 3326265) (lf 3326265))) (node (node (lf 270351) (lf 360488) (lf 270351) (lf 270351)) (node (lf 15637979273) (lf 12819300408) (lf 15637979273) (lf 15637979273)) (node (lf 13577312605488510992464) (lf 107764085456946) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3228009))) (node (node (node (lf 13355901063) (lf 10939727916) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 16107044908) (lf 16040452267) (lf 16040452267)) (node (lf 63227757764691) (lf 120953527591004) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329235005) (lf 9002956955159259398182) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706439) (lf 1597526) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 9298077853035035983936) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 93467883945996) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 134148203872316) (lf 3326217) (lf 3326217))) (node (node (lf 12416458889) (lf 837755296490553372) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 909801897895477256) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 7748461254658811691028) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162439)) (node (node (lf 1237135) (lf 100063611633704) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 1826896) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662547) (lf 12348915768) (lf 16443662547) (lf 16443662547)) (lf 3309941)))) (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 8053751848) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 1004413779926663224) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554908754100) (lf 115462009143366) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 80396297311661228071944203) (lf 918841538581725238) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 102816619602099) (lf 918833285667848244) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 666607518889443336) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007711) (lf 9003001997752602951730) (lf 1007711) (lf 1007711))) (node (node (lf 10134659219) (lf 702640714760290320) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616424) (lf 131955086458956) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1892581) (lf 8117396131735627300876) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8117513256112264724548) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 1044912086343999500) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 1044916484659019796) (lf 62129722466349) (lf 62129722466349)) (lf 3293521))) (node (node (node (lf 1597579) (lf 1080953531236483100) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 12080021548) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 1044942872669577284) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306077753) (lf 120960372670546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000833945388945089052676) (lf 1080971125435793466) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524299827) (lf 138550545711156) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 6789149491433807593480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 8117477220718175928376) (lf 1958111) (lf 1958111))) (node (node (lf 83418980840616371454885892) (lf 112159850332176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078618) (lf 14630469716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 909804097791148044) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 9003002010946742485066) (lf 3506479) (lf 3506479))) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 990873288258060308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 11408998442) (lf 16040943823) (lf 16040943823)) (lf 3490139))) (node (node (node (lf 882786900221427845) (lf 98966985670700) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8633913991695749628042) (lf 1135012667535654956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 122609640030288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 828753596270444582) (lf 16846315739) (lf 16846315739))) (node (node (lf 918820095555379332) (lf 981897981551394894) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134152768102548) (lf 9298023806540972556346) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718605901) (lf 9002893888271801679880) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195139) (lf 107757508788284) (lf 3195139) (lf 3195139))) (node (node (lf 10134659209) (lf 138548129792016) (lf 10134659209) (lf 10134659209)) (node (lf 35738221912093) (lf 107764958093380) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 115458653700116) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 9003056064037875679324) (lf 3408193) (lf 3408193))) (node (node (lf 778267) (lf 11677319208) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 1826876) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194345) (lf 115460666966066) (lf 16175194345) (lf 16175194345)) (lf 3195245))) (node (node (node (lf 22541129293831) (lf 878300895061114926) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971407) (lf 810743596075876398) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026183699) (lf 127550597431391) (lf 63228026183699) (lf 63228026183699)) (node (lf 114852675792889672658288700) (lf 8117396148228301717546) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9346855575561) (lf 1080983770423492698) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 12885606464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 107761535320076) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293453) (lf 1098993765584617532) (lf 3293453) (lf 3293453))) (node (node (lf 828750302433935496) (lf 10469343260) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806208975238779568160) (lf 1004418174752014344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 81369229656084) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 1826959) (lf 102260219002920) (lf 1826959) (lf 1826959)) (node (lf 8043708269824413548682) (lf 14764728412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 13556596796) (lf 16846315731) (lf 16846315731)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 16107044904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 122609103093820) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 134153707094086) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 927840484922605620) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544308438262509879316) (lf 97865662087176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105595) (lf 1044936275599523896) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 79170474672144) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 981897974504915022) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 76971183144972) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 990899677409542212) (lf 3522847) (lf 3522847))) (node (node (lf 33537050976269) (lf 864776898415689756) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565911115702338) (lf 9932890132) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 110016382146554406048989228) (lf 101166210285606) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277139))) (node (node (node (lf 872488965) (lf 98966985670696) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 864791188308672556) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1004413780866187334) (lf 1695823) (lf 1695823)) (node (lf 13872496543863466164280) (lf 127558113624156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 7231952413996934955016) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067577) (lf 1044936275599687736) (lf 8658067577) (lf 8658067577))) (node (node (lf 99516339626131) (lf 927820693713305616) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026797) (lf 16912449620) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 9002956940865608237068) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 990907372917112912) (lf 3391797) (lf 3391797))) (node (node (lf 720662262378037388) (lf 98959536521256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630405) (lf 122605479493652) (lf 1630405) (lf 1630405)) (node (lf 16040714415) (lf 11409162282) (lf 16040714415) (lf 16040714415)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 105564055535660) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723149) (lf 1135019264605519916) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843418129) (lf 990907373118521426) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846119099) (lf 891803990382575654) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 1080977173353726030) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 1135009369000935482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995575837) (lf 81373255860236) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293443) (lf 107759387836476) (lf 3293443) (lf 3293443))) (node (node (lf 1237129) (lf 837755296490520604) (lf 1237129) (lf 1237129)) (node (lf 68723570810925) (lf 1004379691844468744) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781959) (lf 134150351650836) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 1319063) (lf 918833285130780712) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 13288333382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 12348522552) (lf 7852679251) (lf 7852679251)) (lf 3285391))) (node (node (node (lf 1188972292462395396) (lf 878301994975412276) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16174669969) (lf 11677646894) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 6124949611188743929864) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153060609606975708) (lf 8560172049193664806954) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389073414974177288) (lf 1335416) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 115458116829196) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 1099005860212703292) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 7527082315773431414812) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 74774039224328) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 1098959680723976212) (lf 7449960523) (lf 7449960523)) (lf 3244363)) (node (node (lf 4362346513) (lf 918839882200645672) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 1564780) (lf 1679437) (lf 1679437)) (node (lf 66528306159701) (lf 15570108476) (lf 66528306159701) (lf 66528306159701)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 819744752848519196) (lf 1335429) (lf 1335429)) (node (lf 127005875298439) (lf 138546787581992) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 14966161468) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896983) (lf 127556905664586) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624369291) (lf 864793393975787578) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 12080283700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672326) (lf 108860778528776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105535) (lf 882806687403638840) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 9664036880) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1080977167783477326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 7453367388276404027404) (lf 1892515) (lf 1892515)) (node (lf 3522857) (lf 9002956972751445442630) (lf 3522857) (lf 3522857))) (node (node (lf 85835946946058649289785356) (lf 8043708243428550230044) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943859833552900) (lf 882786897200971796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 111061815083046) (lf 1957999) (lf 1957999)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 112163272884264) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 100063611633708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 1099000917913403462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615707) (lf 134155988795496) (lf 8389615707) (lf 8389615707))) (node (node (lf 112709673787525) (lf 981896882039767116) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 12214501430) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 8560117987306438590472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 9002956965054864048184) (lf 8658034753) (lf 8658034753))) (node (node (lf 810733704834072708) (lf 8855364976076177129488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504349) (lf 16912449622) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 120953527566416) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 112155286667304) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630345) (lf 12819185706) (lf 1630345) (lf 1630345)) (node (lf 62129856946257) (lf 11409391658) (lf 62129856946257) (lf 62129856946257)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1335340) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 8053751852) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271052884099088) (lf 122609640243282) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926889558125) (lf 8117450189224807006246) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 13087211604) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 12483231802) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788972978204) (lf 666609716033650700) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3178761) (lf 115454224498748) (lf 3178761) (lf 3178761))) (node (node (lf 1319061) (lf 10469310492) (lf 1319061) (lf 1319061)) (node (lf 516155) (lf 14966390792) (lf 516155) (lf 516155)) (node (lf 62129454243881) (lf 9002758786880050085908) (lf 62129454243881) (lf 62129454243881)) (lf 3227973)) (node (node (lf 1269911) (lf 1135006070465789992) (lf 1269911) (lf 1269911)) (node (lf 129206509478091) (lf 14966931530) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255332403) (lf 12348686392) (lf 8255332403) (lf 8255332403)) (lf 3506545))) (node (node (node (lf 1122439) (lf 981883680853491747) (lf 1122439) (lf 1122439)) (node (lf 16107552912) (lf 7084387492795500675124) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 8559919828922833928200) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105000128732) (lf 9003001993354556440618) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 9731940489) (lf 1135039058432458864) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 1080976068271833164) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 134149814779916) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 7748542345840383574084) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 9297969746852769595420) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 12818939916) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 7748542319452104507412) (lf 16846250187) (lf 16846250187)) (lf 3490125)) (node (node (lf 1319057) (lf 1135012667535654952) (lf 1319057) (lf 1319057)) (node (lf 44535388921869) (lf 16375513183) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727329169461) (lf 111063828348996) (lf 68727329169461) (lf 68727329169461)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 417827) (lf 1135019264605519912) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 122607492530226) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104664461493) (lf 13154222148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2885787659) (lf 1135014320561684532) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 864790090139303988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 7231790284410349322248) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056863) (lf 1044932977064640562) (lf 1056863) (lf 1056863))) (node (node (lf 3422724115) (lf 702640712344371216) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 1080976068271849548) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 7231952416195958210572) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 990899676335702084) (lf 3440925) (lf 3440925))) (node (node (lf 14698111123) (lf 7527109337371195686940) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 891789698409218060) (lf 1614019) (lf 1614019)) (node (lf 62129722662957) (lf 8117513229723985657876) (lf 62129722662957) (lf 62129722662957)) (lf 3211601))) (node (node (node (lf 1597575) (lf 981891931620196380) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 864790088797028396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 945863680263340100) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528440393833) (lf 15570108496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 42334217707533) (lf 12483584058) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 127552476479496) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 9002893914660080746552) (lf 2023663) (lf 2023663))) (node (node (lf 10182981046450943836164) (lf 7527136352371890192400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260044443) (lf 138552290541646) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 9002893890470824935436) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 8117513259410799607882) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 1134992876326518812) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 1004413777510744084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 11140956198) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 1597480) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 105558753935404) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 111057922941002) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599019) (lf 801731997163995174) (lf 16980599019) (lf 16980599019))) (node (node (lf 918813498284261508) (lf 1135019264605519907) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134152768102578) (lf 7527136375461634375738) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398294605) (lf 990866690986704904) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304157569216) (lf 9003056044246666379320) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1499287) (lf 8855419019271705673744) (lf 1499287) (lf 1499287)) (node (lf 35738221977645) (lf 16912449656) (lf 35738221977645) (lf 35738221977645)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 9003056058540317540434) (lf 3359035) (lf 3359035))) (node (node (lf 778273) (lf 131948911886376) (lf 778273) (lf 778273)) (node (lf 1908873) (lf 14966784056) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242064) (lf 108863597101106) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 13087211564) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 983084) (lf 11745419407) (lf 11745419407)) (node (lf 63228026200147) (lf 122610311331932) (lf 63228026200147) (lf 63228026200147)) (node (lf 68726792364093) (lf 9003001991155533185062) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892968591) (lf 138551552344150) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 113262583201856) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 97865930522636) (lf 139103053652125) (lf 139103053652125)) (node (lf 3457291) (lf 990907372917112892) (lf 3457291) (lf 3457291))) (node (node (lf 1319049) (lf 864776894657429532) (lf 1319049) (lf 1319049)) (node (lf 1564855) (lf 1004413776705437704) (lf 1564855) (lf 1564855)) (node (lf 16175145191) (lf 8117396136133673811988) (lf 16175145191) (lf 16175145191)) (lf 3211591)) (node (node (lf 1564823) (lf 1135007169977434152) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 14094426194) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 134152767569976) (lf 16443662515) (lf 16443662515)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 138546787287080) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 122607895183416) (lf 44535388872717) (lf 44535388872717)) (node (lf 134706416615604) (lf 120959567364166) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9597722763) (lf 100066497577014) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 112162266251316) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 9002677715489687502856) (lf 51132995510293) (lf 51132995510293)) (node (lf 974959) (lf 1044932977333436466) (lf 974959) (lf 974959))) (node (node (lf 10403094675) (lf 79167790317584) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 13691191372) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 8560117989505461846028) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 8560235113882099269700) (lf 3440927) (lf 3440927))) (node (node (lf 8043618171440365453450) (lf 7527136358968959959068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 76973062479884) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 9003056024455457079316) (lf 68726792233005) (lf 68726792233005)) (lf 3342673))) (node (node (node (lf 1597587) (lf 1134996726765027356) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 1080962874132037676) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960038027404) (lf 107759388057668) (lf 120960038027404) (lf 120960038027404)) (node (lf 13872528070710259515496) (lf 127557442535506) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 81000834017446539126980612) (lf 102265521111098) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 9298239976024551850036) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 747672312182259720) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 909828287046959160) (lf 1958079) (lf 1958079))) (node (node (lf 10182981059645553156100) (lf 8855355968876922372112) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126004372998013082) (lf 119854821228628) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 9002920912068589207564) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 1044946171472969802) (lf 3162419) (lf 3162419))) (node (node (lf 121506840682645) (lf 10469965852) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503843527) (lf 1004423673115541524) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 107763548586026) (lf 16040943791) (lf 16040943791)) (lf 3539291))) (node (node (node (lf 1105927) (lf 107214463729708) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 13690830892) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 122610311200848) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315707) (lf 8117396146029278461990) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 918836584202731578) (lf 1499191) (lf 1499191)) (node (lf 51133398229021) (lf 1098953083654373384) (lf 51133398229021) (lf 51133398229021)) (node (lf 3219847) (lf 945863679390810172) (lf 3219847) (lf 3219847))) (node (node (lf 12416376981) (lf 85764860084252) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311917) (lf 120959097626716) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 120956211920916) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 1099005860212736104) (lf 3440961) (lf 3440961))) (node (node (lf 188431) (lf 819754091852234792) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 13154902084) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 127555295051826) (lf 17248952553) (lf 17248952553)) (lf 3244397))) (node (node (node (lf 22541129293829) (lf 11678277678) (lf 22541129293829) (lf 22541129293829)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 134155384815724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 114852675792889672121417788) (lf 8560118005998136262698) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143082815497) (lf 1135026965952036954) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 119859653066816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 108861046964236) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326221) (lf 120953527566396) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1134992876326191132) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 990866691188293640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 990873288056471572) (lf 8255283307) (lf 8255283307)) (lf 3342663)) (node (node (lf 8191210140627507527822) (lf 981886979388424232) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 14967079004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 655420) (lf 16846315699) (lf 16846315699)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 89620666974236) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 983080) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 14965932092) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147507) (lf 13556645962) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 1080963977066709046) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 113261777895476) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509764628) (lf 101164197019656) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105591) (lf 101162318004280) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 9664004112) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 13825114190) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925351) (lf 945832893065166860) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 9003002007648207601732) (lf 3162407) (lf 3162407))) (node (node (lf 51129237020685) (lf 9298023790048298139676) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868503918561476612) (lf 14966489108) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 110016824881924623630434348) (lf 11140562982) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3293523))) (node (node (node (lf 1409359877) (lf 107214463729704) (lf 1409359877) (lf 1409359877)) (node (lf 25841543503883) (lf 100061195714604) (lf 25841543503883) (lf 25841543503883)) (node (lf 44535523139655) (lf 945864779774967878) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710259417144) (lf 14764834908) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 112709673787531) (lf 13087801408) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299797) (lf 864791192066850870) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855771) (lf 828737103596027912) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067569) (lf 101162318168120) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537312389) (lf 927820693847523344) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 14630469718) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 990868891083964428) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 115455969345616) (lf 3424565) (lf 3424565))) (node (node (lf 8117288054694580748428) (lf 100059182366760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637995717) (lf 1099000914557960212) (lf 15637995717) (lf 15637995717)) (node (lf 8855513644349823500462) (lf 115460130095146) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 112161125400620) (lf 4765048839) (lf 4765048839)) (node (lf 1351112876580225036) (lf 13825065004) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1513271052884099148) (lf 1004423677276291154) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 9298289549712696230074) (lf 990883183661121574) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 1135020368882270286) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 12482953274) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 6789068428839538032652) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 1098986069003108412) (lf 3318163) (lf 3318163))) (node (node (lf 1515671) (lf 864776894657396764) (lf 1515671) (lf 1515671)) (node (lf 68723570810909) (lf 1004384089891045384) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 1319055) (lf 98961684070440) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 14966898758) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219)) (lf 3441009))) (node (node (node (lf 1188972292932182022) (lf 837768497676632116) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 16174817425) (lf 7084369478396991160372) (lf 16174817425) (lf 16174817425)) (node (lf 133055538421954) (lf 6789032397843495747592) (lf 133055538421954) (lf 133055538421954)) (node (lf 140754468946164) (lf 9002893906963499352106) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10035389081661512728588) (lf 1597560) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 113263388508236) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 120955675049996) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 134148204101692) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 810733700471226396) (lf 6107144219) (lf 6107144219)) (node (lf 12953526433) (lf 122604674187272) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 7748515297854340235284) (lf 7181262891) (lf 7181262891)) (lf 3293515)) (node (node (lf 1319069) (lf 105558753935400) (lf 1319069) (lf 1319069)) (node (lf 44535388921925) (lf 884831) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867093) (lf 884796) (lf 68727597867093) (lf 68727597867093)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 837765192095219756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947084) (lf 134155384815676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986667575) (lf 13556875338) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 918836589504331834) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 1080962874132299828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248672278) (lf 111059801817096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 7748515317645549535288) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 79172890624016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 119860592590926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 882782498147827724) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 9003002008747719229510) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 113260167282716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369609413) (lf 1004410478975811604) (lf 15369609413) (lf 15369609413)) (node (lf 7584211023) (lf 11140726822) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 5637472291) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 918836583665713196) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 122609103142986) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615675) (lf 16375513196) (lf 8389615675) (lf 8389615675))) (node (node (lf 112710479126669) (lf 13691543628) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025331) (lf 1135007169977679926) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 828737105475076104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 8560280143281303289912) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 9664364560) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 131956025983066) (lf 68723570860085) (lf 68723570860085)) (node (lf 134155989721284) (lf 93468420816916) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424567) (lf 1098999263142838352) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489035404) (lf 113254932512808) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15637995657) (lf 14966669354) (lf 15637995657) (lf 15637995657)) (node (lf 62129856913489) (lf 134151828045866) (lf 62129856913489) (lf 62129856913489)) (lf 3342691))) (node (node (node (lf 11208351879) (lf 1597484) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 138546787287084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271052884082704) (lf 1098993770618060882) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 70926889492541) (lf 9002893904764476096550) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11745222795) (lf 138551552344148) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 138550948364346) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121517887267174711324) (lf 7748299120674179547148) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3211529) (lf 120952453726268) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 85769960357916) (lf 12416360585) (lf 12416360585)) (node (lf 516151) (lf 1004400582565707784) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 6789167512429386874900) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 1269903) (lf 864791188308672552) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 655423) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 115461069619256) (lf 7718199347) (lf 7718199347)) (lf 3539313))) (node (node (node (lf 9731907717) (lf 12080930868) (lf 9731907717) (lf 9731907717)) (node (lf 131954281660560) (lf 102266661453876) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 81372987424776) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754468896988) (lf 1044928579286925354) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10805715085) (lf 1135039060579942512) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558569) (lf 112158239785036) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 6789149493632830849036) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 8117477227315245695044) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 7084369465202851627036) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 9396019212) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 945837291111841812) (lf 16846250155) (lf 16846250155)) (lf 3539277)) (node (node (lf 1581217) (lf 112155823800360) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 16376389748) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676557187077582389332) (lf 13153992772) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 13825065000) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 1004410481391730744) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554908754148) (lf 134153572876356) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033271307) (lf 837769597188259894) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 105565196386356) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 46734814781461) (lf 7748299118475156291592) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007735) (lf 97863783120946) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 8043483056850111528976) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 119860458373196) (lf 66524279119913) (lf 66524279119913)) (node (lf 942115) (lf 7453313345080875483148) (lf 942115) (lf 942115)) (node (lf 3473693) (lf 107759387934788) (lf 3473693) (lf 3473693))) (node (node (lf 12550627467) (lf 837755298235498524) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1004413776973873164) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 9002956945263654748180) (lf 68727060930637) (lf 68727060930637)) (lf 3244369))) (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 918833285130780716) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 1004418178778546244) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528440295481) (lf 884816) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42334217805837) (lf 13087752250) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 131953475846196) (lf 64325255864371) (lf 64325255864371)) (node (lf 104575551798932480008470554) (lf 9127690248) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023647) (lf 8117459206319666413624) (lf 2023647) (lf 2023647))) (node (node (lf 10182981059645553156114) (lf 864770298930003984) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 855786745484361882) (lf 119852807929940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 909804095912099852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 9002956974950468698186) (lf 3359023) (lf 3359023))) (node (node (lf 121506572230805) (lf 10469687324) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 122605479264276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 134151559610406) (lf 16175194319) (lf 16175194319)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 131952334995496) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 12885426220) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 122609103372362) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599003) (lf 828753594928267302) (lf 16980599003) (lf 16980599003))) (node (node (lf 918820095555379338) (lf 1135019269370642508) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098979476296319124) (lf 864793388674187322) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605909) (lf 74774038937608) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 1098979471933669432) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 122605479125012) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 108861583835156) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1098993765584830546) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 8053424168) (lf 221207) (lf 221207)) (node (lf 127556637982856) (lf 1564732) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577380161132323209296) (lf 111062620389426) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 138549404860460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 16912449580) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 1098999263142838335) (lf 63228026216531) (lf 63228026216531)) (node (lf 114852675792889672658419804) (lf 1044926380263669798) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7600842263877932630150) (lf 14631067738) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 12885590080) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944780) (lf 101164465455116) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178765) (lf 1044950569250865212) (lf 3178765) (lf 3178765))) (node (node (lf 1515681) (lf 918820090991181852) (lf 1515681) (lf 1515681)) (node (lf 1564847) (lf 122604673957896) (lf 1564847) (lf 1564847)) (node (lf 16175145189) (lf 828743702544842772) (lf 16175145189) (lf 16175145189)) (lf 3227975)) (node (node (lf 1826967) (lf 864793387331960872) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 14093639762) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 13153894460) (lf 16577880275) (lf 16577880275)) (lf 3375481)))) (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (node (lf 30239724216359) (lf 704552) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625501773) (lf 1004418177973239864) (lf 59929625501773) (lf 59929625501773)) (node (lf 1135041812513980596) (lf 127556637229126) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403029131) (lf 981884785264377910) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 8855355988668131672116) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 91268592222216) (lf 64327672045589) (lf 64327672045589)) (node (lf 974943) (lf 882806686598266936) (lf 974943) (lf 974943))) (node (node (lf 12013707411) (lf 864770297587630096) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 138552156323916) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 828739304498331660) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 9002956971651933814852) (lf 3473695) (lf 3473695))) (node (node (lf 1286173) (lf 864776895999770652) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 122604942622732) (lf 55531042086981) (lf 55531042086981)) (node (lf 110016824881924623630630988) (lf 93469628776486) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162451))) (node (node (node (lf 7158066364012550996100) (lf 1135014318951071772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064743462) (lf 1135006070465789996) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 990904631520952460) (lf 122608700719172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 113643749955258445950943288) (lf 14093746258) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000834017453136196747268) (lf 1135009371618508858) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538930286613) (lf 837769591886659638) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 6789167505832317108232) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 945857082321141816) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312403) (lf 918813496874467344) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 16107044948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 990868890010124300) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 9003056054142271029322) (lf 3309875) (lf 3309875))) (node (node (lf 121506840682637) (lf 138548935098396) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893165191) (lf 1044916484390510612) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 108863060230186) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 2617319431) (lf 100066497314860) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 1080976068271767596) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523155985) (lf 14966161488) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250203) (lf 828753598149492774) (lf 16846250203) (lf 16846250203))) (node (node (lf 3154255887) (lf 13826023502) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 9298077849736501100602) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 9002956938666584981512) (lf 68725718605853) (lf 68725718605853)) (node (lf 3252619) (lf 990899676335603772) (lf 3252619) (lf 3252619))) (node (node (lf 1237141) (lf 810733698323644444) (lf 1237141) (lf 1237141)) (node (lf 68723839311901) (lf 12818677855) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 86441664369572614215221262) (lf 837768490630152232) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 13154115652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 140753663541480) (lf 11946262578) (lf 140753663541480) (lf 140753663541480)) (lf 3309933))) (node (node (node (lf 1188959098322862084) (lf 13087653934) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953444497) (lf 7527109347266800336942) (lf 12953444497) (lf 12953444497)) (node (lf 102158438002440724053245970) (lf 5460866824533992112136) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139105067245789) (lf 882798990016872490) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 44531361882121) (lf 16107462768) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 131954281152576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297830044) (lf 111060070252556) (lf 138553297830044) (lf 138553297830044)) (node (lf 3375377) (lf 1098999263142838332) (lf 3375377) (lf 3375377))) (node (node (lf 1946378259) (lf 6862999529118679597084) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 1004423672310235144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 1044916484390223892) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 2214830097) (lf 12482723880) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 15570108511) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 14093533244) (lf 16309182643) (lf 16309182643)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 89620667007004) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 16912449576) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 122609640030268) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 115462277578826) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 100066497855542) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 98961818550324) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426781003847) (lf 9127297032) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 1098979471933276216) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 810727101253910544) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1080977167783460942) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 990868890009960460) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 1098986069003436100) (lf 3309863) (lf 3309863))) (node (node (lf 51131384569877) (lf 112160655638556) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512599404548) (lf 1004393986301149204) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824868412175078228012) (lf 107763280150566) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 102265520603176) (lf 4630585349) (lf 4630585349)) (node (lf 32438613270539) (lf 100061329932332) (lf 32438613270539) (lf 32438613270539)) (node (lf 61028331806791) (lf 1004418178912763974) (lf 61028331806791) (lf 61028331806791)) (node (lf 13872528070710125199416) (lf 134155183489116) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 112710479093899) (lf 1135012670153392192) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363464596172608782356) (lf 918834387595395126) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003407790235) (lf 7748461248061741924360) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067521) (lf 8117513249515194957880) (lf 8658067521) (lf 8658067521))) (node (node (lf 12147990677) (lf 8043708236831480463376) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311931) (lf 16107044950) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 9003001976861882023948) (lf 16443580645) (lf 16443580645)) (node (lf 3473717) (lf 1098993765584617552) (lf 3473717) (lf 3473717))) (node (node (lf 990879889489084564) (lf 102258474057768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356277897) (lf 12819152934) (lf 13356277897) (lf 13356277897)) (node (lf 1974385) (lf 120957688315946) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 112163272884268) (lf 9597689991) (lf 9597689991)) (node (lf 1351139265865949196) (lf 5772050476) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1513254010252525584) (lf 1044950569250971730) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2072701) (lf 91266713354278) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 1335380) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 119859250413626) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 666609714691473420) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 990900775847247932) (lf 3326211) (lf 3326211))) (node (node (lf 10805747849) (lf 918820090991149084) (lf 10805747849) (lf 10805747849)) (node (lf 68723570745373) (lf 12818907144) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 7231871355800711905300) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 1564833) (lf 12080021544) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 13557555274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896979) (lf 108863999754296) (lf 7986896979) (lf 7986896979)) (lf 3457393))) (node (node (node (lf 1188972292932182020) (lf 878304193998700596) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 12886327440) (lf 819754093865517108) (lf 12886327440) (lf 12886327440)) (node (lf 119860928987282) (lf 630578718649188360) (lf 119860928987282) (lf 119860928987282)) (node (lf 1153060609606975708) (lf 1098971775352045610) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389081661512712200) (lf 16912769148) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35737953558581) (lf 981896874993287244) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 127552744914956) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 9002902928456405270596) (lf 3522833) (lf 3522833))) (node (node (lf 6107127827) (lf 98966515908636) (lf 6107127827) (lf 6107127827)) (node (lf 17248559289) (lf 1099000913752653832) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 8117450179329202356244) (lf 16040943819) (lf 16040943819)) (lf 3342667)) (node (node (lf 10805813393) (lf 12885426216) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140427) (lf 1826924) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727597867061) (lf 16375513148) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 837759151358033948) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652258) (lf 11677319212) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793849541) (lf 891820484734795844) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880247) (lf 134153975529546) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 918841538850160698) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 1135006070466052148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 9127460872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056431) (lf 8117450199120411656248) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 7527082309176361648144) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 8855419053356566134862) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 7748515293456293724172) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 1044943972449714246) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280076) (lf 9298086840443081441308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758931077) (lf 891794096455729172) (lf 13758931077) (lf 13758931077)) (node (lf 7584210991) (lf 115459861659686) (lf 7584210991) (lf 7584210991)) (lf 3490135))) (node (node (node (lf 9463472261) (lf 119857706909736) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 102260219002924) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 1004418179181199434) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332443) (lf 6789167522324991524902) (lf 8255332443) (lf 8255332443))) (node (node (lf 112710479093893) (lf 13691805772) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 12214517814) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 9002839845076273135624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050865) (lf 990893080339775544) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838921751) (lf 79172890951696) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 138553095848026) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 97866467393556) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 134148204101712) (lf 3473719) (lf 3473719))) (node (node (lf 270363) (lf 5637505064) (lf 270363) (lf 270363)) (node (lf 1908933) (lf 12819251250) (lf 1908933) (lf 1908933)) (node (lf 62129722695761) (lf 101167015591986) (lf 62129722695761) (lf 62129722695761)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 131952334995500) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 704556) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 68727329366109) (lf 9002902911963730853926) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 119859854393430) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 112163071557696) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766861) (lf 9002677717688710758412) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227913) (lf 127550328799292) (lf 3227913) (lf 3227913))) (node (node (lf 1220745) (lf 1134992876326158364) (lf 1220745) (lf 1220745)) (node (lf 516143) (lf 882780300131205128) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 7231952420594004721684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509)) (node (node (lf 1564827) (lf 918834384642424872) (lf 1564827) (lf 1564827)) (node (lf 129207314784459) (lf 1564752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 120958627840056) (lf 16577896691) (lf 16577896691)) (lf 3228021))) (node (node (node (lf 1122437) (lf 13087703092) (lf 1122437) (lf 1122437)) (node (lf 16107700368) (lf 8855274923874838855732) (lf 16107700368) (lf 16107700368)) (node (lf 51132995625029) (lf 6567707497755597504520) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056891) (lf 828760191998033970) (lf 1056891) (lf 1056891))) (node (node (lf 720655664502898824) (lf 138551552344184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 1135019264605585484) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 747674507984289804) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 8560199085085080240196) (lf 3326229) (lf 3326229))) (node (node (lf 12550643867) (lf 100066027552796) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 14966423564) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 990873288056635412) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 12953329809) (lf 13690830888) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710789) (lf 1004413778718703654) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434528969722038816768052) (lf 115461874925636) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p28625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416e1c3905aa0770e2c81d5021841240827dec20b1f7941ce0248f70a0e316fc6ed506f807a0e62836c12b20d740041cc46fd8f661bf409450698a2e18223cfc7b50f3d1cf63f6873ca0cf05fc0d950658bfe0e64831c75f0fc5356e0828e5c9aaf355c6ad506184c20254123505fa00a1f8a82ec05d1cb2088282dc0650aae0ec272cc0e101ba00ba1ccc37d0731356628c8025044111e61c584789aaf355c6ac84911cb1355e24484851aad41662448f0a9e1b12442448f0c8e171d54385505782f2190423084a8a0ab07ec0b550538c920ca2828d0311bfe35142418e00991316942d1852699070d940a282ea98f305ec01747eb8fda1faa637cc8318f2065c0cc8c6e98f332240c98c78a09f15342b44c83990631dc0ca8cc49a5b0ffc20c8d2c9dab1cb43ab4e639b123c542438f409cbb0df401e812920020e6223cc5ef08f1356e6ad8e63090e39726b9cd731dd6121c76a4479823611e266bcd1519ae121c68844a782ea1184253504d871215fc293504b808a3e127cdc0471f350cae1b1832aa09307440ed816a8e431d1c39043a1883e0e82823c1d903ce05aa822d037208707d40ed81b6a0830a7c017823d030e0cb281fc6970cf140f602d8222a07713e423a50398aaa15443574285840a0a1281bc1f502d540d61c5811108f140ce324832aa06340c46a5847f1a9940c624684871c553efe35f8fbea05f1b041bc502d871611e2815c07320531f14370c7b30dc13c260a282f09def3bdc78184351e11409e103854d043d40961b081fd06f10cb61b1832ca0470d8c324832ca04315fc04e8248a03f1acc2fb866aa03b14bc2b1501b8b6216b4293439586fa0e5280cc203010a08ea803c251200d40565328949014226b2809d013202a34841ff8d34a02b404c80a83fd1a45405e2978398a02b100c809cd2b1a52105468d50118d6a19aa807c40508023c4a806c03b2011402e1b185e10bca0ca2804c5330735401e20c85330ae20df41018085007608ec38e839a8ebf1ecc3af50058f661bf2801c5cd0b961aba800c7610dff1d1c37f46558a2a145c32a4ab58aae2ad27ffc12103393ff636086789ff71adc1b74ff986fa102c29983969fef02147d94ff58a6219842cb46f98e5a1be27f9c38709f60ec27f8c08904711cb63fa872c9fdf3fbc2c4858b161d3fbe526858714cd3fb60fd8feb81b603fa7f4cdd5044e365a7f3ce050a62381a7f2cfe51e0e14d479f4fe58a6214cc784447d823611f216ac35d05a93f8e01b839700de3f8636e87589fbf00dc1cb4fdd870e017c07283b09fb70b6c55a4fd981260faa7ebc18102fa0faa393c8090e4d3f560eb81e901fd1c0e3fe87029f8b18647e240cb8c8a190c29340c7818e005c0654221840e08827e9c09307d92ad61038ab49a4f349c7838d1d1df1349e693840107fe34c2693cf230832349a7e8c57b07da0fa4014864b0a4d3f3e29b85688393072407a4fcd8c8e138c33c4d1d880e0ffc68e444789f603942234fcb81260fba7e4cfc91e0e105c6984fc9882a106c68e4fc79a5e3cec20c8f049f8b0d74107859f04ba073416b4fc3808a042c0174fc18c8205e418d465186c619447dfc5a30d5d3ef62f7811b053506f62ef860c837706ec0e881bc9f7707ec07f46dd8fee1b727dcc05100e53ede35f86729f6b197c20d85969f6700cc20980ef01591f363ad85bf0d9f1b3c3e685929f6315bc2c94faf807e03ec0624fad8ae209442c94fab8cc213fa7d4c0c1034a06ac0f64fa7872e165c7d2c75b1f471f943e64fa18cc2180238ecfa10e391b4636887e10c011dbe3b78fa18fea1d5a7cfc535007a12441cd4f9d8a46143c7cdc42507413e662f6865305393e5e244810702553e5631a8f938e7620243f34f85812203022ccc3f9000516561c48f8489ff166427f85949f2315bc20185969f0b15fc04e83ec9ef719441944f618122097c123410b821a042c0f647159f0a1c52223c5b3088d36c61278db68cfb36c41278dea8cf719ec349867c8013082c15f8f60800700240018f7a9f1f0514187816a9f1b13ec22347199ece07b236cc6d90e311dae38b87b30ed53e2e12f827a9ee73dcc38e4f898fea1dba3b1c38507411b2636487629f0f1d8c7c2c7f50f7d3dc61c28f709f0715c42b78db09f031fd438e4f7f804e04ea7bec7650ee1001e00380030ae208e23a1c6d90e851e4e36887928f830024000854107511b3636687c08ecb1b343b24f7b8ade0f4a7bcc6d50e3d3dde2cb8f758ede3dce3fa87c89ee314ec1d04775821e04ea36ac6d50ee93dbe35c86309edb1fd438a4f6b822204ea379c7d90de53da60a48147005d3d9e0a18141005d3d96323818109792ad6032822293f313e41ec844693c71d1440487f886e30d641b842bb8576043c14d4611814203c2305c6110a1e182a4eec9dd060a0bdc18189e293bb277455a82f913f1277617d830713b93d8e7b18345066229027b1cac90672291a7b0c10f0bca0a6a7adc17d03020fba7acc48b08fe3aea68ccf591a32105c7764f598832105468b4f579eae3d6c7ac4f5f9bb637b41518dc89eb73d6c6fb4f579eae0ac41518dd09ebb1a6c349817f06553d6e1538dc09eb3374c7abcde5055636fa7aac69b0d323d4e02e806103d93d3e0238f4e9ea3011409d4cd39ea23d4c0198cd29ea731f47a8c035007231c27a7c4210741) (ReplayFast.packedGroup 6 0x3fbc5315105899e132459951039fde2d0c2c68b0aa203185c31850ff82f606ca87ed0130ffa3bf420c8f28822b046408a81eca1f70c4c0b54b239292113c59150f986c605fc0f650bd81c6169c85e50f782fe0cb287ac18107be12fa862c2470b564312879cb411292114459150f18b66039422450dd827e4372844c33304664222864d0c9072d421e3209086a1df05fc81950ed8bca18323a0c17509923ffa16ac1dd20c20cb20e4c1ef0dea1c240e441cf827e18740e7874105a943ae01f80c0a1cb43940c28296a1d3013c10950e59f7a439414c50e78c7619b2872c5ed09793e6634e8f9905dd438e0878296a1c30e2c1c484baa1bf05fc0db50dd8c3a0b5286dc3d921a943662fd81211b11435e35a81ef0b1202847e450d58d261a5c25f90d383ba3e32868c70b033d422e0b9863d2116067a867c045018143360ba84a8a197077425f50c98ac6431e366875898f313ec22481ed075e31e284fc363213d43162bf8f8ca187162c71350c18a1a147430650bf83ea06da85ec3af089142ee3228248a1731afc33c50b7846636ca85ac5370c1942ce81084269a63093c69850b186e2067c857c7090ea10c760b9831ca15b05ec0be802e863b0d0c18e50ab8bc640d23bfc7a50efd42a60bf9022a14f14ec30650a58d2a1a7433c50a38b2e1bb43e850a1879610ee2d0843aa13f193419585e98bd21aba12dc5a104b542760b98335033d426e352826c863b18f418e509986e219b43e9874aa10b04d484250578302415a84bc6cd0f9542560f1816a895719041e584aaa1273da417847dd8fba03d2848c6530981423e0a282ee8f47011406147018f461c02846c3f10855422e336870b8e162012844c1790c820c72383c19f0e0e03d2843c17909554216097802ea1071534840c05b044107260e4819ea0ff16a42e7507d8a9a0882832c181097d41760ee80fea0af0f6425f504181023fb2341c3d9088d17261ec818b0ca612fa2e1c5c90d06170a2e2c66d0d12171280bc6f50ea1403e04980c8a01b05d431d8461095140262d0825c8e0f1bcc3834ffb8f261d727fbc63b09513fc63af870e8e431c843884fe3886210ac1ec84ea9fbf015c02c81ec9fa31b4c3874fc981ea17143eec6f70fb93f1e2d384489f8b14d48324fbf8b4e173a7dac015004204ea7d4c20b20813e9e0228fa89ec30df47d34f0986ca3c2268ec37d1fc5203e1808fc4901b081c82e44a789e6129a405c5311f6920267e48fc68c2307bc308480789e6415a3fec407201d1fee20c900c8fef00dc80b47f58c8a3efa1d0c38907411fb61ac8ffa8fcb0df480447e186fa3f7a3ecc5751fe11ed61288ff68f670fe468e47ab87123f423aac2091ec10dce1ac837284b70d7c12d423b840608ea11cc20304710f5e1c083d6874b0dfc1d243ab86fe0eaa16bc35d05ad084e100821284230804108425d86be09721e9c38107a50b661ae82d885a70d741694289840a0a22143c205050d0dbe1ac836e86db0d641b6436b86b20daa1cbc37d072d0e4e1be839287370df41cd446f870611ba1d3c37f074d0ea61bf83a888db0e0c2364473870611ca255c4f3095510ee27b843a8dcb1d5437247538eaa1d4a38dc7550e351bde3aa86f6839f1ed40e747098f6a1c223bdc7b50ef51e063da87808e8f1ed43d546f58f6a1bd2009c74700251bb63a386ec8dc71d1c37147318e8e1cc2369c7b30da51e2e3d9878a8dd71ecc37547958f661e52045c7d901151f5e3ec87d68e531f6439447258fb21c923ccc7ed0f311cd63f687348f3b1fb43ce47d38ffa1fea3d2c7fd0f491cce3fe87328e471ff439147b790121eda3d1c8090f451d1640487448e77202439d47bd8fa61f823d8c7d30f611ebe3f287ae8f0f1f943c347738fca1dca374c7e50dd11e163fb87848e271fd438946c78fea1b1a3c7c7f50f1d1a4640686908f77202c34847b9901e1a423dbc8070d2114263dc85088e271edc28447118f7a1422387c7bb0a11073e38881ce8e1b1c3c0e746e58e26073a36bc70d039d022e372808a80271b5c00946d38da6004a365c6cb00251b1e3638012a0f701243b1431b86b60c6a18ec35b063912a627984a8893713d424d449d89ea127224fc4f5093d0f461c083d087ab0e041ea43cf87020f3a238c38308e141861049060a0a70d8c829502f86c240ba83cc69f207d40f6103903c9f370e147cd504d84124132819c363206541de1899024a0eb14e47024fdb8aae3f6a7ebc3891fad3f661c48fd888fb17bc23e4fcb87123f2a7cfc37d1f3d3e661058f989f830d6c7e04fd387123f4a7cec0471f393dee1b18f7a9ecb138c7b2426d86ce09b2225c4fb0895090e1048242848f08241234245841209127a7c3891e9d12e627c84b887e30e241f843eb87120faa1f4c38907d10aee10582ba888b13ec222444389f6110a224c4fb08910bb61b282ec85e30d9417842f386ca0bca23ac38b08e90cbe1b1832e86530d8c194432786c60c9a111c2070445087e103821e844b081c11242498412092214bc20b052d0a6e105829a88ef0e2c23b421d840e0872175c36505d50bbe1b282ee853f082c14f429984160a6214ec20b0539092e104824a87630e1c1d843ed87120fb21f7c38907dd11ee1c5847a86f30d841bc49f98b4e27e2260c4f9098112f627c84bc897713e425d44bf89f212fa7adc3891eb5)) (q (ReplayFast.packedGroup 6 0x468c582837d0a5e00ec20b8b09180e30fc624847f0ba60e6c3ab8bff0e2619cc2178c470cbe23125ffc4fb0a8615045ff905b1865301e5f8852f23462fa420b803b08fe45c43b7839a9613468c5848c3f0ade316a584c90708be2c245824b2da0b60f1a584c41708fe027c2148af8960b2fc46118c31160a18ac0b08c06960b30c48d18c270902128c57dc4f916592686087829c920f31044d091a318aa2fc4355869909f231942038c4d0b9e16fc5848b0508c22bea22fcbf1120e472c5f68bdb23421a8420291cd17a214bc01d845f072e1d6c8e28c5a88bf11fc22f51cd813e10a28e2c7732389472e83989a1813e10b2483d1a1013e07ac0ec81e109f22eb45d281b51752128c8e591cd134211fc5ce83c116aa2e9c07f80ef120d47365d28bad23422ea4251809f0d4202848e6842d08bd47368d08ba903d6076427c847f173a250c1e080fea397128c27c8a60a393128c23851c78bca043c15f829ca38b15bc8b88be8a387108c7ec51c180aa15141d44f978ba6417c7cb499b89f213ec21a84a3133524de27c84772076008428b8ff2926b13e427d893508c224da36bc79d0dad46fe350869909f2109433a84e68da31b443ae51bd81de10d449b480b84a2202a8ddc4f909f646e604e857f07e146de2f2829ca36b107c8d6490581de24128d9c039020e0e0c2438b570ff546c632b84eaa35f007c06051ad89f213ec1f583e9002e14343b151ab89f2467a8d4c4170735417e82f860084b7034c12d51a78d561a642e746e980de02ac37486dea34b1af41b651a389f204428d0c5e3207504460888476a33f0e2c23e519d810209fa84cc65303160cb237cc6b70c764262143c1050baa0ab409486f9050d466e8638560a3330454816505d83a241728b8c087080a45c28cbcc93055a31f28cac51d04912bde35285ce88df11bc00683aa88bf117c2618af6a327191c25c4af78972128c2028af6a323097c8c7c247231b1454110518b8afe0fba8c4c4130b7e164a8c3c25f044102c620980ef0161461604384070159460e0b3815503d94606273818109dd45f627384ef22bf060426051478ade16fc8a350ed810e15bc87651558a8201441d44bb78a822eda8a6c2db0445450e3248674a26f150c87451318a82158a876c40707a542c616d829a9feb181433a4f77813602741964bf9810e15bc2038f7707a52f9615f90ec97bf011409d8bd7804e03225e6c6bb06de28743184bbf83e242c2382c7eb0e0911c608485dd08e12eee082812296f700441434a1d8ea61fca3cac79516f628745df4731884644da388c2870e621c4250eca1d178d2e4635d86310fe61d4c1b94a318d760dca50ec1e506c60d941b3912b17760c645c88a31143a083c4db4b91849e2fca5abc7610dfe0492540c22716ad1f8e286851d0c0d1c3625184708dfb041401e86fc8117022c3864795a26245f45e68b7b17ca2a04150879517f20afc5c8915f090e2e445e3912b17762fcc2b8824f17be00f41b1836107361d843ad86ff1f4604ac2cb834f06862b1a3efc7610dfe04a23cacbf322622f948be8b7b15020a845e6879522aa2e441b18365053e006408080270fbe3e845e347df807a12143f190050ebe04ac7cf818f07e603223cacbf30a3a45345dd913117ca12142b88795000a2f1c330824f22861d7c5ef839a8f2b14748a68bbb0ae244c45f284850ba60a845e38661049e18048a187df0f2a3e8c2388ff509420fcc5eb4a81a2620d8c1b2829721c60a6408085e51501450e3e7859717bf102c5ef4bd787fe3f2c5eb4a8197f22f945e68b91178e450c5408bf2a2871a8c34d86749503124401e836306c20ad43308fa115022a243f18335228545fe7b68210a2fb2f342998bf2a2f7006401380c4a2f315c42c95177803e03128bac019004e030a8afc10122bd3e8624485d31f4145361b18367229945ce2c38fc8901715c4405517189460f525dbc0510f810796356869b176e07928b7c54122db16fc2b0516b80e245a681485609efb1b241d447c1886a0ea22ccc4350b323df43e051678a8215828b2cf7d07a5458e2f1902ca2c31474125515f820e0d8c1b29131053e179462e515d9fc20e628adc03707323f840385159845a00dc8abc7610dc601ca8aac36306ca043c14f5153895a11d26adc4911ab5454628e8608a29f0d8c1b28367043a008414f8517043d4536048824aa297014436d8072a2930d8c1b3857f013a092a8a3c3f90b2545162b88712976f44f45db5143a00a04aa8a0c57507a544fe3c98768a27b0d941b39026a277007c06150afa15e067289cc541074944de2568fcaa26b02242ba83d4a23b14ec7cd41e586ce0d8488e41d783ca075c0b551338bc6181a898c36306ca44be08d85ef053d44b60238762a2570d8c1b39120a253179414c5127866a2a02892c085015d406618c857120313d460d88f50a24725c44b7833712f544860488242a23f150402883aa8dfb0a1437e872ea23b173c13c511b80b6087288cc35b0c7a1eda88bc4610796131479245e98bda17a221dc0d30875445604b808d0855444e05e81f7037144467f08394a21f062c32984bc80fb035406b802e80f305f40bd807d00f200ba886c611202f405c1b9510b82e60c6e31e831aa213188417951078c3a04fc16b508b8686422a881cf69005e0a341774fc3812208247e14fefa206) (ReplayFast.packedGroup 6 0x2dac233805316a63e6c49a91a716ea2dbc5b28b670b7e10d42518b1e88cf0f045ce8b670ab22dd48d386d4879b03bc48943ab801e0f341d5846388ce2e521d5c00f234210140ec81e1023e2e742318bd117d224d488e8bdb17c62fb40db83ab1335118e0ec81e1023e06cc0f58bd117962dfc1e0819316b603fc4828be2879b08b423e8bd0801f0f345d2800f08e214bc5ce803d020e0e643b086ff17962dfc157846288e315640298b7e879b2f140b08b95007a14bc5ce83990ec21bfc5d2800f17720f34083803d16fe2f2c0928463832604aa007c00f1749022e5ca91a317d1003e5fb800f02c22e5404f808b08c50f3615e887a87572fb40cb8bca824b2f041548bca8117101422f803d0a5e2e741cc87570d9201441d5849922aa1d8437186ff0f1e041c5dc837f09e23974092806f054207bc0688b4910f62f0410285dd08e21b1c3898907079a05d4045487b8d4207842f282db05360a640108ba888c705a45ad400f8a5e1aac34c84fb0ab2003c5e2822d16b603ec0af85cf17c62e548798b9d020e0c1c72e400f880a14bc0078463172a00f41cc87590d9a45bc5f144658122097c1214463871a0e8c2ac8944801f10145ce847f172a118c00782a1008a2f145f681b1179604ec151810f1781118e01b815f16b5003e23f852f06fe117c27c8937176a1b242318713001e08141d58bc108c20afc43d446388be13e423184650bba0eac5508051057e057c5ae4bb589f21d5c1cb8bed07e62c5a49bc56b0ade24dc5ed4bb3832a24125d6d11d237d2ea610e825f06592e862268a06973b2e745d08bd109222ff25d0cba1174b46845f44ba1973a121c5e84b9d973a143c29d903b17fa12245f44b9d878210140f581d909f615645ce8f9b236a469c07f8b5b16fe2f6c5fb893b17c52e765ce8bed09062fa25ced1a117da123c5fe4b99806a3ee249dc0ef086a16fc49d4b97804e0fc2202c4fb08092dde16d83148bff12242ff4b5582c22e5237dc6dd0df52d1e3ad8b1b9f46163a58bc1b109d12c4e08f9046960b3db436d445f89f6117a57dc091048d25160af83c6926f13e427d809307e124d627c84fb08423f623e6c7cd072d241e101852b228923466368c690cca3072388cc470946316a1e8c1090bba1c42029cb9517ee0f4402947b58b9e2f8c36ac5bf165d0f465f891bb177a0f445f686d517a215c4128852b17c646243e786eb0f6a11f236ac41b0ae20944042852b06fa00ec36a8bfd23462fa423f87fb200e1d5c3b0875b062e1e3c3768fa3238e02bc2cb8bc1099e11c2462c4cf16550f468dd8bbd236a2f4420c803b0a560e5c2b88251010a106401d83d09017431c80e470fa18e0e5a36ac37d0916202c7d287fa8c531ccc15c462588c22c522b9cfa5072d11f61e08b5a88d710d48e043d189f21892029c05307a211f45fb8bdb080e15bc043846b17e214ac8d1809f0d561a6427c86290cae2fe42cb87cf0dd64614057818f09d22f8c2e7842b01de10d42b983b717a918a6029847d17ee2fc4295846b17b6021c20384f909d6063c05786ed0fa2451c5f146258ec21d6c3768fa3015e165c0c791b08bfb150c027822b042115ce2958b6516d62d9c043856f0b7e451c3e48f8907aa2cbc2308b3688d72f6c019803b17ee2fc45e8846b16b51296297839688fb2fdc1298bca88d70edc5ea859917c5119e0b08bc488bf150c2a084059772416c5ea43d197e22e941e88405173a14bc01d8401072e1d5c7c48ba7086a43b45d9440587022fc449a86ab0d3213e427d8ba707f610d42028bb30b9e14ac2b785bf21da234458f8b1b0ee23e2436a839d0d9a1f243878b170abe163c2e884670be6195c81d86071b0d101627d8af487a32e945f88ba107a210145ce8bb309f6416c5cb83b716aa013c1158033126e2ea41008087070224d4295856f08be1efc8b68ba688bf1b1c2358712880b2ecc5d28bf108020e3404f86ab0d32173c5d3842b0b7e2c2a1e8cba107a22e741db8b55013e2fc435581eb0d32076427c8ba701fe2ecc2e780ef0b7e25121e8cbf1010e14bc01d8401072e1d5c7c48afb07a9014e5f884fb08be23145d68ba5176a14b44838b9d0076122c8d487610dc6014c5d0905b07762e5c5aa804f045601ca029cbb5175a2e74245852d007646a43ab8f89080a021c02983d1086a2e9a029c935091614b401d91a90eba1ef43ab86c907022d1c27884f9094612945d4838b08fa2e6410285d50bfa189431487130ae60f343dc879f160a126c24e805307512c1627d8b18926b13ec2a18541172e416c5d045fd8baa17f432f8bb2920f2fc44838ba9094624d257dc56f176524d65d3809f03d6076427c84fb07660f045d08b5501fe46f2483c385010e0e0427c847d173240ec23b82050a2e040401083c11fe62d545d08ba7006610d402886cb0eca4552462c45f013e07ac0ec84fb120e23148d18b0507660f0407f8935189630dc5b5843501de24e249ac45f120e23145828afb0902314404f81eb03b20ecc1e08c3b01fe2ddc21a80ef12692bee22f8907160a128c57d890708be231458291a3013e2fc40f581d909f213ec0b0815f076603fc5898c5f16ee314461d84a323792c4e27c84fb0c56303c6068c090902128c584c43516252c165f88c49160a18ac0b08c0a960b31248d18c3f09022cc2462c90708be027c5f886a10d32))) (q (q (ReplayFast.packedGroup 6 0x498e0b98bbea4c3343c1fd8eaca4bf0cd41a58a3c943b1aec50e8372a4bb0cfc562525b822a11da92cc01b005203226bbcd85090a35da92bc6bd06e5489e30b922685a7186416952558fae1702929d25113120ccc4b5525186960cd452051fba0a647ec819524f83a6078c07f449b8c2e126a87ed0fd08120fdc76450fd9db20fd4767501ba0360cdc1a78988a0372b7419a89aea027180c80d500d865a403419447fda02643f43fe841b082e3c0250eca1d0c65084e02a8212a49b180c164524b86760cf44ca52378d7648da39fc7290e7d47fe26291fe9643113c5905249943a4402923d1cf005d491609b9036a48713ac2135241826e0b2a909c28b24260caa91fc293058548f60f8834721b148ee1d78066a277005489d5239863e0b1291bc6b315e5473e35686ab0226473a91ac99115920d0c57952338a9e0ec2918ce3d1aa20ab46e7522f8bca0a6a916c0db088948ae35d8aeea2df11344ce50d98d7645ba446c0d700cd16d628585b486df1aec1b7874d0fd6436431a86171119262e19883470692262a914caef15ca113456f45b58a1a16d2913c619157d489626b84cf160d488e2bb83eca443023c04681eca43f011c060521d8af2091a90dc28321b948661d883c6a42f02640f652059ece48140175215834a0322909c1db05dd484600a801f0191483e1c5910f11d948362c4858b152141de1499076a417082c1795209868e1d02903c16b026204e403e5205826205aa147c30f051d480e84c84e88fdb07c41a787ed143a47ba900c5170a3a16d28ffc4f7095619048f851fd97ca0bba4b1c96312c20cd45114963868e0cc44b1414985de0bb40a482209ec30ca47b0832aa3f7061c123419d89aa06721e8c20507a13ffe0b9833b1ffd47e6103820b05d947de2bc8afaa3eb1a7c34b8674a3e7446431e83430ff219aa605c4f5181618ec8f8c7a50f75151e2a38568926716bc49951ef8d6617d431851ed803a00ac064496586aa25928f5c5f90242028c66f486590c62194293485d90b6217429351e983520322340c2ff21b10a3e147908e8c6f178c30646338c6e1a04319447d814e11f28f3c3370c7a47962fa866aa3c7039c0f64c0d812a091a588d02d09811dfe58885f915211c2e255877f18190676335870b033917ee2fd8aa8a3c30d3c4b551df88c23cda8eec4e50cf1476e013802101cd476609f849ca3ab353c8ea8e3aa3af38a46a482ad1b9147561568dcc8dbb076c17946cb8dba1b2a8e9c4c515d940a6028902922cd474618f81ec946f186451b51cf822e07b28e5c6650cc23b0224cc5130a2212628e2c18b030611ea8dfc7eb0c593e567ca91069d070a0c74151bd826e433a8d7cb050bf906fe0f8834f0fd9068e0ba90d121cd06860d081bf03453fd634f86971fe91bf62ea86fc9b8b01841114d479c26351c1568dc4a353109c0624f319e6238142068cf8a34f062c197519ba18e387470283fd1c69466603282209fc33f8403b42e180c20b828cbc5890b1628128c4c41919c1461e2a185fd0e2b1c542b05171a32e32a28b7c36f22db287431a5147802a46ba8a2c3ff0fc10b86170822285af00d464c41c18fce1fcc39d875305ae07041b75137945e161c513510d821e0a6a814d02900e1442e5148a5d0bee296a87dc027018143d608a847aa1b3186431a50c7a14238042018dfaa1430ffc20a8e18a13b00dc0388fe10fc141de0bf832aa0af108c7e950478ebe2e9281dc9b913920cdc4db4f318816104c6754f17812203125efc1b117bd34e62fd85f914d1100678b8f31080234e280ec037009e17f45828070a03300fc0624a1983ee06ca500c9c51402163450c500f93f60d044f3500d822e0a6a803cf6d0bf93fce8cd83969f4327ec1ab8954815f04ac00880ae9f2f27244a6834f13713d9600f82469ec302641234c6d8a1e142c16d914d00420a7a1e8c38307a131a62448f9698cb46848cc4c5583e644320e7c4f5039d31362998f60988314ac8b64c3b856a3e82058c033016130ce26a90d89337045c4cd4c3181f643aa1e6c4830799309e297906e984714ac8b74c1d849e4062607c1fd21f5303606990a0895705e42554c0b89924032253c4c9094d08e61288238981308ac89b4c078686442a5ffc4e121e92fe627090568ff70df43fd47f786fa1fda3ecc2030fb12ed606d8fc697671b0483b4ba989f23d925d2c52f0fc12e1e0238421201d08e6042857104712dd629a839896df12b41f74b6b821604ea5b3c3dd01be11125b2c5470a921aba5aec5e5057a18325a9c54d230d2d260c084bc963f15dc1f84b0980be07b2550c1f701ae07b2108c5430421266e0f081df128b17a414e4937926e10541ff8ed8926f3b3c2018ec8926b13d459c49338b56149a482c5e50c0d21ee04d84b107dd1ed604882488e231924145832b03b60baa386c1f7017a3faa36ac1f906f112667b3816a88fb07c484e4471855a2f02233c53b22590f36083870c87570af414d400f801e2f4435586990ab211c45ce87b508e2119c29d83c1075646846278b9d023e10140f581d903c211f407f8499086a0f348da81b5171e2ecc63243cd879a2e1a24cc4fb126603bc5bf447d89f213ec7cd893518ca311c3888b0888e32fdc2ac805308ce0eac5f1852b080a45bc3df86c922aa10d45bf893517b5119e29d83c12342101427c84fb0ab2) (ReplayFast.packedGroup 6 0x1e3289cc4f709ea44e296dc03722af455c1cb42858bba0a1296cc56f07a94b5e0198070a2b3013c8ac412d9eda43a2069c0d302594b562288a948e43080c390518b813a462a7a9cf53044923fe6a282ad1b85236e2f4829890f321e446e88ff0bf2221243cc5fb11b617dc43c45fb8bea17ea969c5eb0bce1aba6ffc4811bfd2bfe2428e2a95fb2bfc54585f715f94b467c991ee93c71534111431d8d6618f418e89e30cd54b3e3c3875aa59b17842ef86aea49307cc35d924906e54b2e0f783570142067a333c649065d18ee31d84c70ccd4b260f9834d06e14b1e0f9833306e1402659d833715a93d6e195811d0ca6193423a4f4b81a6402263cc7030e960daa3cac0e50b663d2c223470d80520fba03bc0db176a0e1c2d38f8d09f61afc0fb83ad0b9e0ef41da80ff0e1a02cc05c80770f2a3d6c28e85210c463da463c4f5b9eb63f2c0f68ba90bce051431147958d7e1fd435786471f9501de04f879480eb01dc0008074a58b154c35752c3826a04bc1b38e5903da05f4842509b840e09b27a5d02104d93d1684d82f29e5f07cc1b8443b9e5e3d2c2518f44825b168421d812d04b9405e80b80f4a58305140b54a1d83e6287295fc389070a109a95ec5e308e94aee1278df2a46b45b41b941a383de0d5c05081a2a4570c4c36a47818d3e1a4c2e7472b8aca159c065412d8f021caa007c00f17e1049e0968005024d466619b895293cf25544fd834313cd406e80d9234a147284450b84cf12b501e60fd813700f206ca61dc531187541de35c922a851f187c1474d2b8c9a41da5ffc55723312ade3278bfe956316cc2d3827893bf277c55b8ab115c12ade17e8309156d2ac61808ab09a4f14ac8514d0788260fe468347b39a4e1ecc6954d0f9a1e4aec20584131a094aee68484191d35343e75a8ea3081a343a95cc58f256f3e941c952b587f23a62958c18122254ab620b84091a114a6692f8df4a52f4a5c7135291889a2332932cceb04a236b292fd29124c93c06521925f12cd34ae69583fb081a3c02695cd2307ea34aa948c253049e338a932d2a919d111f6040847ca4a3016c9495207899a2caa68fc4891a3d4226670824d1b1d36367a284871b193f467e892911aa53f4624284911a95332e01e8d489743284c5d089fe94334ab46f1447d9fa216a42d385a519961ab434f86ab0d4a400c0fd80ff01ae4a4c90c838508fa4a64903447d9fa2332c2d3869f0d4a1ab4355900303f603fc06b85a92526168c830926504ea41742db80e90b360bd483c830f02c211f450c92b088fb4224928847ca11327dc9338c7b148d11f6261865703e20dac23e874907e6137c3a2908924ee499c22e8c7b0f0a1f2c27f5089938627bc4e5908914214ace37687d109fd11f61b587510e921c24393847d1386295450f8a3901a6083c12e447d88fa31ec933447d93fe11f44f752b192b6499c63d896a98df31bc0cc929ea54b064c6a749ed82ea05cc4f64ac1a54a0bf41848ac0a53b4a7465145518aa2087a390c5750e421f62957c28b20a54ab66d4825119cd4a5e67882511b6531ee68d929724e531ce63d822918e5399e4dc89c705fe26d24efca0313e60bfc4ef4cad9cce33441148cac9ccf08b41138e66a557378c65382271b494aa612882531b554a5e128929e9a3731c41288c908f671ecc209840b1a35499e94b8ca6a4a7494c93352a793ee256c1a589c2a54b2bc41808ab2a54727dc4f082ff142945060449140a54329144b48335147d3f465d98ccb1fa14a6e1138da69fa34a6c13c405580aa3f4294fccf70456338294ece33045636826a6ce2b1a9a122471b529b81b23eea75dcf6720a936f66de84911a79332e75d8ccb23ea447483c5299a026210a6cdce1b0456366a94bcda5045638e293ac04f00a23662665c69f0d4a1ab435590030b4e16941e3838723ea332c9414d639abe35a42428d6294670c241808a32a3db041c2438e5c9feb19d488e86789d771a7c34b8ebb1fea109433c50139b46329464782291929368e8f6822d044e368a7facff50a8e49d41e3854f070e16cc6659012a3db364c1158de09d773fd489691f520f247b40d480b301723fd42a386030d5a1aac1e38387252e008c5d98ebaa52f24cc9198f67154147b67fa91f524b247b430189332422151c1e3854f24314a56299852f1c714a4e2a88220a03b389c1ff8e149d770f1c2a792190b6609e2665c02324313326115901c991b323424884871d75323675284891d39321e02a820101123f42642ccc9190a321c2428c8c999333242488487199d3326665848919914a462438e3097af00645eb528f9c06365c1158c98a51b174c300528b992e37cc1158d94a513355c1158f0d9c763c346a752879bfe35142448e06a50b1a7c34b867525073fd43018c88a4c70cd493152818612287293fd27d1bb5398693f822d044e398293fceb30456392a93ecc9f044e367293dceb31c9608ac65a52798b563f2c9165277a4e2327a93acbb304f149ce6dc822b1b1d49c6712822b1b3909a6134921c9fc31f8401b8fe0a48f082c9234fc5807a12447e250a38ae2094404290a3015949be2998fe6a4cf499c4c8526d866a229a809c69f0d2e19d47fa9012a4d7181429e52698d3e1a5c33a8ff50c0624ca12dc72704b5499e564833f148d481e0fd80ff249e481a932c69f01fe417406a921d0659)) (q (ReplayFast.packedGroup 6 0x10e002846d0c0e178c2f084c309e613d459a84f107e613bc8c0915f08823d3c3b180430e1a25042298b370b4e173c96683b503d21122220c4f309ea2cd400285e30bc2457c1f385df08da2cec47088e309e22d2c5b485a708822cdc229858712822db438cc1f70e3111b627984f5166a001427886470f62138c26f8b0308da2d7c5b18f8d088607a406d8793259a40b400c9175170b1d8c3d94b6389ea13cc59a84df16062d7c27189a7000a191c47088e3126649a42f18aa3098204840c28b791ea241cc3d9446d89ea13cc59a80050f62137c58184e3134e11b429d853724d62a8c0908b791f7e2cdc5ef8b6288db13cc27a8b35000a1ec425884df1606138c4d38647170a2de48398be506562b542368aa3067630442058c1888db13cc27a8b3507ca191c47088e3000a180c934846d0a4d2e1627984f5166a0f9400287b109be2c0c27189a70c8e238447181211546180c934852708da3d3c5b18b370aca173a236c4f309ea2cd42788b4b08da2d942a985cf08922cdc06d845312812de60028bb10826102c5bc911d17351ec627984f5166a191c33c445b8a763d3c22d87b118c52e060c58b718ca60caa402cb71100a1d4c1b84b6389ea114c5b14b7d98b2121c6164b7191c2238c33584d116060f645fc8443075a14225a7c5a7259a181c29b85ce895f144c292860688e724542298a1288db13c42368b4b0d5e12bc2394b4b9696102c5a74b6d98b230b4243840d176201145c64b6989e21abc2578bea96c314dc3034b5f800a14ec5af8c4507ea30b25afc3f908163082593c185005d1e261ef87888f27077421f84c08e1b07dc7f545af8e1a149a29cc3ad0b5e1122002c4f309ea001459a4393888648b42d3827a800b00141c98bfb09ee1e4c29c8443088a1a7c580c1dd09811e4e27b8005164e110c00284f7164e169c3c984f516022cda593c5f307262fec1dc83b3077630ac5b885350916310c6304b0189ea48b43b6894109be114c58147938be62fec27a8b3b0bea24d23c4c4df084d1e1e32384c08edb110c222869f21951da625c84bb0d3e434a3b2c18b212113de27b84f5163117ce27a8b288a13192c3278526874b169c7c640af8b0e318a002c3a5000a13d458180af077e136623684739852102c631446d88122eaa057c393015e3184204841118563d3c5c543a589ee13d41d284da874f036c224400589e613d40028b3509ee13d41d2c3d9163100165fd80af0726136c25684d9078a0efc29c84f709ea00146128b69186a00dc02883a70d921d5c7fc8c58800b2fec1c984db095a14e405784d9078a0efc27984f50ba614241d2876d0ed21b8c3c9846d08e612142448005001a2d7c5cd806f01d203bc5b68b808a13307c2848b60874b13dc27a83a5074e13f400080511ff62d7a26cc53909ee13d461c8c5709b20f046158535090a3fec23680010be5136662b8539187213dc27a83c716e21364028846d0be744fc1d3453987660eec1dc8b711856315c284c0370a6a3fea26dc4f309ea2cd226cd07b077e315c2448bae88af097c5ff439388ae0ecc5fd8bf507262f3a22bcbfb17ea0e4c2df84f708ae13646148c1f081e44e422acb5108a913665fa85bf08ae02bc27b845b08aa1e0c364913917a5116e1f9840f08261d8c0238b8888af2f4c5fa85bf0f122fec1c9852d015e13dc1bf854122721da43b386c90eca1ef43c987870f7e115422d855f07e6104c07484d908ae30946108b81012630ea26cc52d08ae30845c084ad0e62467c593856b180617cc102850888af3e6c5be43938b7e14b420584d90f121e0c3c286c90eb244e47cf8ff90fc200ec29c84db072612143f08b8508ae0eec5b4445788ae13cc27a8423095a2c025c2cb9f16c12d8e820894096a31e1c3b347b188222e3229ccb8507762d4226dcb6302be2e8a057c0af0a1a2fec29c8bef17ea16fc629878909b62f647e5873117ce2f2433087b10362138c5c9848916651ec63c48faa89b7136c5f5478989ee0fe496f84550ee31e143b844db8b7e13dc279840f0cbe11543c187891f121ec496f84db031e3eae5c38bd898a716fc27b83f3084211543c18f8925be2f625f7c4f717ea2df42df841308aa1e0c364913907662f4a29cc0af0a722fba61dcc3b08da030c2448c5298d7094c7d540af815e2f3a629c04517352eae2078c2c96db024c02280c496b3024c06244d989ee102c2df845488af0e4c2458bea815f2fec0578b6d09b22d643ac87850eae3e24286852909ee00dc7fd8bf508164b7c22b80ef16fa2f9c3988bd896e706c48674b6d8a522d6401b87e11ff63fe497244d98eba1ec45d58b7316da102c24584d89757143c29480371ff631ac245849118a640d45d54c6b8eba1ec45fa840b09b22faa621c4ad18860fd43f087571f124b7c63540af815e2fea593c4f309ea2c9a057cbf5081602bc3ab8f9f02be2e4a057c78f015e121423640af82be2fd42058f8925be14345ec8be7172612447cf803d0ec21d7437f86ed0f6213645f5873116fa2f240c98253056a02ba973c25904f5136627984d8a5cb10249724ffb890a3fea972c40d07ea4b927fdc3991ff611b2972c50d18c62e34622873118b111b627984f50ba611b261dc1b1173630ec60852e3812600ba26cc65f09b12e7e248815f173d4b8604680931f194b7e27b84f30ade0f3a96ec0710dc6) (ReplayFast.packedGroup 6 0x23061c28389089e10ac4604707902602840f784c31b8a3d3477f88d5116203442288173067e1c1a77fc0a103de1ad42c4908b1dfe22827a6c38b07121d940c78385071210ac276470d916a09c429185110a3e146442e88f1108a2ecc38688f510fe15741a88df2910b1b04812480587122012411c1d106f110ee40988b50876208a43bc8f50d7223c2426d267253a1994945443b88761ff4291802d004a144428c86d50d2a1a4c303884d04be088c87b908f24820a72426c6951e123d9409b85230a22181c016887905363d747ab884d10ee22141a08df69a4705fc14f47fd83f240ba21dc3770876009428c8f4d03f200ac28f8161036e07740bf824904da348c8fa443b84e20e241c2801d005607e421d91a9037110ee646838507120e2c7b281a5085e1ff4386843a9ecb00ac1c2801d071246a40dd4f4d8622088a411c02b003a03044114ceb87120e2c8c94c61889e233a411c38507120e2c21787fd1046215c0508cf519e633ac23f8c609dff0344228859d21ad3b8641484cf11d13aa641484d511b139fe015801d0189390e1c283870e1a0f1a6e2c5b3070e0e24072844a9b6337c46b1cdb11c69355621388be9a47148c288922b0c1932360c090e098c7134426288ec98c30e141c48429070a0e243fe88b898b3169c2214c5783ea04dc0db413382f604cc0db4c5383f206da622c1f521f1310e1a789829317260c4c59126987713544cb4c399872354c1558d3e98730aa415a8dd0986b4b3c22c4c339aaa39441438e42985b0c446414c2b81360fc2614c9fd140a274c619895691ff23fc7034c25a442478a172c2e523a1308625684ea983f304470283f51c39304620583f91bf5303e1ff8ea89807178c23d4bfba52a38142958e0297f30d9c06e809b03d92b2e1aa8aca97eb1b048a14bef848e090c2be832a97d7103401d839697bf102c5ef4be7876214541f84bdf87f23bfa5eccd4f055237325e9c44f15c92f3e48282c29793113c5034bb1807a0e5a5d7c0db01aa0fb25d5c03b16f714bc2a18ff284770c645bd823a9747169c9194b9f81b60e925cdc54d17192e4e272843094eb0c0453a4b8d828a37125c5d06b024d202e4058ba4971307f4960446980a20e0c36486c708d2447a5bec4b103192de68aa876b0bf92dc604e857f048d2db6969847a96d314ec3074b638d9245525afc4ad08f52d3e77784911d9d067e0b98343033d2d3636091dc969714348a84b39836e44740d94983a246262c9258982966b00f43ef4b27850639fa57ec5e9053d2b5635a9172959f029c5df41c384ca088207bc25f231a1d52079c0f3038603da539c6b702ea133c5df4a538c923ff2238cb9508e22ff251ec50b20d124de10f821d0a2a3d9249ac243012a485a461cd67090e3a8a41dcc8d1ac51dfe57e85fb0efd203e87e89371dc120161c287b28fdb10442078d22850b042414247b18d4a4944178443b8a22148c41d88c31172230446388bb0aba17d4303843a8b93102c2e4479b84a6339a3c9c79314a60cdc51e4793869a0ccc56747698a6614bc29a8f4c8e4f103420c8e268e33145428685688e1b146428885688d1f146c28985688d17082484d4689851a0baa342d0ad036517ce9328e048bbf150c2b045c9871a202420684091a6917060a283650d5e3c24179830f0646266a278c5710b2d136e10180850d8d0156100805489b3114452a44998f8e31020c2c185023911b633486890b81116e263880687b3132486641e98f4a1e6a002c00509ed06260c48b26838b00fc97140438b9e1afc303400589b6071402186970d26001434784f508b6436c1ec8bf90ce2182c2218f8d03d2181c0ea81e301be40d459489a716722cec81683bb0032126460782f50fda2baa22dc46d000a010c26d81c509ea116c35f86070c1614ec5af84d9095a13bc09b8b2916762de45be858d14bd116e002804309b6071427a845b0ce213bc30586c5095e181c288853b16be12b41f38313026e2ca459b8b3b08a6161c4a08b6d01023aea22dc4d90086136c86a845b0009071626d84f100861a4c34b80050bc6071425e81dd08920ecc26c44f180861a4c34b80050bc607a41ec846d89ea2c0a0e2c043000a19c434986970bc607a41ec83e70a4a148c34581c50d0a13d458184ef09e211242368b3708a6182c4a086c503ee410404083af062602e4902446d96762ca428786970be211b2278c0db0086001433886930d2e178c0f483d90a1e17c434581c50d0a13d45948b3b160613bc4a08453166e11b6361860b15d634ac804880483d3110c3c98f8c8087010c2f941cb8fd647ba057c2ff0fd9010e00284f309ea2cd42368043015e269c0e586070a76136458183d9084d072e2f085e3169102be27a8b3b09e213545a68b4f09ea2cec2798b350d16072c0e28b3703d202bc58141e9967617c41ec85c90ed22b542f183430c0e07a429d91cc808713d42368b3b11c2238c2798b35000a17c434584f103960714021853b0a6e3efc59b85df160613bc8c08b5f1696114c2c383e7095a25045b680db0e31177e26183d909c210ac4d3809f03d20d0c56a844183161d9423c8b7083d343448084043898624d4002846d0c1613d459d84f3166a17c434586070bc2178c0218b0307b21a0c27084c10eca29cc4d381dd15aa27e41a18b3720221ffc3fc828f0e7a1c9c55f880f141d)))) (q (q (q (ReplayFast.packedGroup 6 0xdec11285230a22181c0e583850716323420083911e2a3c3c25192bf11750e460bf8c5710f10dee11285230a22181c47a838507160e3c1c8840108b617d4417920f09920dec785445b870a0e2c78a8f0f0946209426a920e8803148c288860702f223d41c288b1114617d42638f148723148c288860702f223d41c2838707120e2c3b2876d116222842fa8ef6871f05e41c4838b1dfe13aa112c5230a22181c0bc88f5070a0e241c582251df63c0c2fa88b10eca23b41bdc46111c9092e2708765113d089629185110c0e0e2470f822507120e2c43c8485092204dc6bd42258a461444303822506f6122c125437b844a148c288860707120e2c793847f049713ac1bd422582f20e241c58efe8397236411281cb0a461444303824b07e605e447a838507120e2c453876509ce23e41bd85f507ea3c52112c2250496183c1f9817907120e2c1c788a70eca13a485488350056147c1398246871f08943078ceb11b223a44678fab11c50dee1c2838907163bf479284851e55092e12583891c29092e0bc838907163bfc112860f04950c7630c82ff0c61092e47483cb119d0896402885901f6390a0e5c3f30b421344249882e833b05d4266834b159d05e646c84f5063a148c28881790c0e0c5c47a802d004a00ac28f837b070a14641c38389071617d4268819d053e072c0cf824b044a0e3c47a831d09ea13440ce81cb033e0c5c0168523053e17d41f9851102f2181c27783910801072e46f81ca87230e141c4839103620b220e5c6b323ce224c3ff82ff0395100627a8179033a0c7447a85f50a461444303845a872310046968f03080e34921c7cf2b1e823c5478e8e8b1cf639942ee8109071e0e442a28575190d116e1c283890f66009428c8225005a0e141c58f511ae6355c19e84aa833b116c31e8c8d033918f622d84f5063a134447a85f507e61acc0bc802d09de3fc431e88b523ce238c3ff87eb22020c24422463d8d2619aa27ac4f5033b067441444f58c7a323427a463d8c7a22fa335c14524560c447cc463d89c213d646c845b870e0e2c27a88f5063a1acc31e85230a2205e4303835b071217d447188df11d2116c23087471e4e3c6c3dc84391dc2233c30788f08927130c6468c62863b05e447c419d82f223e40c78ea911b2148c28881790c0e23d41a185f5070a0e2c6b985230a2205e430381730c7a23d435983430bea0c7433587f90e8a301c40187090ffe1e6408f819d092a124c0d081ef0212057c01d808504060dec1c38ca91c260144365806e8b43168426b84d311b9168646384d5117105e62d081790e1a0e2c5d487870056007404080c920b916860bc838b175220a40bc87870b4222fa41acc611025168646c817907162ea418b88f50a4600b4288802b0a3e0e1428c801d0b421aec0cf88b5049621bc5d9885d0466183409d829d10fe36f447f45a18b4222d419a817919d6130c386816d1026148c288851f0a3223f442e45a191b200ac0bc8787003a0e2c5d480c311ea148c01685111766183409d8813176647ac43f44ab90d621cc107883487b3185c8f8880682f323a40bc83d9117e21dc47a86bb11b2131429185110a3e146430788cf09563fec3d685a10ea621bc42e92c71cfd21de45f88d9098a067c45a886f0c1e233c3858f751e9905e61ec88f507e605e418b83850712109c21584c31a46139404f88770d763cbc5df487787120e1421384e5085600ac00e88b504ea03021ecc8f1201223a443b835b11ea13cc32088df11b23b843dc874711c611841ec83f31a464afa808c46123b1402645f88f110ee0d6c47a88e909e6190446f88d91dc21eec26287a5100e238a7fdc35b11ea237c8ff88d89fe30e241c584c1230212e27c3cf8722613eae1c4838b222d309e2978c270a823fc2621c523005a147c8fd8c43205d3dd63078c609b8b1b0c36a48df8c2e238a27ac4f509e6237a067c0d1019e37120bbc1771fed3d963b288b09e9b09d44094f2fa4da20a21acc35906be067c4374eff8eca229a770c59d0b3e37164678dc510dd39fe13988129a4720a427288be98870c4414d4ad5a15e3cba4c5c34b10b923f60508bbe91d70784357476f886a2fac3b790ec91a73dd48a048c182fe0c9a42cc01d07e62162455cc431315222e2b783ff0b2521a6299914490c314cc12885931f4a1f82109c5450425207634e86748f0f137c675470d87120e2c3c346f18942139a307c3870712316221dcee111f1067e0cf826f116910be1c28389017a1394217419f916a10ec0cf86f1103a20a443f82cd0a22148c016829b0e1a06c473f84e50c1e30e443c8df690b300ac062481d859a2ecc41481f90a4600b41898137103a0b0c42bcd2303651bc645a843b033e1bc442c8857112521665d986f090af067c41488b5061a148c28886072481207629185110362181c165470d870a0e2421587b3117d1bc637885230a22147c28c827111e2217447c870706a621fa383c5891be91bc6378881d0e0707f4188902e8de300ac1c2801d071213943fe80c50f660c44445419f916a10ec3868813033e063c015801d01820e141c4870301461bc2381cdc510b2034443481ef070a0e24138886108a2167456a86f18856215a0cfc271102602840c7802b003a03040f784c31b8a0e241c5870711a623f406888c101ea1bc438192cb033e05d4455876511d5) (ReplayFast.packedGroup 6 0x39023a7c1d306f11cd6105820718591c46066870d8412146236bc8990682221a345c207191d199e06685a106ae083c40d4611841236aa307c20f1b29182606685250a26081c43381fd06de0de4431860910960c442fb884f041e369a2d0c20b041220c41ab8341106e230440a452391ee148c42d820b04120d5c1a088a51182209a291c85b0052082400d852301824a62291c0cd0416082446088a50a3308cc6d5437185fa320c448436f84160c4c28c436b86d60dbc4288351103d0dbe19c833b102d0dae4258875067e20620bac175109621d41a0888282eb05d419e835310a105d64338339115d03d6187820b040e320a078c209049a36ca066c84310da082c103820902ea16a41368271019a07740f180f106de216c45981f301ea1bcc3a7863d11ee199c452833306d60bd417e82eb112103d610480f5013e4a5a1b7c86d02ea09cc40840f190da05d41398811040e082443681750b5209b40ee82710416216c45980f10c7a23dc333870c81e321b42918175040e09cc2d4820904e209b40f188cd089e22f407888b303e6216c014801b06e21b5c06088270142183c2ac88f30612082c103836f21b2184c17943718e9a1fac39a886d0a4605d410385a9041209c413681e3119a113c45e80f11166235c1b8903705ea23cc47086bb0c2e47bc31a88f70ab2147a1b8c85b023e04dc43e834506061c442fc88f281e305d44368207041209c42d4826d00d203c44368207041209c445981f310b616a413680cd0dae209c30886f30e9e1a2c1b840f180d222cc0f9885b019a082c2d0809f01e21bcc3a7863d11ee43bc386c8a5258e1a2e35d88f28c7b1adc96445a18b42139428f83c308611686459885b041223dc1a692988a3f1afc2e7417582ea147c45e88ef10da148c948451f90da1484291802902ea0fb428982070036147c31e927701f62e142d0463d82ea21b428f80d90d161a7c34b851b1f9e19d47f78e268a3f147c3478e25040e376c1148d9c8a3f23bc436863d0f0e09fa0bac86d02ea1c34477876d0c7a147c3c3c68f06260c443c3855d1c491e1e292820b0a26148428d889710ca2aa445683391d05147e292820b0a2600a429082070a36082400d8f5f03fa320c81785691bb61e1c4328aa9252e147c0604787860215744278899110e0d0476f476d902221b4291845111991c3613f817582ea1c34477886d0eda216c2c488f68edb09bc6fa86d709c24ac2388c2b910f91c360ba84df10da036483c868a82eb21b4137870d013e02f436b81750dd3239c374882682eb22cc47786bd11ce05d4413470d90da03647dd886d04de4672374c4c911ad05d60ba8bbe8daf18f4365885310420cfc44d46cb8d96205c19a88508d970ccc1a5881e8cd7214c45b8341113518f61058209064e0ca40ee869f0d1518c61df842a8c1f081c2d6d29f18e11686104929710a9148e07285b30d1507a60f488068a3f082c09b82c28a330b145d984ae833f062c0cf45118b5a09b227ac3130c1512ae18686d489271a7434a88230655116e00e905d017242b203cc01d01f601e221dc5b3244510be1958327085315f457d440184be09e21c8c1b1071f024c3d1438b8a022d1a1c3c03d070d0e2601e8107070f2d5c1cc43858692266202ac54500a90dee26484d5167d0d661a18a888497344c76e81951ad5072e0f881ef1251067e10582090ca60cba0bcc4c10976191c277413f827e0d241a389a4827f2a7c1a78974819f375c6ec84351bb500b69448c848057187480840259a36329a00ec1cb003a0e1c1c28081078e1564012802b005a10bc41481f111ea237c29185110a3e1464422830913164362016c1fb033e092c45a402b82f2229a00ec179114e007401281cb09ca236447a802b0a3e42a40bf8247033e204c4718c5710fe17e41829248803b00940e5878711ea23641ac88df102620a447480cf11c605d40f784f3003a224c808813f0dad0076409802511ea1c0c45a801d05ea0c3c43f85f9249100760128703116a0dec47a8523005a14441c2801d0716183409d887f060a20ea1bdc02502f2229c38892af04be3562125cbb31885009647c838b11b223d42fa80250a46144430381790712229c471876523be23a2112c461093a071c7fb41cb839622fa012c8d9044a00941c74225804a0dec11285230a22181c0e588f500560e141c3838907160e4421a8401049617d42428491118e23546c28429245a433a125c0250a46144430384010716092c7a0440182f20e241c5843b1d523d92125c37b044a148c2888607072210d40bc8389071611fc20088a10eca092a200c3850716398c0af860f1c850e461c3838b0722122c2428f1887230e1c1c58f1b08fe3c72012c1cb004a0e141c48d548497232423088ca804b23d4249824b09ce0dec11285230a22181c0e58391080200f408f838b070a0e240128ccf02a610ac0fa838707163c6c21a8c5d18be147c0d48f4703da3fe43ab8f8920c2450473c4025870e0e2c78d8435004a0e147a38ff90eae1b247c49155238245046c68d5716a639e2200c37b070e148c288860707160e4478d818f044a072c6c381b11a66021c01d815f199e03bc02886e887231004125c1cb02f20e241c5824a86f7072c0bc838907160dec1c8824b11ea116c249c5f511f1116e29185110c0e0e141c58f0f080323a423088e28723)) (q (ReplayFast.packedGroup 6 0x78426181d914b206dc34c8c130cc60d4c1a68c4915362b9c428c2c10da9213e42484f9098e12044a18451167a212c20b84c30d561a642e783bf084d212e26184f909f60fc43f188d0909313e459d8b3f08c22cca339c4c30d421a6433c441789861a8434c84170ce6212220bc4f9257a13e420b8b07149a213c5bf884b23762fdc1288bbc909f13e420b8b0709f63f64425cbdb09462fa2238c4f9234646ac95e84709093105c27c8847960e2c3c2638af88e9f013c02884048e8f00548bb4417882e1d1c207840318791d1e62383f7189d105e27c84fb1fb246b420b8c2f08362e0a20bc415082e2e3a33bc47b0bc6190c33b422590061d1c3ff879d0449124e186849324260bbc349874e908b1144597483f890e1224769911d1de920e688f822d1f0d20de29a848b082a197c36887e4906b426414f48338316194c84c832b16e23ef43b24831951a132c552482f80c62c220d1c4cf0345072605181c8905b062c329910f08f20caa0dac815036920ae1f7857b0cf120a60fa90490365209e14e8f56904b37dc1568dc09047038c017482183ea076c0d9881f816602e437c481b8bc64714819454b88a22452094c4211fa614347a7400180020034094451b8a3615342a58067005d0b46323867483831aec16882ff0c32070240cc08f2429205e88790570ec9153e01a807283d3153c96241c583d200aa00ec01d0389142600e8508831300740c44685803a1a1240ac01d2159204e00e92c290230074849472b803a1caa406c01d1d75201600e92468f73007494147a3803a4a123ccc01d24091e2e00e893280fb007403e4787803a440a3b7c01d21091db600e8fc28e6b0074406472f803a3222388c01d1f51032e00e80ca8e1b00747b446f9803a3d9a017c01d005d149e00e85268daf338436b8da48d971b2c39746dd8a66347236bc2511b1d1b2e3c584588d1749cc648468988fa147a0cfc19f08551a0667b8db904a238e2336c1df11d519ae299876e8c730da4455461186222e22307c1470d1100160028be08c13007412c80cd1cb116be93c83a68b430c1491e45258d6e479a1aec5e318c9073e1ae81ce8a47134c90345198662492a1b7c0e324750dae0f8920885a31aec340419f886213841f840f18a66163a014c0cd041200a4078851910b505d6272842c81e3082c104817520a62292014c20b041205d4829885b00520ccc4524029916600741b582d1033e02f442d817501e2082c1049053019a149428980290a42081c28d82750d8222947d78fcd04660ce42d7887d08fa0dbc3478ba10a4649cc2d0868a833f216c06681750416082482988a50466067a2d0c1750d82216c168820b0412414c06688a9108e0ce4107888109562252078c0f1041608240ba905310a2168418c8dc88b4308246d940f1819a082485b80f0833f082492f819e81e30dac16885a1017a03c22d0c5a1041608240ba9053218622722d0c20b041205d4829885b0b42033410490b71151168642d817506d6082c104905304ea229419988b281e308240788d311a05148e94888bc86df036c7c6436b819a16840ba82d106de1afc304836b10620ce4915883286d70b440ba836f0d7e1824066820704120dac1078523019a083c10582072456212c1418d9086d70dac19c922b0e6a21c2304c60902ea082c1049053019a081c39a8851106e221c1078d8f049e3692168c2d110b50dbe97380cc85a30b44105820902ea414c066823311490dae39a884e85a30b441b5820b041205d4829836f10a50dae105820902ea414c1b582d111360dbe365861085a3082c104817520a60b44308436b86d60cfc308436b841608240ba90530c220ccc1b58bb310410b465d9836a833f08246dd4175833e05d4452419f90b619ac38841758cd60b4442d820b0412067c19386dd02fe05d41b7888f103607c42678a7325521be21b7c20b04120c9c0bf819f05a20dbc36b882686df082c104832702fe0dbc04f80cd02ea0b4435b816d0cd6081c5df860f10290dbe42d817505a2082c1048327065218e40bf819f0cd6497c35b836f0e961f4c413866d0daf133c473417582ea1b74444866b040e36540ba80cd041e20e2335c2d110b605d41058209069a0d5c33588c110410b4642d81750416082445b82d106660d2c45788c110590b4642d80cd10920b4410788990dba1c3445742f786620bdc59346678ee64502304c0cd0b43096413b4371828a0bca1b7c20b040e0db417a837110850b461038d9482eb082c10482d1106205d419486930c1105d616880cd0dae20c4107820b040e21441b7817510960a0c72242d18dae1db4066820705a216246fa85a1041e3692168c2d10dae03341038209109222bc10785238466363a168c6d70eda033410382d11092083c6ca80cd0dae148c13a876d05a221241078209040e422407d868b0d1e499c1afc24f24e50b461058209065218e4460819f059a03342cf82070d6a162416886671b490b46066835f0416081c60c8e571d0e083c168883f102a1edc26787f921cd1b5e3b6820b04121b5c46086dd10362264427870786ae1c1a36bc76d0e6a226442786d70e0d1db62918275019a082442388fb10be1db410788950dba22a411983411b551b76105820704120ca4193869d0db91db6105820704121db445488c110560d5c6ca476d819a081c10482330682) (ReplayFast.packedGroup 6 0x7b4386874e91d3088c40a870d03d9239e299840b186a1f82472c1dd03aa06da471c1af035207b2470c8e1069a0d2c4d24071806e013c03845038a061582470cae906ae263a46fc0910afe408440b83f089fb3e841a5834d12bd01c6038909d0db613f48bf48dd886a236e8aa88d996a2116246bcab5078d235637c885891a337ac21a8de8919f14bc7f948cd82c605443ef48cb82c605440f648c985c20884463c69924212316027854322d522fe0a9816503d922f61598df691771f7c06248b9902a07b245bc10f005d22d607e80f903d922ce67c852b19ed22c628488aa915f142425c48978c32225a456c5e9053522ae2bd83f0915312d433648a79c4e388c3328dec914b191c0c648a38a1207aa450c5d30799227e711819519e122766768e1104a236ba44dcdb719ea094471a4187830e22660c1802e828f051c08e4897841e0c047ca489580fa03fa449c1d5212922461b2814503d9223e09881390c1120960fd80d903d9193e4128d428897062c81043e587ca193c580844a91130c3c92244938516124a443d04d08550dae26a836a91071824136488184be2dc243fc06100ba07b243ec11b0bde42c22a7c051045a153a43cc479190521de2268a5490eb14d483748738d5e21c60d281ec90df1ae4180855d21ba3e4c317486d90da21bc6c3848b1ae921be23f84811af121b66bb8d8890d703947e34869813207b2433c1f920cd21961f683eb0af612f2417c9dd139a2aa417f89d08003000441741e9800207a2431c00111b5217e0008bf890bb0004612485b80022db242cc00118890b9600082e490a700048c14849800224d2409c00115f9170600085c09017000492d47f7800225123fac00110251f7e00092208f830004969476d80024b323a7c0011ea51abe0008b6a8d57000455046a780022d92350c001200517a600085e88d33000487c467380021db208ac00102291946000909e89f700047ef44f980023e9a252c0010fe911c6000903888bf0004328410b8002042a202c0010d5d07b600081ec86d71acc8f242bb83e20d1c63c836a83d7000496990f483cf111c86241e1886a014496e845880a714041e940018002014c0af8b9481171f7c1ca400180a60f14000400f8a0a140c1e9800b07510006045803d17e20784252875b1f4600048dd8405011614bc5f18bbd16fe2fdc2df8fac80032f6c029800107762f52000cbe3011600f45f881e1094a1d8437f87570d92117c007846b173a10d400083a883c32f8c045840b17ed07665918b0c81172f441e0805396b6014c5f883b917aa0dfc02881d9172a022c1df8bd117c607845fe853717ca2f0410281090f8200dc15d8bed0e9e2dfc35383f317ee1b741cb80e90eae1b1c0418b7283c300dc00782bb17da13e4242853516ea1d3c3ae8b7f0f7a06c48d8928c83b3078417a8b1280a7078417a81e703b205ac5ad81e1045a117c2ac82bb17da047c0298b7f175a1a9c5e883f3101619cc3158bfc83c30aec5f686ab03d61a640ec84fb03c22d6c5bf847117a20efc1d991b517e22f545ed8bf717c603fc2e7893a88e307845bf8b5b178a05843508bf107722f5402884710f8314cc5fb46a182c22e541c686a088e311c43a7c0ef081a34720f0c1e117c51a9e15d8bed09f22c5a350c00f17a214bc8f68be9234246ac5fe8417178111c65d3800f23da312c8d091ab18a2105c60241e183c22f6c202c2bb17da13e427d91c283c30aec5f68bad03c22fc422f8b5b17a200dc23883f50a5e0e5c3ab87590d921b343508451086a158442484048d432d6c22f9155080a21246208bf683c30aec5f68bad17a22d6c5e283b917aa2fdc21a83f50d4207842b788690eae1b247c4846b22820f4c5dc8bbd0106097c813824305b60caa238c52f08be0fd45d2874f0eae427436488490f821012231c50f0ad1105e29a8858824b145c306400f882e05a45ad86a717e2118c007822b0e9e11c420b812517822fa45aa803516ba14ec0398bd10dc6121c3b087f68d4f118c20b81250a6e2d745e0446397fa2f2c15a8462882f105c5e2412585020494231c463082f217442982f503ce1a9c0078537082e47f442d485390a60bd435381e7041a0bc442d885d97fa0ac45e5485b80122f041518bca90b30ab46ad485586023ee2429cb95055e2f2a428c03d1715213e59a8f9e909710c42138093186121164228b14909308ac5ad42bb8d420aec34c84c30cf119ce5f8800f22b22e9215dc2bb109219cc599484989f20dec42484c7135d212627c837b135119ce15d89a309f22312312c0d10b3a16247e4441783ce07641e2816a876b01ec01742bb876a105c31282bb1829189627c8a5f14c2118452c42bb8ce6105c42484c303b207840db86a106a60d341a082bb0946131c4298ad1237643da15dc6a10d32078427c8aa515da2b5c25586d51a560aec1954417876a130c0ec81e1036e468c62543b58ce6130c0ec81e1036e468c20b91130d32189460b884f076a29645998353069a198c54d884b15cd213e34c84f914c22cfc1a9834d0cc62a94576884b90a2317a1dac4fb098e2c94533894b08a22d0c4258c3f086a30dc20b84c30d561a642e783b5084d212e8dd8c01049e316a312c4f909f6212c58e86251631212e33981e10986105c889884903b206e405b84f9109e2cac25188531096197c3318c1a90a7))) (q (q (ReplayFast.packedGroup 6 0x1842b385650cd616dc0748bb501f603e413985cb0b9a03f47138bf3194e38440288071040e409c83e82cd002a007c010887f0402387413488eb1162312c70283f3017a1a8471a803705ce18846e783df031a07ac18b8e2f08fe04242ee86cb0729080600783f307ee23b471a400f886a0b345f984590f061b243968f890752003c8a085011b760f4c89082e500220c5c1448dce80e301843358bf31c4e03f407c8bb50ace159403883f30402387404987ab1fa60fac350851d0a421dc40238e05081238d46258c3e84030fcc2b383f5225a3812038c3bf0cd6018407485b71c4e38446d2846b1c3a024c07d8ca717e6381401b80710176108c0148c2f116a22340178119021a414422e839480e3018433580fb194e381401b827301d216dc7138e111b4a11ac70e8b711b76024c100805106fe2fcc2e685cb176a159c2b287ab1fa60fac350851d0a420cbc3b880451aa201c49558233096212cc8288e2f072a041c3ab86c7046e08d4537423381f2214a038c071046627a23b8c0c9188a060445a4341886a11643b8914080c31e14030827317fd01861df806084d3081c21088ea80c31e14139907d00ba018400a8bb5041a0794103866b01fa22d413483f311d623b486342698cd61e14134827320fa018410681e5116a03f402e8021003e00548138565176a081c2b3834111d622c405e86a105ce18841ef8f7b03191b2e76a8288868319ac139907d00c208340f288b50b9a172c010801f0aca09d48139083040e159c2db80e9172a19b458e872b0a12063405e834111ce37b2134c3bf0f0a19ac0488269118e08340f285b701d203ec07c82730b9a03f45a9902722422dc4026887f059a3054172818b03d6314447386cb00071b7400146cb9936327464a8c93194210d415186cb0509239e64b8de711a2239a628cdfd193e3d7c6e48e210a6631443f048c787e619ac07c827301fa2d4c8908061118d314676a8284879f11643b883ce988337ac6108de88f0b0efc3c24c3787f211aa3c2cc370f0a31042058c48989f12c42744c4187723102625c093084612c41f54c4198821e14624cdad049e379a620cc4118910cbe049832e989319ac3c280fb133332441278c96865f26641974c47817600ba622c70d1589310e07d8c8e9333076c0c1818b111a00bc05d8fd8865f22d419782e91331306e05d8c2e8f0b30dc1398b71182230dc60d8785077209cc5b885b701d231046fc8d9708d637ea620d27501d21b723c2c27316e216dc0748c8f193a11ac1dc8c9a88bb1d643c2845c88d711ac21a88d8987f22445624c37986e30f66d9824f1bd930de139866b01d22dc407d8dfd1b3a327c70a8533009e0ffc68e4c2f816a1be2610c575184130b66c7824f1b293096299848b0cbe4ae2610c089086a45942354c1b81f619aa60cc57d0489305e028804f1ca527367518d0504a239a2335c66b0102009494b80e90772227402883bf0be600dc03786e30ec23fe43c6cdbb19f2093494c466b84e62dc45cf85cd0b6e03a44e683650102493c0fd80ff1092035c830845f16a6145428e83b10c620efc3d989ff0cd64aac187816105be42d49188a8c8cd719ac93a86dd1bfa000e6fd80031bf101561bf8054800710d422c87830f1a3e24371800300dd19ae64c8c9d193e31c43358c9a980b30147138cf907f6387260ac5670aca08242e685cb16a60b8c00f8b1d0485301660283f9082633ba609c57d0809301e21a90ed0ee21162602ce2719e2101c70a49cd81023f542b38565041217342e5827303f6273407f8b1d20c214745624c019a0e49825fec099005d2fe667b82511b712fde77a8ed31ae2105c7434a7589d20b442774a1b905e2aa41848a7493cb27944fd82ff1435273612285150afa10144e6824497e349145c54ac58a92188a3c9c1fb175241521a0c793158a0d045714bed8d7e19d25f4c3f31fc12f8e3b685e9059126561a2835106a626525f0d16900e92f6e31082ee97ab18848474bd1878a224a427c491109d2f2e2c08526978b02641244bc18d4e3f3a5dec6b90c691ace3598b42977302ec05a880c975b14d49378e3c86f744141bd8b2a975304e43cc4819808a2062451c8a308092c761b1840508be2c725d3d2e101912e5634e8b94973b18ac7394b958b021882329c653234d2e3e215843107be13aa5c5c7df01912e263e0902c970b0f747c64b838eda1834285862296ff21fc10e40af8c3202ba5b9c62108092db602e822296d737946df82ad1a812d9628b902c96b7050c0334b57861e423a5aac47104452d460f7891496770b8c2024b35966a38042478e06966b12342488e36964f12344364b2390da12447314b1d8c9a149a582cb0500e52c6e0fe86ae962f14544e64b13885613848dc4b09895a46e2580c487092234ca57ec7c1022b04548164ad799b2337c2428cdc95a313bc610842a959f2b3c246848f1d492b3e74f84911d812a862458d648c43188430f8526897f062425f4a738492147414f457b8af610124e6c51d0c45269631184049333101419785e90c45262e1b386f9104925160ea81e3111e05aa49dc1f5036524d601d88ce9267417c09548fb96361f0a47cc14f02b607b247bc5950f6523d6048842f048523ce04780c091e300a435f872b0ce923be01b88ce91d7024c1f680c90a2a3f5c47548ed811e47a2475c20d03ca) (ReplayFast.packedGroup 6 0x28544f7895b08d71aec931445d878e07a490c4459942213344ad440d8eda181a1e8c4d712b50f3e40c905c86bf08a46cb42e5a55a3ac42068d0a846b13ac218406386c607b2004c9dd1435000e00183b30011018635f85cf0d3e3fd2004c02900c2002407e80f901f609cc0018bff0b6e03a45fd8063016602e437c869922420d7c1e8406380c22fec00480fb04e6000c5ff82750b6e03a411a806305ca499c27e8cc71de20f3c72b42e580c22fec00480fb04e6000c5ff85b701d20b941afcc2d133211641af928a88b308041e7c54317c1018e0308bfb065e002407e80f901f60934139800317fe09d42db80e90cae1afc2528fbf0b9e2bec34f85a508fa19e4031831520ae0b3417991cf1ea20f3c1e8d2671c7236942a18be1194d0f3e6168999009e0f3c93b8c1107a10f3e03a86db0dbe3db47d190e9181214047128bdf0b1d08d60308bfb001203f407c80fb049a09cc0018bff04ea16dc0748f092026116411a84fd1bea26641e7807513ca1b8c2c687610fc2379a22cc32f01fa03e407d86bf1f7e173c2d2847d00c641541fbc0450d5d0bfe4ae895105fe25521ebc51500c50f4636e8d45006a365c3d58e02879f2fec64a8d931baa0f446f0432f8d361ab42e742e580c2002407e80f901f60934139800317fe09d4895809115f6448486285150a1a1474252823500c622d418f82f3062a181c144c1610591018e03183b0846b2bec28e850d0a2a02448629121225608241d88607002a018c000880d247221ca055c22b0a861c546044009846a07ec004806104e6000c5ff85b701d238e40408fd520ba499c0128fed000201d437187c7076214fc2b080ab116508d60fd800304e62dc45cf80810469093634a8af6846b41747ea823501fd0026004808120ba169c356800303f60004919400980c209cc0018bff0b6e03a42e7869b010241740048c7b1a362fe42958fed03f62f84000853f0761002604080610b9e1a6c139800316e22e7c1d98b7120ba2ffc21587b3001207ec4298235800241840f0c5150761002680989fe800707847088061001203ec0f080030b9e09cc8fb80fd0b461ab45da85b701d208d4023824d1b76329c71c85411c4e387421a834107ee45541f98e350d9223b488e87bf1c7a14b42b0926710fe4a4a0f0c0610006173c139800923ee0f3c030800901f6000c2e7827323ee2ed42db80e903c208d2126c4211fa500261448e1100c2020414480030b9e09cc2db80e900124a4c00f921d0f1902ae126929880130dfc9338e39015600940288cf91b4a36ec01992d70f561b6c2968f6d09b638f4604810122c60b347178109020e373c0048d5081572dc47138cf91c3a0fec05542898102018400185cf04e616dc07482e5113a487400f92931c1e33b42958c9b05123662172c06104e6000c2e7808120ba1ab4172929303f621fa172c37f0b6e0184139808101d20b945b88025252e2fe463d8541065e308c22e8ce119a61efc6718f6d120e30242e882cd206a33cc2e985dd19f6002467242e585ca33846788c3719dd0b96365866b0b3249dc3b884b2851300cc3d540ab9b4a11ac70e400f8dce02aa001cbb500c209cc2db869b0d7e0a2407d80031c2203a40078ca7078e38e47138dbb025237d470e8575086a0d04044915507e60fdc3b38d630ee61bc41eb400f81fa03e4074820901222dc457d91210a2a329c02883c7008e1be445a86990306032401783f3111a087c713800f1c39000e030828901f61afc34d8695176a09d413985b705ca000a1e8c0370f55000e00183cf9b5e093c6f442e58b6e01841398275176a1a5434d86bf051203ec00180e905ca078609489990cfa078461e42e580c20a2407d83c684034aec6dc41e187f20d0421a88db1b71000e07e80f901d208240488afb22421454286851d03c2000c7078c9b0a56080445a86991bd213f411583c71b3223242128e0d11c2181c8e28e130902382a100c2e10df2366401887aa8007448418b8afb0a3a15ac5b88091041203f407c80e9040201441728003008e1be445a869917160c7c1f98425079e14ac2a088db086a23446e3899507a2471470b43cf87e6386c6f98e33086a19941e79105133d000e5b880e91822000a172d121062e2bec28e856b0122082407e80f91c4a14ac2a083c7008e1be445a8699063e37b46e4899507a24714710420181d2329464e8c9f040215041fc843501ee11640268f7d0f05078657d85152242024410482e520260f1c02385210f32375c8908afb0a2a0b948098b7101d208046ed8dd903c23782100cc9d193e0fe410042e5843e0b940a44799905e1e6437c888c8a4308240a482e510210a2603082730b6e0204144878d1c222dc40748e3919f2389c6538e1d0a8201441fd843511b20ea2144c08100c209cc2db925f20ba1a6c074828919da383c64d852b00661eac2908d988f5708ac46245218a421e160fd8b7e85132dc4074828919de31c46788cf70ee30fe446e46cb8b3219ac019832e8cd738941348e1a8b3332741348c9e8a4307ec4488f55012a463a259cd9b19390a265b880e90511117612880331b720cbe295902883c316641fc81e0849b09346dd428984a637b46f582698826301a11ac061046908de28585170c0d08d604083c684670fc42588430840303a464f8c9b193a11ac6214071881630d47fc40618772)) (q (ReplayFast.packedGroup 6 0x142425e4b6f8d4a2e524f2c03d20d925f60178113822625f2436c427089230aa417c82f10da123c4f24b5f8aee0fa2454cb6f0a3a2d7a0f5c8a903d52ed691785e500c7045c089806305312e7e2bb83ee971f37f43938cf092db1b044b6457ba4021db22bbc5770af52dce2568476964f2a9c96a892085570aac6e44a8986ae0d2c5444b2388260fe46944b0996122dc21b2c36516e52c7e76e8d2f032635fa47bd0f111ed2c2e18f9161053d221e28a850d0a3a221a584d0f10b29267e2be899f04912c1e4958af508a22c2a57bc42b161210c2231c51708c52ba64fa8a0d069e25622a5ca130a96281a3c5c78b08912b8634f844894470bb430f8606932b370c6a282a91bcd258e3ec8f79226921be4b08a2f0686288a410c1d30365187630e886e844b131c1124389890e0e22283c4190a0d1a1601486848feb07d43fa473fa41a44da359c6b312c51b2e4ca873e8aa7154c31146b3868a1b2a18ec6bb0639193601488208527193414945ab8d721aca1f2c5ab07c90eae2f283aa91130514444439188460e4236fc5ed0dbd2b56256841f0a1a0fbc013850f08f511c6106847095971554202486183de2b52283c57110c111a62838468958f060c7ad48fd869623f2390c3810e412a0611591868f0f47e43c347a380521e8a537c4d1135d297e4ee89a291ef0fcc47b49939f4a3eb21fac3f50816303a1facead07ea3ad2045c03d011525462058950881310244c949678052259a525c30f1e1129267718ecb092235aa119c2330855290e3d989de946700a43b7893a94072f6c10382ea93a7274c5198305041e280a519c9f3060e2b824e9c9d3041e2a0a4f2c483164e3c3a204c9e50812103c7514a1b8a2a13b600f822088b313b45048c2908b220ba4c7cae906aa263a4f4d035098116467d2859093cb3ad474d84151d61104617289e5082234124f3c3ff1d55264e75f8e9f08163ac24bec11703d90a4e149832880fb00a403e495593260c044be4335866a25524f2c2e51d3d0cd64f3834f066a27c24aac95f233225524eec4d309ae2cca1acc35914f5267e19082c88a331464565497b8a3a15f4562840492cf1cbc5e549658c2e18d2417ce63164641644364825869227223b8ca2f133e289239fc82f12ca292a344cb8d03f621fc412822087d7259c5234303808a04dc06442758b521542139c307041e292212dc09b07d507c658e829e80f321fc11040778ace149a001c0031386000c13a8a47000600a413980770b96173403c83030e562fb450f877102531db485a407980ee1564001802906061cac5f685f100f225ac53281f1250101de09480030d121cfc344820f060604a4001827300ee287c5158a6514b2297c52a83310bf21aec520910121521f9c118825a8d131a24181445b97fe0f1a181c1290006259c094800300f225ea107c30306122aa203cc00304ea00a403c81fb026e3e3c4ae882104e6083c50f80db217a1dc422d81ec933f0d3c4b0497b94ce0d24515496f8c922fb24b6c64708091cfe515834712d5083e50f8a5f14722954107873f220d259e8f08a6691b30cdc520482f86920d1c4b6477186ca07941078a3886db185c35d916d06d904a6094896e8dbb120c2478eea825309d4139800301d204a404081fb0ee225ec417895d10224b0483e804d01ae0efc1e783f3192e379c36e8df4905f04a46e9477181021dc2408cc97044e36523b8c1290b83374c2d0cdf3045a325a0a3cdd31b2a08a46f941298102000c01482730252172c2e685670aca1dc45da8147041a409c83e81e505c6005400f802101ae1a8458e8509102207ec44880ff031a02f40d48763101e293215dc49109123b320a3c771025217342e58081000603a45e383bf03f605540b0888d105e0c3c0a388b50b820b7c30f90b517ee28ac93788ff22e2475c2058c171a39051e2b2856705ea000c014827500961a140a386a10a120aea0a3c559000600a413a86130d3a0b7c30f8621028e42d45f68a2b171e2b4447f8d190b4120be2ac800304ea09cc46c47858d760db23b8c3b90253020413980030b6e03a44b38bb5078e4a2c5e381fb02c21e147c782db105e04a4030860b145645c46fa91d51a8e475c3b88dea905f09cc001905d10fe088428585170c1a193c5154785978e4a2c0748785043a087c82e808f002a142c28a81290ec6091c1f9882e930b011c21288ec92cf09cc0408bff251516865138a4314a216844b3497b83ca2a045e14971a526173a4b7c003138525765198a4905fa28ea367c56b0d9d254629992b70b25241e3e7875f0fc23252475c76d058d239e7f48cb291bb142c3b1473f8e7e3d2a15dc2bb1455236e88784790ca523665238a1f138628e4532820f03812326106821f08e3079423842bb948e25ac53082bb14b1117e28a851d0c46117a0a3d05d01fe012c0a3807c918f173c7df8b1e918b131c53048b1958e0cfc4c748579c9208ac659482f9b5637b46f483411bd52046110801f11611e660c484ba8f0726544b8834d12f51c56014845b036d1c3e19f89708de30ccc1a589848dcf0a2c19343cf879e23e236fc323022e0a7a365c333069625ba356c32d030622b4194469b86ca1c3401781ed022e0bca33ec857059119ae297870f0abd17761458b568ba341445044599960e2be426489968a4327845048a11141e07144f744db93ee) (q (ReplayFast.packedGroup 6 0x27c0638c9b18c20fcc32b84c3168e136a0e9ca0b13d611ac4fa40e180060a1c66c80290b960ee413b827903a6053c1ca8009071e173409480e121e2159c2b285b717a62ff49558a4d11ce18c42b5857110be32346d482330ca209221cac88f026204e403388c704d90a1e0e980e10772336413b82790ace15942e685cb005205ac449814104da2e2447b897b0a4e1db41438009009620ec37c809d0c622be2143c2790b9617342b385650052336413b889304da25ec29385e911d5074e07083b919b209dc13c85670aca17342e5802903a2074c0ea815b00ce09b447b897b0a4e1db42f487c1023a0a1c025802f013a18c463983179eae28aa143c5cb0b9a09e42b385650052336413b81d504da25ec29385e90eda056c16340e184f2336413b800300522884143814f19661f7c3fa80e109f10a1e51083b919b209dc87882790ace15942e685cb005205ac449814104da2e244bd809111be149c3da86f90eda17a418b82cb0062002441d8c33050e0fd41ca87570d922a6c6a380cf2381288666c827704f2159c2b285cd0b9600a40e881d504da25ec29386510f690be665782f915520c045104cbb817e02dc37c4cb5829e32ce3ef90ce9963343c3bf8de48fef043c3fb46538ca62dc43b24cab8126303a630c67917920b2a609cf731f592b3e0018968906720cc27549d1a05a20ea4abcfbf1a1520968098277104a09644fd482593a226cc41289b88cc7472c76386631d7d24465338af306662b72480c90112ae028448849999332329a3f2ccf30fc92a865678d5f154235a25f5d12b18261ed24edc9db1a19264e2db8d0918ea32f449b885718c214cc4c98bea9503000c2db8d091502244263ac0030b6e2eae684891515032a044ed80ef19662eac65549db98ea341401b89db19f92a0665d80ef1a19276e2a18a8092a326cc4a889da950334344678d04940b3acc74d8e4b196a14bc54049fb9d263a3c2978cb093a327444fd834513b527ce4dd89f3069a281265cce9f1d7a32e46808e4c87a316341e88d3497470fcc12685c90f663efc5af84b11745344e7628e51045632fa38ec71d17d5342693d8d089a233a846598a811c9134267598e9b1c962eac68442519a2239bc1288ed29a17173c2d1842b1a16026c1194d0b865e2e8a681c42b1eee08cc1964b13962610c25e9c79b1385279e6818bd3082a279a683c001005d340e7518ebf07fa3ab2680c03716f532c67498cb11502391a4e8c353069a27425d1c5cf078e00045d142ed847e0d94310832105d90e2e1cb838b119d2c760148b1d0d3a43da675ce2f090e35425a3d2ab24fe2d1c6754cf39f4a03c2483c90713fd31ce63989fe99d73fa464c495186ae253a461c8c31d71239e4a888e70bf6379263ccde318f2374a5a3c533168e3fe2672d02b0ac132f665e8e4f04563b0a5e9ce9f08063a6223ac7c108e92f263b68b608b232f4c56f44098a6616441cc438f87e60e3c68781b108110e3e1fa838f1a1d241e5e4891487eb0fd475192b51d35239e95588e709fe14cc48349c58042323a4aec95d1ccd161e4e289c90b0e26ea671c29d0c9d3386089829a85f7278450a82fb13ad0bde4dc89b513660bdc4db4cdf9706101266ec6c31f7d33660fe86c306f133562d3800325c2433a667c029103d332610a8276998f0824022809122561be427c4caf938e26d417d89b2991b149c562857697fb1e6c004813902620b1440985e917fa149a639cc8d0f3509ce1078273144928ee120826c85f30c1c17c8a3a98bf128c4b140e38892038c83e4951a55649fc4a888e69203029c05289008e2f17f46648717014a411a50dc5b301ca09b249bcc5f18e608b41138d00848b097c49b82770926091450d8242993b14cc8f648ab812622aa64dc4eb084e031a42bc8571d412ff611f8bfc926f097c49b4c91880a07a43114c8f803e063443f4c8da55620441298c71044e3382644c27704fe03641364c87844e368263dc03700dd31e61278da898cb14bc2998ec2850f3a946af82871d01318e6b38d5d04a23352630ce6d195e08ac71f4c5f9a1a31d41158cfc8f371e6c6f14c5d83f209fa62dc113053d314618f818c8f371e6c6e941a38b121ad40d14c458ffa182a621c7fd04fd3106131921c987f21fc83e427986c209e22e1c5890b852806089829c8823465c50042e588220b9474d4c3988a6248261bccf90326354244cc329065608f444c498fa4ae0dcc83b8b40866f29f419b8aaa827f04fc4c78a8486cf43c413e427986ce09de13c8276986b4084223433d95920cf45794c2f906a467a614c029047a00bc3868ac6982b13244bb48099b5631046ca47ed9c42121c6a445c9901217243f64b2188a62c825e9cbd312511fb63f68f1308263482607c5cf1f7e488a603cfd1250d2ff630485108c97457c3b2864b053d2fe65a1894b08a22c925f9cb31165e2f862ae8a088a47148c4d14bdf95662bb457581c515912b8e1fd8f28952b113454a4a919c4e33c41298dec8f1b497c3c64a839c42121471449739746173a4b4c27720fe09fa1c2c385150625cc1a78a9084f3000c13c464f9872193a1c2c38515c60d544c64385868e0e12470c8e114ba29141a7896897b72ac41364b8f9e622e3a5e3d18b088d2ac65589232918f2ff40f64821918e10aa1edc3ad07b6149a0edc1db10412f0e223905a972b) (ReplayFast.packedGroup 6 0x3c0253dc0a31375092e12583c68cfb43fc33e4a25a2f6031c854829e939f2f1c50d494f96ca2932387c94f13660cfc4e7411785360a6408b90228d671acc53d870f14492a160508a26833b25d45148a9d15162a1454c86bd0339240e052890284d709ac606433d867a2a6a5b2c91b08a6298a5a7c07b0d0922f65a782b1856222f46a142b185620abc6a94b4f9ba6379415a8d40876b01fc1da445b88b6404a5a3c6a511052c860898296899b48942664b13998603bc68a4b119a2e03bc6624b079fba416c13641cf81a2073a580ced71db239c46108e5495ff43dc9014add97be2b9a540ca81091e12046be424b956a49da0ccc199049512266a48e21091238a256bca811e6612246bf4a819b063cdc2418f3c9307260c18a4a7f8ed2381c2968e02934326845934119823200ba224c82308910d8e1b1829694d700bc4118b84803b00a48ba801c899b2c3c2668b3e8333065c0cc8cda89f313e40174a5f83f21a124a1c93d1296131c4a14a43966226b426a8b4494772f0c1e34a21806e00f463e49d5a30228cc27745238af61832269c4d30a45260e3108370889b1134583413f827e0d644f9882e927307740ea81b285bf0b7416f83230cda07b231cc2b51a9d14661548d4886b30d644c186390a310d6631c8359130511365908939089a251a4d0cbf90bee43ca239c47313fd208e06f882285570c144d082aa86e30dc418a459993aa2a5c5358a9d0b3229da506c4ef2302058449d42ab855637b2505cdcd1b2208ac64941ad835a069c0f64a0586aa37da2ccc6b9112d11fe2f690f6864707b41918a0086930d2423f859893f731bc94e49f599d203bc6f6498d8f8240d22cccdff1c0d0d2671b8aff1c010cf64c68a8c866f0cdc198c33d06920cc456e45238a46166219bc337150d27ce84c919f06520c9c2f591c493d72d3c6b649e7a3a62b7a269c599098a134c4d4483190622aaa4edc9af098e26a24ced05d16fd26068a789809327297c57c498d898a2a924c0c21f16fe1b7c2384979a1324392245cca91c7608ac6d3447f891611fc7184955941a0d0c4f548e79a9e0ad471d46ad8d5a231e14c920110c51ab619686ad03ba4804670476b8ed6084a452cfbd0c9d223e01d8cf085570aac714487993562424228899c80c7018c14d4857a1e22ad450d4825904a2a32182c3051bd920fe4bc8aad068629fa412cc39154d0c1671482b51a9109ce13983048de30a2c2ee869d0651183e3b790368ae706bc0d4885c898315cc2c943d1843e11c4324820d03ca087c10e8b7f08e2007c01088a4865f08b471942ff9346028449e42e59ae220fc77442878a121302070c0e107a20a1c3fe8878850f0b9430782ff01c20f440fa812f026a1bc4001832f029e22ec66c828685cb0f443078137026a04bc17f81f501c2000c378882505ca2d644f348258c161dfc6898ec71d4a3b147288cbf0a5600dc02791568de300a419783c70862069405b8d068c1f0bfc82283d087f32b5c5808d1f1a490e5620583f91d910bfe66c82ff072a0a1e1e881f501c2000c126896904ee3c2434b860f001204dc143906720410e561ca82ff01c2404c4aa439585fe33641e884e104ee16dc07083f3111e0f440fa818f18ea264c2158d0910ae32f45898261204200ec219869900e205040a788c708ee32dc8d98c8085ff33641e881f503624b0417f80e120264a8a17fccd905fe0f440d881d703ea224c07085b704ee096450289fb20262fec41282cb13e634441ae840b1186282217fc3d101c200a42db839510490bf617e82fe8ca31bc492e898c87a303841e8887901c219441e8901311ce07f41b086bf174627fa4abc04f0a8633924aacd0f150124de26a895a85fb255418482fd13010fae4ab83ea918f03bc730488f926e276a20dc91b014625aa1e8c88f118e194407084ef07a227d44e18937195a106c20c8f110452396a4fad01313750f460019013120227fc1e88a1692af255c57983571321255e1a6834b135d223e0708651111e255c1268f092546231a4abc1fd0d86255a475cc3b161d231e32880e1000616dc44788eb09de0b9446348eb8ca2038400185b707e62eaa473c0e103fa1b0c3288956918f26ec48089da911f038480946518006194402290cf11e60234434c27911f1194607088690ca221e635f8ace8ca321a44498003228e031c11a865101c216dc126842712d209dc784869704da404c1f988790d064a8c8518cb890f3237c5b2921890d303840eb86c30006451c3c08fbf08b9194632880e1065e011400188f3219e023447c465181c2075c4499049000608d4063914708461e041d2845d24321afc28b8b1109d50c164dc89c7060a26ca318c0cb0ce9183e2158a4289f31be4033446b8c423c221caccbb24890e3e37c903685db02544344287928a09b211ac01921f5038666c85cd0b9600a42b383b904ee09e40708c831e12051430f869d046a4b041ca89a105da09b40ee832c846b000c014856701c23c24310869d10f20ee466c827704f217342e581d103aa07d4136857f09820a1c0948bed193608d447b89d319610a1e1dc80e1028a075403380290ace3c2431085cb19b209dc51d860f005e056c02583b901c205140ea8067000600a42b38f090c42172c66c82771476183c017803110f2074434e826d0afe130411f81f502b615ac13c85cd0b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab43278aa90932087401088330aea25442f984c71456236c41f855d1c4a080400945f39ac628aa2baca9b1a861b746f844998c9e19ec014888d031200bc2638ac7253a1c3c6f841eb8cf609e401481fb000609dc36283150d962dbc24c8b7704ce085432781eb0f3212ee2638df08933223434d43959bda11ac1ca8df488d72fec4ca8fe1192d0f4e2418ee8862f01d410041c583f61f7c001864f1be232044bc811306de0362009c01319a107065978ae70d7a46943a687eb166215740e086350c2e2ae2009cf1f00a2004a044c1c51411004e73e8f1f1d1a3cb46688d8b04060dfc0828575011210d401a80130eee0f4a14dcb2f0aba2cc2113cb870ca9066657484fd136901d64cc8d9500ea3f842a186e309323b4a06cc6e9188e134a012c1fb01fe03640018689004a1c64606402583f63fac07f80d70d120ee40cc924f20aa0efc06c80d51faa417400184630e3230fc347903510862ea485a84bb0be600941f68178804b03a41f984df0c720c5c087829b08d614a401289c31456299c53285f5060e3792012c22700490c5e3c683168be7423427444bb8862219425d8ba110ee134c44e4025804a17cc5d68fe08c7303a431c8a5890874a5c93f89c28d130664927905503f603fc06c80d701aa3fac82e8689041230341218b7117521454286851d243218344f4907b085a13ac5fa8c3a838b283c4ad89e1142227bc26481c48d1307ec07f80d903323fac00180e90d122fec22d89c3252e00942f98be917411a260cc81fb01fe036406b80d5249e41547ea905d009222dc42186890a16280a421c1fb01fe035492780d720aa404c4ce88431751280e0fd8b7f0d121454501499d83f603fc06a924f20aa035c02488b720260bac4e182fb14311d3e1298c9683cb08340f292c120921d3a197c32f1bbd25868828a60896f12dc1f7489d9432321c0124227a556286401285f324ea089c68e447d80062ecc23e8c88906704549008b888c7300942f9889d00a231ea092c50b024916d645e8a2a8af7182c2bd860d0cde142c2da89a4833307ec0cc83131875148e786831f990a00b46198d5681330264089831f14e5066613c8cb106ee000c31c81990c1619bc5e0826f03f603fc7f580d70a46117231cc199196209bc188827902aa07ec41986391091231e5fa84ea90670664658837704de0c4413c816103f6000c7f5878d1456193c463863997ea20ca0ccccb106ee09bc0cc860b0cf2192460c81991962182c1bb86790bc2183429d8c76833332c4137831104f207ec4ce8cb106ee09bc188827903f6066407f8c0d04d6145428e857d134906660b081fb1fd6334c00180e90f1a06644e1887707e610c41df928b0d1616b4933884d1456349c31c419983320c144b04cb183f630ea59dc267167532be04c831f232a2802291c53b0c1619c42914c81822632023c1c0510f051a6e905869a993745bc4d547718a62165c7d28f9e8d971b2c3b84c939bce31ec64b4c8d8b7e0802610ca8d18422aaa63dc037222231ea3c1cc7b006e45723b8c7830ee12d1e5a38f08990333849008362844f3fa4113918897b32f646f94c778f1a31d62e484311499257e4af895084b712c412d46d18a3a324229ac5350da104266b78ed11de63a147738109109d077e0ef81dd02260eaa639c859036e077c0bd8a01061e0a7a637c52d0a5638f2630d09722cd1ab60fd8003062209bc1bb86ac952b2a3454a8aa698a309e45c54b0b8132314231cc63909151ab658586df0d5930ee07f80d904ed30e61298cf6986746bc03a4877949a21dc5314b0b83da044c58545199b9214646f64c279fde0fac77649f186720d4c4f84b1f963e25325dfc72b0f012cce5b8878c96570ccc1a689f09513291c5df896a940b499c345824f25150d0e4b58a67068629024e3c3ff096522b606381af11751e0e5448782914b2294417411d805200bc08e80c086c70d8c45644cb9666132c59549c190ca12ea4dec0a118ee08ac67f49b982f606da4dac9b9136a25344e480af138d26ee04680e692bf2c7c1a9895e936f04dc27749b1940a26ca4a9c3510672254a385c9bb136226dc4de870b13812b2e26a91f2926f24dc50b46558766111210dc21b0f0d0a1e11b9133050d13362668997135e132c4d44551843e154432a8aca984b24f42278b149843135c4bb4bfd905e28225e7c161141a06ea1bdc37b13b52e0e5e782ca967f08a4712478b9bb6327c1168e24865f0cbc65143ad875a1e2a591c0970f15131e54d8aab098e2a92262c4c509a22cfa08ec8150239189635a8624803b44ec00e4b0b81322c2a4b6c40f164515e61b0896c84d715e413548b7841622da474c20711d127a628489e8879f057c1e7497b8d2a2e0a38ac57912f507de0fb871490e70114439462588a21892415c09310552f7e1bf8c2697a72b049514bc7882a309258dc3611635279e4f38ae693b7276c4d14b8d971a05aa502c9c9129a28144e344cf94ce2984267896a908b211449e4bc3889229aa5d5c8bd221a3d5a5d1ceab1d4e39ac6108e4c88930ebc2244b8594c6136626c891a930f0ccc4c34a5d86a20d5452e4b1f86aa0d444e44a29867626da4baca2912ea0d5c54f4a058bee28120ccc199163d2d965b28351068e291a5b2c96b068a264214bc10f052d11fe7ac8ea4852f443423f8296953b2ecc13f46518ca2) (ReplayFast.packedGroup 6 0x7ec01280f9002603340b081d70772053c05a822701ea2ea4664888c844f004c06681fb004a03e41df816103ae02d4001868f175201341f982d101d22f4c64a8d1d1ba9075e13c83f6819b009400983bf01f20334113826f0ab2000c231819907720b4416581fb03ae04549608063058d0b465d68fe6858f07ec9608c07000603a4163859915510b1e47f91710f06351a113c0cd004a004c1df83b9033241240018029059622f45dc822709de13a454d902305a21acc34b8a49074e2a52113c67b0d9630844f58a9a819b0094009855901f207ec0018155077e0ee413c846310a604540cc80cd06260c4413780630c9e2aa460385988333000c2318537216a181c827847c819b09dc878816d03f603e413c800308c604543ef868f0e32027c07480cd061e0b2408986df106a30ac0cc84c309d213ac1f980bb08fa19d4017904f0d62013429482270526301c52c42938a52266468e9075049e36b2113ca89133234746f341998cf620bc2138993184d03360fd80f904f2045418a80cd03322ddc0e2c64f0383301c54d419984ee07ec13c87df01f2000c644888d1e8a1a7c4028a0101762bfa066c0030cf620bc59786cb14b226640668b770c9e2a6a066c0e91bea305c2c58c9280eb3bb47678cc5101e14cc7f040138026009407c81fb000603341e38279033209bc22d8bff038201140a78b1b079e23e43ef8bb307e600a41bc87930d2a01341b78f0900ea13dc113818b038a25544ac422789d6428c6b189c2838306640128013019a09e40e08bb303f609bc22d80f9044e0d742578bb909de1742113c2c708f2301c50441c1802603340cc826f08b6221430588bd13ad06660128013019a09e41e380f903f6000c0e08045029e1f7c5c5887302160fcc0f28c8908fa404c13b8ab1168e01340cc807483cb081c032802e83830f1c0fd92c102d6050c13b8ab517b50336009802501f207ec5c38279019a09bc1bc88850d260704113814f02620f3c47c87df084a079425c847906ba0b120f2c18d0de20a4c1978a4313b607944b0830118f10a4e8518db11385089e16582c30a7624120e0c885008e2c6c30581c1117a404c4eb421994ce13544b541e595862aec26a897e838b272c4f089ef142a285c509895b0b3e18642d585f51595033613c8025008e0ecc5c3801301f207ec13b8259019a07941ae911d0a761d8c05a8bb91836262c4398131057e1e4c44682190389079613b8259019a09e401280f9008e0ecc00981fb0006079416582c5029e04c41e788f90fbe00bc212888d043219ec13382150d8a17a436f89a483cb07ec35792c1001231e42da41df9742388a0e2c8af031a414c14986068383081c02381fb03ca2ee446e413f800603a418f8bf2802705540fd802504f21f7c07c885302c2000c009835d03822fec1e3813f06260c44137837709ea2ad40ef9053038a07ac1258a0524ce1a2c5158657044e15ec337843319be10f460884f111a612ca113d29d081e13c44ca9051256d07ae3878953145225320e2d05301d24a2c0e283f317ae06343238ffd09620e544eb41c5a51611ac4eb413f878e09e407c81fb04ee071409f83eb062e07ac7c786710cde28ac59d822683d709dc13c81fb062e3e3c0f590530d650c5e18a8ab508f904fe13b83c701f2000c09f8317251628ec2118c4e862f07ec6f6834104ee000c55a885704da2e8455883f3009a01d209fcbfb027e4a2c6a18ab505b637040828de720a2397209fcded062e04fc6fa43419f1e275a09fc9c3027e080218bcd6d1dca3b3c2438a08838b09dc13c80f903f6000c150860b024a0c540e286710cde2cec50d9219009a48441f98b6500eb2fec074928b0536270c4cc8075213a3b4214dcecb1fc233020e2c2a1062a182c0f5905324a607120f5c2db0bca09b4191903e838b37b46f98df1038a414414d41c59412284c2df8d71091a3b4a0e0c279004a03e40fd801306ba05540b082f5170e0ecc023911d0a7631445ae83f3038a0c3c189827703820fac82992528383000c6f681eb2516350c6f8820d1bde120c0e041eb805207ac362840d046e099c45790a3160107ae8c9905301110716014860b024a464c82980cb1ffa07143598a9b154a30546f841c581d23d8c6f68df31bea36ac6f48deb0b7e0d0209fca09142616fc1e98d708027009407c827910a605540b08013078e04fc18782c9156a11e46038a09140a296209fc3c704f203e40fd8003027e0c4455a81c503d62c8432783170e1e281451543178c9e37b49458bf7136632344ec41eba132231a0e2c3c706222ad433d81c503d62544502884d145d07ae94589d6838b0f1c1888ab506ee09bc0fd82790fbe03e432788a5038a1ab44bc811314ba0dbc06c929d12b104fe07c81fb000603a413b813f03d628ac54d83170d6627cc6034317954e29241138b77191a2fda113ca0513ad07ae18a853d17f600a4327830505b611e450d826d18961a5c34f85b10c6245f436583f31bea4a2c18b89b0827f0c5413b853d04f200a433d813f0d8a07ac7a2864f17ee099c17182171456228c100882f17e507ae16d847925162ff2009c15503f6009413c87df01f2214c0148161170e0ecc0238227130a31441f9839d00260c3c18982c904ee11e408986df005e12e44468219191e099c1498bca802719ec13c81fb000607ac188826f06ee)) (q (ReplayFast.packedGroup 6 0xf5e272917a84d7110c135844486bf0d7c6ea41ff8d8207fc1bc40638bd2018a1cad0711bc102761059149013a25f21adc35b07290f4e595903a833b1a7434a847103390f3e66c827a875f174c2ff43a78d760c2491a43958c8213cc1ec4371836204721b0c1d90b220c244834345892221d21a0c19312d5058e159884e82bb1c7411c411d82b60d0208cc05b040e00fc07d815d02a2058c466811d023207b21a0c01319690c96009827a817b03bc05e431f84b209da18bc52b0ac2425c7d642f38d2a1b0c1b842eb90fe278a172d249141d0b8e34a881c85bf07d403f8b4e858f19c433786a70ad10a6e0148019004245ec0da4293a2f60a72144c6490cf104fe0ee817f027d018e16f806284b7004c13f42278baa0414499420994261ae450a40ff81fe10120fdcf071df2100c78241e7926e28220f0c2090df207820f2c6650b2d078612482470c1221620efc4e50375075e02b80e6833b0b8c10f41998822161a0bcc4e50cf503fe2be824681b7109433d40d78d0e47ba06aca8115ad02f62df87aa81730b6c03140818946100c4b1404d81ae036c0f08bae802709e402680030d1e03fc040801301aa02cc05e80b903f6207c307880d17e2035c43940ff8026035402681fb00060efc0b0815508c61c6407c88b510b204544718c73178a0664164817881ab004c040924f20ba1aac009808120ba07ec07f80d51465060e23190b4809b0204026407d84ee0c4410f404d802607ec0268137026a04bc0c18ccf00f9060e0fd802911290136026801303f619340b5404d82c2013203ec07d10e5013600981fb0006060c05c80bd01f201343b1850f0a2614ec40f88e3116a0ecc33d8c73030216bc164864f10622a54711404d830603e400980b3017a02e400180e9078e055442988e310b205ec0c081f708ee079402683af033a222418981d710ee2e84914928b253a0ccc5fd9267081e0b1c56641d78496270c6f6852113ce0ccc4f7419d878e004c0c180f902aa238c0fb83af016602e4429817b03ca060423b8859017a000c0ce831104de44841e3801303ee0ebc026800301d2075c43b8a051741075e5fd824b138637f44cc903122b506760ce8877152a2e8491483452515067693b85d08307004c0fd893901fd05e6327882f15350506343862e827f2f141364109a03a37f206cc4e90b91033604d84b70cd9032612d87b28027020400940bb94321a0411486d6816b358474d84871d5d01d661a8856804b17ec69c8a2e802701d40a78025002644ac07c81fb0ce60fdc122888d11f20f3c085816106de0ee41d9824520260244620912b013e02d413780bb0316408421384c309b502ee58591b905d60b1421384eb0c0604fa05ad12104ee2dc40c58bb32485022629585bf11f6308a03ac075004a004c0488209000602244068047016a09bc57d8719078d02d601280130412022403a8bb9161207ec0b5814302824b0489580f9016a0b2c161835d0bca0a7c3b2801300061004012809118820e9c06c84e91be2077c93f922910ee0d2c17e8dde816b0094009809104120224406804700ea2ee458481fb02d6050482492c1225603e40018009078e118c08a90b5175627440bc819c81130094009912b01f2214c044831104de089c58b8afa8113004c0128091188201d41d381fb01f244ac4298089016a3e3c04c829302aa000c200888d04ee0a8410483c708c61c641448ac50f6a2d84192818b0306226407a80d9017637c4064922910ee0d2c64d89968193389c7828f33193a35fa05ac1fb004a004c89580f910a632bc0488c410112055403a83a700060f1c231871904ee10040668315022a42d43da888d0d2a1a7446f87650c9e30a433a84eb01761b2c4078a8c81130094009809101f244ac429815500ea08240fd8003008e0efc4c280c9073a100444680b5031200bc7c781830112494c94540b5841207ec65780cd130612648528b4a80eb0ecc012801301223104895820901f207ec0018075258205ac8248bb90286075c1dc825904de097c80980b5021248fc16582c30aa6045419084050d8a19c42e8410983f603a4504810920662e04305880b08b104265da84790a4502d681082491f1a0f5a03ac02500260244620912b00ea0c44137837715f610a43684075804a004c0488c4101f244ac429845702aa0ecc10481fb01d20ee40848f8f04ee026414980b503ce142c28a8517075a0b243da86070b2a062c09f84d3253a4a9c03a429386ba0b2205ac1fb1f1e000c89582c905261b1411b8be30c4602d46484293859244ac104924d0c0a04fc21383db11bd04fe3378671192104260fd80f90122310422b912b195e0c54179910904ee187c12c811503ce0fcc14986cb0c1604fc327810883cf0244908921903ce112c4e7429381d20fcc5fd90a508463e341d8804d05260a6c95382c7a51e347463e848719410a6e5b28a9a85272fec00180e92516282414d8a131be616fc1724227812231041378377085219b20ebc09115f643140f040f58ce219bc33640cd995e0dc205ac32517d5004e0668161029e00940228013077e03e40fd800301d202d41b0826f16360f3c08587df08c61c64347819917660fcc28d83b9206a149c5d482d1009a2234813849301ea34744cc8ca91942121452c40f581d2379c1498342816b004c0cc80cd029e009402281fb18a2) (ReplayFast.packedGroup 6 0x10145ae8be505120ba414f83650ffa24e4272827704da090433c8f71005e01ec070467983b601fc92242e980320084298428985ce155411180210d1d032e14491c70375015e2f2880f0d7e015c14480cb22520af43fd40cb80ae203c35f8289238e410c2f2820b214a032c408860d057a19e417840578bca082c407872f0d7e19bc0d78f9b16ba183420286ad05d20a3417386f10d0e038402b803f005d1ab60d781a909ca1afc35680e1007e3c5c512481183f21b045ae8378901f2d74621480d80262a72405c0290e5d20167b8801922c51fee09b81f5214a410c47290df208a1a1c3a7803f0f0e016c1784005800a4462372c0050dc91a4600286908f7700143dd47b7800a1eda3fbcf63145507860fa82ed03c1087e02d8f8f043d1aa635482228e7f051433445538026246a293c0630c9d106e29b85e90a4d0c8e20d8a4c8187030c0a681590d0d016602c80570aa5007607d801c85df1a7419182ee8b1b1cfc5168a8f0b1a2ab23efc6990db90fee6ed8ce70826378a029c08707f6014a3e0cacf04b51eae30b83a783e60e9a3c9c1f3202d1e0e0148135029619a23bec3b9077e038c1e280e08ef7185c5944779846209521a5c36925420d2c4c346ad8d521ab23bbc1830eeb1afc09447718eda376a1afc35f1c051db659f8d9c8ed73ebc047c08d011e1aba3b2ccf7254a37ca2c5d0a520f2110c2bc86d084f309e42c545b584f216d22bec2790af91d8e13c88ca8e9f09e462d471d84f22332176c27905d90b1e13c82c6823309e408c42eb84f20baa031c27900c51c5613c8cde813309e404c470f84f232ba386c279164101e613c80788aa309e42a846f984f226320d6c279035911d613c84748def09e45e4457384f215ca378c27911c51bb613c88ba8dd309e464846df84f22e2236ec27914011b5e13c89c48da309e45cf411384f2044a2bbc2790aed1b1613c8b5e8d7b09e438a46b384f22f8a22ec27908b91abe13c88be8d5b09e45aa46ab84f22dfa354c27910fd1a9e13c88e8800309e400041e984f207a2352c27910c51a8e13c885c8d4309e442d469f84f2214a34dc27910911a3e13c88128d1309e4405468784f21f7a342c2790f8117a613c876c8b8709e435745ab84f21a9a27dc2790d410d7613c835c894b09e42f4449984f213ea239c2790949042e13c810a880b09e420241ed84f207b220ec78d17090c0e133925085b309e457e411584f20452123c3b3084d05ae15f8774827b004c048860b237a182c5c1809102d604f430587e3048e1ed411b85290a6e004c04890eb0932487c009914705860a2c111901307e6079c16c8423088e486216ccddf1c020e5c7198ca322b236820b5c13d0c161f8c3da8091017e078414882c2827b182c009917b22c60244062804700fe0c0c063809f027a14dc5c1413d83ea05ac09e90491112004c12280e1202609fc13d819908e61b5462982590d260b0c261917d05020f242ca84331c0a16ac20e87790efa1dec3ce873d0dee1f6c5078a151386245450b8a1313c2185c24f80f30b862de416c4681822e414a33fc0171efd19e610b82768437155410d467380262492336c6030c0a149a334c27903ea22e2298c1f50d09106615a84190cc214c2332c2790d2a1a74352832d0fed0ff68508f2307fa3cea331d0f104ed09ae8788b7104d5038e2d390f101c506762108b5882bb14cc0ae40ff84f22d4c12f801f033a03fa094c2790251174613c85d08c9b004c7c5464799f637dc1298e3c89e309e427842a385460abc69f4141828219a231cc62b1aa5161e20f85868c6b14bc8644631a27a30fa314cb031282113c58c461f8cde19c423846199aa2093c69e460f98923812300c6c106ea097c1e84535807a124429a455f8a02157a2ffd1f50a3d02c62df92b3016117ce1158b7a8bdb17b477742bb857635ca2f7c1f9036517b60cb81931a6d14c629885050ee117464668fae8a6b14d45ba45b591da22d445645318a62180483187fa801703bc01986e30dda01bc0058fb28b63462c5c090208b5733ac4fe45999a9200d464f459798e21d3c653458b8166069438688b484bb167c12e41418cfe0502147c517051e088a065c0cb0cf1161e56a8763002e006445443f790ee000c1fb411b82360b6c2f78c2e8afb06bc08a457b8026031a290c6a50a4115d613c8872823b09e408e437184f20dc2224c5331115008e011844886471a8c19145698026331a0e1c05d0385158602280c10aa706ac13c88708a7b27ec945452383ba21b21c5c52b07150aae15082aa898314cc26045218d5225ea224c01508910c8e2f683228a3709e46594515805218c227bc76b238113ce29383df12cd13c6176824689b701247b544d3920225ac53d890c87d30fbc59183e8896f2c4c76d44839a9a12062408d53090638c2240c481091e352a259c8111ba51286599842a8433086452c41b583ea06d224cc0310182334a23fce250a5e37f223ec8eb132511ae01f8b58875306ec4b540539f121b24028843500a60ea222dc22d08b3080471c445788ae11fc760445788ae3adc2428e9e88af3d642408e9c889706c433d443d8c521fa2214c27f04ee16a413644118cc63a5c748865f1d290e6e4628a66825704140cb848d007a04ac800839a881b12848cf44018f6a2f140d943f7949a246c2278a5487b743dc1ecc26104ed))) (q (q (ReplayFast.packedGroup 6 0xbdc32381e10c561c6461c8f4887fb0be41fe44bb8302069c0d68161026e0cdc17b827307363a4217bc181034a069c0d68161029e04dc09781350f1a078428e8b4b0e5e12ea0d6c161029e04dc097813503ea004c01487fd04ee09fc30487f50b5212e435f81ed0aea06b400f899b0cf642e4852877705de17b4214878d00b60bdc3fb85c08eab0f3c13b470f8a3a2b142bb43dd87ba10aa1a0c253068117ce5e38505106d142e3158e288753027c1d44227884a089a144c6c1051111c62d3847083a300dc2f940cd8aee0332065c50b03a1025604a80ca8c6f14ec31b409983ba0262297c1dd0e1d008e01080228a27000c28944f3805213ca06cc3f301b112be29787cc850f12bc14343ad86d2263a0e8c517075902660e880988e1f074438742b38d5a1b94248835e854f0a9c1598d3e8d5b37943568e3a8dcb35046a782291a750a966a98dd1054a2daa103c2070a2e088c28e85e517a90a3e305828f0c0d1b763a782c8872b0e546f14699814224b42c489308ccb2a1448f461f8c3e0b5a051c0a3123a029c485461f8146029c48b45ed84c60924322840489db1b045fa90bb0ce907fe36086d503fe031a25cd0ef0006015c4b74149829227fc1e0820b877e1e2a0a4c003077e0f0412687810bda1a5c2d285a70b52241c809820b04ea13b400a81491ee211e42ff917d0972211c19745ed877e173c36183b30cc60efc2e786c307820174001890706c2404c13b825f14320fda2f5c091243d16d61e2862e853b30f4713410b8a762d7202cc03f053a016408545af93ba29bc4c940778aca01da2c6c5cb083515f64478dfc89db16a42d285a709da488a2b4c013164d14a683e89708137445404d81ec81ab25b406a8d348a4f309457c45138b52169c8ed44d1949e000c48c44cd817e012a012c025221512ae0148bbf1ff90f3e00983ce8753047c2618195075106ae584878c821700a48258091034a06ac45b802f11ea098408544898cbe123c54f414782d2051a23dcd431ba60a946e0444b9be630e471c434b86964a82207c61f046d0f2e5ce8e74867b09dc6e291468147028c052896a85af265c481896a852f072c4c84293939e097c42b41f78026067205ec0330a5602f20f1c50908e9075601e82d6836f06ec266889a81ab25b457140b38bda354a02ec0471ee20efc1d9857b01aa004c0b480b3044e01740f1904320f6112c285850d1f96111417081d480bb017402380131e2e15ec0db86ec83ab03f493b80f91c4506de0ea81f9085103f6483929d109a499c2078b0e80bb004c06a857b008e3dc4896805d0a16070c07e81ab05921d1c8a640fd83da1a640d28c6d059103562bd804707823dc4920805d844e02cc02383b3225a14342898fcb0af603540db80fd00ba05847ab405d834a0a5c0b0866504f2017478440fd889603f424441b7a0c215a207ec4c71b6203f400185af152903f64128c5907ed03562bd80b3225a143c113804701aa11ec013802103ee031206ac0b3225a14347e582270af6239432a80fd060a03545458a9915260cf41e58f2081fb02cc896850d1f96089c2bd88e50caa19ec82185130a1e0efc02383b3052603f40db881500ce1d5425540fd8cf603f478b84ab898e36c41fb429391ca410c32787df01fa3c5c226878121ee0a4a244c33d1c45089e059822709d10d9e15085271179089e0598f9b0a1a3f2c0238f71077e0ecc11384e700c247d422182dd80261132113c04706ce089a155c6e50f59089e02380b31ee23e747cd80131e2e06c41828599035206bc0c785290de215f4273865720460b7436e8d491c52122411340b3802602cc02382ab06cf078c2da42ab86ce02cc2bd81b1008e3dc47ce81af1e2e426437882dd0afa138c1df865522be1e0422682aa85bb0b2c164811305ba0a7a155c2ab0f0213421b3c4ab01663e6c28683b301260fb47e38366895706740598f9d0af615f40238f172132138c0d781b11ee20efc32a915f0d261e0422682ab09a20b24255874e89a3163471340f993fe285c2688a08816717ac1df8047076644b428785130166067406287470f324194046878118ba0452059c18101f203f4059811516922b844e045eb808e49640639211170e03e407e84bf0f3217ac08a422798d2089c744434b869622c2397c2a1104d13f627e8f9687370e6c52c419d808e06721e9c3d3201e40ea36bc2351f0a220a355c6d70445154635581810aa11a3621587b3132d199e3c185308aaf45948aa4435976e10d433387668823058432742ad882213ba032c5d5055a3f12026c421008e024c0328557170e031407e804d0d4d18be1df80e088db19bc338840482831ad423687eb028218bc400868d24a911b635a87d50ffe11b2356c2291b4d1a8e30f8a3c82d741cc02485e502d60afc2728b688cf3271c94745618d1e0b220f8c0290e5e07c2238c02914d5030e02280c2882b10542058e22882327e427543fd882228ba0fdc3fd03f50f5e40a86a280bb053c0ad8687005204742b0805d0edd0ba63ba860a853b024487542898c920ca4131840484db467c40d4243985a3692120c8690d5e012a105c4710441032e130824280af179402b860501960a740bd91c703ea24ec1eb81b6819705fc85480570c0a14340fa906111222ed202bc05717ca24e40ed88590bca203c35f805701961834105872f0cde) (ReplayFast.packedGroup 6 0x6960978530828704bc26d40a5825e0292099c5e90c1904a60008276824f16ec60540f98b9a1632059c07b00fe199a033c26511221aa2010cc410b9d000636183130622004c0008021018e45ec097805d00ce172c09483630dbe0712033c01302d2000401080c704e20c443a3821d0d8607f466e89bb02aa1a7c2b9813310b2060425580f88043058400081690d860c4c093804b00ce15942b385cb02521454010853114ea05642e4877f0166265a010c12700ce159436185cb062604a42b38515000209c418881fd0042050c1b18a0d0266193c2e4878d144d04ce34d845f09e1049e1df8067800205a413886c3062207f466e87810b9e23242d1815509e21e341fb9277138500060b482710d860c4c18881fd0026019c00080a5228e049c66e878108ba487c0aa8686824f004c11a85590b9604a41b188f10c9e275c1df8013046a0d8c3278aa90dbe301c5388975153e2a5c53b8bf71bee196c44b400182c2019c1f9816904e21b0c189831103fa16dc00081270f02173c1e388c90b460554278878d0266195c2ff89c3021649dc94592670d1616b427f83410f921f447c0800b183a31fa099c96b0c1600946a98df7032633ea093c3bf0b960c4c361812911e20c44138800100ce07f421884a115a213ac01281330ca637dc208886e80030ee436181fd19ba173c2d183b312e6007c119800080cf05a413886c3062207f409780670bde24e483381df21fe06040be8551024e0ecc1dc8820824f04bc01484f9073e1332033c12f02d209c43618313062207f4009802919761a1c05f812700ce173c1df82e9204e04cc32781a509c211d40e041a5825e00a40a688e502f613e2033c5cb0b4e09d41e381a5044e239403341278d860ee466e85cf12e6168c00081a9030230ac12340f5948a296c18489be80df1bfc093803d177601bc2438dcb007a1bfc5dd812702460404037849122c63742074c02900ed01ce15e860a80df1bfc08f812700de11e4818406f88f203d419c803d0dfe048c080800d024e121c37186d900e60eac1148ab50bca00f46508ddd1c16153c0378e2d01d208045b0902700ae09c417e4229871a08a480982de80e70e341668073045232846cf8c091c5908a6100853716ba0382039c5e505ce0b6c6508ddd00e608b4716820116c219bc27d4211857a21f207ac479067200f437f812302020034093848705ae1b647158169078a38b46ee822901ea367c10882590ea908a61e28e2d0452367c07ac303049e48bc8db86a321020b9c12f860b01ea408a127c3c51c5a38bc17b82451bde36d41278571095e388219cc6ff024e121c24884791c610bde717840b1c410b7e01e807322c6328216bc48d024d018e1ba8062858f108422142a792a2257c58f42a5825e412a14ccb3106122822143c93f124e0c2448940c98192172210dd181050e139a100c537058e0722071cbff01c5055e38e90ea8297150c2a08e5e808304bc0ab814b0082004c34380c083e3406c37386ca839308dc7e7413b821e04bc09d41b789ae07220d6c2d70c3e19920d3cb6b054e0a920acc5af08f9053609790be82670efc16888f10ace159423c80130052172c2e684a500ee2b1435e857708be13ec0f8874f053214240e182a1180e05340998427046a06dc2e48a4c829b13ac2738a59031e0fcc14e860f10a2186440440a5802605640a6851a800b27dc57880a503ea00a400282f5060e2f4c543814511121a1c01f83c5034e016c10d81c30cd1069e0098a4b0d2a25a2002c12f03ea004c0d380051bc20f1482492c105d618bc13f4005834e02942ac8005025e07d401480691b4640dc9608ab5197603f2002caf10aba2bbc13b85a90ab2069c5738a47000a147c5798c790bea097c356400595e2157457782770b5202942ac81a715d6185c573809f002624a428f8af3246e04f48f787f10fce1bd40798c950f020eec87b886b1bae2b2457284370009069e5738a4715e202940098169035a15642ae8aef12d21afc57985f5040232a430587e3057a069c4cc420195ce2bc45758617035a15745778559002625a435f8af323de1f9c39d85f502d2291c115910715662224543860b03c30d4c6fb41ad802600a40d683bf077209fc13b85cb0b9a159c2b2886b03c22efc28a87770b1a0c3c38786bd0b0107865788ae7025e004c57986f70bea354c7148b35180e16442708474835b02940098af115ce291c13f89690d7e2bcc2fa8e391c76182c3f182bd0402069e7ae87b4834b00a41eb4137861e1e1a052c0a5150e06940d382bd026d069e09781db05be40da0d2c12f014a2a1c165812f1276029454381bb098607d4833830f03022b7209bc12f12720294543893b02fa06040dd84c303ea419c56e830f11122d5c641807f00f6155435340a5825e06940dd84e515be004c4948137014a291a0d2c12f127606040dd84c303ea419c1988aed159204bc57982a10c822bc4305901f0ff21d147e082810c9d04de523812f03ea419c564833919d103f602e83c681f303f407c839b253a1c2a07cca0501f236c209ac5e50e9d04be0978135029e058409b88590c121d5209bc14f03ea04bc09a813703da18240b08754826f058409a81f50052205425d83cf06f21a5409b82151e1104de0d681370976182c0b08dc5030206940d3814f025e04d48718f571552131c1fe878d0f36)) (q (ReplayFast.packedGroup 6 0x41cc1f98ded0986047c02841778a820dfc313913110721efc24b861b21563a24102871280a315bc0438557087200cc32e86590cc21edc3dd87970f4a12540bb883d0ade15041bf852b00a21c4a0bbc03322950146028837f1f121b1c234817725b1065671381919bda198471441438542182a02cc0fb00b1046e14e82a51521040e14e8f17152103b62958e26815b012409d40858386170a026c04d1bfa058404240a9814a2a42042c3bf02be1e2a040c201028501366fe83c1009901ae38e8c30809b37f4105826f1bfa0efc64f859904b249dc712825f1b6603b403580811c4209ec0264081854221f431b91d6809b389c0268fdb01fa0fcc21284211c46317c70a404da3ae4474711804d01023852035cdb30406389c6a48cf1252e02b411c80850e3e1bac0818e210706041c369806b0152064c6f64103854221f440291d681db49dc12f8db30406327c7138d490b32096413d827d19e208e4042871f200a03b471081910206041408d8dc882071bac80281030da5064693b837f0702382470a8fdb0b0e372444f8bba820733c40358123230a227c2c38e1481db327c1c181070da60144075c3b31c1102b667882391f021f2438f86eb010a080c2958bdd07e63eb405691250ab603b403580eb0322065444f841f1c2a0e044b187210da618fc0818107055612a213ecdb31c4e3894295805d084a10847118e150fb23e043e488a71f2109ee12f829c809b108402680fc84df37f413a826f041509e616d837506ee260213ac3c11bf909be094832480431b0c0104251802645ec8b1424f8f0a1d343f5831c848f124420c423382d2327a047c08f21d508b670c8e35080e33d206bc0d706d5086e8b390290f7e113c5b14213813e0fec50a862b1c52104c71e4201a15611e416241ffa53637920fdc3b904d5075664b8c7d056a32a20e4c57f0a2106c65938183877243c2096c1b1058504ae28e85e10bca3d8207cc29d15f62a4207ac3f50126343a065c1f31235025630c8d4281171674095407783aa3512005c013012a14dc1df800b0772022c899826b15ee01dc21384e509be08d46014077877e002c04a8013005214dc0459133077209ac57b80910bc615fc82680770a92032a045c3b9077e002c04a808b0402109c21880df84d6237a045c5650052022c28e80f8811715941df800b078a004c01480950a6e01dc8268887084e42d4303847309ca0914825812d0c5d002e1dc8013012a14dc00582011f9e07242a484270862024c06f400b878a004c01480950be215642b285cb0b9a03e417486f70bd211cc32287890b020f8c0c180e103862ecc311847511124abc0c6800b20a22cc4573893d05322872005c5cb05d2173437b8095002600a42b280f90f1219142c083e3078a060c07081c308e617a43118889255e063423a8bb30cae0a842b585b707e6130c211808b192a28640058a58811707ec143834b01ea12dc6a18251020e022a0fdd25319ae07ec5238991014224a20fdd0150612256c35d89c3122a27b447e40b585322b9a005cd41006a230c05a84ff189a1f440058d04831b21a4098818c8307172c2e686f70052159407c84730bd20ba41e28161025b059c7c7862281bf00a4065872b09f5032e2a3871904f609fc878857907e102561dc80290196025406f812d09de13a43378671095a0f942d5841b0cda169c0c1412d819604b43f18237005203e4100412d8772032c04a90f104ee1ff4000820081bf0ee404a90f107250256065812d0402032c29b821b01be004c1df87b3018e19bc33885ab005206a425c80570362172c07c87770b020b0c04a869e825b04b40fd801301be0efc0638b8e83f7032c10085650052138c109412d81be0efc7ec8b8e8197032c0e485650466032e06580290e5642e2065c01301be0efc29b812d0d823f3c2a380cb0b9215240fd857901261b42096c01301be0ee41df87190b9209f4878844d1fa607ea078c9051445037e07883b903fe04b400980df06c243c43be827c81bf091c009824f01be03c2096c013049e091c078812d01bf12ac065c6c100520ee47e7844d0196037c2c5412d805207fc12380f1077214dc2f8822d1f9e151c38c8463089a1524096422d8ab21df411681d8849f07fc07885f10ab208043be800319b207641b0822c848f07242b282338052084e3f180f883ff084c0e482131f9e152423187190a6e151c01480f10772004c0ff421381e20ee42f8800305ea156410981d9000208b64958a1d0b21084e878812883ff1134096d0f104fa110c2bc83e882571ae42e340f1878a0ee429b80f10052389c0968533025616641cb87610eb61b8c7d1821324fa153482780f90b6e15ac2c9829d03fe2a42109cc9f1c122e646a441ff8a660e5c3b086e30eae3db40ff824524fa367450a8c9f1c12215410941ff85ea274c0ff860a825704b4713802901e20f141dc853717ca04ac14e8a9110320244022811d17de3c5c13c826f13bd04ae2998537193e04ac3f0854d209e1d6c07c85b70d9d04b61df8dfc825749f464f8e091b3a37243f08545059e04b43ab40f19c4e376c01480f102c208041df8dfd030614cc15082bd1a92388c6f6812b1b9103c61df85b70b9617342b2841b0ad637f42998161078a16641cb875b1f4603c432b86f6845303845cd81c0843b158418a41c5861a1b720e0c12f206d) (ReplayFast.packedGroup 6 0x299c35b879301a2060c52a404381ba027c00380030f023ce483f86b114ca291c4e1891b01960c243c9837301a21d4452a86f5088e03cc21192711dbe031c12f90f702ed008613b86c30b9e0c0c0008770801b00a425f9065228d001e0038cf10ab2085c64f80331c4e03b42db8a911bda00346a4819300421c9c1238bb103a238a426087611b3a140449a878b071201bc0758e20804301340038cf1042e327c01980dd01da16dc01087c50dc2010c4ab8d9c808701340198bff1f723822006c559000e2a44678800d07e61c9c5c79073009a01442ff89c8801b001c54880dd1c4e03b42db800d009a014427f87cb0d9a00868b385df1c122ffc6ce400d8ab237b40038a9119e2085c64f80331c4e03b42db87e109821d6c2808fa3126a31ac27f878b1c52195c0b540079c4e03b42db800d1a9202946ed802100b236cc2b8829d042608cc26091790f9233647c0831f000d00862ac800d1a9202943c5802100860fcc11990731bf9010e2ac800d1a9202943c58021193e389c07680030b6e010c0308079054a0a7203cc4ff0b26014428088ee80c315643e7875f174a37f4030860a808700846f6800d1a92389c07685b705420afc6e480431b660a742b891790f921f2c7c0872d0d9a140c11d404380060a92010c00d1a9202946ed81951c510036713855901da16dc021800d033a37f401e807907e6108c5d88e150eb615bc7d184c1004201f464f402180061c740ab81a9053a00841ec876280f3000c08f8043001a06746fe803d0b6e17443a3810301ee0a7403c82028207156464f8043033a37f401e80ed0b6e367493b895680f3031c0d481af081e019c03c40eb84221462006c043001a06746fe400d801a376c0218e2701da16dc01e810307e6108c5d88e150eb21d6c3668fa301d6112402d80f70539040e1c6803f1c4e000c2db846b1e2e04247c18103098100362ac8ddb0f16092c6fe800d02c60fcc08486c31955092e021819d884a01720b1c5590f16327c2db811f0b3203b46ed89571b3a1e04001838d001a0fcc08480c70126303c4408ded21ee1afc1e9400d993e16dc08f859901da389c0018bb107164b6c3b08657001a058c714860b054247b4037824b1c4103ae2ac82aa8087010c6fe819d01d638840768ddb23da0abc6f6419d81d6388471180431bfa123401e80ed07321d6c7d18e27082a000c03e8c9f02ae063c1c4407d9c4e156407685b703a2367403e85cf0d8609dc12f8db3053a45e203ec5a50b5201f2075ce23008637f4246803d01da0e643ad8fa31c4e105407585b7033a143415185a923ee36cc07c9178855736743b685de8547010c6fe803d1c4e1054711848d01da0e643ad8fa301d6067428688a70ab2173c3618e2701da000c2db858f071615bc2b88e151b6609dc1ec8093110249dc3b890eb027e1d8a0cec5e30ab2202c28f91328087156471180eb0a7606742f1880b008506767118e270006067470a84030ade0e3402680ed0b6e388415188a70b1d0a8e3e487cb0f1e1b3428183cc81d7389c07680030b6e38a413a8dfd033a03ac70a42759c52047c01e83050be503ae32f856f08062f1c2c78dfd009a1f2c366916701d508ce1c68e27000609d2109ce270b6e37f40268213046509d60848391082909ce097811c8497458c0c7823484270fcc839805d05ea084c6784217878a085c11cc0dd0251085e67882170e4e09d210bc0dd19e2085c548824d0f0216dc11c803b252a0e5c3ad8fa31c4a389c6ed84c1089213fc2808e150cae233c33590210ee218ac88d90811c52484c51e42398b6e37f40268e251c4e14ac11c87cb0d9a459c1db8e088473389c7d88b711c2908ce295804d1bfa01441db84ff18c2382210bc0dd0b6e33c410b803b0465085e10b8233809a36cc7128e27062e14fc2a190811b39085e94a83970eb63e8c6d98fad1c4d03c6609823881bb03741df821701ba002c7f2857d1bfa0964678823304960e643ab8f8101e1092e67880dd0016092c2e685a90b6e12442428c9f04e6360437c8f3484e7141c6d9424b8b6e3cfc66685071ced08ce06e83b921e22a442e685670aca16a447b8a4d085641348dc9021094a2e0210bc3c501b903c671382391b650096150802481bb03740b480f081bb376c07885a90a3e09341388029152209cc4ae807b00fe051409b85dd01ba19a480d8dec81e3085c3c589c3252e097c07082710b52147c10b878b1bb6270c50a8e250c5638a494b825f0a7603c45e9421784b2085c12f823315220a8a119d27719e237f44e18e2504661c5c6ce42178b52147c13892970546270c1259277042a085c8a68c75148e0bd45328003123607cc518874b0fa6299c3c084c314b214941948a4085470e3402689c28533124437e4287828a000413886c30f62101213fc0e5143614bc448427d990a03bc1fc427ba5c24062137d01303ce2e8a105c47b054635041548dbe833f221c0cf42058576350a0f1c5cd09f6159c0f142039bda35247138db31c5219842b8849108110806365817f066d06563158a1482ef24441a688d8819f024400990ce80a3229c6fe83bf1c4a37f41d98e091bfa0f0464f8dfd0092065429d83a11c2a37f40ca911d19e237f4713856f032a41cc1f980490a760e841d98657010e155c5ee8051019e05ae160860a80a301340ca8dfd02d6389c295856f02ee)))) (q (q (q (ReplayFast.packedGroup 6 0xc667685bf1846086c3e180891f4615bc27f81ab19dd003e1e0805d20e600c40078597192e014c645400f8062003a029c19306c500c61df805d20e6104c018844b06c21d944cb40318826006c32b83bf0b7e00c407780fb0042014428f82530ce606bc0588347020500c620983c100ba41cc2cb8c9706c2265c0c98c7c801f0ecc70880ef1ee200c4233907300420d9461b834b1c3a021c029800e86cb0ecc8398021035630dc1b1c96b06c30ecc8398939054a3f1c1fb434b8212119c6024109983e04221a0cab501f903fe0f980fe867b000c4064077944201da076c2dd0a320a74515402980520ed2009c01301d9078e01481e2801b004c00640cb8026032a0d8c01303610ce600989a0865300a427c432380261072051c01301450c7e0098698863b004c2f5429780260a5a0d6c01303590c5e00986d68187004c06143038052235202bc01300ad0bfe00982fe85fb004c19142f78026134a174c0290cd10b9e014838e85bf004c1b042d7802618a20c3c029030d06d601481b4859f004c21442c58026487a14dc0130535075e00981d68577004c29342ab80522f0a152c013129d0a8e00984d8850f004c4a1427b8052208a13ac013104908d6009823484d300a465d41d980260762127c013120d092e0099146848f004c5fc423b80520d9211cc01310f108ce0098844845b004c2c8421780262d42109c0290c410846009854a8397004c0e5420380262e120ffc0290a110626014818883a300a440a41c9802645ea0d7c0290f7106a600990f28183004c06040e78026039a0d3c013124100be014802e833b004c4874195802625220c8c0131281060e009891282d7004c4a34163802624aa0abc013125d04de00989148253004c491411b802624f2081c013123d03fe009890881f7004c49640f9802624a207ac013129503ae809800b03fe32a200dc01b1ee2005c00a805d13a9006e00d80eb132e14ec7b8801500ba002c1e0907313fe0a3c29e40eba0e601740dd401b80ba41cc0dd81591c46056411b87e30a7644cc7b8801b002e01741e083b3045a06ac1f783ed172a077482e8fc7129d038e26284ca81a70abc03740c780522efa028c0011109000e028800301a6031c212914701c603ac07a907d0252038207ac0e300a2000c0698029177e1afc06384df0016000c1b885a9080a184c11a86a1018e09c42ac8425180e03b65048b3115ce0e9c49e40eb878a038e028800301a600a45df80c7084a451c35f8fbf20fe11744dd803f11e61aba028c0d309ca01442e8800880a3038c000805081c7034c27287fd04ee01742d480e104ca1bc45cd851e81a741e4069867a81bb000418a40d38016147a062c6bb049e1e143a687eb22022afa05ec14500120702047c427115610c2046c5f50c2e2f3203ec12f208901e61bd84eb2539010e2eb85d90f6d00ce07d808e80430f0464b802119d201746f683f3084237d41d983bf1be616fc6f58de911a211545db40219bea37b403c83bf1be6027c1e08c97017a36540108d43006637ac20f8df11102010a019c3bf1be637b41e08c970b7e027c4fa8269006500860108033876637a2010c09f077e37cc6f683c1192e16fc29589f500660084814407987660efc1e0809f192e27d46f68df31bd237d420985bf04d237ac0d584d080871e341d4402182c21702004c00900b20fcc1e0804280130084004405980420164004c07919b2002203cc07f00f604bc014873f17a21e0412682871e12099413b405980f201ec014807f102a04bc6a08021031e0f041e286af222a00bc08085130a3e182c53f8059034e11e441d83871ba901661e2812f031e016203cc003005201e401f8747018a023440a86ae80f31e6c5264061948e299452c8a6714621d343f585f5063a28e2010c0611b8a000c014807b00fe205401083c1078a1abc88a824d159e04dc35f895d14ce291c5328a590196246c2fa9249146e2e42010c1f5025e001c03080211b8a000c1fb85a704f6419c1e2824d04ee3c2403a406180423714150818f025e0f1403083f3049a3c245e980599a820f0402c8dd480c30f1403f8003005201ec40a81f5025e3714150818f02a60f041dd86af0dda09dc003886b04c20d844e68c6300860166632806f0ec22ec2021c00301ea406468740218052016c6e2827704ca054c03f8668800f001c71283bf0042000c08d80790b32016400583050b6e37f40218e271c5237b46a486610922018429a85050ba61f9471087310211010e010829d01a6098403c800b0086000c08d85cd0b9603fc2b581c900f9034e03c80210016000c08d829d01f22dc42b5807d82120b446fe85990b6e0e5c3ad8fa31c4e06442c7407980420a7402c804300060f0c2e88157025200fc048802904c21d8c46a81a92165018613a8e2280b308e4021c0071c4a16d40108a91000e0a74712825f00060cf45a940218042016400580290086299c02c800b1c46389c32f8e288043130c0104059800e3892021c72b1f6d0086010804300a31afc0018969001623c2010c2710002270c02c80210f15010e02180010086014402ccddb138601341c68271143e1b0c00183c524fa389c10680e320fa295406986d507920ffc8a3842b1499014636180070b9e000475989c30eda0c0c3c5404384ee010c52389c306122992021ca470086037404f80031236) (ReplayFast.packedGroup 6 0x58407080030b6e04a419b80aa82530f6c42c40fd81ae000400186cb01ae000418a82cd02c203842db80ab9a86325c6f98c6f015603f46ca816116ee193c4eb40fda5162ddc6fb8067082e3702070c0030c15035e06b80bd01ae04bc0fa81c1209209a402e80e1156a0bac07e40d7828e04a409880030276035a0a3c24b063a03dc07040d792d6299c5238a65037e0d3c3a6874b0fd61f4c06b8a58827704c463c413987662ad40704129826215ec1f9824b00061b0c13880070a52038418e81f702520efc1d9826e826315ec1f9824b000604c43618271000e14a4070831d03ee04a41df83b32026079c7198ca31c1a36dc21a8e188263047409c801901c22cb400582cb056204c44eb413984ee16a411a824b0af60474001804703ee04a418b83bf0f0200341ce80b5051e11dc24140c981920302098c20f150d025e04b80e6825310942bd40cb81960182088c14901c1043e59680e0821b2a6c53c8aa500562a8a081c1472515038e071884681ff04bc41440fb800e096a061c12f018503be097893a81d3000466c40df8d823f3206cc50f040d029e053831e819304bc17340b1825e06d204cc30f03ea04bc12d82c9013212e400186bf0f4643fc3474099800a02c406480d903e604bc1648479061e0bd404c8c07061e0bd40fa812f0766089c33e893921fe24ec506851702fa0e7c2988329043e097c3c68060813304bc1648c57013236c403040d9816204bc16484790901032609782c905020c3c17a8191032a03d4094922725a24372058c12f0592096c1408019025e0c3c04482f515ce1e04058893b02da046c58a8b29157607cc0e740b194122cc4573847905020554187808905ea07d452c82770162083455a825f04ca0f1c87b81130de21a7c0fb864b1b6205b414381f314621d343a4873d0e8a0b4c55e8aaf069a0c6a058d28b140a0d3419983d910b22b4a051ca170bea0b94002408983ea04bc12d85650ace172c2e682770112078c16c84750dbe1a1434e826109e6259c8a9829a811304bc12d8089077e002c6034089800e006400982ba810f402c340408583de154a03ac1cb01fe0a5a038c0a3132e2944050815680cf00846f34049877643c2022c18f0589006e00d8e24807718e46a0401b8a16376a00cc0190b4e014428f8277077221aa00cc0190b4e008c003801b007609343c08cdd008a224c7e383a50a720ecc0708881171a07d4156904904ee088c12c908f065a07c423c8df31a8612f41bd8e911dda3b3c7728e710b4214ac0ae848703a60e22022c03b19ba006c0aa827710d6039434f8045061e2ad403a885903160ab41bd929d09fa37c2022c03b19ba09dc072869f10d60ecc0b385a70b9e0064305831504020b3402282db1a86193c6fb8dc10532379a022c27f05e500ee3be80010772198a00dc01902d2006c1de8bd11f8d00c67bb82910051006e66e8277077621aa00cc5a70046006435f8045007600c4361801b025e1a4c0ac907b0a1e37c480d818706560cb4087813b05161c445b8827b1f19011601880190d7e1b0c00d812f0d26169c0118471021a04c4087832b06b20082018c0190d7e04bc0188cd51fc500c600c86bf0d86006c09785a700762e9c018403b825e13ba018c0190d7e1b0c00d812f0d26169c01184330b920124018803b070a406c15f8187065500ee00385b71a2e3b3c776803b00e2057c58840318b4e008c00c86bf025e17244cb80490d86006c2198045006101260978158808b04bc1c2901b0262061c13d88688063172400385b71a2e3b3c7778eed0b9a1da401d839700e205846f9875901423a4425786cd0c56157a00dc12f008a012409c8fe302b213bc30585c90efe0e1477740198b4e00542e740138b96173400588f102aa059c00a8001077e0ee42b3856502d2156400c81ff09f6184c00d851d156e0f7c279844107b2004c80d82d90409006e2b380e904261acc18a40198b961734478800108ea00644178431084e1a1c00d837b0061014e009861309f500c606f8db114b1006e2138431029a1334472830302f60744291827701be144410a821c80330b442e585cd11e20fcc2b3856505ea1564275818f099a09dc435801b163a00643c68999012a183c37887e10c121d84080806f070e0cc4102401b84c20bb4378819e8033299c52c8a4714ca17d450e8552802b05843be801b04e6057c1df816101c21534097800b1f6a08841388053002a062c08880190192274c57c84e908ad00660978fb502be0efc0b080e10a9a088c005827302b6088402980150316053c0ee82ef08622fb42754015877e057c0b080e10a9a09cc097815b002a3ed411080530032005c018842b16fa10c2029c15b00cd00c60b0815b02be0efc070854d025e3ed4110806702be0efc0b080e10a9a04bc7da822104e209cc2ac80070192274c32881d9045a0db416b401b82c21df4139815f077e03842a6815b025e002c003813102721cd4434816d003600c40648af900a60d243448115096a179c27d4053825e265c0ec811f098626dc5d98651045a058c35d8860806321a40ad814f025e10ac218809b0962063200dc18b12de044427580d908620d2457c40158a9a0212007c05d077e003c67b907300ba0efc1d983c1001e33e47b88017002a334c00d8c710b7e22cc32b80310b5a014c53186bf20fe14a2029d19124bd)) (q (ReplayFast.packedGroup 6 0xd409186fb1f71035e1898008817b023426a809a810b17948948bb5022e0c8416a4027803e2ecc004401f8016003c33880d709be009c20f80850cde43043e0801f0b6617a438186e8803f0fc400f845c810b0eec013c0e101ae107c272842309be19bc26190c10792000c3c6896b010a29645158a61004e0f7487880bd148204ac82980e9201902f684387011ffd009e1f880bd1a06009c33f91b70a31038606b841f078d035e33880d71f9a15ec06b80e3218219c47e684b10cde039c1f680ed08da17a40de853b01c203bc21f80af00461e3437490210b620a54120802e81df2a4406e40e183560382076c43b001d03a614a802881cf009c1f38f770cfe46dc04c8cf10a3206b2071c67101ae3f342bd86710cde035c7e686050c06038c58481e92099038e3c680e1815e037617e8cf081af13a409780e101ba13a400580570ce20b0c00485ef01ae3f5a070c33d01bb430443d8fcb01de13a206bc7c1001e0c341494001800203b206ac0010361032e0008b2e818f000450940c580020ce2061c00114c502f60008322814f000405340b580020822059c001033102be00082a48157000413a40a380020eb204dc001048d026600082dc812f00042b4408d800208e2044c00108c501d6000823280c30004108405f8002193202cc0010405014e000871880a300040d4403b80022cda01cc001135500ce0008b3c806300040b5402d80022a9a00cc00115b100560008b40802700045a1400f80020c92004c00104b5001e5fa86c106221a92001c26b2371000600780010d7e0144567400181d200240018013086210ac00084eb09620f840038019005a0bd400a80310d5e09940eb402d8002002400180130862003c126842b09d612c41f08075003200b401886af03ae09941308f0914320182016c0010012000c009843115a2003c21584eb09620f84003801902d21a7c0b083c700be039c13283b1046e00b44d180ab0236296447089bc802b003c12682f51e122b02003c0010012000c009843115a2003c00a842b09d612c400c8a09142a29fc1f985b7000e00c40af8165077612643578f0d07f220ec01d80970c5600e412c826104ca38f40a580f1119e0f2a018c00f0032043a003c015002600240038a090002000c2188ad102d2058413e8136802b002450480010006004c21884eb006600c40a280148067182c0048003002610ac000843109d60f8400c8a09001e0934018801516ae0c3c178828d20b600a41e340318c160024001842b001e1e0412685dd170201cc0188139078d00560008075066a2f4c0464013802a0004004801309d6107c22040158042000480d40138002000c009878d0432299c4b58a47069e37c2009c009000610b400c91b9105a4082007c00f00260022007c3bf0ab20024001842b0862003c1e280150016016402984ad0065014e00783c50012005400580590b96173400184310ab200042758475018e20ec02940598b9617340048003085615942b38007016a2f4c02c808908ea09f2044c137032a0c2407c405983fe0f7c11d4033907602aa007c009000610c4215800100a209c40fe84eb096218c42da400180120fcc0008059000603fa000c0010132003c097800905ea000c0ef860b061e032c523400f81122b3c13b86970d7e02640fa812f0066182c3f18b39001e04fa04cc00904ee04bc019839f000605a41d9809901ba069449c821516b500ce04d803301130004044409b801200cc001842b003210c427091b9014602bc1e3800103ea055404d8be700be0b3a057c1690065028e0048033000610ac00c80a300b607d405981510136099407340a380322cb2019c00907e6016401983c7017a04e2019c00907e60164114400f800609143c640098066000c06187b30146001c00785ff0012030c0018bcf006613bc0ac80ae8187058c5868b03001200040628b0f0d7e030a062c00900022b7c17a92490bea2be2061cacf01470efc05140af80060352051c03300061ecc00380090ab2006412781d9000208b40b187ab05ad002607480af0012000c01980a302921a3456f8019000e0b7c0ec86bb00d2058c57a80d118aa0fda057c0a30032001c16f811102920064003905b05760f1c5cd800b002a070455085cd14e9028e00c80070066000c16f8c008067006401983f7000d00ce01980030f1900ce00c85948007000c05180090065028e0b48002800b1acc0e24003800a000c06b80130145023650789f7142a023450b40ab96622824573811b0ef60e9a051c0d7000602242bd40058002035a001c0d7000a030c055830f0002000c2db8019014602bc062805d230213bc03b869f013208dc3f18b6d1fa6499c1ec8a0524e615c433c84c1251d03160028003018a0382057c0af19490386051800501ae02ac187834125390316261815901c606040a640af994e14ac06b80ab000a030c63e82a100ba32648f68ca108f2094416440a3803200141278006800b035c055830f01460014945802111ad001600280d70002000c1f540058f02006406b80ab0002000c05b8269013208dc3f18acf04ee04a41248697160e0f1c01081770009028e3c080d701560c3c00082f50006285450480af04d202642f8812907a6028c062819c815f000c50b80d7000202ac50a8a09061e27844ad80af13ed02ae06b80fd00020c54166878102aa) (ReplayFast.packedGroup 6 0x1d843a18047054201bc0c78235053e0b3422d830a808f00bc8db8c4504690116161820b0041010e00480410ed615ec0fc8273005e224c03e8611007a04d409640418012003c139802f04ce0994002c03506ee0dd41b38005004100f63fe8273007900be1398045008605fc017801106261a7c27a80210082003c23c80e5060a301c03a4045808605fc01780350daa1a4c09e832c8087003c2bd804321322e04341823f08f2205a021c00f0af6000c0178011008e0f1c026804500b2111c21189c3099e4a741978ab51fb6124c010804317b101162678044809b000c023802f0496013414e80f724ee428c022404d8022000c02383c7001e00bc2bd804d01ca111c21181fd0c221a2455a885700f2282441784f502790136046809b00c20d5c82d8102808f003c017800b077243c4023804d011a026c1ab8d43009e00840908074809f0c4c01a404d806a0c14024c3130041011e06184cf054601162758e2280870084061896b099e37c415383550aba29a2020c42f04c20c9a01fc1e1013500f63058035917a0b2c010402f8c921b0433a8035005e221201ac05721dd00be3248ffd001e1b0433a800b004e4474125806b088e1172016c493004100a622986b509ae0d5c0db87db10061712011c61723dd0086515802d0042275c0018009053a2a4402f80911c4e49dc2c4800b09da2aaa010caa9034e008405580970d06003a010caa5012e1144551802106d207cc54d8461004628ac13b90f1088e0e8c1e4849b094e1e844bb8753002e18f4555402388c2185c3d387a90f5a1e743948753093a00ac24d80a3039a0e8c10790f109ee09745364021950e2a8c55280ab0d722a6c23080210be217ec55586c100462fd44bb8a7d09920d6c2cd859f0b7616f423a8a6d01aa3d0a010ca9b150e2a8c30b8aa501561ae401080231556089431d85891455008e5a684e502f2190c00b90a7084d008654d8a871546185c55286b912ee13240108aab004600a4403835b0f4e16f48df402995462a9454d8461150e29f45fa826d00163d0c2ae89d680472a945518a9b12ee008455586170d7216fc31687f10f3e1c0c08640218992185c35c8657044a182c275863b18ce049a00ec5f50c8d00362fe804f1609000e0068003007e054c00e83f302d20f041e2802306be2fec0af86e517621d8437f803d0ee20eec00790f1001205943438075005203041598101031e1ff430582a10245000e00683c502d2008c3b883c1003a057c1dd800f21e210ac218807f02a601ec0b2802110be00bc02c80bb000615fc830809d0309008e007826502d2016c004801d078201fc0a981650d5e0ba40c4884b205e13aa006c0231386003454840238046018200ec01d0132008e024800e803b05a407d888507821dac1e2815f00fe01ec0b2801d09de46040d9401d99e202c42e4807102b20bdc4cb8f391e76157405380c28037182c00bc0090d82037c00d817905c647d436286d10046005c04981a48037002406f87fd03f2009c7fe90790c86006c00e81f7017e04bc04789b9055500765c981df0582429a00dd0a520f2037c36081f9105603340dc400d97ba027c034800d0022002c1dd8dfd08fe3894704837d0a82057c6a48ccb1c4e006c00e83970eae00d4021848d1c46010406380b50b7221044ff8137084603cc70a86f30ade1c4c30a80450d2101060088dfd077600340af8d490016389400d8043091a388c23f8ccb003a0e5c3ab872d02d2376c0208770808b176c23c8dc8808738945f080ca806b0034005801108fe37f41dd815f199600741cb87570f1e1b247128d4900363824034809f1c421fb47138e250a822f7406586b90aba16e40c1883d01e61bbc379804317be11bc2b684970d210076006800b0022057c6a48e2708fe37f41f98109082a0074013818f0c161f8c15087310fda214200dc0110ab237f423f800d02d2376c00d877100b6036401a87570e5a0104711848d1661010601f805b02a60594343802f001a103c0e1903d1bda0d7408982cd055e38841428dc8806b389c08f8dfd19962ec41cc8109082a454c3f6401b8ab205a46ed8e090a82004408f8dfd199611fc2b186350f8e0fcc084801d031e034c6f6400d803600346fe401b806a0f140b4801a806b01046a48e29068a1d743de83c51c4a14b40328dc9060a0ebc23c8e20804312b48a98b730a3a2e5a008c0a507820044139859880230114052800d0016389402e8e27084238542b783b31c120f0464f84251c4635241c6804d07e600840cb80111bb6042c28c8dc9020a00d2008c2af0a9e00d436d8011020a041c7c483d51b921034710404587660f04052838d009a017421083f3084a058470a8c9f1c12452c7118f890102388425191351b6604bc067400d801a0294714400d84e6029402e84251c4602946a4848f014a017421083f31c4e385432f856f001a388445084a30f221dcc3d783d509ba020c022400d80ba029471380b7084210940238021056a0a7433d84890122267c164800d233d02de052805d084a3524711848f14b102961d983c1014a002444280b6814b002402e839d076602941bb805900420c4c02e8425012e0d4c04d80db20f204ca052c421084a0b1c5b390f1088a1a5c162827711ca029436a40b781c20efc02e8075084a032405b80bd065e0182064c04701910386878800e806b))) (q (q (ReplayFast.packedGroup 5 0x4a2c674800b023a01441824019832a028401780410b2e1e3494f823d001613b45a24017942a004e00e8013002e031c10b8028802f004c00e80410006005c010870701960c4c2fa80ea802f0d5c18385f7002e16242ae8140802f0d5c065803b00621354090802301421c140d04013803a005c06580130062031c5d980a103de00841a88307024217e415c87390e6e1c24392819b0e82068412a81730066130c11888db0031005e015855d003a003c0028003006a00845d980f5014207bc01e809b164a005c01c403d862601040018a1b03f6013201cc09b01162c9201ac55d00820d441838c9700720bfc594811b0c2e07bc0368bbd006a011c3f44039824217e421e8632806b0c1c1a8855d0c2e2ef43f887e90fe61fbc384879f0e461ccc38d87d704ae08bc2c28583006a048403a808b162900d60cd82b70572071c0b781710baa015424f402b803a04dc5078a17042e028430b8bb31412008409083510bf200ac7b787f10e1206840cd84c302e6294c4f7402b97661c0c17d40298b12003c09b80a10052068c31289ff14221a0c503401d800a0104001895b134e26b44d1802b05ea0c1c180802112fe2ecc3088c83135e09cc15f801c8057001401c855d0d7225943f887e70f3e1cec0158035110a26ba01ac5890bea010c0058ec680570c4c188802112fe486c86e802b13120a045c089a8802f03443ee4005806a0014001831301fd001601a80170f1a003c1308263025e182c0228004806b00d401e8021001e00bc13981f9002e00fc1308263012209245a58366807f00d40108003005e09cc020803f0392014c502800b0112338a029c021002e02cc4f88df4807f003c00189990082090c008860f006a00841398077005e016c12c801707e600fc5fd8a05072e27c43ab90071be500fe010800b053a031401f4035805e09cc008818f05420174005805301120b2401a82d10f6a0c343078095053e44bc0808c0713c901761398011001e000c03b825900822fec030860f0486266402e83f3072e1d5c7b685fd08b10186007802f04e6005c1308263012209243f1800480bb003c001802f00b60104502824f053900f61bb803c802f017400b800e80bb002400787fd03f20a7454880a904c2098c0178401000a0cf48604017802e111c04c801709ca109c008842c80b701043ca404f802e05d2026c0412025011e50d87230ef101160178866808701046568cbc8083017c3c68043001e0994020800906ea0ddc13385e9008a0464008800b11ae010c1888008808b0af405c4043801200bc2328041001209cc02285e50006002c0088bfb005e0da43078c79012a010c1f989990fc2) (ReplayFast.packedGroup 4 0x7c200800106de195401540379272219c150864f06221c3200cc2a1003a06ec4338375002a193c30590c1009e007c0078401088e0002006c009006e0dd400b802f0542007400c8311001a11e4019807321820212019c033180e26fa006c31105420074018864f001e182c2908259051207ac0064037805e0ecc00b82a1003a00dc085803980460c1201bc0230a3100ce94588e703aa122c11582b51a7500c69458bd914160aa4018400da516019c64b80370019006601782a10066007400480150c9e0ddc0b3860b0cde0c4400c83d0806700bc150801d00120054019864e806b37c46e08def239237aa014cdbb1b5600a46db401584f20994133801480670c441ba852109ea0494300808720f215e4355403198fa08ac69d400d9be6325c0068d94805f035c010402b8096297a014cf8303c9009e00e8d408047038402c401d803a005c13980af025e037200ec01d0042005c53283071385007600e801704e605840978021004610c46ed805914b229947f185f9004e3792011c017018605841df8394803b003c00b827302c200842158447015a01647af401984ce1c5200bc005001100561bb80628027001c32740058026005400e80170e0e004c00e800f00060654050801900b600140108313008212cc19f8ada800b0014020800306a2)) (q (ReplayFast.packedGroup 3 0x4400489c3018629942ae80031bc20c0451c802d00260d0c6f9401b8542007200cc2a1004d003e00789450041001e1508006802b0a8417c401391120082008cbb30041003615091f5002500060018017005e0a8400e800d0002004400a80190c16015c01889c280330a8400e864f002e11e40194015805e0a8400e8001002201dc5fd801700120ddc1ba800d00be00543278995024a182c0e182e101be07b4378817b0cee41441cc87570eb61e3c7d180cb0be223045fd831114ae28d400d8a3f14b626fc30e919b006a0c640144001805e0a8400e800906ea0034433893903b606ec87f8019006e182c8db90c1009e) (q (ReplayFast.packedGroup 2 0x29040068311000e04bc51c896b05060cec6e0400380120044007801b0006184400a80190012299c52c87fd024225aa008c00f00360044000800b077200e2008c6570012003c00d80030286184401280151bc9003e0048049002e0024008808900160efc0fe80030772003c01181151bfa2a0c52c40118012) (ReplayFast.packedGroup 0 0x480050012000c000800b001e004453391f517ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28625 : (runProg 6 (evenMask 217) (s28625,get4 s28625 0) p28625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h82 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,Z6328,Z1931,Z1931⟩,⟨Z2990,(R (R Z7253 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4410,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1235,Z5531,Z1235,Z1235⟩,⟨Z2142,Z6736,Z2142,Z2142⟩,⟨(R u63 Z3233 63),Z7568,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z406,(R Z4751 u84 84),Z406,Z406⟩,⟨Z1403,(R Z5802 u107 107),Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z6929,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R Z7746 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z648 79),(R Z5125 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6063,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2750 u118 118),(R (R Z7156 u104 104) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5327 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z6539,Z1957,Z1957⟩,⟨(R u127 Z3062 127),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z261,Z4484,Z261,Z261⟩,⟨Z1288,(R Z5572 u107 107),Z1288,Z1288⟩,⟨Z2295,(R (R Z6758 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u127 Z3255 127),Z7649,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z478,(R (R Z4822 u48 48) u112 112),Z478,Z478⟩,⟨Z1491,(R (R Z5832 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6997,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,(R Z7799 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z696,(R Z5173 u106 106),Z696,Z696⟩,⟨(R Z1763 u106 106),Z6136,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2826 63),(R (R Z7184 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4237 u48 48) u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1065,Z1065⟩,⟨Z2019,Z6616,Z2019,Z2019⟩,⟨(R u63 Z3140 63),(R Z7296 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4612,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1330,(R (R (R Z5648 u48 48) u112 112) u124 124),Z1330,Z1330⟩,⟨Z2347,(R (R Z6832 u94 94) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3294 127),Z7684,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4890 u48 48) u107 107) u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1509,(R (R (R Z5869 u48 48) u112 112) u124 124),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R (R Z7041 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z7839,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5203 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6184 u18 18) u82 82),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2881 u24 24),(R (R (R Z7216 u18 18) u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4304 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6691,Z2084,Z2084⟩,⟨Z3195,(R Z7380 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4678 u48 48) u107 107) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5723 u124 124),Z1375,Z1375⟩,⟨Z2383,(R (R Z6901 u18 18) u82 82),Z2383,Z2383⟩,⟨Z3357,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5074 u86 86),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5995,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R Z7111 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1906,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1906,Z1906⟩,⟨(R u113 Z2943 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1935,Z6460,Z1935,Z1935⟩,⟨(R Z3013 u124 124),(R (R (R Z7258 u18 18) u82 82) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4426,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1261,Z5541,Z1261,Z1261⟩,⟨Z2146,Z6744,Z2146,Z2146⟩,⟨(R u63 Z3238 63),(R Z7612 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4764 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5808,Z1412,Z1412⟩,⟨(R u49 Z2524 49),(R Z6975 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7753 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5134 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6087,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,Z7169,Z2768,Z2768⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4176 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R (R Z5333 u86 86) u106 106),Z979,Z979⟩,⟨(R Z1972 u104 104),Z6555,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3082,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z268,Z4502,Z268,Z268⟩,⟨Z1294,(R (R (R Z5582 u48 48) u112 112) u124 124),Z1294,Z1294⟩,⟨Z2318,(R (R Z6763 u18 18) u82 82),Z2318,Z2318⟩,⟨(R u127 Z3259 127),(R Z7660 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4855 u48 48) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1495 u94 94),(R (R (R (R Z5839 u48 48) u106 106) u107 107) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,Z7012,Z2541,Z2541⟩,⟨Z3540,(R Z7813 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z706,(R (R Z5183 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1788 u36 36),Z6148,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),(R (R Z7190 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),(R (R Z5371 u86 86) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),Z6628,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3154 127),Z7333,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4628 u107 107),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5659 u48 48) u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2355,Z6842,Z2355,Z2355⟩,⟨Z3318,(R Z7689 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,(R (R Z5886 u18 18) u82 82),Z1513,Z1513⟩,⟨(R u113 Z2622 113),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7849 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5207 u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R (R (R Z6191 u18 18) u82 82) u94 94),Z1871,Z1871⟩,⟨(R Z2885 u24 24),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R Z4312 u86 86),Z141,Z141⟩,⟨Z1168,(R (R Z5417 u86 86) u124 124),Z1168,Z1168⟩,⟨Z2099,Z6700,Z2099,Z2099⟩,⟨Z3199,Z7424,Z3199,Z3199⟩⟩,⟨⟨Z353,(R (R Z4696 u48 48) u112 112),Z353,Z353⟩,⟨Z1383,(R Z5737 u106 106),Z1383,Z1383⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R (R Z6906 u18 18) u82 82) u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3375,(R (R Z7721 u94 94) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5081 u86 86) u106 106),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1606,Z6007,Z1606,Z1606⟩,⟨(R (R Z2695 u84 84) u124 124),Z7117,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3647⟩,⟨⟨(R u79 Z754 79),(R Z5249 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,(R (R Z6212 u18 18) u82 82),Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4034 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R (R Z5303 u48 48) u84 84) u112 112),Z940,Z940⟩,⟨Z1939,(R Z6495 u94 94),Z1939,Z1939⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R (R Z7263 u18 18) u82 82) u118 118),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4454 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,Z5558,Z1267,Z1267⟩,⟨Z2156,(R (R Z6749 u18 18) u82 82),Z2156,Z2156⟩,⟨(R u63 Z3247 63),(R Z7639 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4775 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1426 76),(R Z5816 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2528 113),(R Z6982 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z7763,Z3465,Z3465⟩⟩,⟨⟨Z676,(R (R Z5144 u48 48) u112 112),Z676,Z676⟩,⟨Z1730,(R (R Z6102 u18 18) u82 82),Z1730,Z1730⟩,⟨Z2775,(R (R Z7175 u18 18) u82 82),Z2775,Z2775⟩,Z3701⟩⟩,⟨⟨⟨Z35,(R (R Z4190 u84 84) u86 86),Z35,Z35⟩,⟨Z1023,(R Z5340 u86 86),Z1023,Z1023⟩,⟨(R (R Z1976 u104 104) u118 118),Z6568,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3094 u44 44),(R (R Z7282 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z273,Z4512,Z273,Z273⟩,⟨Z1301,Z5599,Z1301,Z1301⟩,⟨Z2330,(R Z6818 u94 94),Z2330,Z2330⟩,⟨Z3264,(R Z7669 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u76 Z488 76),Z4875,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1501,(R (R (R (R Z5848 u48 48) u106 106) u112 112) u124 124),Z1501,Z1501⟩,⟨(R u49 Z2546 49),(R (R Z7020 u104 104) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R Z7817 u118 118),Z3561,Z3561⟩⟩,⟨⟨Z715,(R (R Z5193 u84 84) u86 86),Z715,Z715⟩,⟨(R Z1817 u107 107),(R Z6163 u118 118),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2850 127),(R (R Z7194 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4266 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R (R Z5388 u86 86) u124 124),Z1086,Z1086⟩,⟨Z2040,(R Z6652 u104 104),Z2040,Z2040⟩,⟨(R u127 Z3165 127),Z7342,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4637,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1356,Z1356⟩,⟨Z2365,(R Z6881 u118 118),Z2365,Z2365⟩,⟨Z3324,(R Z7694 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z599 76),(R Z5060 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1517,Z5955,Z1517,Z1517⟩,⟨(R u113 Z2633 113),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R u79 Z742 79),(R Z5224 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,(R (R Z6196 u18 18) u82 82),Z1893,Z1893⟩,⟨Z2912,(R (R Z7226 u18 18) u82 82),Z2912,Z2912⟩,Z3817⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4370,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1217 88),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2108,(R (R Z6714 u18 18) u82 82),Z2108,Z2108⟩,⟨Z3215,(R Z7440 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4712 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R (R (R Z5748 u48 48) u112 112) u124 124),Z1392,Z1392⟩,⟨Z2401,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2401,Z2401⟩,⟨Z3393,(R (R Z7730 u94 94) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z620 15),Z5104,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1630 u24 24),Z6019,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z7126 u94 94) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩,⟨⟨(R u15 Z761 15),(R Z5257 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z6224 u18 18) u82 82),Z1923,Z1923⟩,⟨Z2965,(R (R (R Z7244 u18 18) u82 82) u94 94),Z2965,Z2965⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,(R Z5311 u84 84),Z962,Z962⟩,⟨Z1943,(R (R Z6527 u94 94) u118 118),Z1943,Z1943⟩,⟨(R u63 Z3025 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4466,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R Z5567 u106 106),Z1283,Z1283⟩,⟨Z2204,(R (R Z6754 u18 18) u82 82),Z2204,Z2204⟩,⟨(R u127 Z3251 127),Z7644,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4790 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R (R (R Z5824 u48 48) u107 107) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3506,Z7783,Z3506,Z3506⟩⟩,⟨⟨Z691,Z5164,Z691,Z691⟩,⟨(R Z1736 u36 36),Z6120,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2779,(R (R Z7179 u18 18) u82 82),Z2779,Z2779⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4210 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1046,Z1046⟩,⟨Z1989,Z6591,Z1989,Z1989⟩,⟨Z3124,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z284,(R Z4596 u106 106),Z284,Z284⟩,⟨(R Z1314 u18 18),(R (R Z5632 u106 106) u107 107),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2342,Z6825,Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R Z7676 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4879 u48 48) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1505,(R (R (R (R Z5858 u48 48) u107 107) u112 112) u124 124),Z1505,Z1505⟩,⟨(R u113 Z2570 113),(R Z7036 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3569,(R Z7827 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5197 u84 84) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6172 u18 18) u82 82),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2860,(R (R Z7199 u18 18) u82 82),Z2860,Z2860⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4284 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1129,Z1129⟩,⟨(R Z2053 u36 36),(R Z6667 u118 118),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3186,Z7356,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1367,(R (R Z5702 u48 48) u112 112),Z1367,Z1367⟩,⟨(R Z2369 u48 48),Z6891,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3328,(R Z7708 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5066 u84 84) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5963 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z7062,Z2647,Z2647⟩,Z3633⟩,⟨⟨(R u79 Z746 79),(R Z5232 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1899,(R (R Z6203 u18 18) u82 82),Z1899,Z1899⟩,⟨(R u49 Z2929 49),(R (R Z7230 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4396 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5517 u48 48) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6727,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7478,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4720 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1396,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R Z7741 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),Z5112,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1655 u94 94),Z6031,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),Z7136,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3674⟩,⟨⟨(R u79 Z787 79),(R (R Z5266 u84 84) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1927,(R (R Z6230 u18 18) u82 82),Z1927,Z1927⟩,⟨Z2981,(R (R Z7248 u18 18) u82 82),Z2981,Z2981⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5283 u84 84) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,Z6411,Z1932,Z1932⟩,⟨Z2998,(R (R Z7254 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨Z194,Z4418,Z194,Z194⟩,⟨Z1236,Z5533,Z1236,Z1236⟩,⟨Z2143,(R Z6737 u94 94),Z2143,Z2143⟩,⟨(R u63 Z3234 63),(R (R Z7581 u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4754,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1405,(R (R (R Z5803 u48 48) u107 107) u112 112),Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R Z6939 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7747,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),Z5127,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2757,(R Z7157 u104 104),Z2757,Z2757⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5328 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1959,Z6540,Z1959,Z1959⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R (R Z7274 u18 18) u82 82) u104 104),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z262,Z4496,Z262,Z262⟩,⟨Z1289,(R (R (R Z5573 u48 48) u107 107) u112 112),Z1289,Z1289⟩,⟨Z2300,(R (R Z6760 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7650 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4834 u48 48) u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1492,(R (R (R Z5833 u48 48) u112 112) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6999 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3528,(R (R Z7801 u104 104) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z697,(R (R (R Z5174 u48 48) u106 106) u112 112),Z697,Z697⟩,⟨Z1765,Z6139,Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R (R Z7185 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R Z5364 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),Z6619,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3151 127),Z7320,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z295,(R Z4616 u124 124),Z295,Z295⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5649 u48 48) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2348,(R Z6833 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3299 127),(R Z7685 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4894 u48 48) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1510,(R (R Z5870 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3587,(R Z7840 u118 118),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1860 100),(R (R Z6186 u18 18) u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2882 u24 24),(R (R Z7217 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4306 u86 86) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2086,(R Z6695 u118 118),Z2086,Z2086⟩,⟨Z3196,Z7387,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4680 u48 48) u107 107) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,Z5724,Z1376,Z1376⟩,⟨Z2384,(R (R Z6902 u18 18) u82 82),Z2384,Z2384⟩,⟨Z3359,(R (R Z7717 u94 94) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z608 76),(R Z5076 u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5999,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),Z7112,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3642⟩,⟨⟨(R u79 Z751 79),(R (R Z5245 u84 84) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1907,Z1907⟩,⟨(R u113 Z2946 113),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1936,Z6464,Z1936,Z1936⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7259 u18 18) u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z218,Z4436,Z218,Z218⟩,⟨Z1262,(R Z5552 u106 106),Z1262,Z1262⟩,⟨Z2153,(R Z6746 u118 118),Z2153,Z2153⟩,⟨(R u63 Z3239 63),Z7629,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4766 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1415 u12 12),(R (R Z5811 u48 48) u112 112),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u113 Z2525 113),Z6978,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z7755,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6091,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2769,(R Z7170 u118 118),Z2769,Z2769⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4178,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R (R (R Z5336 u48 48) u86 86) u112 112),Z980,Z980⟩,⟨(R (R Z1973 u104 104) u118 118),Z6559,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3086,(R (R Z7279 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z269,Z4504,Z269,Z269⟩,⟨Z1295,(R (R Z5583 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2319,Z6767,Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z7663,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z484,(R (R Z4872 u48 48) u112 112),Z484,Z484⟩,⟨(R Z1496 u94 94),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),(R Z7014 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3542,Z7814,Z3542,Z3542⟩⟩,⟨⟨Z708,(R (R Z5187 u48 48) u112 112),Z708,Z708⟩,⟨(R Z1789 u36 36),Z6155,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),(R (R (R Z7191 u18 18) u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4258 u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1075,(R Z5372 u86 86),Z1075,Z1075⟩,⟨Z2029,(R Z6632 u104 104),Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R Z7336 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4632,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5662,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2356,Z6847,Z2356,Z2356⟩,⟨Z3319,(R (R Z7690 u94 94) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4900 u48 48) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1514,Z5915,Z1514,Z1514⟩,⟨(R u113 Z2623 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,Z7850,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,(R (R (R Z6192 u18 18) u82 82) u94 94),Z1873,Z1873⟩,⟨(R u88 Z2892 88),(R (R Z7221 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3811⟩⟩,⟨⟨⟨Z147,Z4316,Z147,Z147⟩,⟨Z1171,(R Z5424 u106 106),Z1171,Z1171⟩,⟨Z2102,(R Z6703 u118 118),Z2102,Z2102⟩,⟨Z3200,Z7430,Z3200,Z3200⟩⟩,⟨⟨Z354,Z4700,Z354,Z354⟩,⟨Z1388,(R (R (R Z5739 u48 48) u107 107) u112 112),Z1388,Z1388⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6907 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3378,(R Z7722 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1627 u24 24),Z6008,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R (R Z7121 u94 94) u104 104),Z2700,Z2700⟩,Z3649⟩,⟨⟨(R u79 Z755 79),(R (R Z5251 u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1919,(R (R Z6219 u18 18) u82 82),Z1919,Z1919⟩,⟨(R u113 Z2955 113),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z5307 u48 48) u84 84) u112 112),Z941,Z941⟩,⟨Z1940,(R Z6504 u94 94),Z1940,Z1940⟩,⟨Z3018,(R (R Z7264 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4456 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,(R Z5559 u106 106),Z1268,Z1268⟩,⟨(R Z2159 u44 44),(R (R Z6751 u18 18) u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7640 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4777 u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1432 76),(R Z5818 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2529 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R Z7764 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z688,(R Z5146 u124 124),Z688,Z688⟩,⟨(R Z1733 u36 36),(R (R Z6103 u18 18) u82 82),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2776,(R (R Z7176 u18 18) u82 82),Z2776,Z2776⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4198 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5341 u86 86),Z1025,Z1025⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,⟨(R Z3095 u44 44),(R (R Z7287 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z275,(R (R Z4538 u48 48) u112 112),Z275,Z275⟩,⟨Z1304,(R (R Z5604 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2339,Z6819,Z2339,Z2339⟩,⟨(R u63 Z3265 63),(R Z7670 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z491,(R Z4876 u106 106),Z491,Z491⟩,⟨Z1502,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2547 49),Z7026,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3564,(R Z7819 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5194 u84 84) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6164 u118 118),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2852 127),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4270 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1096,(R Z5389 u86 86),Z1096,Z1096⟩,⟨Z2046,Z6659,Z2046,Z2046⟩,⟨(R u127 Z3166 127),(R Z7344 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4640,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1363,(R Z5692 u106 106),Z1363,Z1363⟩,⟨Z2366,(R (R Z6884 u18 18) u82 82),Z2366,Z2366⟩,⟨Z3325,(R (R Z7695 u94 94) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5061 u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1518,Z5956,Z1518,Z1518⟩,⟨(R u113 Z2634 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨(R u79 Z743 79),(R Z5226 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R (R Z6199 u18 18) u82 82),Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4372,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1218 88),(R (R (R Z5495 u48 48) u107 107) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,Z6715,Z2109,Z2109⟩,⟨(R Z3224 u118 118),Z7450,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4714 u48 48) u112 112) u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R (R Z5749 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6911 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z7731 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),Z5106,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),(R Z6023 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),(R Z7127 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3665⟩,⟨⟨(R u15 Z766 15),(R Z5259 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R (R (R Z6226 u18 18) u82 82) u118 118),Z1924,Z1924⟩,⟨Z2968,(R (R (R Z7245 u18 18) u82 82) u94 94),Z2968,Z2968⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z963,(R (R Z5312 u84 84) u124 124),Z963,Z963⟩,⟨Z1944,(R (R Z6528 u94 94) u118 118),Z1944,Z1944⟩,⟨(R u63 Z3030 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4470,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1285,Z1285⟩,⟨(R Z2210 u44 44),(R (R Z6755 u18 18) u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7645 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5825 u107 107),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6993,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3515,Z7786,Z3515,Z3515⟩⟩,⟨⟨Z692,Z5167,Z692,Z692⟩,⟨Z1737,Z6131,Z1737,Z1737⟩,⟨Z2806,(R (R Z7180 u18 18) u82 82),Z2806,Z2806⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4220 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,(R (R Z5350 u86 86) u124 124),Z1048,Z1048⟩,⟨Z2001,Z6600,Z2001,Z2001⟩,⟨(R u63 Z3127 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z286,Z4604,Z286,Z286⟩,⟨Z1317,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1317,Z1317⟩,⟨Z2343,Z6826,Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7677,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4880,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1506,(R (R (R Z5859 u48 48) u107 107) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2575 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R (R Z7828 u104 104) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5199 u84 84) u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z6174 u18 18) u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2862,(R (R (R Z7200 u18 18) u82 82) u118 118),Z2862,Z2862⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5401 u86 86) u106 106) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6668 u118 118),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z3188,Z7358,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4668 u106 106) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R (R (R Z5703 u48 48) u112 112) u124 124),Z1369,Z1369⟩,⟨(R Z2372 u48 48),(R Z6894 u104 104),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3351,(R (R Z7712 u94 94) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5964 u18 18) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2654,Z7067,Z2654,Z2654⟩,Z3635⟩,⟨⟨(R u79 Z747 79),(R Z5234 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1900,(R (R Z6204 u18 18) u82 82),Z1900,Z1900⟩,⟨(R u49 Z2930 49),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4401,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5521,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6728,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7485,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z391 88),Z4726,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1398,(R Z5799 u106 106),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6916 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3413,Z7742,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z645 79),Z5114,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R (R Z6034 u18 18) u82 82),Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z7146,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3677⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5267 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1928,(R (R Z6231 u18 18) u82 82),Z1928,Z1928⟩,⟨Z2984,(R (R Z7249 u18 18) u82 82),Z2984,Z2984⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5284 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z6424 u104 104),Z1933,Z1933⟩,⟨Z3009,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z200 1),Z4420,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,(R Z5535 u106 106),Z1259,Z1259⟩,⟨Z2144,Z6738,Z2144,Z2144⟩,⟨(R u63 Z3235 63),(R Z7585 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4761 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5804 u107 107),Z1407,Z1407⟩,⟨(R u49 Z2518 49),Z6972,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,(R Z7750 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z657 79),Z5129,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6067,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2766,Z7159,Z2766,Z2766⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5329 u86 86),Z969,Z969⟩,⟨Z1968,Z6547,Z1968,Z1968⟩,⟨Z3073,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z263,(R (R Z4498 u48 48) u112 112),Z263,Z263⟩,⟨Z1291,(R (R Z5577 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2303,(R (R Z6761 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u127 Z3257 127),Z7651,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4850,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1493,(R (R Z5834 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z7000,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3531,Z7804,Z3531,Z3531⟩⟩,⟨⟨Z702,(R Z5177 u106 106),Z702,Z702⟩,⟨(R Z1786 u36 36),Z6140,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R (R Z5366 u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),(R Z6623 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3152 127),(R Z7321 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4617,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5654,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2353,(R Z6835 u94 94),Z2353,Z2353⟩,⟨(R (R Z3316 u112 112) u124 124),Z7686,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4895,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1511,(R (R (R Z5871 u48 48) u112 112) u124 124),Z1511,Z1511⟩,⟨(R u49 Z2610 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z7841,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5205 u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6188 u18 18) u82 82),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2883 u24 24),(R (R Z7218 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4308 u86 86) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R (R (R (R Z5413 u48 48) u86 86) u112 112) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2089,(R Z6696 u118 118),Z2089,Z2089⟩,⟨Z3197,Z7394,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z346 79),(R Z4692 u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R (R Z5728 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2394,(R (R Z6904 u18 18) u82 82),Z2394,Z2394⟩,⟨Z3366,(R Z7719 u94 94),Z3366,Z3366⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5077 u86 86),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6000,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2679 100),Z7114,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3644⟩,⟨⟨(R u79 Z752 79),(R Z5246 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,(R (R Z6210 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5297 u84 84) u106 106),Z917,Z917⟩,⟨Z1937,(R Z6468 u104 104),Z1937,Z1937⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7261 u18 18) u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4446 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R (R Z5555 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2154,Z6747,Z2154,Z2154⟩,⟨(R u63 Z3241 63),(R Z7630 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4768 u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,(R (R (R Z5812 u48 48) u112 112) u124 124),Z1421,Z1421⟩,⟨(R u113 Z2526 113),Z6979,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z7756,Z3463,Z3463⟩⟩,⟨⟨Z669,Z5139,Z669,Z669⟩,⟨Z1712,(R Z6095 u118 118),Z1712,Z1712⟩,⟨Z2773,Z7171,Z2773,Z2773⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z5337 u86 86),Z990,Z990⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6563 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3092 u44 44),(R (R Z7280 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z270,(R Z4506 u124 124),Z270,Z270⟩,⟨Z1298,Z5585,Z1298,Z1298⟩,⟨Z2326,(R Z6777 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z7665 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4873,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1497 u94 94),(R (R Z5845 u106 106) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),Z7015,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z7815 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z710,(R (R (R Z5188 u48 48) u112 112) u124 124),Z710,Z710⟩,⟨(R u100 Z1797 100),Z6156,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),(R (R Z7192 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R Z4260 u86 86),Z88,Z88⟩,⟨Z1084,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1084,Z1084⟩,⟨Z2033,(R Z6640 u104 104),Z2033,Z2033⟩,⟨(R u127 Z3163 127),Z7339,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,(R (R Z4634 u48 48) u112 112),Z300,Z300⟩,⟨Z1341,(R Z5673 u106 106),Z1341,Z1341⟩,⟨Z2357,(R Z6868 u104 104),Z2357,Z2357⟩,⟨Z3320,(R Z7691 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5057 u84 84) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1515,Z5939,Z1515,Z1515⟩,⟨(R u113 Z2624 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7852 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z735 15),(R Z5222 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R (R Z6194 u18 18) u82 82),Z1885,Z1885⟩,⟨(R u88 Z2903 88),(R (R Z7224 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3813⟩⟩,⟨⟨⟨Z153,(R (R Z4354 u48 48) u112 112),Z153,Z153⟩,⟨Z1181,(R (R Z5427 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2104,(R Z6712 u118 118),Z2104,Z2104⟩,⟨Z3201,Z7431,Z3201,Z3201⟩⟩,⟨⟨Z364,Z4708,Z364,Z364⟩,⟨Z1389,(R (R Z5743 u48 48) u112 112),Z1389,Z1389⟩,⟨(R Z2398 u112 112),(R (R Z6908 u18 18) u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3380,(R (R Z7728 u94 94) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z618,(R Z5087 u86 86),Z618,Z618⟩,⟨(R Z1628 u24 24),Z6015,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2705 49),(R Z7124 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3651⟩,⟨⟨(R u79 Z757 79),(R Z5253 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,(R (R Z6220 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u113 Z2956 113),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4122 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R (R (R Z5308 u48 48) u84 84) u112 112) u124 124),Z960,Z960⟩,⟨Z1941,(R (R Z6508 u94 94) u104 104),Z1941,Z1941⟩,⟨(R u63 Z3019 63),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4458,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5562 u48 48) u112 112),Z1273,Z1273⟩,⟨(R Z2162 u44 44),(R (R Z6752 u18 18) u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2530 113),(R Z6986 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,Z7765,Z3498,Z3498⟩⟩,⟨⟨Z689,Z5147,Z689,Z689⟩,⟨(R Z1734 u36 36),(R (R Z6104 u18 18) u82 82),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2777,(R (R (R Z7177 u18 18) u82 82) u94 94),Z2777,Z2777⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,(R (R Z5345 u86 86) u106 106),Z1026,Z1026⟩,⟨Z1978,Z6579,Z1978,Z1978⟩,⟨(R Z3096 u44 44),(R (R (R Z7288 u18 18) u82 82) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z277,(R (R Z4540 u48 48) u112 112),Z277,Z277⟩,⟨Z1307,(R Z5606 u124 124),Z1307,Z1307⟩,⟨Z2340,(R Z6822 u104 104),Z2340,Z2340⟩,⟨(R u63 Z3266 63),(R (R Z7671 u104 104) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4877 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1503,(R (R (R Z5853 u48 48) u107 107) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z7032 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R (R Z7821 u104 104) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z719,(R (R Z5195 u84 84) u86 86),Z719,Z719⟩,⟨(R u100 Z1847 100),Z6168,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2855,(R (R Z7196 u18 18) u82 82),Z2855,Z2855⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4278 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R (R Z5393 u48 48) u86 86) u112 112),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6660,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z3175,(R Z7349 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),Z4648,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R (R (R Z5694 u48 48) u107 107) u112 112),Z1364,Z1364⟩,⟨Z2367,Z6889,Z2367,Z2367⟩,⟨Z3326,(R Z7696 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5062 u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1519,Z5960,Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z7056,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R u79 Z744 79),(R (R Z5228 u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R (R Z6200 u18 18) u82 82),Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R (R Z7228 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4374,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 Z1228 88),Z5510,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6719,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7452,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4716 u48 48) u112 112) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R (R Z5792 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6913 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R (R Z7732 u94 94) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),(R Z5108 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1649 88),(R Z6024 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),Z7131,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5261 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1925,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1925,Z1925⟩,⟨Z2977,(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),Z2977,Z2977⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5315 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1948,(R Z6532 u94 94),Z1948,Z1948⟩,⟨(R u63 Z3037 63),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4478,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,(R Z5569 u106 106),Z1286,Z1286⟩,⟨(R Z2212 u44 44),(R (R Z6756 u18 18) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3253 127),Z7646,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,(R (R Z4797 u86 86) u124 124),Z455,Z455⟩,⟨Z1471,(R (R Z5828 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R Z6994 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7793,Z3517,Z3517⟩⟩,⟨⟨Z694,(R (R Z5168 u48 48) u112 112),Z694,Z694⟩,⟨(R u100 Z1750 100),Z6132,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2814 63),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4225 u84 84) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z5354 u86 86),Z1063,Z1063⟩,⟨Z2015,(R Z6604 u104 104),Z2015,Z2015⟩,⟨(R u63 Z3128 63),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z288,(R (R Z4606 u48 48) u112 112),Z288,Z288⟩,⟨Z1318,(R Z5637 u106 106),Z1318,Z1318⟩,⟨Z2344,(R Z6827 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3273 63),Z7682,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,(R (R (R Z4885 u48 48) u106 106) u112 112),Z512,Z512⟩,⟨Z1507,(R (R Z5863 u48 48) u112 112),Z1507,Z1507⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7038 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3575,(R Z7829 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5200 u84 84) u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1854 100),(R (R Z6176 u18 18) u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2865,(R (R Z7201 u18 18) u82 82),Z2865,Z2865⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R Z5402 u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6670,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3192,Z7361,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z340 79),(R Z4672 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R (R Z5704 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2373,Z6895,Z2373,Z2373⟩,⟨Z3352,(R (R Z7714 u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5071 u84 84) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5980,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z7070,Z2665,Z2665⟩,Z3637⟩,⟨⟨(R u79 Z748 79),(R Z5236 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,(R (R (R Z6205 u18 18) u82 82) u104 104),Z1901,Z1901⟩,⟨(R u49 Z2932 49),(R (R Z7232 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4406 u48 48) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5528 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2135 u107 107),(R (R Z6731 u18 18) u82 82),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7486 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z393 88),Z4728,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1399,(R (R Z5800 u106 106) u124 124),Z1399,Z1399⟩,⟨(R u49 Z2509 49),Z6920,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,Z7744,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),Z5116,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6035 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7152 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3679⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5278 u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,(R (R Z6232 u18 18) u82 82),Z1929,Z1929⟩,⟨Z2986,(R (R (R Z7250 u18 18) u82 82) u104 104),Z2986,Z2986⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,Z6456,Z1934,Z1934⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7256 u18 18) u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4422,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,(R (R Z5538 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2145,Z6742,Z2145,Z2145⟩,⟨(R u63 Z3237 63),(R (R Z7586 u94 94) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R (R Z5807 u48 48) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2522 49),Z6974,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3455,(R (R Z7752 u104 104) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z658 79),(R Z5131 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6072,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2767,Z7162,Z2767,Z2767⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4174 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R Z5331 u86 86),Z978,Z978⟩,⟨(R (R Z1971 u104 104) u118 118),Z6548,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3080,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3080,Z3080⟩⟩,⟨⟨Z267,(R (R Z4500 u48 48) u112 112),Z267,Z267⟩,⟨Z1292,(R (R Z5581 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2317,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2317,Z2317⟩,⟨(R u127 Z3258 127),Z7656,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4852 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1494 u94 94),(R (R Z5838 u106 106) u107 107),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),(R Z7009 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7807,Z3536,Z3536⟩⟩,⟨⟨Z704,(R (R (R Z5179 u48 48) u107 107) u112 112),Z704,Z704⟩,⟨(R Z1787 u36 36),(R Z6144 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z7187 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4242 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5369 u48 48) u86 86) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6624 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3153 127),(R Z7332 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4620,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1338 u82 82),(R Z5656 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2354,(R (R Z6837 u94 94) u118 118),Z2354,Z2354⟩,⟨Z3317,(R Z7687 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4898 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,Z5882,Z1512,Z1512⟩,⟨(R u113 Z2621 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7842 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5206 u84 84) u86 86) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z6190 u18 18) u82 82) u94 94),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2884 u24 24),(R (R Z7219 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R Z4310 u86 86),Z139,Z139⟩,⟨(R u88 Z1162 88),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,Z6697,Z2095,Z2095⟩,⟨Z3198,(R Z7395 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z349,(R (R Z4694 u48 48) u112 112),Z349,Z349⟩,⟨Z1382,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1382,Z1382⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6905 u18 18) u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3372,(R Z7720 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z5079 u86 86),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2685 100),(R Z7116 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3645⟩,⟨⟨(R u79 Z753 79),(R Z5247 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R (R Z6211 u18 18) u82 82),Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z922,(R (R (R (R Z5299 u48 48) u84 84) u107 107) u112 112),Z922,Z922⟩,⟨Z1938,Z6472,Z1938,Z1938⟩,⟨(R Z3016 u106 106),(R (R Z7262 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4450,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,Z5556,Z1265,Z1265⟩,⟨Z2155,(R (R Z6748 u18 18) u82 82),Z2155,Z2155⟩,⟨(R u63 Z3242 63),(R Z7633 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4773 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1423 76),(R (R Z5813 u48 48) u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2527 113),(R Z6980 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,Z7758,Z3464,Z3464⟩⟩,⟨⟨Z671,(R Z5141 u106 106),Z671,Z671⟩,⟨Z1729,(R Z6096 u118 118),Z1729,Z1729⟩,⟨Z2774,(R (R Z7173 u18 18) u82 82),Z2774,Z2774⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5339 u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1975 u118 118),(R Z6564 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3093,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z272,Z4510,Z272,Z272⟩,⟨Z1300,(R Z5591 u106 106),Z1300,Z1300⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,⟨(R u127 Z3263 127),(R Z7667 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4874 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z7018 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,Z7816,Z3560,Z3560⟩⟩,⟨⟨Z712,(R (R Z5189 u48 48) u112 112),Z712,Z712⟩,⟨(R u100 Z1798 100),Z6159,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),(R (R Z7193 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4262 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1085,(R Z5387 u86 86),Z1085,Z1085⟩,⟨Z2034,(R (R Z6648 u104 104) u118 118),Z2034,Z2034⟩,⟨(R u127 Z3164 127),(R Z7341 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4636 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5679,Z1343,Z1343⟩,⟨Z2358,Z6873,Z2358,Z2358⟩,⟨Z3322,(R Z7693 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5059 u84 84),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1516,(R Z5947 u118 118),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨(R u15 Z741 15),(R Z5223 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,(R (R Z6195 u18 18) u82 82),Z1892,Z1892⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z7225 u18 18) u82 82) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4356 u48 48) u112 112),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1216 88),Z5445,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2107,Z6713,Z2107,Z2107⟩,⟨Z3209,(R Z7434 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z366,(R (R Z4710 u48 48) u112 112),Z366,Z366⟩,⟨Z1390,(R (R Z5747 u48 48) u112 112),Z1390,Z1390⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6909 u18 18) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3392,(R Z7729 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z619 15),Z5103,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,Z6016,Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z7125 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,(R (R Z6223 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z5309 u48 48) u84 84) u112 112),Z961,Z961⟩,⟨Z1942,(R Z6512 u94 94),Z1942,Z1942⟩,⟨(R u63 Z3024 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4462 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R (R Z5566 u106 106) u107 107),Z1282,Z1282⟩,⟨Z2203,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2203,Z2203⟩,⟨(R u127 Z3250 127),(R Z7642 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4785 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5820 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z6988 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3505,(R Z7768 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z690,(R (R Z5161 u48 48) u112 112),Z690,Z690⟩,⟨(R Z1735 u36 36),Z6108,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2778,(R (R Z7178 u18 18) u82 82),Z2778,Z2778⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4206 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R (R Z5346 u86 86) u107 107),Z1031,Z1031⟩,⟨Z1983,Z6580,Z1983,Z1983⟩,⟨(R Z3097 u44 44),(R (R Z7289 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z282,Z4550,Z282,Z282⟩,⟨(R Z1309 u18 18),(R Z5623 u124 124),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2341,Z6823,Z2341,Z2341⟩,⟨(R u63 Z3268 63),Z7674,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z497 76),Z4878,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1504,(R (R (R Z5857 u48 48) u107 107) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z7033,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3568,(R Z7822 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5196 u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1848 100),(R (R Z6170 u18 18) u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2859,(R (R Z7198 u18 18) u82 82),Z2859,Z2859⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4280 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5397 u86 86) u106 106) u107 107),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6663,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z3177,(R (R Z7351 u94 94) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R (R Z5698 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2368,(R Z6890 u94 94),Z2368,Z2368⟩,⟨Z3327,(R Z7701 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z602 76),(R Z5064 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1520,(R (R Z5962 u18 18) u82 82),Z1520,Z1520⟩,⟨(R u113 Z2636 113),Z7058,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,(R (R Z6202 u18 18) u82 82),Z1897,Z1897⟩,⟨(R u49 Z2926 49),(R (R Z7229 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4376,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5514 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6720 u94 94),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3226 u94 94),(R Z7473 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4718 u48 48) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1395,(R Z5797 u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6914 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,Z7740,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5111 u48 48) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u88 Z1650 88),Z6028,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),Z7133,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3670⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1926,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1926,Z1926⟩,⟨Z2978,(R (R (R Z7247 u18 18) u82 82) u94 94),Z2978,Z2978⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1955,Z6535,Z1955,Z1955⟩,⟨(R u127 Z3057 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1287,(R Z5571 u106 106),Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R (R (R Z6757 u18 18) u82 82) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),Z7648,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,Z4817,Z459,Z459⟩,⟨Z1490,Z5829,Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R Z7794 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z695,Z5171,Z695,Z695⟩,⟨(R u100 Z1751 100),Z6135,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u63 Z2815 63),(R (R Z7182 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4234 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R (R Z5356 u86 86) u106 106),Z1064,Z1064⟩,⟨Z2016,Z6608,Z2016,Z2016⟩,⟨(R u63 Z3136 63),Z7295,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z291,(R (R Z4608 u48 48) u112 112),Z291,Z291⟩,⟨Z1324,(R (R (R Z5639 u48 48) u107 107) u112 112),Z1324,Z1324⟩,⟨Z2345,Z6828,Z2345,Z2345⟩,⟨(R u127 Z3292 127),(R Z7683 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4887 u106 106) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,(R (R Z5865 u48 48) u112 112),Z1508,Z1508⟩,⟨Z2594,(R (R Z7040 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3577,(R (R Z7832 u104 104) u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6182 u18 18) u82 82),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2871,(R (R Z7215 u18 18) u82 82),Z2871,Z2871⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4302 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5404 u48 48) u86 86) u107 107) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨Z3194,Z7369,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),(R Z4676 u107 107),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R (R Z5721 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2382,Z6900,Z2382,Z2382⟩,⟨Z3353,(R (R Z7715 u94 94) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5072 u84 84),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5991,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z7108,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3639⟩,⟨⟨(R u79 Z749 79),(R Z5238 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1905,(R (R (R Z6206 u18 18) u82 82) u104 104),Z1905,Z1905⟩,⟨(R u113 Z2940 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z4408 u48 48) u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5529,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2141,Z6735,Z2141,Z2141⟩,⟨(R u63 Z3232 63),(R Z7567 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4732 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1401,(R Z5801 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z6921 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7745,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5123 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6036 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7154 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1930,Z6264,Z1930,Z1930⟩,⟨Z2989,(R (R Z7251 u18 18) u82 82),Z2989,Z2989⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28625 ok28625)
