import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s24049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8855220860888101011472) (lf 155655) (lf 155655)) (node (lf 15906349197) (lf 860280996443275272) (lf 15906349197) (lf 15906349197)) (node (lf 120410819158163) (lf 6789068426640514777096) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846250203) (lf 828753594659766310) (lf 16846250203) (lf 16846250203))) (node (node (lf 7453250302387237781643) (lf 1080966172666970136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 891794096455729172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 74774576168968) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 129749620686896) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 116554675683356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16980123837) (lf 122606687420454) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 882786895388770324) (lf 7315726437) (lf 7315726437)) (node (lf 3293523) (lf 7674755369545411149892) (lf 3293523) (lf 3293523))) (node (node (lf 1318945) (lf 954868680561950784) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 1004423676336767044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991999184976) (lf 945847186716147748) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 6442999836))) (node (node (node (lf 1089541) (lf 8855301925681393827856) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 1004418174752014344) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 990866690986508296) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067180221) (lf 945847188192903206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13892722831) (lf 963886874261880856) (lf 13892722831) (lf 13892722831)) (node (lf 8120639543) (lf 122606686879780) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 1062926485121433612) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408153) (lf 7674755359649806499890) (lf 3408153) (lf 3408153))) (node (node (lf 963870385950048390) (lf 7822239238048180518958) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557171361) (lf 120952655151152) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 990873288056373268) (lf 16040911015) (lf 16040911015)) (node (lf 3162467) (lf 8117504252211544850506) (lf 3162467) (lf 3162467))) (node (node (lf 417827) (lf 9298239982621621616704) (lf 417827) (lf 417827)) (node (lf 7315628113) (lf 122608835002438) (lf 7315628113) (lf 7315628113)) (node (lf 111830139851395719213236274) (lf 6979715108) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 954865386523361338))) (node (node (node (lf 1105927) (lf 9150566924451595370512) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 122604942131212) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 909801896485978120) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105591) (lf 945857082320945200) (lf 2105591) (lf 2105591))) (node (node (lf 114908697059465) (lf 136347495694360) (lf 114908697059465) (lf 114908697059465)) (node (lf 136352328261814) (lf 122608834625572) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832845012) (lf 7231952416195958210572) (lf 14832845012) (lf 14832845012)) (node (lf 3522871) (lf 8117414170323392626744) (lf 3522871) (lf 3522871))) (node (node (lf 981886983751221386) (lf 9150548926545760272430) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14295801989) (lf 1004411580500721714) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 7231970434992514236436) (lf 16846250187) (lf 16846250187)) (node (lf 3424633) (lf 1062970465587101788) (lf 3424633) (lf 3424633))) (node (node (lf 2617548809) (lf 9298122900026426048596) (lf 2617548809) (lf 2617548809)) (node (lf 8781650092566125297862) (lf 122609506091088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896951) (lf 909828284765110308) (lf 7986896951) (lf 7986896951)) (lf 1117010366271782998))) (node (node (node (lf 1677860873) (lf 864786790262095896) (lf 1677860873) (lf 1677860873)) (node (lf 7852154901) (lf 122604942589964) (lf 7852154901) (lf 7852154901)) (node (lf 5839167513) (lf 7674674271766769500168) (lf 5839167513) (lf 5839167513)) (node (lf 8658067577) (lf 107759924707376) (lf 8658067577) (lf 8658067577))) (node (node (lf 10134659219) (lf 102261024309276) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 129757338239012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 909804097522712588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 945857084602859576) (lf 3195205) (lf 3195205))) (node (node (lf 221199) (lf 8043645209526441345082) (lf 221199) (lf 221199)) (node (lf 14027382921) (lf 101162049855544) (lf 14027382921) (lf 14027382921)) (node (lf 16175194347) (lf 936830094138802196) (lf 16175194347) (lf 16175194347)) (lf 89619862126608)) (node (node (lf 7046832137) (lf 1080983764853325914) (lf 7046832137) (lf 7046832137)) (node (lf 12396716473473078771728) (lf 12818743400) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 113643749955258445950943288) (lf 990900775847247908) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1134986279256260624)))) (node (node (node (node (lf 1138821) (lf 7822239221555506102288) (lf 1138821) (lf 1138821)) (node (lf 129754989936780) (lf 860285394489851912) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605092909203) (lf 666607518621007880) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 936839987327270950) (lf 2072701) (lf 2072701))) (node (node (lf 1946296333) (lf 963875879145439256) (lf 1946296333) (lf 1946296333)) (node (lf 101717107859607) (lf 936830092729516052) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 828760195756130354) (lf 3326211) (lf 3326211))) (node (node (lf 116558232961156) (lf 117654187327516) (lf 116558232961156) (lf 116558232961156)) (node (lf 516151) (lf 1004400584847409194) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 81370840072212) (lf 7852630117) (lf 7852630117)) (node (lf 3277145) (lf 909834884653596740) (lf 3277145) (lf 3277145))) (node (node (lf 6509830173) (lf 8043744292016778559552) (lf 6509830173) (lf 6509830173)) (node (lf 6241787979) (lf 1062957271447494724) (lf 6241787979) (lf 6241787979)) (node (lf 141303419347153) (lf 91267250044964) (lf 141303419347153) (lf 141303419347153)) (lf 864786796906020910))) (node (node (node (lf 2483134469) (lf 8855364976076177129488) (lf 2483134469) (lf 2483134469)) (node (lf 3288719377) (lf 105012488110088) (lf 3288719377) (lf 3288719377)) (node (lf 7852499029) (lf 747672308155727880) (lf 7852499029) (lf 7852499029)) (node (lf 139104127525053) (lf 828760191729549360) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13892706439) (lf 1117009263874179096) (lf 13892706439) (lf 13892706439)) (node (lf 4362543129) (lf 14965669924) (lf 4362543129) (lf 4362543129)) (node (lf 6241869853) (lf 801717702841729036) (lf 6241869853) (lf 6241869853)) (node (lf 3473693) (lf 8117504239017405317170) (lf 3473693) (lf 3473693))) (node (node (lf 84626873552489231146975240) (lf 7896071250339426730030) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1153027620231151776) (lf 14966128688) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1108016365720617126) (lf 6936777493816350752788) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342691) (lf 8707854105766852788298) (lf 3342691) (lf 3342691))) (node (node (lf 1368103) (lf 963883576398102606) (lf 1368103) (lf 1368103)) (node (lf 6241689613) (lf 111063493050442) (lf 6241689613) (lf 6241689613)) (node (lf 16846315699) (lf 846774590507466788) (lf 16846315699) (lf 16846315699)) (lf 1080969474624847936))) (node (node (node (lf 9597689991) (lf 9150666003643397701648) (lf 9597689991) (lf 9597689991)) (node (lf 1089973376620322978) (lf 882782499154460684) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112082825364) (lf 74773770403848) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056439) (lf 101162854842416) (lf 2056439) (lf 2056439))) (node (node (lf 114909770817673) (lf 1135043453861691416) (lf 114909770817673) (lf 114909770817673)) (node (lf 94905178124558541550665754) (lf 114355585286180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 7231970430594467725324) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 7453367412465659838520) (lf 3473723) (lf 3473723))) (node (node (lf 51131384569869) (lf 1135002771931267118) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 1004418177570586674) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 7453367392674450538516) (lf 68727060930667) (lf 68727060930667)) (lf 3375485)) (node (node (lf 7046832167) (lf 1135023662652194900) (lf 7046832167) (lf 7046832167)) (node (lf 8781650092016033906830) (lf 122609640210514) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 1062950674377408548) (lf 16712130775) (lf 16712130775)) (lf 79166716444688))) (node (node (node (lf 79174032212100) (lf 95663954444312) (lf 79174032212100) (lf 79174032212100)) (node (lf 3825508373) (lf 105013292859412) (lf 3825508373) (lf 3825508373)) (node (lf 8120967253) (lf 828737106011947016) (lf 8120967253) (lf 8120967253)) (node (lf 8658034801) (lf 111057654333488) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 927847081589604380) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026781) (lf 1004396186532397094) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 936825695286984716) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 1062950674914705464) (lf 3260743) (lf 3260743))) (node (node (lf 1319063) (lf 8855364999165921312826) (lf 1319063) (lf 1319063)) (node (lf 114362498449544) (lf 909830485197799484) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040943823) (lf 8707854076080038838292) (lf 16040943823) (lf 16040943823)) (lf 116559171977240)) (node (node (lf 58827831894059) (lf 9298276025712291807322) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948497) (lf 630578717038575624) (lf 16174948497) (lf 16174948497)) (node (lf 140754200477880) (lf 1062960569982205988) (lf 140754200477880) (lf 140754200477880)) (lf 864770297587531792)))) (node (node (node (node (lf 1138823) (lf 7896044212248988041232) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 1004410478170505224) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929188018558074372242) (lf 801715503818375176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329235005) (lf 801732000922091558) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1171471) (lf 1116998268757737496) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 990873288258060308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 747674506507878412) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 8117414167024857743410) (lf 3375377) (lf 3375377))) (node (node (lf 5838675991) (lf 119853210615836) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 103360468844592) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 747678908983590932) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 990899677141106756) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 9298122889031309770816) (lf 4362346513) (lf 4362346513)) (node (lf 7315480645) (lf 909835982755938374) (lf 7315480645) (lf 7315480645)) (node (lf 1153054011731837136) (lf 101158828245028) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1080959579020197934))) (node (node (node (lf 4630814725) (lf 8855391997673941401616) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688721) (lf 1062924286098661384) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433429) (lf 8117315064743311228936) (lf 7852433429) (lf 7852433429)) (node (lf 9445872513899808129212) (lf 97863514603568) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 44533509398541) (lf 1080981565829988376) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639513) (lf 101161445556260) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 936825693676109836) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359023) (lf 945853785262669874) (lf 3359023) (lf 3359023))) (node (node (lf 3959644179) (lf 927837187193028654) (lf 3959644179) (lf 3959644179)) (node (lf 680003) (lf 7785406512) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 8707664924895688933396) (lf 7315742763) (lf 7315742763)) (node (lf 3457393) (lf 8117513262709334491216) (lf 3457393) (lf 3457393))) (node (node (lf 127005875298439) (lf 1080977167783559246) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 1062972121162809418) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 936846584397053988) (lf 68727597867093) (lf 68727597867093)) (lf 113262784675918))) (node (node (node (lf 11208351879) (lf 105557411463192) (lf 11208351879) (lf 11208351879)) (node (lf 4094107699) (lf 909804096918732812) (lf 4094107699) (lf 4094107699)) (node (lf 118211661586583) (lf 7674647250169005228040) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 103361072824368) (lf 2023663) (lf 2023663))) (node (node (lf 936836693155233932) (lf 1080959575597105180) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001394393267) (lf 122609640030244) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 7453367388276404027404) (lf 778319) (lf 778319)) (node (lf 3375425) (lf 8707746009480191049784) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280076) (lf 8855301946572114755638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430101703) (lf 1004406083345154104) (lf 14430101703) (lf 14430101703)) (node (lf 16175177957) (lf 8707745989688981749780) (lf 16175177957) (lf 16175177957)) (lf 3539325)) (node (node (lf 3825606693) (lf 9150566962934502342742) (lf 3825606693) (lf 3825606693)) (node (lf 5436465169) (lf 120953259155548) (lf 5436465169) (lf 5436465169)) (node (lf 16577781975) (lf 936852081955274788) (lf 16577781975) (lf 16577781975)) (lf 864770297587499024))) (node (node (node (lf 10403029131) (lf 864791188308672536) (lf 10403029131) (lf 10403029131)) (node (lf 7852236837) (lf 105013292957716) (lf 7852236837) (lf 7852236837)) (node (lf 1549304248956272724) (lf 882780300735184904) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8657838145) (lf 990906273405468720) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 105559559241756) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 882796792805621798) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1062926485121990668) (lf 1892547) (lf 1892547)) (node (lf 3359055) (lf 882808888842813500) (lf 3359055) (lf 3359055))) (node (node (lf 1269903) (lf 8855401027962940342330) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 122608163913788) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 765703198936973348) (lf 16040714415) (lf 16040714415)) (lf 117660831105048)) (node (node (lf 15772016811) (lf 12818571300) (lf 15772016811) (lf 15772016811)) (node (lf 102157552558725185994768402) (lf 7231754255613330292744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615675) (lf 114356994572324) (lf 8389615675) (lf 8389615675)) (lf 1116971880478375952)))) (node (node (node (node (lf 1335435) (lf 7822284257551779889168) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 909801897895477256) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933445) (lf 891787497707962376) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792889672658288700) (lf 846767996390572070) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301985295) (lf 113256140750872) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 122605479460884) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 846753699786424332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 7674737345251296985138) (lf 3522833) (lf 3522833))) (node (node (lf 14429642899) (lf 136347495694364) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241712) (lf 122608834625584) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274567) (lf 846758097833033748) (lf 7047274567) (lf 7047274567)) (node (lf 3473761) (lf 107759925002308) (lf 3473761) (lf 3473761))) (node (node (lf 12886220944) (lf 1080969471202164800) (lf 12886220944) (lf 12886220944)) (node (lf 7315480589) (lf 990900776048754758) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 111055640854564) (lf 7852679251) (lf 7852679251)) (lf 981884785264377910))) (node (node (node (lf 10000375941) (lf 8855401004873196158992) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 105012755988492) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 828737101985349640) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007727) (lf 882806686598234160) (lf 1007727) (lf 1007727))) (node (node (lf 82209907429036952849072136) (lf 1080983764853276696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12886417590) (lf 107764957872164) (lf 12886417590) (lf 12886417590)) (node (lf 8389369941) (lf 76973598965772) (lf 8389369941) (lf 8389369941)) (node (lf 3359031) (lf 97864320352306) (lf 3359031) (lf 3359031))) (node (node (lf 14698111123) (lf 8855392014166615818286) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1004406082942500914) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091)) (node (lf 3539315) (lf 990906275016179792) (lf 3539315) (lf 3539315))) (node (node (lf 1035927981061849222) (lf 8043744303011894837332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967755) (lf 114362027933776) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389332) (lf 1062947375842476068) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 116561319559252))) (node (node (node (lf 13356032135) (lf 6442680344) (lf 13356032135) (lf 13356032135)) (node (lf 4094058517) (lf 1004418175020449804) (lf 4094058517) (lf 4094058517)) (node (lf 1108007568553853078) (lf 8707664918298619166728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958079) (lf 936856480001851440) (lf 1958079) (lf 1958079))) (node (node (lf 3422724115) (lf 954863182198259740) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 12818645028) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321745) (lf 8707745985290935238668) (lf 6510321745) (lf 6510321745)) (node (lf 3506497) (lf 909828287583830072) (lf 3506497) (lf 3506497))) (node (node (lf 270359) (lf 981884780768084022) (lf 270359) (lf 270359)) (node (lf 14430036103) (lf 1004413779926663224) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 909808495569223700) (lf 1957999) (lf 1957999)) (lf 783715955024183312)) (node (node (lf 7046897701) (lf 1135024762163822678) (lf 7046897701) (lf 7046897701)) (node (lf 7584096337) (lf 122610311397468) (lf 7584096337) (lf 7584096337)) (node (lf 2039929) (lf 909834881834975268) (lf 2039929) (lf 2039929)) (lf 981863889643962384))) (node (node (node (lf 13624270987) (lf 1135007169977434136) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966112276) (lf 1004403881905946644) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 8707773004689676255240) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018097) (lf 115456506216496) (lf 17249018097) (lf 17249018097))) (node (node (lf 46731190542357) (lf 113256140750876) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 1004417077253636134) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 81367081975828) (lf 1990851) (lf 1990851)) (node (lf 3211601) (lf 936852084371357756) (lf 3211601) (lf 3211601))) (node (node (lf 1564823) (lf 9298276008120105762874) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 936856481008582724) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722695761) (lf 846767993437601828) (lf 62129722695761) (lf 62129722695761)) (lf 95668450738204)) (node (node (lf 8633913991695749628042) (lf 105012487553032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 666607514057605128) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599003) (lf 129749620686884) (lf 16980599003) (lf 16980599003)) (lf 7600842263873569800208))))) (node (node (node (node (node (lf 286739) (lf 9150368766067990708240) (lf 286739) (lf 286739)) (node (lf 12617859212) (lf 105012487651336) (lf 12617859212) (lf 12617859212)) (node (lf 133604958691475) (lf 6936642379230459625480) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846250171) (lf 846767993437683750) (lf 16846250171) (lf 16846250171))) (node (node (lf 1155085) (lf 1116994970222805016) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1004411578487455764) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 666609713080860684) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 7785480240) (lf 3187075) (lf 3187075))) (node (node (lf 10000416900) (lf 1080980466318344220) (lf 10000416900) (lf 10000416900)) (node (lf 138551351550138) (lf 1062972118746890278) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852597349) (lf 909808493555646484) (lf 7852597349) (lf 7852597349)) (node (lf 3342675) (lf 8117477227315245695044) (lf 3342675) (lf 3342675))) (node (node (lf 2214830105) (lf 8855392024062220468288) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 107764958167108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991998988336) (lf 990883183660941348) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 138549404860444))) (node (node (node (lf 1409359877) (lf 9150449830861283524624) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 990896930509520904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 74773770305544) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067049149) (lf 990883184466690086) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745222795) (lf 981901273039798296) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 105014769303588) (lf 4362543159) (lf 4362543159)) (node (lf 53332555816989) (lf 76973598867468) (lf 53332555816989) (lf 53332555816989)) (node (lf 3424537) (lf 909824988243640370) (lf 3424537) (lf 3424537))) (node (node (lf 1677893641) (lf 7822257252446690033710) (lf 1677893641) (lf 1677893641)) (node (lf 141300197728441) (lf 122610311200816) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 81370840170516) (lf 16577781959) (lf 16577781959)) (node (lf 3195235) (lf 936859780147445834) (lf 3195235) (lf 3195235))) (node (node (lf 1368227) (lf 8043735292514105196622) (lf 1368227) (lf 1368227)) (node (lf 6241787917) (lf 1004417079669555274) (lf 6241787917) (lf 6241787917)) (node (lf 16577880275) (lf 129749620228132) (lf 16577880275) (lf 16577880275)) (lf 1080966176089964602))) (node (node (node (lf 4764803079) (lf 1080943082923098128) (lf 4764803079) (lf 4764803079)) (node (lf 133602945163411) (lf 801717705861644300) (lf 133602945163411) (lf 133602945163411)) (node (lf 120960574963908) (lf 936823494652854280) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105583) (lf 990893079265738800) (lf 2105583) (lf 2105583))) (node (node (lf 88520417976457) (lf 138546787385368) (lf 88520417976457) (lf 88520417976457)) (node (lf 16644571321) (lf 111063492804644) (lf 16644571321) (lf 16644571321)) (node (lf 138553297944788) (lf 7453313345080875483148) (lf 138553297944788) (lf 138553297944788)) (node (lf 3359035) (lf 846777891995222072) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 981880382721572910) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369543813) (lf 1004413779524010034) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 7674692292762348781588) (lf 16846250155) (lf 16846250155)) (node (lf 3449251) (lf 120954064535644) (lf 3449251) (lf 3449251))) (node (node (lf 7046750245) (lf 981901273442500692) (lf 7046750245) (lf 7046750245)) (node (lf 8191291231262545068174) (lf 990907373118521426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986798647) (lf 936849882931986468) (lf 7986798647) (lf 7986798647)) (lf 119857706958938))) (node (node (node (lf 9739988966106397196292) (lf 927837185984806936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094107685) (lf 1062926485121916940) (lf 4094107685) (lf 4094107685)) (node (lf 8120967255) (lf 8117396129536604045320) (lf 8120967255) (lf 8120967255)) (node (lf 8658067569) (lf 936857579513495600) (lf 8658067569) (lf 8658067569))) (node (node (lf 10403094675) (lf 1080966172666970140) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 12818743332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 8707773006888699510796) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 990893080071340088) (lf 3260741) (lf 3260741))) (node (node (lf 778267) (lf 864793389479493690) (lf 778267) (lf 778267)) (node (lf 14027366537) (lf 1062972119954849848) (lf 14027366537) (lf 14027366537)) (node (lf 16175194343) (lf 945837292588253204) (lf 16175194343) (lf 16175194343)) (lf 1080953530431176720)) (node (node (lf 7046897673) (lf 1117012562409160794) (lf 7046897673) (lf 7046897673)) (node (lf 16174948559) (lf 7785480287) (lf 16174948559) (lf 16174948559)) (node (lf 17181909238) (lf 108858631045156) (lf 17181909238) (lf 17181909238)) (lf 783705503086903312)))) (node (node (node (node (lf 1204357) (lf 9150404794865009737744) (lf 1204357) (lf 1204357)) (node (lf 15839232140) (lf 1004400582565707784) (lf 15839232140) (lf 15839232140)) (node (lf 133605361344659) (lf 666607519426314248) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732084845) (lf 91266444820518) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731940491) (lf 981890277923356696) (lf 9731940491) (lf 9731940491)) (node (lf 135802102669479) (lf 1004417076045676564) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 7453151215494289850380) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457287) (lf 7231970451485188653106) (lf 3457287) (lf 3457287))) (node (node (lf 116558232961156) (lf 1080981565829988380) (lf 116558232961156) (lf 116558232961156)) (node (lf 516143) (lf 860288695306485802) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1062930883167944724) (lf 7852564549) (lf 7852564549)) (node (lf 3359067) (lf 936856481612562500) (lf 3359067) (lf 3359067))) (node (node (lf 2214797329) (lf 963875879816708160) (lf 2214797329) (lf 2214797329)) (node (lf 7315529803) (lf 1062972120760156228) (lf 7315529803) (lf 7315529803)) (node (lf 1153054011731837136) (lf 846770192460890148) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 963865988708352046))) (node (node (node (lf 4630618117) (lf 9150512881256066826256) (lf 4630618117) (lf 4630618117)) (node (lf 7583703087) (lf 74773770788872) (lf 7583703087) (lf 7583703087)) (node (lf 6241820693) (lf 6567788562548890320904) (lf 6241820693) (lf 6241820693)) (node (lf 1153060609606910172) (lf 846774590507466800) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892968591) (lf 1135023662652096536) (lf 13892968591) (lf 13892968591)) (node (lf 8120705081) (lf 105015306240036) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 828739301008605196) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490077) (lf 936846586007912498) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 864786792409727022) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 129749620613168) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 7231925398996240449556) (lf 8121098345) (lf 8121098345)) (node (lf 3178857) (lf 1062960569982451786) (lf 3178857) (lf 3178857))) (node (node (lf 3691372583) (lf 8855401038958056620110) (lf 3691372583) (lf 3691372583)) (node (lf 7315431437) (lf 111057654505546) (lf 7315431437) (lf 7315431437)) (node (lf 16309182643) (lf 882803388063301668) (lf 16309182643) (lf 16309182643)) (lf 1135012670153392192))) (node (node (node (lf 10134560903) (lf 9298239956233342550032) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 1004410478438940684) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 1062924286098276360) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056431) (lf 882808885621522480) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 864786790262095900) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 122609505796132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 7453331359479384997900) (lf 794719) (lf 794719)) (node (lf 3506491) (lf 7748515317645549535288) (lf 3506491) (lf 3506491))) (node (node (lf 85835946946058649289785356) (lf 9150666020136072118318) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 105015306682418) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389533805) (lf 7748515297854340235284) (lf 8389533805) (lf 8389533805)) (lf 3391869)) (node (node (lf 3825524745) (lf 9150666041026793046100) (lf 3825524745) (lf 3825524745)) (node (lf 1712209) (lf 1062964968028889170) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 101162854842404) (lf 16712130743) (lf 16712130743)) (lf 783705503086870544))) (node (node (node (lf 1812045835) (lf 1080959575597105176) (lf 1812045835) (lf 1812045835)) (node (lf 7852204069) (lf 81370236092436) (lf 7852204069) (lf 7852204069)) (node (lf 6510256153) (lf 8117414143935113560072) (lf 6510256153) (lf 6510256153)) (node (lf 8658034785) (lf 1062960569982206000) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161207443) (lf 954868679756480540) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311931) (lf 860285396503117862) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 8707800028486463782924) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 7453367414664683094076) (lf 3293511) (lf 3293511))) (node (node (lf 1319055) (lf 954865382027067450) (lf 1319055) (lf 1319055)) (node (lf 13289160840) (lf 936852082962071612) (lf 13289160840) (lf 13289160840)) (node (lf 16040943791) (lf 990873289667346452) (lf 16040943791) (lf 16040943791)) (lf 116553870237720)) (node (node (lf 10994736874783047434250) (lf 1117024657037197408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131955422773392) (lf 630578717843881992) (lf 131955422773392) (lf 131955422773392)) (node (lf 17181909176) (lf 111058459639844) (lf 17181909176) (lf 17181909176)) (lf 954842291477118992)))) (node (node (node (node (lf 1204359) (lf 837748701971038224) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 891817738707189768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 828737101985251336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68726792364093) (lf 6936804525309719674918) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973575) (lf 1135012667535654936) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 1004423673115541524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 76969035464716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 846774594265645106) (lf 3440913) (lf 3440913))) (node (node (lf 3691175955) (lf 1080983764853276700) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 107764957872176) (lf 1564847) (lf 1564847)) (node (lf 15839568068) (lf 765693307493105684) (lf 15839568068) (lf 15839568068)) (node (lf 3375457) (lf 8707854102468317904964) (lf 3375457) (lf 3375457))) (node (node (lf 6509830161) (lf 981890278326222912) (lf 6509830161) (lf 6509830161)) (node (lf 5033730061) (lf 1004413780866187334) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541456) (lf 103358119936036) (lf 140753663541456) (lf 140753663541456)) (lf 1116988376039227438))) (node (node (node (lf 9463472261) (lf 9150539902853831098384) (lf 9463472261) (lf 9463472261)) (node (lf 4362477585) (lf 1062972116733624328) (lf 4362477585) (lf 4362477585)) (node (lf 64327672045637) (lf 747672311913824264) (lf 64327672045637) (lf 64327672045637)) (node (lf 1139548160517701820) (lf 1062947375842476080) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 82209907356971112272592904) (lf 1117010363385823256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362543129) (lf 122607894986788) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 990868890009862156) (lf 8389402717) (lf 8389402717)) (node (lf 3457327) (lf 945853786067976242) (lf 3457327) (lf 3457327))) (node (node (lf 3959644171) (lf 8855364992568851546158) (lf 3959644171) (lf 3959644171)) (node (lf 1614019) (lf 14966226992) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 801722105317441556) (lf 7181262891) (lf 7181262891)) (node (lf 3482023) (lf 945870278742392912) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 1117005965339394126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929465358) (lf 122609103437898) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389599349) (lf 945853783786012708) (lf 8389599349) (lf 8389599349)) (lf 1080977171206242382))) (node (node (node (lf 13355835527) (lf 116553869918232) (lf 13355835527) (lf 13355835527)) (node (lf 3825623077) (lf 1004413776973873164) (lf 3825623077) (lf 3825623077)) (node (lf 1108007568553951430) (lf 7748434226463977652232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023647) (lf 1062952873400696880) (lf 2023647) (lf 2023647))) (node (node (lf 936836693155233928) (lf 1116988373152940060) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393259) (lf 120959097602084) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 7674728317161321299980) (lf 1827035) (lf 1827035)) (node (lf 3408193) (lf 882806689819557944) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663780156267462668) (lf 9150449851752004452406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503843527) (lf 1004410481391730744) (lf 15503843527) (lf 15503843527)) (node (lf 16980517101) (lf 882786898610257940) (lf 16980517101) (lf 16980517101)) (lf 3359103)) (node (node (lf 3288637449) (lf 9298140915524447191126) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192783) (lf 122610311299164) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 990895278289027108) (lf 16577781943) (lf 16577781943)) (lf 927820693310210064))) (node (node (node (lf 11476770955) (lf 954863182198259736) (lf 11476770955) (lf 11476770955)) (node (lf 7852236821) (lf 122605479002132) (lf 7852236821) (lf 7852236821)) (node (lf 1549291054145634328) (lf 8707745983091911983112) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249050873) (lf 114356189265968) (lf 17249050873) (lf 17249050873))) (node (node (lf 7748434236364146507923) (lf 1080969471201902620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 1004410480183771174) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 76973599424524) (lf 1892515) (lf 1892515)) (node (lf 3408207) (lf 8117477222917199183932) (lf 3408207) (lf 3408207))) (node (node (lf 1564827) (lf 1080966172667281466) (lf 1564827) (lf 1564827)) (node (lf 6107553867) (lf 891820484734795844) (lf 6107553867) (lf 6107553867)) (node (lf 8855513644349823500462) (lf 91262686642212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 10939531288)) (node (node (lf 12550758539) (lf 630578720997998600) (lf 12550758539) (lf 12550758539)) (node (lf 102158438002440724053245970) (lf 7453115184498247565320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255135803) (lf 115455700910116) (lf 8255135803) (lf 8255135803)) (lf 1134986279256293392)))) (node (node (node (node (lf 1335443) (lf 7896071233846752313360) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 1004417075240370184) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433491) (lf 909801896485879816) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672121417788) (lf 882796793409601574) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956875) (lf 1080977167783411736) (lf 9731956875) (lf 9731956875)) (node (lf 4362543159) (lf 1062930883168428052) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 882782497342259212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 7748524321546269409330) (lf 3178773) (lf 3178773))) (node (node (lf 12282159239) (lf 138546787385372) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 111057050353712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 882786895388868628) (lf 7047274535) (lf 7047274535)) (node (lf 3490145) (lf 1062957271984472132) (lf 3490145) (lf 3490145))) (node (node (lf 303139) (lf 1116998268757999680) (lf 303139) (lf 303139)) (node (lf 6241787973) (lf 1004423676470984774) (lf 6241787973) (lf 6241787973)) (node (lf 7852679219) (lf 114354578391076) (lf 7852679219) (lf 7852679219)) (lf 1080963977066709046))) (node (node (node (lf 13221601413) (lf 9150548910053085855760) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 76972189581324) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 846751500763267080) (lf 121510330785989) (lf 121510330785989)) (node (lf 974959) (lf 891813885987192880) (lf 974959) (lf 974959))) (node (node (lf 82209907429036952849055752) (lf 1117012562409111576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 136352328261814) (lf 107758515421220) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 6936777489418304241676) (lf 6241820701) (lf 6241820701)) (node (lf 3408183) (lf 1062947376379822130) (lf 3408183) (lf 3408183))) (node (node (lf 12550627467) (lf 9150539919346505515054) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 882810542271004722) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 8117396136133673811988) (lf 15906726059) (lf 15906726059)) (node (lf 3178869) (lf 1062963868517335120) (lf 3178869) (lf 3178869))) (node (node (lf 8486322024707295297670) (lf 963886874932985940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 122609505992784) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 97864319909924) (lf 2023543) (lf 2023543)) (lf 1080980469741125716))) (node (node (node (lf 7305658333200028598407) (lf 131948911755288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852236851) (lf 990868890211549196) (lf 7852236851) (lf 7852236851)) (node (lf 9076798001593970114710) (lf 801715508247674888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1827007) (lf 990899676335603760) (lf 1827007) (lf 1827007))) (node (node (lf 5570207763) (lf 100062001020956) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 6980100132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 882782500563746828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522881) (lf 936849884542795832) (lf 3522881) (lf 3522881))) (node (node (lf 270351) (lf 9150666024534118629430) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 945860937456959544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 8707773011286746021908) (lf 7584211023) (lf 7584211023)) (lf 819744752043212816)) (node (node (lf 7046733833) (lf 9150666042126304673878) (lf 7046733833) (lf 7046733833)) (node (lf 6510223377) (lf 129755190755432) (lf 6510223377) (lf 6510223377)) (node (lf 8121131113) (lf 107759119400996) (lf 8121131113) (lf 8121131113)) (lf 79171279847440))) (node (node (node (lf 11476885643) (lf 864793387331960856) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950965997588) (lf 1004406080929234964) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 104576584825608357357961290) (lf 936823496263729160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018049) (lf 120953259130928) (lf 17249018049) (lf 17249018049))) (node (node (lf 5704458261) (lf 1080977167783411740) (lf 5704458261) (lf 5704458261)) (node (lf 12953559227) (lf 1004418176765280294) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 801722100888141844) (lf 1990819) (lf 1990819)) (node (lf 3162451) (lf 990895279094595644) (lf 3162451) (lf 3162451))) (node (node (lf 1564815) (lf 927847082797678656) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 945863680263340100) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722695729) (lf 882796790993436708) (lf 62129722695729) (lf 62129722695729)) (lf 100066497314844)) (node (node (lf 12684976269) (lf 74773166325768) (lf 12684976269) (lf 12684976269)) (node (lf 133605092925651) (lf 6124985639985762959368) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980598971) (lf 7785480228) (lf 16980598971) (lf 16980598971)) (lf 7822203192758487072784))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297942718657935556624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15839232170) (lf 74773166424072) (lf 15839232170) (lf 15839232170)) (node (lf 133605361377491) (lf 7231790284410349322248) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 882796790993518630) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944059559947) (lf 927847081589604376) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957911) (lf 909808494965243924) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 666609713886167052) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 129750157590576) (lf 3219847) (lf 3219847))) (node (node (lf 116558232961156) (lf 1117009263874179100) (lf 116558232961156) (lf 116558232961156)) (node (lf 532543) (lf 105014501474342) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 936830091722522644) (lf 7047258181) (lf 7047258181)) (node (lf 3178841) (lf 909834883848290372) (lf 3178841) (lf 3178841))) (node (node (lf 2214830097) (lf 9150539929242110165056) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 107759119622212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991730552880) (lf 91266444738596) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 819750800632234030))) (node (node (node (lf 4630585349) (lf 9298023783451228373008) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 990866691188293640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 1062924286098178056) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224653533) (lf 1062940778773151782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892706443) (lf 116554675683352) (lf 13892706443) (lf 13892706443)) (node (lf 3825655833) (lf 122606955348004) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 747674507178983436) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 909824989048946738) (lf 3375389) (lf 3375389))) (node (node (lf 3825410069) (lf 7600923345159537033262) (lf 3825410069) (lf 3825410069)) (node (lf 869299194305118368) (lf 12818645040) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 1062930883168043028) (lf 16577781927) (lf 16577781927)) (node (lf 3260771) (lf 8707800062571324244042) (lf 3260771) (lf 3260771))) (node (node (lf 1400995) (lf 954876377143345230) (lf 1400995) (lf 1400995)) (node (lf 7315529741) (lf 1004418179181199434) (lf 7315529741) (lf 7315529741)) (node (lf 16577880243) (lf 7785021476) (lf 16577880243) (lf 16577880243)) (lf 1135009371618508858))) (node (node (node (lf 4765048839) (lf 1116971880478933008) (lf 4765048839) (lf 4765048839)) (node (lf 133603213598867) (lf 1004403881369075724) (lf 133603213598867) (lf 133603213598867)) (node (lf 990909030104334484) (lf 945830694041813000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105567) (lf 101162049536048) (lf 2105567) (lf 2105567))) (node (node (lf 114908697043081) (lf 1117024657037197336) (lf 114908697043081) (lf 114908697043081)) (node (lf 33539064487979) (lf 111057050353700) (lf 33539064487979) (lf 33539064487979)) (node (lf 16913244378) (lf 8117396131735627300876) (lf 16913244378) (lf 16913244378)) (node (lf 3391803) (lf 8707709980683172020280) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 1080959575597514798) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 936846585403932722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 846758100785922068) (lf 15772246187) (lf 15772246187)) (lf 3187075)) (node (node (lf 3825606695) (lf 1080980466318442580) (lf 3825606695) (lf 3825606695)) (node (lf 8781650092566125297806) (lf 1004423677276291154) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130803) (lf 990893079265738788) (lf 16712130803) (lf 16712130803)) (lf 131952334995552))) (node (node (node (lf 9731907719) (lf 954858784151683096) (lf 9731907719) (lf 9731907719)) (node (lf 4094107669) (lf 1062972117002059788) (lf 4094107669) (lf 4094107669)) (node (lf 6510272537) (lf 828737105206640648) (lf 6510272537) (lf 6510272537)) (node (lf 8658067553) (lf 936859778536783920) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013707411) (lf 1116994970222805020) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 7785406500) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 909804098328018956) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 8707854095871248138296) (lf 3162439) (lf 3162439))) (node (node (lf 188431) (lf 8855301948771138011194) (lf 188431) (lf 188431)) (node (lf 13960265924) (lf 105015709433912) (lf 13960265924) (lf 13960265924)) (node (lf 16175194319) (lf 945837293393559572) (lf 16175194319) (lf 16175194319)) (lf 95668450738200)) (node (node (lf 1400875) (lf 1135026961187078234) (lf 1400875) (lf 1400875)) (node (lf 14027448465) (lf 14966227048) (lf 14027448465) (lf 14027448465)) (node (lf 140754200477880) (lf 936859778536783908) (lf 140754200477880) (lf 140754200477880)) (lf 819734300642738192)))) (node (node (node (node (lf 1335429) (lf 7084387473004291375120) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 860288693024784392) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 747672307484622856) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329366109) (lf 91267250126886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731940485) (lf 105559559241752) (lf 9731940485) (lf 9731940485)) (node (lf 100617327796375) (lf 945837291984273428) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 666609717644263436) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 7453331380370105925682) (lf 3178761) (lf 3178761))) (node (node (lf 14228299908) (lf 1117010363385823260) (lf 14228299908) (lf 14228299908)) (node (lf 1581247) (lf 105015708942384) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 81371645378580) (lf 7852564517) (lf 7852564517)) (node (lf 3391835) (lf 8707800059272789360708) (lf 3391835) (lf 3391835))) (node (node (lf 4362346521) (lf 8855401031261475225664) (lf 4362346521) (lf 4362346521)) (node (lf 5436432397) (lf 107764958265412) (lf 5436432397) (lf 5436432397)) (node (lf 140753663541484) (lf 93465468026916) (lf 140753663541484) (lf 140753663541484)) (lf 981880387217866798))) (node (node (node (lf 2483200005) (lf 7896161305839299887120) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622097) (lf 122604674154504) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433477) (lf 6789149491433807593480) (lf 7852433477) (lf 7852433477)) (node (lf 1153060609606910140) (lf 882803388063301680) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1187857) (lf 981902372551442456) (lf 1187857) (lf 1187857)) (node (lf 466969) (lf 122607492284452) (lf 466969) (lf 466969)) (node (lf 6510321749) (lf 882782497342357516) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 936846586813218866) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 8855301942174068244526) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 129757338239024) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 7674647256766074994708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211625) (lf 111058459885642) (lf 3211625) (lf 3211625))) (node (node (lf 100617059360903) (lf 9150548944137946316878) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628045) (lf 122609103339594) (lf 7315628045) (lf 7315628045)) (node (lf 1126035163082014898) (lf 891810587452260388) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 981897979403911246))) (node (node (node (lf 11208302727) (lf 9298275985030361579536) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 891789698409218060) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120960574849172) (lf 74774575710216) (lf 120960574849172) (lf 120960574849172)) (node (lf 2056415) (lf 909830483788398640) (lf 2056415) (lf 2056415))) (node (node (lf 7674566190327676371080) (lf 954858784151683100) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399648939) (lf 115461539381284) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 8707709956493916209164) (lf 778331) (lf 778331)) (node (lf 3522875) (lf 8117450199120411656248) (lf 3522875) (lf 3522875))) (node (node (lf 85837127537679366701088780) (lf 9298239972726016966702) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 1062972119552196658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177963) (lf 8117450179329202356244) (lf 16175177963) (lf 16175177963)) (lf 3416479)) (node (node (lf 7046897703) (lf 9298239993616737894484) (lf 7046897703) (lf 7046897703)) (node (lf 6510223439) (lf 122609640308818) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 882808885621522468) (lf 16577880279) (lf 16577880279)) (lf 819734300642705424))) (node (node (node (lf 2885787659) (lf 1116988373152940056) (lf 2885787659) (lf 2885787659)) (node (lf 7852204053) (lf 122605478903828) (lf 7852204053) (lf 7852204053)) (node (lf 8120868889) (lf 846751503716155400) (lf 8120868889) (lf 8120868889)) (node (lf 8657969249) (lf 111058459639856) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 963875879145439260) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 1004400584578973734) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 990868890815528972) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 8117450201319434911804) (lf 3342663) (lf 3342663))) (node (node (lf 1564833) (lf 9298113878533520130106) (lf 1564833) (lf 1564833)) (node (lf 13960265864) (lf 945859282216828988) (lf 13960265864) (lf 13960265864)) (node (lf 16040911055) (lf 81371645935636) (lf 16040911055) (lf 16040911055)) (lf 116561319460888)) (node (node (lf 12550791339) (lf 1135039055815114848) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 6567671468958578475016) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 990906273405468708) (lf 2056315) (lf 2056315)) (lf 963849490866077712)))) (node (node (node (node (lf 1335431) (lf 9150422809263519252496) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 1004411577682149384) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 846751500763168776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658419804) (lf 7674674288259443916838) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154255887) (lf 954876376337989656) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 105013293416468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 801717702841630732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 882803390479368242) (lf 3457297) (lf 3457297))) (node (node (lf 3691175943) (lf 1135026961187029020) (lf 3691175943) (lf 3691175943)) (node (lf 1581121) (lf 107758515421232) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 801722100888240148) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 990899677946413124) (lf 3408225) (lf 3408225))) (node (node (lf 6510092321) (lf 8855419045659984740416) (lf 6510092321) (lf 6510092321)) (node (lf 7315628107) (lf 1004417079401119814) (lf 7315628107) (lf 7315628107)) (node (lf 140753663525072) (lf 107756703318052) (lf 140753663525072) (lf 140753663525072)) (lf 1135002774548742190))) (node (node (node (lf 10000343173) (lf 9298113855443775946768) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 122604674252808) (lf 7583834161) (lf 7583834161)) (node (lf 51132995510293) (lf 747672312719130632) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060608667254972) (lf 97864319909936) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 82209907429028706310520840) (lf 1135024762163740696) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8120705081) (lf 105015977410596) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 76972793659404) (lf 6510321693) (lf 6510321693)) (node (lf 3375413) (lf 990889781536456754) (lf 3375413) (lf 3375413))) (node (node (lf 6107389979) (lf 7896161322331974303790) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 860288695843356722) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 6936804515414115024916) (lf 16040960235) (lf 16040960235)) (node (lf 3506545) (lf 990906274210873424) (lf 3506545) (lf 3506545))) (node (node (lf 1035927981531652258) (lf 1135020364117311566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929432590) (lf 1004418179583852624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131093) (lf 990889780730806308) (lf 8121131093) (lf 8121131093)) (lf 963886881576763476))) (node (node (node (lf 11208417415) (lf 117653515763736) (lf 11208417415) (lf 11208417415)) (node (lf 7852204083) (lf 936825694683004940) (lf 7852204083) (lf 7852204083)) (node (lf 999917328870719638) (lf 8117369107938839773192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023615) (lf 103361878130736) (lf 2023615) (lf 2023615))) (node (node (lf 936836693155217544) (lf 1135002771930857500) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393243) (lf 120952655151140) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 8117450174931155845132) (lf 1827031) (lf 1827031)) (node (lf 3440961) (lf 8117477220718175928376) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663781805736230924) (lf 9298023804341949300790) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13893165191) (lf 891817741928415288) (lf 13893165191) (lf 13893165191)) (node (lf 16980484325) (lf 891794097059708948) (lf 16980484325) (lf 16980484325)) (lf 3383707)) (node (node (lf 7046832165) (lf 1080981565830070358) (lf 7046832165) (lf 7046832165)) (node (lf 53331750412305) (lf 1062970465587003455) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577650871) (lf 103361072824356) (lf 16577650871) (lf 16577650871)) (lf 954842291477086224))) (node (node (node (lf 13624254603) (lf 1080963973643681816) (lf 13624254603) (lf 13624254603)) (node (lf 7852040213) (lf 1004400583371014164) (lf 7852040213) (lf 7852040213)) (node (lf 1549304248285167640) (lf 882780301540491272) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 17249050865) (lf 1062963868517138480) (lf 17249050865) (lf 17249050865))) (node (node (lf 1220629) (lf 1135012667535654940) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 1004411579695415334) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1062926485658894348) (lf 1990891) (lf 1990891)) (node (lf 3490127) (lf 8707773033276978577468) (lf 3490127) (lf 3490127))) (node (node (lf 1826971) (lf 1116994970223116346) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 909834883244310596) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 801731996492808228) (lf 1974385) (lf 1974385)) (lf 131952334995480)) (node (node (lf 15772115115) (lf 666607518017028104) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020455122562727954) (lf 630578721601978376) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599027) (lf 120953259130916) (lf 16980599027) (lf 16980599027)) (lf 6715398548333900709904)))) (node (node (node (node (lf 1597587) (lf 8043645186436697161744) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 945860934235734024) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933397) (lf 936823494652755976) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792886373586534460) (lf 909818391173873702) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731956871) (lf 1117005965339246616) (lf 9731956871) (lf 9731956871)) (node (lf 466999) (lf 122605479559188) (lf 466999) (lf 466999)) (node (lf 1810525) (lf 909804095509135372) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 8117459203021131530290) (lf 3195157) (lf 3195157))) (node (node (lf 14429642887) (lf 1135039055815114780) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288176160) (lf 122609103093808) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 909808493555744788) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 990900776652734534) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 1135012667535917120) (lf 319523) (lf 319523)) (node (lf 7315529797) (lf 108858631249990) (lf 7315529797) (lf 7315529797)) (node (lf 8255332435) (lf 115454224236580) (lf 8255332435) (lf 8255332435)) (lf 1135007172595253302))) (node (node (node (lf 13221666949) (lf 981863890047156240) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 122604942032908) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785941) (lf 882780298319101960) (lf 121510330785941) (lf 121510330785941)) (node (lf 115457138689183988937637950) (lf 909828284765110320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 79724190736521) (lf 1135026961187029016) (lf 79724190736521) (lf 79724190736521)) (node (lf 136352328261814) (lf 122608700391460) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369885) (lf 801717706465624076) (lf 8389369885) (lf 8389369885)) (node (lf 3424567) (lf 7453331383668640809016) (lf 3424567) (lf 3424567))) (node (node (lf 14698111115) (lf 9298113871936450363438) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 1004410480989077554) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 828743702276407316) (lf 16040943819) (lf 16040943819)) (node (lf 3277173) (lf 114356994768976) (lf 3277173) (lf 3277173))) (node (node (lf 3288653861) (lf 8855401042256591503444) (lf 3288653861) (lf 3288653861)) (node (lf 131405532717255) (lf 1062963868517261392) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 846777889042399268) (lf 8121147479) (lf 8121147479)) (lf 1117009268907638868))) (node (node (node (lf 1122313) (lf 136347495137304) (lf 1122313) (lf 1122313)) (node (lf 3422855189) (lf 105012756545548) (lf 3422855189) (lf 3422855189)) (node (lf 6510272597) (lf 6936804508817045258248) (lf 6510272597) (lf 6510272597)) (node (lf 9445859000902036996286) (lf 107759119401008) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570256915) (lf 864793387331960860) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 129755190755364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 7674755338759085572108) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567))) (node (node (lf 778273) (lf 7822284280641524072506) (lf 778273) (lf 778273)) (node (lf 14027382981) (lf 1004418177973239864) (lf 14027382981) (lf 14027382981)) (node (lf 7584210991) (lf 8117504222524730900500) (lf 7584210991) (lf 7584210991)) (lf 837759150552727568)) (node (node (lf 3825606665) (lf 9298239994716249522262) (lf 3825606665) (lf 3825606665)) (node (lf 7583965201) (lf 129749620686943) (lf 7583965201) (lf 7583965201)) (node (lf 8121131065) (lf 1062957271447273508) (lf 8121131065) (lf 8121131065)) (lf 1080943082922508304))) (node (node (node (lf 13624369291) (lf 954865381221548056) (lf 13624369291) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 882786897200971796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 990866691792273416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248952513) (lf 1062970465587003440) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946329093) (lf 963886874261880860) (lf 1946329093) (lf 1946329093)) (node (lf 139101174472891) (lf 1004423674323501094) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 828743699055018004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195219) (lf 8707854098070271393852) (lf 3195219) (lf 3195219))) (node (node (lf 1826959) (lf 8855365002464456196160) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 1004418178778546244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722499121) (lf 909818389160312868) (lf 62129722499121) (lf 62129722499121)) (lf 102265520603164)) (node (node (lf 15906349227) (lf 122604673597448) (lf 15906349227) (lf 15906349227)) (node (lf 118211795902611) (lf 666607514862911496) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315739) (lf 129750157590564) (lf 16846315739) (lf 16846315739)) (lf 7895990169053459496976))))) (node (node (node (node (node (lf 1106053) (lf 7084369458605781860368) (lf 1106053) (lf 1106053)) (node (lf 15839084684) (lf 122604673695752) (lf 15839084684) (lf 15839084684)) (node (lf 120410953375891) (lf 8117233999950018412552) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 909818389160394790) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140957189) (lf 954868679756480536) (lf 1140957189) (lf 1140957189)) (node (lf 135802102669491) (lf 1004413777510744084) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 6789068428839538032652) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 6936804531906789441586) (lf 3285391) (lf 3285391))) (node (node (lf 14228299922) (lf 1135023662652096540) (lf 14228299922) (lf 14228299922)) (node (lf 516155) (lf 122606687518758) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 990873288056274964) (lf 7047258149) (lf 7047258149)) (node (lf 3211609) (lf 8707773037675025088580) (lf 3211609) (lf 3211609))) (node (node (lf 4362346525) (lf 9298113881832055013440) (lf 4362346525) (lf 4362346525)) (node (lf 5436432453) (lf 122608700686404) (lf 5436432453) (lf 5436432453)) (node (lf 132507192107217) (lf 1062940778772611108) (lf 132507192107217) (lf 132507192107217)) (lf 837765199141748782))) (node (node (node (lf 1409392645) (lf 927820694518611984) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 1004423672310235144) (lf 4362477615) (lf 4362477615)) (node (lf 6241820741) (lf 74774575611912) (lf 6241820741) (lf 6241820741)) (node (lf 141304224653501) (lf 91267250585638) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745222791) (lf 1080980466318344216) (lf 11745222791) (lf 11745222791)) (node (lf 532537) (lf 6375735332) (lf 532537) (lf 532537)) (node (lf 8389369947) (lf 747674510937079820) (lf 8389369947) (lf 8389369947)) (node (lf 3391773) (lf 7748569357542543196210) (lf 3391773) (lf 3391773))) (node (node (lf 3825410057) (lf 7822284274044454305838) (lf 3825410057) (lf 3825410057)) (node (lf 1153027620231151800) (lf 6980100144) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 81371645476884) (lf 15503777959) (lf 15503777959)) (node (lf 3309923) (lf 990902975675990090) (lf 3309923) (lf 3309923))) (node (node (lf 1466531) (lf 8855392031758801862734) (lf 1466531) (lf 1466531)) (node (lf 7315628101) (lf 1004423676739420234) (lf 7315628101) (lf 7315628101)) (node (lf 16846315731) (lf 828760191729549348) (lf 16846315731) (lf 16846315731)) (lf 963875879145439267))) (node (node (node (lf 79187223900077411688054791) (lf 1134986279256850448) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 837769598262853778) (lf 1004406080392364044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120960574963860) (lf 990866690986606600) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105535) (lf 1062950674377408560) (lf 2105535) (lf 2105535))) (node (node (lf 114909770817677) (lf 1135039055815114776) (lf 114909770817677) (lf 114909770817677)) (node (lf 94905178124558541550665770) (lf 122609103093796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16913244372) (lf 8707691942095406694412) (lf 16913244372) (lf 16913244372)) (node (lf 3440955) (lf 846777892800528440) (lf 3440955) (lf 3440955))) (node (node (lf 51131384569877) (lf 1116988373153349678) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1004417078058942514) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 846758101591228436) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 3288653833) (lf 1117009263874277460) (lf 3288653833) (lf 3288653833)) (node (lf 8781650092566125265038) (lf 115455701016658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130791) (lf 101162049536036) (lf 16712130791) (lf 16712130791)) (lf 136350381572192))) (node (node (node (lf 9731907717) (lf 963865983540641816) (lf 9731907717) (lf 9731907717)) (node (lf 7852236857) (lf 122604942688268) (lf 7852236857) (lf 7852236857)) (node (lf 8120885273) (lf 8707691939896383438856) (lf 8120885273) (lf 8120885273)) (node (lf 8658067521) (lf 990902974870536240) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161191059) (lf 1135009369000722460) (lf 14161191059) (lf 14161191059)) (node (lf 4362575931) (lf 14966226980) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 8117504218126684389388) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 1062950674377801784) (lf 3211591) (lf 3211591))) (node (node (lf 1319067) (lf 9298023806540972556346) (lf 1319067) (lf 1319067)) (node (lf 114362498449544) (lf 122607895478328) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175194287) (lf 990873288862040084) (lf 16175194287) (lf 16175194287)) (lf 116553869975576)) (node (node (lf 32438747488267) (lf 9150666044325327929434) (lf 32438747488267) (lf 32438747488267)) (node (lf 132505178595473) (lf 129757338304620) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712122552) (lf 111057654333476) (lf 16712122552) (lf 16712122552)) (lf 837748699420655632)))) (node (node (node (node (lf 1597573) (lf 7822257235954015617040) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 882810539452432392) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 74770012209160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329366077) (lf 801732000116785190) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79174300680324) (lf 1080969471201902616) (lf 79174300680324) (lf 79174300680324)) (node (lf 7010591510958326464662) (lf 1004418175557320724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 8707529812508821061644) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7674692309255023198258) (lf 3326217) (lf 3326217))) (node (node (lf 3691192343) (lf 1135024762163740700) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 101161445556272) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 747678905225494548) (lf 6778560549) (lf 6778560549)) (node (lf 3490139) (lf 945863681672626244) (lf 3490139) (lf 3490139))) (node (node (lf 6509830169) (lf 9150548936441364922432) (lf 6509830169) (lf 6509830169)) (node (lf 6241738821) (lf 122608700784708) (lf 6241738821) (lf 6241738821)) (node (lf 132507124990160) (lf 97859890708516) (lf 132507124990160) (lf 132507124990160)) (lf 95668451147822))) (node (node (node (lf 4630683653) (lf 954842292282884112) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446959) (lf 1062954524547579912) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 6936723444023752441864) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609606779068) (lf 936846584397054000) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 26939175837705) (lf 117654187327512) (lf 26939175837705) (lf 26939175837705)) (node (lf 991289) (lf 105015708942372) (lf 991289) (lf 991289)) (node (lf 68725987057749) (lf 909804095509233676) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326251) (lf 8117513246216660074546) (lf 3326251) (lf 3326251))) (node (node (lf 6107144219) (lf 9150449847353957941294) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 12818743344) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 801722104512135188) (lf 7315742795) (lf 7315742795)) (node (lf 3285391) (lf 1062960570519355466) (lf 3285391) (lf 3285391))) (node (node (lf 127005875364007) (lf 981897974907617358) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285802479684) (lf 1062960569982378058) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7852679253) (lf 909824986230177828) (lf 7852679253) (lf 7852679253)) (lf 113260637192270))) (node (node (node (lf 13355786375) (lf 102258473926680) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 1004411577950584844) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151175) (lf 7305712368694143107080) (lf 5839151175) (lf 5839151175)) (node (lf 2056383) (lf 990895278289027120) (lf 2056383) (lf 2056383))) (node (node (lf 936828446616682632) (lf 95663954444316) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916399648923) (lf 115455096930340) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 846753703544717324) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 882806689014251576) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 7822257256844736544822) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 122607492825138) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 882786897804951572) (lf 16980484331) (lf 16980484331)) (lf 3506557)) (node (node (lf 7046750217) (lf 981902372954128470) (lf 7046750217) (lf 7046750217)) (node (lf 7583965263) (lf 120959097700444) (lf 7583965263) (lf 7583965263)) (node (lf 16577880247) (lf 909830483788398628) (lf 16577880247) (lf 16577880247)) (lf 837748699420622864))) (node (node (node (lf 9597722763) (lf 1135002771930857496) (lf 9597722763) (lf 9597722763)) (node (lf 4093943829) (lf 860278798225293332) (lf 4093943829) (lf 4093943829)) (node (lf 8120967193) (lf 7453367386077380771848) (lf 8120967193) (lf 8120967193)) (node (lf 8657969217) (lf 945870276460675120) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 981890277923356700) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 1004403883113906214) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 8707854071681992327180) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 8707746011679214305340) (lf 3391821) (lf 3391821))) (node (node (lf 1269911) (lf 963872581281824826) (lf 1269911) (lf 1269911)) (node (lf 13960249480) (lf 990895278490615868) (lf 13960249480) (lf 13960249480)) (node (lf 16040911023) (lf 1062930883705405460) (lf 16040911023) (lf 16040911023)) (lf 117658683621400)) (node (node (lf 11745452171) (lf 1135043453861691488) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222141603906) (lf 6789032397843495747592) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 114356189265956) (lf 8389615707) (lf 8389615707)) (lf 79171279880208)))) (node (node (node (node (lf 1204363) (lf 7600923328666862616592) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 909832137216704520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 882780298319003656) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419772) (lf 828753597881057318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301739535) (lf 963883575726948376) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 81370840555540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 828739301008506892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 882803391284674610) (lf 3490065) (lf 3490065))) (node (node (lf 12282159251) (lf 131948912312348) (lf 12282159251) (lf 12282159251)) (node (lf 96716463925156082222497824) (lf 122608700391472) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449944167) (lf 828743699055116308) (lf 7449944167) (lf 7449944167)) (node (lf 3440993) (lf 1062957271447568452) (lf 3440993) (lf 3440993))) (node (node (lf 12953329809) (lf 9298140903429819285568) (lf 12953329809) (lf 12953329809)) (node (lf 6241738765) (lf 945864779774967878) (lf 6241738765) (lf 6241738765)) (node (lf 1990771) (lf 108856349163556) (lf 1990771) (lf 1990771)) (lf 864791194952532022))) (node (node (node (lf 13221568645) (lf 963849491537641488) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 666609717040283660) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045589) (lf 801715503818473480) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056887) (lf 846777889042399280) (lf 1056887) (lf 1056887))) (node (node (lf 82209907429036952849072140) (lf 119853210615832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 136902151184567) (lf 122608163455012) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 1062926485121531916) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424565) (lf 990889782341763122) (lf 3424565) (lf 3424565))) (node (node (lf 12550627475) (lf 954858784957300782) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1004403883919212594) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 7231952420594004721684) (lf 16846266603) (lf 16846266603)) (node (lf 3539313) (lf 8707854109065387671632) (lf 3539313) (lf 3539313))) (node (node (lf 1035923583015338118) (lf 9298239990318203011150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858300615) (lf 990906273606893648) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566549) (lf 97863514603556) (lf 8389566549) (lf 8389566549)) (lf 116559172075604))) (node (node (node (lf 13355901063) (lf 119852807454744) (lf 13355901063) (lf 13355901063)) (node (lf 4094058533) (lf 945832893937762316) (lf 4094058533) (lf 4094058533)) (node (lf 1108007568553951382) (lf 801715507442368520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1958111) (lf 909834881834975280) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 864791188308672540) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 122610311200804) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 882782499758440460) (lf 1827023) (lf 1827023)) (node (lf 3473729) (lf 8707773031077955321912) (lf 3473729) (lf 3473729))) (node (node (lf 270363) (lf 8855392018564662329398) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 1004411580903374904) (lf 15503909063) (lf 15503909063)) (node (lf 1135039063399416036) (lf 8117477200926966628372) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539327)) (node (node (lf 3825508361) (lf 1117010363385905238) (lf 3825508361) (lf 3825508361)) (node (lf 62127843434513) (lf 1062970465587028060) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150697582724241866934) (lf 103361878130724) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 963849490866044944))) (node (node (node (lf 11476787339) (lf 1116992771199516696) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950966112292) (lf 860288693830090772) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1794139) (lf 909801898499457032) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 114356994572336) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946361877) (lf 954876376337989660) (lf 1946361877) (lf 1946361877)) (node (lf 68723839311901) (lf 1004413778718703654) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 747678904554389524) (lf 1925283) (lf 1925283)) (node (lf 3178833) (lf 909830486607085628) (lf 3178833) (lf 3178833))) (node (node (lf 1237135) (lf 1135009369001033786) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 1004413780731969604) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 828753594659684388) (lf 62129856946281) (lf 62129856946281)) (lf 136350381572120)) (node (node (lf 15771984011) (lf 1004384089891045384) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222074355730) (lf 8707493781512778776584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599019) (lf 120954064437284) (lf 16980599019) (lf 16980599019)) (lf 7084333429808762830864)))) (node (node (node (node (lf 7158066364012550996100) (lf 864770299735310352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 945830694914506760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 945830694041714696) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067180253) (lf 936839988938145830) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745239183) (lf 1135020364117164056) (lf 11745239183) (lf 11745239183)) (node (lf 3825655833) (lf 105014500835364) (lf 3825655833) (lf 3825655833)) (node (lf 6510321755) (lf 76972793561100) (lf 6510321755) (lf 6510321755)) (node (lf 3326229) (lf 891810589734125618) (lf 3326229) (lf 3326229))) (node (node (lf 14429905047) (lf 1135043453861691420) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268019740704) (lf 114355585286192) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911047) (lf 936830091722620948) (lf 16040911047) (lf 16040911047)) (node (lf 3539297) (lf 108859436630086) (lf 3539297) (lf 3539297))) (node (node (lf 352291) (lf 9150666030031676768320) (lf 352291) (lf 352291)) (node (lf 5436383245) (lf 122608834904134) (lf 5436383245) (lf 5436383245)) (node (lf 7718199347) (lf 120952453464100) (lf 7718199347) (lf 7718199347)) (lf 864793393975787578))) (node (node (node (lf 882786900221427845) (lf 8855419019271705673744) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 102816619585683) (lf 1004393985764278284) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 891787497708060680) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 936849882931986480) (lf 2105595) (lf 2105595))) (node (node (lf 114908697059469) (lf 131948912312344) (lf 114908697059469) (lf 114908697059469)) (node (lf 16644513974) (lf 108858027065380) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766869) (lf 6936804511016068513804) (lf 139103053766869) (lf 139103053766869)) (node (lf 3473719) (lf 7674692312553558081592) (lf 3473719) (lf 3473719))) (node (node (lf 14698373275) (lf 963865984212058158) (lf 14698373275) (lf 14698373275)) (node (lf 15369674949) (lf 891810589130145842) (lf 15369674949) (lf 15369674949)) (node (lf 16040943787) (lf 828743703081713684) (lf 16040943787) (lf 16040943787)) (node (lf 3375481) (lf 115456506396754) (lf 3375481) (lf 3375481))) (node (node (lf 3825524773) (lf 9150548947436481200212) (lf 3825524773) (lf 3825524773)) (node (lf 113813078204559) (lf 1062972121565462608) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 882806686598234148) (lf 8121147447) (lf 8121147447)) (lf 117658683703382))) (node (node (node (lf 1140924423) (lf 138546786828312) (lf 1140924423) (lf 1140924423)) (node (lf 7852154917) (lf 76972794044428) (lf 7852154917) (lf 7852154917)) (node (lf 8120885333) (lf 7231952413996934955016) (lf 8120885333) (lf 8120885333)) (node (lf 2105473) (lf 1062957271447273520) (lf 2105473) (lf 2105473))) (node (node (lf 5570453523) (lf 954865381221548060) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 129749620613156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942115) (lf 8117477196528920117260) (lf 942115) (lf 942115)) (node (lf 3178821) (lf 936849885348102200) (lf 3178821) (lf 3178821))) (node (node (lf 221207) (lf 7896071256936496496698) (lf 221207) (lf 221207)) (node (lf 13356277897) (lf 105015709335608) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 936830093333495828) (lf 7449731119) (lf 7449731119)) (lf 927831143100301328)) (node (node (lf 7046897713) (lf 9298276023513268551766) (lf 7046897713) (lf 7046897713)) (node (lf 62128917192721) (lf 129757338239080) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121032761) (lf 107759924707364) (lf 8121032761) (lf 8121032761)) (lf 1116971880478343184))) (node (node (node (lf 13624500363) (lf 963872580610506776) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 1004410478975811604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 1062924286098735112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1157563659344281792) (lf 120954064437296) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 5704491029) (lf 981901273039798300) (lf 5704491029) (lf 5704491029)) (node (lf 16980091067) (lf 91266445205542) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 846758097832935444) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 990895279899902012) (lf 3277139) (lf 3277139))) (node (node (lf 8191210140627507527822) (lf 7896161332227578953792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 990899676537126980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454063665) (lf 936839987327189028) (lf 62129454063665) (lf 62129454063665)) (lf 105564055535644)) (node (node (lf 15906201741) (lf 1004393985495842824) (lf 15906201741) (lf 15906201741)) (node (lf 133605361361107) (lf 6567707497755597504520) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315707) (lf 801731996492890150) (lf 16846315707) (lf 16846315707)) (lf 783705506442493968))))))
set_option maxRecDepth 524288 in
private def p24049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe3a686ee8d8b1d3436247258eaa1c92385c7550e151bc63aa86f08d871d5436146b98eaa1ae2393c72f0e791c2639787088e0f1d1c38346f98e8e1be2390c7450e411a063a286808df71d1437d463d8eae18f2392c7530c79168639c85a089c31c9427047238e461382390c72109c11a2e39484e08d131c9c27040478d16011a002c68900091a0634080048d4f062426584db0e2a1d34353812d029e1d2c2f886190e261d54361826105913fe601e84411fed0b2618382c885970c1c165447d899a11f21dac4d107690fd619883f49fcb0ccc7f24fd7861e3f5a7dcc1a31f713d1e1998f469f8706947e14fb3861e3eca7e0c3391f813e4e2938f929f3b064c7ce4fa1832e3e827a8c3371ea13e5e2d58f969f0b0cdc7c24f69834e3da27bcc3071ef133ae19b8cea808b0cbc0224f6b80763daa7c1c4d31f05087e189821e844b0c4c11243c989ae0f22249c4d309253fde1998344870b0cdc1c2437f866e0dfa1bec33706f90f0e26b83c28783135c1e043c789ae0f1a148c31105210a561888294852f0c4414b42e3861e0b8a16ec30f05b90b6e18782da8373068c0dc41b5834606d20ddc1a30375091e0d382468497069c125441586721052207c339081d06ce0d181b288b7135422d445989aa116222bc4d508ad0a3e188828e85270c44149424f834e093a124c1a7049109360d3824c83f306940fc435b866a0d6a1c0c33707010e0e19b838288270ce4209445389aa114a22ac4d508a90c9e1868326864b0c34192449b89a6126a24bc4d3092d125626984948933134c24c4fe1866a3f82206c3390819043626a810c9eef069c7bb4f6d86223db27fac0351f76040a7f9c5670b253fc60698051036d3fbe67c8123181d3fb601980688d471d0c3514221836606e429082209fd7039c0854fe9843a029c04f80688d7b1d0c35e4fe78ace16327f2c51106893f8e026805906d53f8602c852706b5028e05380a3003d0cf6196833c9b4f04ec6d34d4b883610c42168d4a88230ce42084fdf830e0ba47eec12d029d3f6e09e809b02fd3f660c4871f029e1ab636e86ac9faf17ec16e445f88da11a422f88ae9fab158c2b084fc8e831d0c3a04fd3809a00d40344ce587220eac6724f0f9aa610747874fd18c82192431544118b5610427e7c339066611227e6c6750aa618b27e5c4d50ba20d5c22c4fc989aa33747dc85d108b139e67308d27084639e2208c0f108213f1e1b5836f076e0d6a7e2c0890fbd3f0e19b854509f90b7e18782de8d5f1b3c3574fc181ce104a7dfcfb71f713ef601a81051f77004c0344fb9809a06e2206c4d309aa10327dbc5250a4219727dac1ed05b93ece2fd82de9f630ce42084faf812a0852170c30f05c13eb618785fb05c133be33085b30c31088e189822299bf087c2b7c56f0ad613f223ac44f08e9335666f8fad19aa0e446774fad99be3eb41c78cd89f5b0e5466fcce319be0e9c6684fab9a2e048c61c4fa98c9218fc2f44fa78cc61862789c39707263c4a34fc6cf0d3d3e9627684ef0c0d33762938cdc9f4703fc0a746318cee18c2109c55d061608c404a82129f43027c0684f9f8cee0ca27cec4cb0cda0f7c26d4f9b832e0ca206ac33509ae13541ad40cf81aa05ac0674f99845608d43fb4f9781e21052140c30905013e5619a805301560d6a7c9c28319b93e4622e846511553e3e00f8f5304860a4a7a8c07506fd1ac63aa86b0829b132c26d814d1e4b1c542fbc74d0d4d17d62fb85f509f93c360cb809f01a53c066cd8e090382310a0dbc1a3036d33ae03a838099bb068c7a8432b861a19ec15b832a99a733747868cd31e01337666e8393072233aa66ecf25075633727c6c30d06553e2e0b080b69f13065c06a4cd387320e446694f878aba08ac2c24f6389ae02ac7b14f8580ea0e0a1e2c33504460f1402c835a9f0717f41ff84969f03027c0674f7b899606547bd84db1eff1b6438dc71d0e353df6180862c9ef7065418f4f798be604d41644f778b5603c41254f75813e14760cb80ca808b1474022834e89e301ec27984f109da07e409b801e9ee7159c2c84f71818a023a7b7c0e50bd700e408145e78bd619042f34f6d8baa047c1494f6b89f2139c1a24f698b521814126410d8baa047c22b4107821a002c0834f67866e3d9a2cacf650205163e2c786430b293d9e2a2807f07013d9607180e102fd3d8e2b883c49ec30c4c2b882229ebf0c4c110463589ae15c41e446338c6618fc31a4f5d80ae007a375c4d707891b9638886ea8d071a0c37246ff872a396a343c6870dfd1cb628c834c8d0b1a1439646e78d0a1b9a10ec31304393d6e0c784cb07b6018426d8f5981763d5e38c86958e661a527aac119023a007a7a9c11b022e007a194c30d06513d4602c81b892a71b0c3aa8748863b0c1418e487790ee254c15882a110e1254e43b8953053e224243bc2ab05360aa443b4f4f88d611a422e88b29e9b15fc2be8ee69d933d3476b83ab1d913d361cc83931da13a261d58eea9d0f068c2778241037509461288e891d0d32ee65d8c9904be333a744ce891bae094c7494da78c8e18fc0f982e084a3369c133825104c636ea744c25504d636a2715cd9304be38aa743ce871b4f3a2412d82711b4d3a266e582571d113a1e6de8e8704be3b1a7a5c05100aa05fa7a4c6450c7e04fc24b4f4780760d127a2c1950635) (q (ReplayFast.packedGroup 6 0x43e628c8348960b12047c24aeb861e0c4407885ab049d2a7e29c855694df2a7c5378aeb04be2c1287bc5d9057943d628c90f380860d3a878c59f21df037c1f94a6f861e0c447d38a6f04ea2c12874d0e9057543b601b8ff6a1d70c4418682b8a1d3191c32a85e2a1cf0c4418990e5809a06ca7bdc3e71ef5438e18385f10e4943860d281a3043d16962d485a48c3717c430d4edf9a723b7c13a8dc2a11b007c051908ca1bf02240c2815089c31a1c27050dd8c8219442c6496785f2259a86dc3e30b1d427625085ef0cca062482b82f921393d760bf80eb1eb9436609f8605092d435e04d809d003d435609685f105913eb617f8faca1a7199425084daa0ef064c1ea9076a1a323243a88882a19f3a0463f81d31bf143360eb8da0a197143c19e475185e21d42864d0c903be07446fc50c99b46076474050c7a18e43246e381d31c8943260f081db1b21431e61c8c6503aa304a4efc46f08ca277a862cf5508b1430e233846d1375116e08f845aa183128442f4f298bde40a2781ccd50e663c0c1d58f2881d703bc075817ea17f118c42a4915896612d424f8914a17b0fe422950bb896612d442f50b9896612d42568906a16f063417a866705520c6a415d0b7108a0f3441550b787b60f444d95081815215948404e878c7e164a146ce87051940b62b880ab078d17ce2f9902ca16b42d442283d9109142d61ed83dd13d53e2e0c286970d563e2a7abc089030a0f6c82b80b79eae02da859c0a7035a088a7a4c63f1e9142c61fc8456a13f427c09c8246a15f192c24b50998ae24262856c21d02ee0a5a84fcf77213e0922855c0f70306053a854c18907b2415a853c5ef0c35423e847814ea14b097c62650a3896612f448c50a18a9640a284fc5a9092d3ed611e8f78842708c41094fa781ca091a2dbc11f08b112be2db84af0be23e9c7da8f9ca13b3ed430c50298cca40a284dc223035a0afa84cc0ab0445425e0098102a12b04e40bf4fff9ffe02e2849c1710dd542463568150a11f1aac3654751825a17c43a881508d4f12dc353508d83de3d7a828c17109313d2609f90511e91422e1fc810ca0a70bec829508983da3f6e0558fdaa10f00ec7f25085806a3e3c00f40d382e2034a808c1952021420e0728108a0e307cc838508186aa0f1a83fc35106c941f63868714863b0c7483dc15120f31aac36c5077812e02da7b9c6750aa63dca829d05503da0ca40b3816b20a541d63259032a0e706b4838c23f003d41be33e8f9aa0db0794165c12d05e20b2a7cfc1971f3d0a36146824a8de71c34379506b996632b41c78caea0d3154c2c650678726397a832c5cd0cb9418e1b9855f076516962d2865ca0c319f4194505fa0be0ea41cb8e56a0bf396c1c98e668427157438987190d621cbc109858303ca151c104505d825a0ba40a8505b85ee199c18e50598cea154c7f35057896e199426d505583da18fc32182e102e240ca7c3c7190e5e1a5438986b1046e02542ae8f870616073c05c5053a066192c17042cb8be20b2a828cf7705bd413e333904aa09b19f42c9504b863a186c39486d29f7f19b47df8f9ca0931ac434850478be60dcc23f50459ea60a52821c605093541062a884fca07f0234045801ea07b126c24c83f9098d403e2ad900ea07700e404750399faa164a81bc5ff026e09141715035813e40ce0f68f5ea0631cdc2c150238a96198c25e812f0bde0dcc30d902308fd1d4630d86ad8d5a1d42817c1350be60b2a816c13508fd40ae02681b6a0533efc26d4f8b9f160542813c12f095640962f7847ea0471b3c3a7501583124052810c13f0c0a126280fc351078e194422c501d8cde0c7280dc61b0c72160a80cc6970db1405e04f8f5ea02b3e747928150a027027c7fd50118ce20c747bfcf7f09b5403e04b83b2a01b0124034500b8e5e1612804ce5b073e32ca803c39d195940160a88f2509b51cde36d87368d4317dc350500389b6400638d87349fff1bc43484ffd813e07b47fdc5671ebd3f6e2b88f5e842b157c10a4e799a9639e27e4c0b90d321612354c15101761a543544fc78d0e1b8a7dfc61b1f6b1ca438a4faf839e36827ccce471c720eac6554f8f8092012c0bf4f5987be3d647ce46998d321cda7bdc565078d3d1600880689e270d4422c4f0f812e02e266fc3e90b1d1d5e2b3821e8eab1b3438f475381e216ac126461d8e5218723a6c6190a12186a1e2c31307890cde19b8fc68e970c447c74221834608823a3c31319bd1d160d18fbe829b06240a6474383463f2239ecd4b1e1d0c161828f7a8e73134c7ed473387323c4a1a2c33706890c2e1858fae8e630c4c7da472d846e3e622c8c67d0b211c76197872c8e23171c2f1470f8ce618ba18fc305063d07ae0cf81ea89b7132c26d4349865e0d221a7c32f069d0856185821484ff0c2413f427d861209f2163c307058d085e185821684230c2c10846dd860a3d1218dc30506350c661828318862f0c1418b43f386620fca1a5c32f06950d36197834c87df0cc41f743f786620fda1f8c33107e111fe266847e876713441d9447b899a11ea36dc6dd0db51b3636e86cc8d831b7436046998dba1a62355c71d0d551bd638e86f48d9f1c7438746978e3a1a5a002c6cf00091a3e367868e8e031c4438040478e66011a397c7330e611ace39986b28d6f1d0c35b47298e9a1d2a386c74d0e19) (ReplayFast.packedGroup 6 0x289a4d6c4d509a6135c4e8837313592bae01e8fe495272a4c1cb8a8695330e4c5c04a6181ca0932516c4d309ae3d4245ec6830df60fcc1f884dd06e60d22456c46f2185193626988ad170e2c945d6838f17a6130432688bd145a2e344568b87117a28b40128417164a2eb41c98a61071e2f4c5f2850b0c9a134c21e8bc9098a1664304833d0dc61c9c2dc846708de2baa45ec8ad170e2c945d6839314c20e3c5e98387177622f45ef84d309ae031459483ea915b134c26b88ad17762a645308f51175a2d945ef839517a62cec5d4836314592d9626b84d3115a2eec54c8a611ea22eb48438363145a2ee45d48bd2953319345b28bad07320e5c5ef8bd316b62a641b1812314592d9659a8acd17be0eb41b18bd3175228b2456cb6514c20e341d288ac96cb193432284d50ca6134c26b8f51175a0e2c1c48bdf17a6421c21d8ba90bc62d945e48a2d06e60d7c5cf844f15d62f6e23789ac977319345b2812308f22a645aa8bc8975319342208b8d82462a62456c8ad17592d96326864509aa194c26985e316ca44344e84b6589aa134c233911896bf013c06a4b5b8a223fe25aac43f15b92d2e26a84d309ae0dfc1be8017117713d420a48b789a6135c03f8545070922b65668bde8c9b193445688b717be22ec5dd8b4b117a2e1c21d8bc9089e0d745cf4b4b8c9a2cee26984c0966b134c26b837f06fa0024597c4e51fed22f65928391175922ee32b86450796162c45d83cd079e22fa45dc4d71132226e1ec889a916f2b345d688ad0c8a194c26b85e3116e0dcc44c8463113922de26988b7115a191432985e3117519365e9864d09a622f253bc4d509a62b4a326ca7717a61934322862b04022b345308397175929de32686450c5d22ee23188ba90af216424f8856917b29dc59788b7096e22f2597c4a30956230a575c4d509a6273c26b8aeb13512c2e58584da8dc31c1c3704b298aa61312592c4d309ae3d445668a6107562f7a571cae3063d2c2e8008584915b135432b8645161622b44584b0b89aa22bc26b88970cae19141e9866d165208dc11582350fae219c4448f9b206a2c2a571d00b0dad22b62c684d709aa225c26988ad159a2b8a585c2e5060221fc42a86a711692bae7a88ae386e62eb2520ca4114c12b7626a84d301ce103a569c3391f2d290651e81d514812b3626984d7158714e41be4ab98c0a04fc1704ab585ee0bc443d4aab8cce17bc8254aa3a0be41aa54acc851a3a0e4c68d4a7790ae430442c4a718cf217a241bc837220d29be537825f04c22fe2537cbff04ea3042534c6510b152976000834e9473176c2384a2f89de06e2514c5390701288e2dc854b0a59287627681b6942f15141c14a0383c2369206ec1d31a4501ae19880dd00d61a02500c28303711c062fd862c8d130a0c125445b8baa116a09dc1f302760b6a2cfc4811f81108e01890ca863b061c18e40df81be167c1fa419d833a108c8758aae8847280c555419d9402285c51c8aeb159a2ae418783110626091c7d3824901ae005c534859709ea07e45518a1d04022b742988423065a01040ce86890a362b62211c4230e020fd423b83911f0a2b0a50ecae314d209cc55a4a179402285c2858ab8942f28045714a138016005c0474a0f867a3f1c1f94a01941a280454a827517c1283618783111f4d28260de81bf1619280618783111f4e28040ea8a70940309d40ea8b2e8dcb0c3c18985078416080c29d81f881b31b94344404181b2010450085070a0a2ae2500cb830a1e2b62020c0d9008229ba4fcc4ed0aad1c7629c8cea8083010438e89f9141a2e324fcc71d06220c345008aab14062abc87389f9004a2b8c2cd825b156a2824304862915a610cc19e86e30e4e43dc2dc4a09861e0c341814a0384aa2b8a500ca011412094c8738311061a2d7c0ea81db1405280638e825f04d643ac59a404180821c745008ad904be2d2a500c71d06220c345008aab04aa43a45574a018e3a0c44189825f1401283655c825f167501060208a0997c20c44189871d155628060d9804d03b6282238ec30f06220c4c124824709de004c0dd404180822e0c38e8a2915b2074c592471d97b60e741d58391177229745d4803300ea3dc2020ca770082439c50740418082439c51740418722284c50680410a62439c50040418722284c020859f0e39284e8738a168e3b0c4418981b3036a439c00884ed143a0e0c24083a7144501061c8832d1616068439186e722060c4418981b3036a439c020801109da284c50b838107621c72585d10306220c4c28a8519037601345094a7783b62b8a506c30f0626191e2a2807f03f1036653783110626036427181b482f3002c7fb40d994de440c0bc830f0c8e0c4432a8313061a44148738459036606d487580410022004c27684ef0a2a17a40fc824f10ee2c2c59a8b55141a29dc5ad91090b3e036253bc43f14ee09845b240d9865e105c1a786ed0dd21a1c06c8a77087e43bc5ad40d9833e0c3c189802301b2048c002887f03ce219a88cc46f139d445e1a784dd07e544561f991138d0e1ba2888c8bb093e2302887c8bb221b11944f1510b889e275c24f89d0a2132d542278b5a906f119c2378836a20f20ec3ef8465108922ce22788b296bf0ae45af510586220c4c7fb80070365440e18883132203149c02c81baa1ff14e47c250fd8022023a87dc3b71ecd))) (q (ReplayFast.packedGroup 6 0x256c14f88c49dbb3d3476e857b1db537a602a81b89bbb1d4c14b4ca19bba32841c98de893973d6446289cb08d627aa805c999079a25f24c2c891133611ac4c25001827e0b8a7f2c059036d3eb660681c91845327602a8c9c9f4f29bc6134f9790520f344214f7b9332223c232898c9eb33d6445f8469114d3d66237846d13893d3e167824c9e5f21ac23789449e53210c4248f1b88de1f72743c7cb08de1ffa6ecc6430ca217a267ac1c919ed3336026804b052d332e6c48cf7199309846ba4c9d851206e264dc39118352f960bb80ca97c3065c7c64bdf81d610525ecc6430ca2178a5e9c5e305852f2604f821c8ae7086c2b94bc599960e446644bbb977637641cc8c9a97770eac1c88c9c97730e4c6664bb382ce05c40654bad9e363cbc1c98cf497530ee4675424f89ce138c1418a010026093a1e2cf9507892df61728b7c974f43848464ba58c963a1a5d0c0a721351d2e0d3907289f313e43a54b9f89423ca2146c05505191a9e17786a68e8b439c3a24b9b885a142a0b9c0ed02e52a8622f8aa0947f064c51f49ad894626b25c9c09920c504d609a9046971f0bc486a4b8d830e416a5c3c18920ad1b7633886dc970302847bd4b0187c642020bcc17916012df683787a496ef059c0b880d08f4b2ddc5be87a505d21e0a5bec2eb05ee1df25bbc79f0f560bc43bf4b65834636445afcd770392371a5abd0c703a2077c611450b8a160cf25a6c481070516de2ea85b6967716fc1404b2983da2ae2583c0170016031c0474b0384d209b46134afd80a605fa57dc1dd03c6433257ccaf904ba09d47564af99ac2097c6964af795ee3ae413a8d2e95ef097c12e8d6c94132824020417382ea05cc57ac5a504992bce26b80a102fd1dc60d183350a4e17d23b7c76f0ee213f23e3c187032206343e447c18f8211943e34aef832a06344604aed95da0e9c1c88ef295db3bb41ca8eea920b217407d890495d32ba407f80f7110d2ba642880fb11d52a867a788c11e9e11844eb4279847a09e2545cd5d1bda09d479c4a8386023e7a52ec56909f928fe118809507be02dc7ce43058ce20c121dac09707ae156c1da4a2d80fa12241c14a158c86192c3154a0f8ce6178a4ffc4d3212926b609788b78312054242bc18720b914b613a8261155913860188a0e834308dc05c419f833e2ab41378b38833f097412c8ab682f313542698179033e2bcc2828857082e138419c8f9715da14b419e86df0dc61c9c0d08a7304c22c1a0d0c51b150e2bf45838a15034114b60188aa089c32bec270852d147d1386196844f10ae105c0cf8af30a0a0d1c1b5836502f22bdc28d84d7018a0fac2ba8a5d0e56138242bc19f15e605e457b8b3b071e2bf2296c19f15e605e454144e1942a14b20cfc17915ee0cb4322865309c2067c57e44e182f22bdc19686450ca62a2c2708b5515f6178c50a844f135913864ff8a730246191432984d30bc62854888419f9676178c50a843b15de26b20bcc32d065e146c45b8ae9033e28b451f853302f2215c5668b030a0214c457a8b3508762c1c57d80db089e166427083f295eb2b345818a2d147e0eac5794857945a28fc2998afd10ae2bcc51683a9147d215e57e84d3145a28fc0a283a315f20d8c4ff812310ad2bbe2278afa95170d8c1c48af8942b176c583440f850628042778a14881b07b47d6417982f210bc2188b8e82f305e420b84e7081a2cec5774179882e05e401b83631fca2cd42188bb315162f9a0bcc41709aa134c57a8179081d2bd657a8a21084a28d257ac1db083a2b42577c42b083a2f12196c32d14fd2a0e1c98af694ff135426b8a7e865b0cb412f827516522d3250ac249059a088228dc51b0a322a0c50a8b571699285628a851b0a322d9450a8aef16be2bd25b2c1db15052d5e12f832c95df2bbc5ab832c969b135426b8b4c96af09ac5414af595ea01345004b4d96823f845764a1589aa135c50a8fe113fd2bbe26a84d716ae3f845774b2994e603942f58b289507135426b8a82965314cc5204a0783aa076c5034a5d917a1a0c52e49d1889e2742539c64d14da07545394ae18e5614b2511c73b14452a9629787209527064c7ac49e9893e27a22a4c5490a59289e00b81028a6714cc5668533116e020c10345338c9a2a4c0ea8533144e2a4c5528b1d07322cb2552cb5b0c9a07545528b1c95bb03940814a9395262b745704b258c52131256ec533144e2b741c98ac695bb2d6c55e4aa587262c5a549c399158d2a2e1c58bc0950f10f456e4a838a36146453fcaa11fc22b02513c533150e29fc513864d0c8a194c54e8b3b0bc6176c21d89ad089e2a3a53fca8715062a4c53f835d071a2a2a549c393150d289e1c98a7e8a672a4c5138533072e2a92584c5db0bbe2d9a552c64d17662c242ed8aa49613191432985e2954b2d545d28aa509aa134c1ae910b17252a961d18ba28a67289c32686450ca6178c2998b77171e176c26a84d3154a11e45be83391f2e2cf412f8abc954b1354269910f13a12a667f0836a8a670ea4513432d89aa135c5838fe1174106862198505065a135426983391f2e039c20a85970b72183430881a10336097c3908b4d16862ce429981fd16110686282832d158e2b845568ab703421c8429981fd1549289e5d38a990c9a2f64322865316aa2f142f185db09aa135c4d6844f17363f841af8afd039e) (q (ReplayFast.packedGroup 6 0x1cde39b91988ae714842b94fada19e3bb662581db1b45373e1628db69aef407439bc7371dd931966e683931b9d30c66188c21038631f2619cdf5039e360a616d10522123eb24d5c465135530366bb8c2d184630340e68c12985b30b40ec81bf186530b66168c649aef35dc0f181cb03ae36126bbd1a11aee073c6e351a183b6070470b519f8a4206da616c1c31859467673084311a353fae01c8faf887a3faa614cfaf189230a46074fafa33a3ebc6b9519d83b607047055195989207646074c2983b6070c6144c2fa32a31b460a81c3185d46568ca8dd5039e35e28cac1c103b638628bac22b10c145864cc822b125545463368b0a8ad315a47c29094a26f16ac8ba49bfa32a45424c2c985226e26fa8a8d16122a1466e1ec8304a33319bc18f51419316119c44649bf937e2232779c5bf04fd3bb63378582937f11a444348ad937e1194454445f915a117c8a088a4819b05a40bb80cc9dd73bb41cd83891dd53bb677983871dd9465e0f7808b040d46568b0818d030e21628c9c0f108911bbe37787148eab2e1c3aa82caa32342c426251638272458a86fc3ff098d1b36096849d21bd18f625984da877314f41dc837c860f0c1c2df82a1047a18f436086cd200b2cec0af82c89e0712fc3154cd583264012399ccd51e061ccc1d683a91e0d463e2358832a00b022425a9004a31b0694101518b85f6082a22dc75308b541b6361906ca313152c30d513ba2760b2a8c3c2ed05de23d24bbc2f912ed46160b4832882ab03dc0aa4ee987a226c276cced91da60e44774518384de35828c0c0f722a945fe29a8556a2fb155427e46158e5218528bdc3d910411b7633886dca2f3284c2f5517786a216da8bac0f108250aae155882305621f42155c2a905561f7a8b9c30304093df61808630845f192c3218f7c845b08bc116823922e508be1178842845b26641168944a2e708c44955171882a1122117c7ff045e207a52ec65114ba15b24a0c93f128e11944a0493f88de119c49f516f801a0064047516d9f1a05a414a50fd800e43f28b5c01122b945668958296a2ab08f48914d3995d234f42bf8d38a29319bc18d50a380f645724f4c9e92145451e08682bca26323c44b182f11339428e85189ee93d3428c4f4512f9d5a095c6f84e8f9ba23a3c12f8ef89eb3041c079487f9eb2215489888be90ab11bc23389d48d4f118c45a887f0d4e21524edd14713b644bc898915493b7451c8a489db22b1451e8a3912f22aa118c444822f10cd44be2378467225d451e8a4915908ca451a8b4c51f06b5459e1c98d50a2c7458c24d4d0b9a1609846dc509581420f0a471c8e312ca0bb44794905a12a2412698c25f1a6145961e788f8a2c7126420084c68cb3015432c4913896a127c4895161832a06240c78850a2bf268417c88f2a2bb14fc0fc515b802e09325f2c16917c9016e04e811b00b545664628891045e21b284ad09501fe22a28abc64b0c8618b28aac8bf111a08bc43450c5a2424312473c2e705e60bd4473515385ce25dc17c88e0a2a322340c188f0a29f06941035147928208bc4c7512fa28e24fa0aac2f3225e41e40aa514d85be07e2805d00b07b20f3c4bd5143830e0bcc8979079029541ee0c382f320f644ba471c2f305ce238a48ec2f305ea247232cc6590c96195c3219142a29714f41c0514993d6266c1178946a28f2754117898aa28b01c4037817ea2873edc0dd514188c622823b7c4630edd44fe07f885881a7059c069513da23a112289bc46f226d44ae0b4912aa277254c30d513988de24da492c3d3124944de2368980a26b012c090513381ee03ec46c513188c622c20a6c4b5029942b60d281a3034e42b2897c18705e60c6a356c6ad19dd44b61498291023606da895c17701a10fee1fd8456a253059c1944fa3825a0bb47d151278346069c14851258ea60432871d0e30be20bc43a48618a2472e3c178812d211d29761a8910c8adb15b452e4bb99dea2ee4777512186720cd4229511f823e0a5c086911d834e0ce42d584fca10342040ab511b86b60daa88cc1a503462f22887c23b0b5944361fd8452a21713f45c9c3fb02192d5e5ab81dd218d1b760ca82f30db91bce09a86f3172544260ea81bd1865441e61081d518f9187633090b705ea16cc30e4d7f9afe37bc0de8e1e9fe340ac7f84d7f83aa07246bf510583c2071c0e98d84a1ef0f3440b50ef87b60f444984f2581ee3c92874c18b01ee022479250d5823e0a5a866c1d31a113c9617c8f24a19703dc07d89029fb33f6426d508183c2074c84050c395f215fc57bcaf7210342048538dfa95f32be47d3cdf11a0a09846d8415782ae3e9a860c04f0785429e13082751b6d426e611825f18ad425607b890498e3376c0e98c70a11b42340f081d5183942460b78296a11b37bc0e98c7a8dbb12d436e4f7f8ce21b767bf86dca1032bdc684507388ca26f2835cf650241418e076817e8c3b1874369505f9ece3b267648cc719820e44661505d8c161c9263fcc7f18ee0e645fa505b827e04dc2095057823e0a527a7c0ed1e9d1c3638686d2981704bc84890a694df03dc094415794de302c12e8c5a82a7054c0ab81549e4b12dc5c38f2502a9412e33286a6a08f3f847ca821c9eb327ac46289db88ca276a0e2c1df038a36127a6cf4d05620a843e64f4d90160a7c3ef495b92b60ac4150887492b7) (ReplayFast.packedGroup 6 0x2a4629b8539092527c64f88bc294c746e41f740f980422b941d180f9082e27ee51c84170e0a1bec1f789a308762a4413a8ad493472a3413a8ace8dc3105c5128a3908761c148e38a1e81f300841f086e107ee2b947fb80f9099e132c4d183511375268e26884cb134903e61c6800901f228a42188a8481f31be426784cb06a222bc48480f903b629aa37cc43113e91bde2188a908dc30f2c1b643e195ca133c26586e117ae10a42ed847100421c1437d83ef17960fdc37b843f07c11bde7fb803d07c11b8601083f715ca3fe41f0ca9b04ea2b7a010cb15073e2c540108ae514c60f8421083ef0dfa1c1c8e243e187c20e1c5d743e187360dc45e5850317ae470c24084f51f822a6c01786e080432b941cf839b13460e1c37b8075004208041f08ad504e22dba1f0c539160a2da41388ace8043140c26884cb08423f1c1f7802100621bf455386f90afe0f8404749a3870e1bdc1e58a5b1346295c21089f187de1bf43838a389347140c240842d0dc2268c017843d146d1bde2818b6d158915f626884cd099e132c4e78351135d0f8605683e087ef27c428883cb0b1e0fda274c679234d0fde1fb89f1165615e426884cf09960f2c27489d5234226c2274cae509ca27c41fb857d16561bdc2bc84eb09d20e841c58b1b164201d401d8b05099e132c4ea835f20fd1bde0ea85790076134426581e113f61bdc1f0838b015a2b148e6c075011d1bde37b868321f20d7c55f4b2b8a222b7c0ea8b2aa38b28e4214841b08622f5c5e58feb153528e626784cb147115f6288857d15be0e9451d457d8afa0cfc8e2803d239709d451b51c9899e132c3828a38a38b09d48e28a3695c3146487c85db0d062b828e2c25f02160394521457d8a2207541d28b2a87ef27c41fb8a5f0a220e945ee43f793e200ec56d851117ba139457284d1099a133c2658b270afa471404780ad07c21bdc37d8275152e0e841c58bd1175611045828bc70b320fdc06b8104a38b01d41c58baa93e327c45c28b159576075458a507f9eaa11524f8cae520fe27c48e251c78df60fba8e2c4ff07362b545b6c0310dc3133c265842d0bb61b8419e49f1873e2db483f8ae509fe28ec8e284211f8e0fbc0108025005e1bf437390f9070e13ac27484e5099227c44fd8a6b157e2b14027807519d6007c07091bea38b2db451d84e5159e2c141c38ac48dc31b842384b6d95ca139c27284ff0062144c7e3839f070e09c413a91c516d308045b48b0516d9471652b8a37238e294283fd1c515c926e602783649347134426684cf134641fc4dc4fc1887a3f028e3c43d0b3d471627f8adb00623f1c1cd91c49f8f10847e351c5873e0e1c8e24fc7867a3f1c1f751c589ca297c5e88bab160a2f1a8e1cbd714c62ebc5828bca87df1334267859907dd47060618af2a37f00cc7c283bf00ea12240bf80c3011d46f603a801ea3773f1c1f751af899e132c091841d08e646bc8dcc6fb0e0946de38486e8a36b01bc03a86eaa367048c23950f989a2133c87c51b18e1211ca8d7c4cd099e036c1f84be381ce007a598c04306952b965728be303aa2cc28d6c677064d410633684da9eff06547bf4f4b8622172c32e4d2b8a9a410250bc07f142d06ee7a581ba9a03340413a825f1a5546ae2e884589a0334041308daaa3531694124508f825a423c1654d519ad235441c78d5a814f029c0dc45a38b4e168c32e49538cc217c416589530c3108562f882cb12a633ba04cc0990429171e2e385c509f945f62a7917c823f175408f51a78b92178a8d2c5c906a23c4c0bb83c6a34708e48cc51a186a20db28cfc1ab1a1d41a6325867720d13256339862a9907320c1308c94a33b0c44160887714122aba668c5c908b106fe66881bf03b207346b951538a720e1218cc55b0631385e870801f014601341114439837a074470b422583460892219c4331cb639fc21c8d2099a339146688d90a24b311c1ca8c409bbb44947b6411f823e16dc0868cd91bb921062fc9031108220f423787d8a263020c104510d8c7e19242f150318c92283a585c64b0c7e163218cc66f20620c6237ac6790b251606336818916150ece1b9855b0cc6152c25385ef0b021cd436786f508fe05841d950578a22155a7f2d15322613d7610d9160934319b433289a0924b08ac4924f0793c227b425589169c2b397465a83931cd10a36074828c8ae714fc2b943fb8b9a0fea705c5cd22192e6e0128b9a9c03175482b4cd98a4e3f925d4c53d1751334e19a8f5c837f382c0df8da099a3070c70049c799a622b666c839d074a0e2c66847c19db638540e18dc28bbf03141b245dd8bba177c7414777818a163a3b9c8ad138d1dbe3b787c10eed1dbe3b7877308ce1efa3b7c46f0edd35968ce842d085e349a671cd251c6609847424cd999b20e341cf8f0699b333641c38ce29a9735fc884473d8e7a352c21784191ac9400e80189c4a2c301348cf5105895212d44e14c9980fa123c0a04c6598ca3262652ccb50386329221bd1051ca110d61d183a91cb110ce21a8d270866346a21ac437086a39828a0c227046a24e2884cd9b1ce6070c70451059b26070c7014933844e24ca839c3e9019d30ce04f80ca986330c461981db0382388a290c5210369400e80188a711631174458500388d641ca616d161044e08d44a2499ba282266a2c1c66d2006160a614cc2d1851)))) (q (q (ReplayFast.packedGroup 6 0x2e2340c2b70b9617a230bce6119720e7c73b45b58b6a0e7c1d58f3a8b6b3c5c1d28f0a8b4319448b082948b1714e41c1457da0d605fa2afc517229d14c66808e9704ba354a28bc4f709d6155a112c1a5044914060868cdc87ef16dc66c8e0086930c4408b90630b960a4a183cfd50b190b66589804103922e0a163c035021105ce16c8172854345f431641eb83d62b5a13cc4d7018a0faa13bc44f21e907ae32681d51645058e1ec904082bf16641fa41338a222a7a098c03b011d011e09c80f2805b0a8411e85bf0be219842d983f70d6a1cfc3a4827904ee178430c8617005a066c21585010afa1b1c5c78f7905920b1c0b0815f02c604c4099853116760c1c35f86c10a2e076c0e181eb02021a6c34e8707096611cc3c087210d021684227804683d711bc233878103d61ba4373868706921c8a0f5c1eb0e061a2c1a4c3f10b4107ae357800503d6011c2af83488afb16cc2f88661047a0a841fb85bf0e7e178435a82770d7a070c13f44c98cfa16321fbc6b90d8640121e1c1691f190dee2e4845286f30f2c1b78033115904f609e89e286cf00cc8de435581ee226219bc19706490556154815482bb0d94876836c8043008457283c30b6a0f0c1bd857d07ee2b9426784cb07960d9c264833506a20d541a987bf1376180422184490b16127425f80f513b224240ae837706f213f419b85ad0b8e16cc4eb43378996133c3df80e5003e00d419b415d899e132c3df815d14721bac4b786510ada443c89144c987960f0c1b2436787860dec2be83f70992133c26583cb06721f0c1b387b70f7e26ec20083ff0ada0f041e38379091e12040b5817b210a11323e1c33907860dec2be802107ee133c265835106a61efc4dd83ff09fa0ddc4fd43c386f615f41fb84cf09960f2c19989c3144e0f0c1a883550f7e26ec20083ff0682007c2b68379014a1baa1e1c333099e132c3db87bf137610041ff8341087615b41e183c706f228da3dbc40507f21edc3e14a2787960dec1fb80210afa270c5728a270666133c265836d14562f1c8d7835106aa0d4c54b87bf13761804220803d1486125c1bc89e2944f1344267835f205a2e745e383ef0dfa1b9c1a480450a2a40ac57f49c395ca0fdc0108a4c928710c454b47b1807a3fda1bdc4d109960fdc010857d099e26a43d787b11286270c1bd8a27134a2b94526c42908622f447fc8a96944f0fe41a0883d06ae18045158bc7092646bc2208a9686f7270c4a184d109961ec43d784cf135215f401083f706f626941fc8341107a0d641ab860114562f1c8d78a971ff2125c03e89e38272007a1bdc9c31286134426587b10f5e133c4d4857d00420fdc57283cb06da106c1ac8357178e101c202848109fa0dec00f803d0def10a437b49c392860f2c1b749598012289a4a1c57d00420fdc4a18b8513f60e741cf8bdd0e3a297a4a1c4d109961ec43d784cf13520d7c01b8ff7107b0fe470590bd08aa19242e8816f1eaa13f41bd849a8f8715b41e083c706ee05dc8d584fc8b1705c41df849a8afb134426684cf09960f2c2c589cf135e15f422a845302ee19441e34659a0f20c6a2dac42d1709162e26584cd0f8613444d784cf139e0ce41fb83cb0afa16d44e18a5d07820f1c0bb80a100f23c4c41e83830c820f7429c858b13c116d626584cd09a226bc1e5857d205a250c26789cf0b6e25641fb8ae5082e16d44f083dd107a425405083c70ca214f422c83830cb200247fb81ab085a2bc22dac4d1099a132c4d784cf139e15948d285b513c50f0e1e083c30c964142521c493092a192c8494a39827e410a4fdcbab070e2e12300c5fd0c0213f24d1c5650dd51eb605083c68b63444c1a543e180fa0e0a1a2c5b1136900865728021073a15e428183f707960f841c587ad0742268c5708b73172210ec1a2803706d9268e2818ae117311eb61f08ae500420e7451c89fb13461eb24fdc42916d10f865728021073a0f8451c89fb07421eb251cc4cf09962dec2ed841b14c611c24fdc3e1134527c601d91cc93470fdc57289a30862106c7fc8a8c93472b941fb8a390e0a1bec1f78ff913451eb65e1841b13e10f86010838b15ca0e741d083a507c22dd45bf8a4909022c1427a8fc114fa1b8613a8aba87c300841d283a107162b941f08a5b14a210ec24091371476097c52143e180420e8457283f700763fdc1af843b0dc203e60f08b2080432b9401083e101f21eb48438aeb239628ea3d6cae507ee105c3d6849d1ff227ea3d6cae5082e1eb41fb835f163600dc19983cb14721c143418b2b21f210fc5268a8104c22cfc0d380f10b56295c5b783f921fe0e245c84a578ada0f041e38075146f02a400f47ad882e0ccc1fb8ae514721c1437d83ef0f5a111c52b8b2b007a15f45488a3706aa0d441a98b6d09fa17f47c1849301c601f400f4a3796de33ac24984950c9205bc22b47ad95ca105c51c87050d0643e419983f7079610fc3d68a5b146e29341308a430712069c2d58a510a7213f41ab835316dd1eb6199803b06da1eb42be840107fe0fe45b783550ada46d400f4b6f89a2133c26589a88f5b13442668b6d06a20fe43d64b6d899e132c3df40f9804203e41fb8ae5006e3fdc1af841707462c6c21d8b69a3922cae34186fb21f20fbc5cb4b1b97322b5687c91b7147103e601083e107ee2b9407c8ff915d6105c21f83a313e1) (q (ReplayFast.packedGroup 6 0x1c0c1f9415787320eb41fa800b002e3fdc27281570b6209d47528b4d1d6d16c66da8b4d1b5d055e0ab86b906ba1b1c20e85b08d8f03d436346b9874a1ae21fac157074a0fd435ccdb103b63aaa1fac6b907ea055c07a835d0d8f2bdc35ac0270246076c6d68db30086113c87a80db0dda1a6e34f868f0202022403143f58d360fd40ab83990d691a6e0ab83ad0d351b061ae8e9c8d7f1afc34581db1b691afe0ed8dae8d730fd40ab8399075a10742d8869b0d6b1a2c6d781db1d451a6e6da81db1d6916c66d981db1d610fd60ab8399075a13d42738ff700120fd4218841d1d4a0e0c2d88eb509023ac22d8c4f50706165c2408eb68b2f076c6d943f589ce3fdc00484f50b2e055c1d28399075a1a6c755835d1d6a3a8c74f8b4d07020e0c0218eb1076211dc06d844f0b620fd234dc15709ce3fdc00484f50b2e0e941cc83ad03b636d46d78db107060d7423b8dad0d362d346d9469b81b60fd4889827682af03d40ab83a506c62be2345c481082518de12f827104ea34a230dc61b04ba09bc749461b9a8e095c6994619a03202d22e0c4bd0ea217042a386a520da08122e0c12d05e205422c8c4ab1815116e22d8f6c88fb0624251904120fa11f2165c235046e20920a7c8e7230e2372058c2cb0b22053c46280b11f3e17022c8c14f118a1f7c11c889120a621744418fc5025a0bb446084b520290b2e058814f118a08d4180889085931354832414fa0b202c60588891029e08cc3ef414f90ba2324058889105ee230425b82c9013e3d7c0f28665206a18dc44182cb0d961b0c355874910ae0e9430d40b181621f7c0a788c911820b2404f8f5f03ca065c81a888305de217425b8b87059604b41e586cb01a21aac04188b6829f217438986c3059202c43ef809f1ebe079446482cb20a6220a058c8c9118219940c99053110617c405887130e2a1b0c2fb872910ba12dc178812d171e053c13086188163414c46082c910ba064c4648665096e2e1c7ce83cb016223142c8854721a10b2616488c08b87105c08384328b0312ec7d1447f89ce155a164c58111920b2425985c28593160446482c90ace23142b8889d07a60b9423f889105f6220c825885c8b870b242b388c50ae222741e9866d0ab2170c2c184db0a8e1c6438f86950db61a6c34588908d37160446482c9171a2172345c58111920b242b388c50ae222741e986431f3621743ef8637226241da2e1c18910b9160642e81890592159c4628571113a0f4c33684b509b61c7c36d858111220bcc80e45818ace23142b8889d07a6062425a82c90ab2160c2a3822e85930b2446485810b850b2642e8567118a15c444e83d30592412c441463783ca07b43aa88828b87230442e8567118a170c3ef82391122414c441812d05da3f1480a45c38ace231454185c1846a224223fc8c10ae222742b388c507a6156457790111aee151c2b388c50a9611fc4644581896a217223fc49d14290c762b383098cea1632164d053112208d411988c51ffa1f7a13fc44d169a11220adc2c31ed904e609c8401092902ee01a8be2816b02d40ad80ba84fb10ac2148d26842f085c45f83cf1131085e1e6889a8427199c09784ab063907a604b8fff0769079e1618294822b136c83e847e81670e4437f402d822a229c4528853005a1f540c2808907b612d40f481e71156131c3328b870e320be47278efb02b21a540f081610165079e8348fcc822b2294429802d0faa06141ef866d03d21a6c0f390410106084c432905310fa214c176866d022907a6429830105f622ac825887c83cf00b43ea83df10a6061434d9041147e1c5443285f720a621f409682ed116d059633e832682b30f6c66a411590a604b4452802d0faa0f7c66a40fd860246b2016c02d01fa22a454188ab042e065c4298115114e19f48378be105ca0bec15f887d0be233bc3a486c3171e08ec1f485930b1e19442b182011fe2456208ac02d10ca03f4454852b0456229401688650aba2a0c455821710a60f642c0402d81fa22a454188ab0cc2085c0b281e5032e214c18687690eda027c7ed8bc91ebe414c2d988950ab2195c43e82f909a200b487188730b7a06b4450810d0b6e03ac81f8f7506c23e82089c2611b4903f6184867b02ca07940cb88530ed61d9c10b82f91f360bec1958f8d10fa21cc14c812d0be208f416486c70d861af43a486b5114e404c43281e7035607a413f827d0c6e17042e18159022a044c3a6868b224603f400246b58cc64622359c04d0441085633e8be082cb1acc1728a831156085c0b2819710a60bec195887d042a22a2359c6b310ca2a0c4558165032e214c83788a7065622a42d982f904563952359ca831156085c0b2819710a60cac17c88a90b66254c829887c82cb0594184ca83115505960cb885302ca229c35982e505e20ca443e867b06111ace0b288a70d66085c33186b90cf63e6c17d86b48d73059445386b3042e198c18486b5a31221f2184c8a51152214c184871321510c2617d88a50996414c432855d032e0ca443985bf0cc6182418487250bde228c2638f488d67214c3a7871b2152229210bc4bd10a5059633e8be1053241bc439885305f621f4165823d0d8e1b2435e86b302ca219435788a50796412a0b2c1ab04fa09fc0b2863b042d1abe2b3904c8d3b0bbc016469b896a214a185c237035602542ae830b2092) (ReplayFast.packedGroup 6 0x3e842cb840b1a56101c44a90c311c5101e8619002854303c4027801703460cd405d804719b2086c80b81fd06c2147c7d0852719ba0de41af8fe10baa0ff420484070e9234ac8a98555098e430c57c82a11dd5086e1b08cd90a3e3e843288643043615c428080f117a61c7a28fccdd19b2068c0278335207e045c28f47c38c3e11322dac62508990de629a853b202d011e0278335118a254c1bc8067008e25ba28fc04f0a4e035400b809f06260d8406189ff01d6165c26fcf630a01011e00b851f12a621d41b080df0a4e3e4c64e85b5008e140426f8f628b6b037c43a85271f720a2c02780d512a60de404f831301d6065c06182c30b6a40cc4cf820a8b6b086c103451f92a60de404f831310ea013c2da80e701ca038407189710446147c3e1497186260d841af85271f7214041458f631fb647047d082c30bc6144c31f85ad1f8516d61bc806702050de6027806912e20de42bf835f06c200cc2da49bb87b20f741e7882686f3013c4b8835f13760de403449bb81be2314027833513763f842808f67040e0d9c2038f509377037c29388751f7225c41b0858f06a226ec1ed88391386119448449c3856e1f7423390b493772754421823313320adc45f846713d5254684c914b12a125c64b8887506be0d8406f8f931fa616d40ea8fa6933f283c1814971809e3fb24b7d197003d254e66c80de92a33d9c10f487586be0d8443a89511b9236fc1ce8dc292a307547678edb073a3b9a43ac36106be43240ef81d11bb60e746f7429b90ea0a7c14d492d88ca271248ec46b13a924263ee8233111d23160d180de915b046436348a980fe081a451c3df2095228633d868085370a6c44742a185ca238c450905505422472450c2e511c6457c82a82a18bf60a8244dc89b046e08d4411489b909208cc4cf4887910e20c244ac8951a8210b46a34895885e10c477848878466260a440c8e31102245c42d84651215220644089dd13da11944634881a11e25c44b9846511011c0633b870091073b2c20d8ed290eb21d4154895090fb354c2148d4c8a47148c2e4835a8b6b16d467885b510fa33a242bc39d10ad21f62da839d19ad037e1b0835f01be35fc3df839d10e50e161ad84ed070921ce43981c903aa361a439cdf9037a38923e1c7c3057e0b0c35f819715e60d6a42bc38b1e091f0e363835b15e6065c15c87a18b960a5a06fc35f01be1efc21687a1039206f46fd47a19b120754713476ba282249c11589828e3b19e45ec8592877f131c26282c5890211220ced1630989037e1af87bf06c235fc0278335073e0e6c1c3871d0f6e14e40ce850f006207540de833d1c46010465386df160a00cc03a8f850df6388423b848901be383c0d3801f01d24704034419d86c235fc1af87bf070e1edc29c871d077e135c1cd839f009e0cd43b5819d006601d47c281ff08ee1f0c6c28d830a0a15fc5828d8110ae007c10081a71aea35c40198ab91af20b143d087a3097e2df4047485781ae215c67b802f067a1b7c37d815f1b11215e0198f65018601a23e1c3611afe0d7c3df83870f6e14e43b58f850e3a0efc7b081ff00ea00cc1cf819d09ae0e6c0278335039236346fa820f04022ae46ea91bf0f86007c07080e91a1209646db47c3834e373c3c347bf8f7e35ec0e48dda8f7f07540de8e1a8e3b35fc1cf83870f6e1c743b581d5037a329a3dbc7b703aa06f470e47b79bce07246be478187a225ea342c4f50d091dae6bf839f19221d9e0e48c9e8eab0cd41ab910a8e5b1cb43b387548ed305ac11147678452089c4104755900208cc49647519e36210a3a6c0a101360e023a4c33506ae046422b840909f91cfe5af843983aa10e2395cdc70bb6372a039c20b00e60812394c20d19b11c9e01688868e47190432885928e43154c102471f99b233747ed8f6d1fc11c1e1fd87038aca45a237fc5c90bd11b6e33990310c591b2e53886510de91b2604f82228d8f172422b447d825e11f2360c1890946136a1d9c3cf07651afe2ea90d48d7338d412e8d268a6314c46ef46b5890244da34dc1f50c060b8a342c1f10e8d021604283ab1d2a36ac0ea8e2c8a0314047f04027883a009a2d8cf67040d167e00480688b2f0e0c26f8a1c8a931504243838289bf285c7ed837e89bb46c4374415780f20eec1bf408582ae02141d28399075a13747548d2d1d423fe422084ff09ce3ab4755859f00023a9a26ec363010a13746978bff03b633ea26ec36302ae0e641d6803d00063adc62a8eb50a120004757843f01ce3fdc27386be800711040834001889e146419785db083616642d8800300020d3c37486830dce1c9c39587230a9216e20abc3a509ba055c1b1835d189e076c6d64157874a137474c835f18a2076c6d84085874a02140ab84dd9d560d7474f4157875a0e940ab808509ba0fb420b84df06c60d7435a8c4e89bf0e940428e9906be1ae462844dd89ba10ec3608ea889bb3a6c1ae8ea6810b055c20b83a5010a10ec26e84df0d0a3a9c1b1859718a51a1606d85b18b321464284844f0bb60fcc37e86fb0d0a288a26fceb1004e3aac1b18c5689bb055c042843b082e0e947568eb3004e0d8c62d4085875a3adc1d682751b69009e09180db0662009c021844f0b62137c26e834f0dda1a7c34780050202021403145b18246036c0138043089e0fcc34d870287eb0cc4021844f000a))) (q (ReplayFast.packedGroup 6 0x1e543c285530f0e453c09680830f2641ea19cc6090f2a1de40ba83030672279c3c6461b8c361de231bceff1ba6097c748414b8ef218dc0a587850eca1e1a3c2c1a7034a0bfc7eb476582ea1e2417981870f2219bc3c9831b0db21aac7ef861b896a1e3a0a5c1750f121e543bc82f70f0a1b6436886ab0d860ce43c689e70f0e0c0c5c7814b01ea098430d433982ea1e2409784ab06721d920a5c1750f120bdc0c3812d0296020c8c6479382ea1e2415487648f0b05d43c490b70ec91d661ec83c3896a40420bac3c30f2a1d643c881750cda1e3a3acc3010e430694390417582ea1e1c3bc812d07861e54541875914a205643c743c38ef21d940c183c30f0a05d43c38a3f23011e2e0d28a4d22de080a1e1c765034e068c35f878b07860adc23387928787069c0d18291051e19041e14a5182ea1e1c1768778949b0694541906f0a2e0812521c18b00c204a251fc4b70f1d05d63bc81750c6f03dc3b2461b834e186c6eb4175834e069417d8fd705b6059c0b88175147e1e5431b877905f2351a51fc30d001a165231bc77905f2069c00d800d0eca040c07b863719fd279e09f89e6946f278c513c5e71447172c15c4a1d80ea40ea287c5670b41141628785051b4127ee13e8d2093f338ac72a49eb8312061c0c2881e93cf069c0d2860505c5221e6578e57075639aa38fc887046e1c7a4a9c66f15c524264a98908895b12b418249e38cf2178a4ebc64b0c5d270e73e80b31ccd26de324862e933f2eb46728f090732336a4c8caed1dea3bbc1c78efc8de70f34379496f8cee2f82441c2f11fb9185630a87148f73220c21684191dc11ed6105820705f607e23b6c3931ded0ce617b90ab20f242da199ca3909890c2e030830a820b15742c1400f801e25bc3b687b50f7100760e981bd1855003e20b801d0666003c19c81050e7925c633d8f9a837f07140df46f3893e1bca4b7c00f003a040c7e749698bee16024b3c6370c3506860c58061034123b633488ec91ff1a5438c84da91db025c1eb855b046e14ac7e448c5851606e245cc5b31bad216e33e8fe6907f19dc17e91291f651ef60448a928f6b11bc232883f0f7a17243da483f88ca44843da4635815618d2193c2b7064d20a615b85cb052605a4195481789c613bc183477187b2152c2c1476999ba42623b3c67d05851cfe5dd8ca08d5f002c00481408d031a04138861a8d031a04686825b19f51a0612c82731b7515d632e848d0ae918768c884c68c0f0bc489d459f832e0caa2bac5a30825150e0c484a31fb114d624f84b5095a23fa298c0a107ce0342228c4b7031240a221cc54305a607e20e2c439038a1cfa203c4830c0d0f163df87b707260ece1d981bd0ecd0ece65381d519210d5e6808530866b19ec2f142cb8cf6469a158c5350a6e19720adc7690651037e27189f8808f011c06f40bb86ae02c62ea911e808f011c1b0835f009e0cd40d191030a4e02ec66c8cdd01aa3f4c0588f7302b615542a7917d0ee2173c507889b080e3f842b8865d0b6a117a0adc36119b202c47b980bb1fa6011c2938cdd034619dc34082b12186056a158c67705060c04193415b939621fc19a810d08a20fec8be40b1809e02ec7e980470b3e149c06a836106be0ac40588cd90d5e159c293854d02b609fc1e240b186c2336415885670b2619e42ba80bb0162011a158c0bb1fa6011c2cf8cd919ba151c1b0885b0a023f841f685d508a20ac485891530596414c3a98f6d056e430c79483b31172279c23789e0876718744d88969136e064c1ed82ef173d0b2e1658909076620844be89950c3b0f441b9861d1e450ece119884b105220fc40b90b685970b2c11a83b2902f1b642f784a706e61b3c23d43b3846e207440b8373079e0ecc30ec1d51bc90ac642d804f017601a40058fd3008e167c1b088c50a0233742a388ed0596430c14187530b5644dc7b485e720b6226c5148499093a254c158861d1a71254e11b82350fa123b6443890908d6147a462c85b1fc2140466e8cd920a61d4c7b682b713960d8405d8fd32185216e02780bb00d2002c7e980470b3e33641b0835f06a215c40558f63206614e42ab84e704fe09347d8873d2186271441883db15f1056e66e810d19b2159c2c986790a4e056a2cfc04f0176167a38fc2351031147e421840b84662662204c56f09fa14ec7af40b18a4e336466e89cb0d5e102c058840908bd056e2a8854d02b5102e1198984881315442a68407821a056e88e815a816302c48c788448437432c07f885a8177013c0d1804706c20cd40338cd9013e147c7d08b77225602ec00f8ba703de194432185670ae202047f085e304360a8615089ca843742c456140bb86c2336404f851f01a206047d08335009e068c2938cdd008e0de42a3835f002e086c80b903303ca07f405d8501021a3d8c2038409088609fc24e80f501ca165c25f840b0b96178c32f88810e3e053c11a887585da259a38fc71f046a21d444ac99d112611944c84875a276257c4b1846510f51c7e11a88f110a21194476440b9f420b0c1284409817633740238cd906c2147c8958b771f420cd40d1852706be101c20482a10bce3e4c7ac4409821a400c083873c880f3fcc69586410c7e090c2d642a1846a261205dc35f008e33641bc836105423d8c027801703460cd405d852704fe086c80b81fd01e20d4404f90330a3e) (q (ReplayFast.packedGroup 6 0x294c573826d14d9294e134826b1539293e220810a948309ac5564a3384aa094c5734a21889e011488990f09437082c10381f50605282e01a810293a7274c5b88257169d281e14182be808b113c02249d384be09c459c49d189a6135413c8ad3060e2a3a2cdc5990b362b4453b8aac8a5b19340e481c3155114262998a5888f318344e4432d9692113c5a04307979a09d45684279833e2a74536825f14e9067e2968b4f04ba2b9a06ac0d5060e0e3c0cf8a530c99067e06a83070712067c1968279172a0d7c32681cf143509e6326835d16320754560419f81aa0c1c0cf847906c619343228653146a178c2ed827914422d5453b8a7304c2282a23cc3890c9a19143298bc10bc6176c13c8bb516aa29dc5398261168d09e626a84d308f1067e13c80d5060e19343228653033e29cc1a685e30a1213542698ae715a2176c23cc47913a1142602e8a06833f067c326864509aa194c26981230bc621fc295911084f3035418383950c9a067c2848a4f04f228cc0f08b2c81ab134c26b8acd01aa0df2183c9d30c99067e0cf83070c9a135c269837d13a72c740ea8ac6833f067c32b86450b19067e1cb8a4113a619341c7819f06c6294e58b81d51579067e0cf89cf865a06a4614419f868e0dac32685530402067c4e78a52833f2d5453b819f14e5294e51081db15a1274e32b86450b250c1e27684f509ee1e841834473808611ca4e7c4d509a611e422789d30966273a183c645060d293e52783a1072a2e8a527cbb107122efa183c4e509ee13d418345098a1229941cb8bb08a130eb41ca8a5281ab13b426984d716963d441bf8ab500222cd406a8ae3075a293c5338a590a1200043264ae3893a299429980f5088d2ad655a8b8b075a292a55ac3a707522992504c1d903ae31fa0e6ca0903990bae55a884f05d6214218cc3cf06312b8668582751a612b660048f4495af2b5c432846f12752b5e234846b10d92b26186867d0b4502c60588abb99b216da44ecaaf113a118c44b4aaf88ca2f6a239c44f0246036c23987050d061bec88b434d887e2baa0bac34d0232115200ac015001a05d2550c3ad1cbd2a267178e7704be366a538cc931952097c65c4a5d9c92364412f8e2894b70f8c2c94a578cda161252acc0f214a30da1adc6bf06b529461fc84548ee7349c68a825f19f1117e22f8aa10ee5293602b8afc947f02247c549a18966058a4a9cdd704c236a2387c0a9003d1736818870e822b04bc0c48114869b114c2db85cd0495036606c834c907b17e4316477189661dc240bc03d01ce10fc0844409854e1b72007c00f08111f16007917c8f67003c40b4685801e1a121b3c00f06cd180600786008f57003c41e4307801e0c1a09ec00f02791ea600790388f4b003c70b45c7801e171a3d1c00f20891e860078d2a8f3f003c838456d801e15b23cec00f174d1e6e00790d68adf003c2b7474b801e1d2a3ccc00f207d1e5e0078fd48e8f003c3a345f5801e17d23cac00f1ea51e4e0078f54803f003c00f44fd801e13f23c8cc8319451e2e2d38483082913ee00d800d09f61e2c0818cf88f17069c3c5878f83861e36718825f1d051e2e0d181a70edf37fc12f8e0c89f703d40d3878b15ee070c089c1131b1d13ae27d84eb09ee13cc3b7478b834e068c3c58d8904ba38423c5c1a7034609d466441cd80822b640e68aae8f13069c0d187a08eb7139c3ad478780663dc2340c2e50d01084e17b82128f0b17e478144f989f613e2193c67b064d1e0e0c891a28eff1714507477d8ce22682010c02115111dee0108b1e8ef300845bc477580422eda3b2c02116891d8e0108ac88ec3008452a475f80422ef2051c00f041a007405146cd85da1b32353c66b0d4d1d760c48fd88eb713bc89e45698ad21eb20aac18d02a91c860c18f248c370f6c87444f98b9e13e22f6c4bb220912b67ed904689570f6c256420f803a089c11587a882971e2c10781a7034a052c7eb84ab0efe0bb43cf44ab841e069c0d2814b1fae12ac173877c89570bcc107417580d205d221bc02116d5052e3c5814b086e1eac3cf82ef041f068c255820f1af2075470c420f803a069410781bd1b1510de0a5878b003a068c11387a5086d12ae0d18436816f02dc26d414b8296186c3ce8783003a06ac3c587ab044e068c1798e0282971e2c0a584ab05ea1dfa255c2f902971e2c00e814b03561c820a5c1a7034a0b742f6861b13ce00743cb87990ef6089c0c384ab02951c860d1861b0f160a7415c8e128297084c0a5904e8c37069c0d181a505ba0b6c32490908297151c898401d8296068c0d28bc90039164629585848673151c39b4175834630a200ec01d029605d41f581a3034a1d5a00ec14b034606943ab814b02ea446430d801d06721d8c1ea87b2803b069c0a590e10c9606940d1821d02e20b8c32890ad223200347f48f010b2208dc3ae875b047a00746d84591834e1d8c3d1879b0b221dd230dc14b2232068c0d2800d0f8a1d8411b83391fd23c022e0c12d02b1164611e806118a10ce60a581750b220ce43b04591829605d41ef83d70f5d0ce61e9875e856b12dc8084225856a14ac4a94175815615c4112414b82ea1e240d28779030e0ce40a587950cce0bdc101859101061e344f385c10f0d052e0a583390e4116460d282050406151c041859086731e3c0a5861b0ef205d43c486710672) (ReplayFast.packedGroup 6 0x1e52571c3110f2a007c0bf80ed052d048629c8a2907c204840bf4ad1850a05fa1f0c13d07c125561528954959b318c77181db1b89288e51185e29597113435cc449090a1312198c3310d7107ae0f590c69593090c3cd4ac7855a0a9c157889087fb04641fe4ac18ace458255eccab1c7e0e7c71c4ab7994a324a55ac30f02fd2ace13b8aad81d61122554c38b19c10fd620d83f4954b2f141cc8e88953b12d41824a8f9b2639440ed8c3a8f171e2c2244a879b26395413a8d18870f14cc1cf8387195d049e3918292824b04940938bfc94ff062c3f74a7b8b9e0a4a53cc005089529de2e7829687fb0ff422a4a75a1be13124e7c869127e251a2ffc2e30bfe273a539c42b1ad529b601f879a94d30f5422446af8b8e178a16ac2d509161aba533c8bf01ee245a532c605200129662e389e294a704dc0bf80e905c504860088120949f2b5c49b421ba196086c4534a4d922a3c1a525c05503650fc652383f10281291e06380bf02fd0c4e2e7823a843f0c4c10f8f5f00a228ca44bccdd112d174600885d0948b42641f54a41833a007a51ec6730709086610c8296946b011c1b24a33865a06e2508c28b047505d67bb81748e77110c22f45d1800e1cea164c2c90ba213f24bfc97f130227f62328726822b04542358461131520ce41a883310121a7440749f786d60dbc1f18fe093a7405c3218be093a340dc17189cf8c0613f24e3ccc719860e54662496781d63ec24a9d1671ab523166448c8f0722322a217c7d5106611bc417442b885e10c42158f148b9f174c2e784fc8bcb20dc2f248b3827a1262457c3d9115d15062a0823a915f0f6c7cb4121802e048244bc3eb06d91e4e865821b00591e1e7b389c68e8b149446241bb835201040bf8795037518b6339862c8e77004c3d246718ce20552376cfdb07d51ae6090817e8d3f3b1c13a8d34848b091427e459d8b3a3be2347c1d503a631b2335c3c907d503460cb80d08cbb0a0c880465b84da375a309c0e5003d16ae30686131ca9044e2d581128cb3012486046578cae03ec07f87c88caf1f5407b87ea82f709a41368da482db05b40bd80d08ca71804249464d8c8229a2322ce711cca0e5473a462f828205fa2dcc7ff044e207a2d5c2750d7116963c984548b471c24238459d84ea350a2cdc3750495165630084988aff08a411989288afb097c71945758ea64084569454384de09c46934533995a39641c68e5681e7045c079452d92ce254c67f451b89c2074c0ea8c8080ab0154028817e8a1b03c42d586888a1300d413c45038bf60bf431744e19b4a3a0c0ed8c4c89af135c093812319f9135e609812517f100160028ac889ab001452644d3800a46a2158c005056111d6002857488bb00142be4349800a0d22207c00515e90fc6002914487ab00142d141bb800a06ea1c2c0051e950dd600285a48677001466940eb800a03aa198c0051f1d0cb60028fb6860f00143a24279800a165213bc0051ec908ee002865c82ff00140bf41eb85322bec5ab91948397061c17486591fbd067e1138229103505e600285a317bd0456446845d1111040617b8f7e8003140c00040d5825e150a002c00502f2273a002c279047600145a489d1060e3dbc284400582f2067c002810101aa07ac32284d50ca619342f1827708be28d45088275088227da080c34706760daa002c19f0d061b7c00281070396105c21140058dd21c2434386ed0d1e1a7c227819f03360cbc0bc80d509aa135c1968a9d146a036c20e812300460404021800507e60fc4457889700c611d41ba859d07aa19ac08a432d84ea29ca0e5c23b01aa07ac07a810708822cf47b785331495067e13c80d503d62b9c2cd8ad1089e106c0e58abd033e1ba434383f301b6000c536419f82f227f413c819f15a1072e0bc89fd04f22b445738b9b0dbe1a0c0cfc2770c9905e60cf817914e609e411d80d503d600d4083810315ba105c22080d7169e2ab45a48b3d0b321434270419f84f208ec06a81eb09aa134c26b819f006a041c0818add0b26110400b8b3d065a0e141b08b43070e2d1a0cfc17914e505f6224845e82f3067c19881cb0cb605f42968179009a103a198c33115ce2dc4137823b169e2a742998f6f14cd0cc6198823b16722adc13a8a7b01ca14cc2f58a46866308ec1388273155a29b407285330bd628f213cc0d503d60fb454389d08397072c5b3827916a209c4559427984f2134c06a84c503d509e60e58b670c9a140c28d84d309aa08ec59b8ad316ba166419880d503d6135c304862916c609e45a984211566066c13a8533148a2c247a885b916b22a9439d4279839609e45b3857f04ea2aca2bfc0d503d63fe453c427983962d9c11d8b3701aa07ac13c86291566144c13a834314f2130e0728a4e84f3072c5b380d503d6134c559827514f2130c32b84410a2508ee11d825b04ae2b9a11dc57f01ea08ec13c45e58fb61f5c23187de8aff08ec2f2857f14e5164e00390968aff15fc12f85930caf03540f584d31649164e59986450ca6178c326865709aa2f9c2c6857b10fd15fe2998a3d0c8a194c2f180390c9a195c26a8aa903c227f408180170f0e2b2c2c9857f10fd17964e98ab68397294c5198a4114b227f40e58a7f01aa07ac5298a8715a20abc15682990c8a135432985e51165296613581d71469290601a8adc946728cc5208b4e94a7))))) (q (q (q (ReplayFast.packedGroup 6 0x20da23fc53b04050f5627a847e8523002c7dd425199b2149c25640b181322b641ea8251016219f42648fe723164572058c0b104a20f8c1ea8f6706c60a441bac67916550a461618ac71d91094604c80b107aa00542c4853b0aa21abc1ea81fd0f160264058836106c616242c38ad90dca0a440df804d1f7201a4277800b04960942148c1fd02ca154429d8099002a16dc2e7823b0eb6163c1ba82908eb7026400a85cf125e01343ad8068925f3f4c497478b87aa026456c81fd0dca154429d80b10b0e16241b18361002a0b0c15f90610b6e173c0b4823b0e76333414b80691fa61d6e005878a8e770a0c1ba858e8a533984736839319710f5610383d50cf2026400a854d0aa21aba1eac75b040e06fc2a880b10b0e16242a680990aa60d8c1b08015057e0c442db85cf047614a42c7860107aa131439d475b813202c41b183611fa6439c560804d00d2002c103854d0b1215443ad823b14e608840bb87430f1529ce2c4823b0b6e1e2e3c5845e927f0adc8b6492f95b200d416187a2801f23e4007475b8c822c62342c4e50d091d1e27a875a8b5323e43a342d18b520b423a6c5390e99140e33b8502924b0f5c80748f9a232005246dc481087613941c1801709ce104a196c1a906591a9e23786a690fb14e413f482b846a249205dc0bb0b6d1e7e186919c8eef069c3cf47239a2e364438ec2751c9102c604c80b10cbf00cc56c808e8b1f154404c80150f421e5c29440b18e3a163c2a680990aa2197c39182bf209a15942b38563158202c41e8c5e51a960f441ed882b1132119c4d447238586197a326c4c70c9a10cc37ad0b911b6240232fc0990cbe00dc377c069009a06fa368c22921dd1b2e59b8e3e8cbf163c32f867d02ca3e340fe816b1ff60d9466c81be8a670d940238387870e14cc73283931961197e3658ac71579193630b8d2104ea367a2d0c26f04e234fa298c16920c1091609b8244884f109c298442b885621f226ccab915a511e672d8e611cbe396426c84788a6310b453943af846608a41d7450f9cc2365413a8d1a87d304b485540999646026217acac905ea2c9218dc27104b636d216ec2a7055a2232093c1d10e7d02661f482dd06360234045853102961e5409380990a1e15342a881ff0b9e404c14b8cd906d9143e18d853120de0b74046808b0a1d14c6599831a8a1f026432682c305270a4c8938794824f0c6c045808d01320b74062850f029641bc3ca81268a1f0c6c06282010b1d0c6e18d9072851f29ec0d1828e87cf126c24c843b098d0c6e04c82dd07d20c6a1d7c861127e24ba1aac3af0dde136a18dd12b0e460a4c14b8ac1209a0b0a093c2c3024d090e103817303f1085610a8cb7200e32c210ac2151cb20eac73a4215874a0e7c72f41e78eee38fa0b9c207059a082a04cccdf05ba0c442a681e70cf2026404581a7011a1e542a885cf02e61c740f341738b0e291c0b9823a83cf0b7418880990116069c04687950aa215342e7820120de0b0c14a81eb034e030c05e804d155e05fa04cc09907ce159437a80990a622e041f380cf009e065c895855105ba069c2a685cf05860a5466c85271fb607bc3d0806709f102660f385e707d202640f3855105ba069c2a685cf2256033c14a850f009a080c033879f042a1e7404f81af0486003a10ad02b03f213bc8ad4099a0e607f480981e7042a154416e81a70a9a173c18883e922562e9414a85a1047606a432f806705ca2b7456383f7013222741e68b3a813326fc4e7899b06361b4435882270132345c1aa88f89677370c71f8b3983aa3b6a59bce3d071a32aa0f3c2dd03ce15440d3854d0b9e278a592c2f911e12b2648d82f31339079e16e8285050615440d3854d0b9e079c33e83e91f1203443d4806715911ae635c84c695fb119c4ec47a3a24e1e8a557c0ed0f31165624d843b0b291bce445887b111a21843798884907b0bfc3a984488eef391c1ce8e388973236c48d84b912010b7616e855319bd09160a5824505c10bae076817e85bb337c3bb82eb155e0b740ff83e9174a20f23bbcb33155d0b763bb80c5040207fc5d2814b05ba0b8407680650f312abe83982eb164a3ff455742eb964a07ac1758b250eee07fc8098aafa1ca06fa175d073164a085457e8877164a08541818afd05d63ee4277824904a1227e62f83ab18cd1f061cc8ed485d70fa410a87c1166e3f941f4912b0e46085455e835f170211641e68aaf05d6227a59bce131c6e07247614abd86ca011c55e4b359c720e7c655495592aa224a57ecb2515f90b9e17382f305da258a173c8f105ce238246dc4bb097a272241ec0d305c1198648d88db0d3a23822f0c633107a13022d9c6610b66178216fc6010b5909160fa824505bd2cce1008cde965b19d4595cbd90b1904e624e8915027242e23a4c74917e60e445fb474987560e4c63c401b80361d223c5c78b08992c9615f8b2387d21c72590c1d31be92c7e25984b511e92c7621c82068c2b199430a84da96370324060817e85930b2411d47b38cf21eca089c0f502252c660d186490b9e0c1a2e3c5c7141d0b461688248962f01f41bf4b1380aa06da584c3bf089916762ce8dd095ff0b442074afd87d21b2a57dc5f904752bd67618dbd03b63172578c1a9036a0cb6020832c95772aec35f43fb87f645a2577c13d09292bb66e98c6b03b63bea573c16f0102) (q (ReplayFast.packedGroup 6 0x1bec0af86168093012c0588049073e00dc1d186ef0a8201241cf835f006e0e8c377816d205a1eb48b081c482db02c40258049073e0d7c01b83a30dde05b47b3900b1056071411a809f202e1acc32886430b6e17a443f46ef80d201340e243a3873e012405886ef074619344d582ad042d19361af864d13710e8e6558d9107460e947218e4716b61c7468b46ef873e00dc02486ee8c9b1eb46ec8ac68a833e8419b896f0a8204cc103439f946a0e7a2e8c5e7158d0e7e0248b3510e60764649839f1b2910ce2a28206878f364468b825d1c510ef6514804a830319dc57d404980962c8c0c0830d077a26ec01b835f00962b64034804908650ef65918181056e0c3402583bd16ee44ac7d0819701a24394579809b14521efc10a43bd9646060415b804b15b210cc3b490e506ca011c55b839f11390606591804b01620ae42e583c703020d7c1de85d101421e921deca0f0265060651a818105722c8c00b8a0b1671060651a82b916460f1c895878900ce019400f875b009602c410a858b0302041c1b28353842a0d4c3bf864c83030854188912b16ee2bcc0c091770b961004162844307a203d424e84bf052e037c1b28cd9077a40d4256830303ca22041ec8fe513f11d6e15c8b23078e012c058875b002e282c51a8b398b962476507864c858b0b14226475b9ece452c5149017105608521e3cad905722c8c02580b1086624747de8b39078e1d6a024c0490f492ce6023902d0e591d6e439811305061d6c1cf8ab6923b1e1c1e3c35f006e2f641e34787809602c448e8215008e1e1a48ecad910fa00d448e4b2380960b0c18689bb057e012c0588ad908663fd459c8b2322ee117a59cc35f0b6e2cea591c0b100962b6443e82151676011c2db4abd97b2166c089454185f6191a29ec53d0a810f1e80683c6937744ac5bb819715e6034404d84329357028406844339ece28a410343b3876610ca3d2cbd9078d15e613e90030af207ca2e8c5b100950ece2408e7882f705ec67c826b1a4d0e361398da4870f096c1388db083e71dcc6d0404b870e012c1c689ab0ba20e34025838702da07cc3398207221a1e941d94533947a0ae2169c2990bcd07ce1c680b1009614cc2e8820704161b44616820f06be425401b882b0766013441b8303096a07cc169801f033a2cfc79b45d1871a012c1c385d113573e8445090e5076521e66f68ea904be3ce22e8c5330a220e341c380b1041e17443dbc6730a9e1aba2e8c38d0ba20eca1c6c38d13751e960268f5d0e870e1451946d183da0c0a1c6c04b070e14cc01b80b10da23e8445090e5150614442ab855f0a6e2c8c0ce8ab71a960e341d18e668da30e1c3688a27141d1b462e88ab71a960e3443c8d990d97070c70345d18a66144402580b1157a155a1c3c5d1070e0ece6bf87b7071a0eca2e8c387008e012c84a85d08cb32a0c2ab45d1a256011c2e880b107a63e840688a832056026c27680df0f6917462db874287a70b0c43f8ac7046a402c59c8dc2870f1744025838706be425489580b107a616dc22c82bf0c821b2c5f088768ba30e1c02580b11376144455e855715060b0c56386ca87a303948c9404b969200dc034865913560a44505803700960a4456c80b117b21e94560830d114219ec2cd86d115f1012e058804b006e01a402683d0809700dc034804b008e116432885d0969328d44d5493f8cf6172c49f4b4794ea1122592c173049928865108d9c935702c41c3835f006e01a40268659002a2d1c59289ab22112d1e1e985b7057e06fa5a2cd9b1687347c13a8e7696830a9c15687268ee7348c13a8e828227044c3b94b3f9e420e646734b3d96ee42bc1e349bb967a2cfc4dd8cb6967f0e941c58cae967b32c473283991ce926ee1c68e6a9357085c4dd8f9713563ba259dc5e507ba21fa55ec4ed06f240aa4d5c3cd1355174601b80690ba22af21e9c87f07a6352a4aaccb11cca0e5c73843d390f20f4c1e7852b136521e665a838d1cd10c4e18883128f0f1cb43c38206854743242a5895505660a8c43c4787a05a1e1a520cc931b2a0e4c6cc48739cba32d41cf8e728ff3290426246d18ff21b447cb47bf90e61efc1d583b29613272c11b822b15ae1ffa42ac85520ce32da3bfc77f0f89290609e849901022902499c5550b8d21561c88b3a8ed31da4816483790aa08d441b482b985a402c41583cd12650f1658d8289078919361c38b090c992cee1cc8cac8dcb07c43724a73806229ca3c7cebd07163b122c7c04715b2242444d90c50b1d045608a878e9373085c159900a923b26e40344115822a08d4458c91d116222fa48ec46112392cde11d86c90871147e484846b0a3e27ee11b89fa8f1f400c11a897e8edf1e3c3b7457d9b4615f47424b3384be38c2595ce7704be38ba592c5c919a243148958ad890ab21544794b238f36034258cc3ff0ca52b2631a83ea95832b6414887a50e5927ee11a881e91fb240447e846510a509f613e89fb086239fa44ec75b1cb90f4e1e9889c8bbb177472285db1c912af655e8849909208ac11b88029093252c1148848957b2af411582371d0d1fe611582370ff20f4c3ff4abd8ea22ae61148f2e955f08dc43f4a7b8ade088a539c02b192524be859879c90ab089c46848378456232a3c5cfdb19b11d6e70281c31b290886873804d21ca027c11046e5835e13f22c7c855046e) (ReplayFast.packedGroup 6 0x30455680370092012c03d80c90cf6167c165830d01820cc45ec844d089212140bc407b8092019c03280b10032083c01b80c101920ae402585cb141e048400f83e5024e01ec101829106220a143a3817c80f70ae41888f6700f60f12148c5cb040e037c815829715ce0b14561412797b21e72090c311002e03ac1d1844480970ef401b804907ca0194033804b016203240608019066a049c19b8be112de18fc20c855f061a07f409087f90899049e19a8049009600dc0338065077a0f9405880c90182006410789db0f3e06fc1108f670522049a19ac04900960cd44b783f8866b00dc00c804900960ef41f28ac707c20fe42da87c306690fe6224844d07f213121dec03700920f940328067009602c406480c10032011c2db8415066e2f844b782fb0c820ef420cc2071ece049e0938ec8877b157c06f83bd08921d4c8964415841e2b1c4ed83bd07c3417c10343bd86220a46224844d01d6007c0f782030c522b2c1df808082fb3d3c58d404b889a006401b8049057e0b0c1868a830d720efc1e24049803202c4024804b02fa3ea414888a10cf60cd618381c48523147c38f417d8096012400c8047016205f414880fd066a3d3411b895a866b0a4458489cb20a6034411b8d3f1a6e10b441942919212226c236871e8097012c02485e68097012400c80b10522012c226844907f203f42624291803202c4563889b009600640248291008e382c2db824b15ee0754395427f918a254c1cc83ab1a91012602480b1003209fc1de80d105220cd21abc8b120050cd633d88a1061a2f64886859b060e2bdc0ea8cf484ff09fc02480190162045213fc3bd0032011c2db85c9066a0ae2024c3bd17b243ac1488ad900320f84450867b0b36469c13f8af706ae07543c8839300910f8601b829115b2006402380b10e5a0ae42db83e08803081c368820a87c309fc56443bd81620afc00c804702fb16dc025caaf0bc901266818deb04c236ba00cc049002e282c0bd80490032005c505401980320c340248ad9006e03241b1809b002e012c15f867b0bc617142e4913506621ce403e841508920ef2025c03700920d8c00c830d15b20d842db859f009605f4064873915a6044a1dec4c1154505b629e837c803300dc02482b900220d8c1888ad90192026c00c800902da085455181130a720f84568416d85860ae42e58a0f06221ae40bf804b850a044a024c049006e012c06480c102da100420c83bd0ba1106601b804b01820324024816d08022c34284440185720ef6186850882db012c01b8065009200d406480c1062209dc27d801e809300dc1b18049009600dc10383e502d9013e5a684f50d15012602780370096032406080b100ce01941f28bd9221a179c51483bd05720c3433d874300910ef651e851715460e8c00f427f8892113413f848111750e8e188879513fe13121cfc4490bce43ac075801f06ef069c089404f806e0d8c027433d8b6e117a027c03706c20cf46b2845f0b6e05d402740ed81da03a455a824886a72b1c586433d806e0d8c19e84491eee044a19ec311006e012c06480c1089203ac033806506c2007c2db84ea80970a44505804a853b14f41c1404f857e2d041e3404b806e0d8c025829d009e00540e18513067a19ec21986ae867b0afc0bdc17b0e45012e14e804f061a00dc1b083630522012c33d8abc8097012c0ba8112858f0c3419082fb0c5d0a7601b83610b6e013c450845f058e00dc1b085b706c60a4405883eb053a070a163c03706c216dc02788a106c6012e22f887d00962a5210ac215195a2a8472d4215842a0e9c1d48cb6842b39f41d58cb2809f3fd4027416d9ece070a027c04f02da08542f342ad8756321210ac04f0572085408982070a8a0a0c4a88242853b09fc22484f506ee105210ac037009e0d8c0e1c855110d05b601b836305862b1c7cc415f855a0a9c14e8870809f02c401b836306c2013c0af83cb1fea179c15c8a2922ee0a642c58547058a0ecc4bf90030f8e1cdc2ae816d12a224d44328465126d05b6141811282bf162c23b853905862b1c71c8cab1c7629cc28283a91c862d343dc8e411c920cf422785992375013e01b83630522013c5058a94809f00dc1b1804b948209d42944049956e227470a8a4107261b2a01bc04b02da22a4025804f006e05b40af843306be01241c087ad205a45846bf403782da012473a804f06be39cc7318cb1006e012c1d68e711cee0004737843b11b63fda0b6c04f006e0d7c024804b016214e409985111fee05b40af874d0cb2019410781c3002e01fc50582030c4e1abc1618ac71dbd070e2c58a29003e12fc2008b3c82bf013c01b804902bd05b6058804f009604cc01b85111fee0d7c0248d9b02be05b400b8a0b168505b68958b770a22162c51484bf14a23e0c3d6856d17b213aa0afc069009a352a027ca35009d034632b82370f25013e10a804f02be034404d89ab0779013e0248d9b02da38fc1b2804f04d201a401a8d1e82db08540248d9b00962b640af8ff50a720e04739836506a205b415b81c319ba38220b6c87d08bd057e51a816d009238fc0af804b00920b0c15c85cb22561e241638d9b00ce0d941a98add16550b1e10a8a29002e282c48e416d85a62b1a0afc29115b2012472c8cb10096085421a858b0a7239c423b8d9b169a39bc3c38419058e108c68f86df01b6))) (q (ReplayFast.packedGroup 6 0x11168468d9b1ce6076c62144338a36309c0f08dfa87f32f640518f5e873f367c73d81db188d01e603c8a288577153c2aa82030c4e0e7c15d86af041e13ea1cfc2030c42189c1618bd907090e7661986ec839f0e7c12b825b073a35d40e78db6829f053c473887480a333640d9852100a20f221e9ccdd0eaa3f821e7cc6519760f4c1c983f904be3a32052c0a50791045608a8827079e3e5a215c84707ba27b2213c4b710990296052870e870f0f644714121824229841c344238c86275a20cc4d90ea5105632089b6873f30bc12b839e86cb28b41b24407871a115a1fcc76d199d0e1e1c38e8e87c3187c2d3840687a73734745825f1de10f1e3ca829684af095c1388c5b03b63ae21e2c013140102f629a80bc8783043422f43bd894a12ec48843a3a2ee0faa18dc31b0c6d03be0778c98873f309c6fd81cf1b110e76613825b182102d604480b4871f246c17788e0870f0e1c897431b863637dc12b8eb6871b19243288655059103b6076824a824316740908df104e634121c4c39307563caa1bbc60109350d961dd817e86a73954729860d1c9d0d2644f8bee867b12cc30a4307860e0cf41d483ab1dc90cf666383a7198906160c287da866b064c0c487c8866322d4461846311910c1e7688ecd075a3302175cc6904ea3002165c567125d0b1653284c48537004c14d4125824a3eaa151c38f1cd50a8660c844f183d0a6e008814100a90a4e7c888b484ab16dc12a40e981d20db2148c061031623b2142c6e30bb6168a13ecafd13dd09de0c6919884b33b6c63081db1b85095666e8de919a108860868cdd08a611542928de883df19e41c241e787ee06cc66c81b5023a46aa0e4c2551b1d071634f8dbc837f0bb417c897882fb15b41e0417992022604174896a826f43641814127884e10aa090c271230504561ee8ee8819303241ed90f681931e0440f40c381863cfc20e8d6c8187106c2188d628183276423088c2817b17b4480407b879e2692034c13d162d01962a78932809b1a04296404b93923e444e040479112118c44840198032011c026804b018601ec186867b127e0ca4060806505f62f64269812680cb012c023807b0032030c33d832900ca0c34060804d127e02f401980c906be022c54182fb022a131c13e8068822b105c034cbd909a613ec00f80eb00d10326025804700f60064061867b0652019418680c1009a24fc05e80c500660d94541820105f603242638bd91aca2d142698479073a15f2064cbd90bc60e7c8da852280f7011c0258019017a030c0328099009a00cc03d820f01160324084c2b90bcd03262e58ae280d31dbc03440c1817a030c284407b80f6179c023407b808e0ae42e5804b003202f40618065009a00cc04584fb15c501a66cb8d731442363a026c047003200cc0268069018601ec33d832b01920ca203dc0190066013403480c3017a439c0d18799008e031404c81091bb23ea41a4874321ca088466e8673205a07b40ff81fb1ece0d948b1819d018201ec76e88e3149a3b02060c019018a03043224109857201343a28019006601a40d18799008e439c06180bd01d622b401b82770116031404c828901e627fc09b859702f2042408a812082f3013481584f1141e037c8b94121915a2f647af81ff02121304544857919c504265078447221a0672074c4df19b1030600c80c50132193472183891c79011e08481bf057e011c060830d0032012c05e80c300ca0d7c01985b70a1213ac541808b0b6e0c343cc80eb01d10426060830d0032012c05e80c300ca00cc0d1808b0f3200dc08483251f1a07ec320829304410426023804b01820064019835f0346022c18680c3017a01943cc80eb0b4a2a0c15f830d01d609dc0d180e98746111c22f40c983f60882060c0c101920b0c0e240c980960264060801900ca011c1b1835f0586032443b90e504421da40f681ff03f63d9c76e88e30f1e3afa064c019018602f48738099041e1e6404580330b6e1e544ff856907a5030616181bf05860d4c00c804b017a030c03281a30f3209dc01b80c110ee0f1a060c0190096030c05e81a300ca1e6401b808b008e0d7c01985b709f20a4c32885d32056405c372833f08bd011e023804b0182006415f833703f608840df40c1809600640628a35158e006402580bd018601940628047057e2c3428480c0808f006406480470bbe012a064c04b00320c440628065018602f428480c91506022c01983770f3203ac08683a3089a117a064c2c3158e030668b80c1029638dc3cc803704b238a2060c20103cd02c60a38a9280cf0e3467c404b8cbe0062024c04910d6089c447403781d20baa016c2770211006601b8019061a00b402580c101921422025cff50059006602585e7003200dc06480c1005a00d4875827880970b0c0df803700320324060802d21ce142200cc0b10032083c0168035158219445ec858e805b00dc1b1802c809308d48ba402d8242019c02580370092032406080190162179c8868bd905720c3433d85e3060e17142e486c912ce1cf41ab822b005a24dc2328934824f2bdc0ea81c919950486033804b0092006402380b10b3e16dc08a406780920484058801900960a8403382bf17c219044b780b10032011c22f855f037e431487281ef044104860258019008e0cf203dc2a30535012e02585e7006e012403d80c9061a) (q (ReplayFast.packedGroup 6 0x8a412b4139863606fc09c818104ae1a3c236415b8406056c14b82d70a0d0106020836e86ab00641aa40f387a633647c98565125e03cc372435580ca0c9e16181ea85bf064c1aa42c98e760132034c381002201a403c837d04f2193c24b42bd86d21c0c8264231898a29d416f40f3880603ca0d4c24500ca0b0c07085510a9a0afc00c81a906de3fdc003815da09a05742b380bb0e0506a6122806501c2005415f81a9083e117a0d4c019185201060d480410b0e16242a6855106d627dc29382c90f42169c08684070a620af2070c07100cb00541ce8065002a179c886807701521444193867b07aa037c007801904622bc407043c983aa07845fc439d8aa2153452c4259980635140ed8cfe83b309641ce8c7b03b230721cec1e303ae37ba1c7c913122d0e3620e847286cf43f41b34181896a06021c1c8f914f5052631f814886bf14dc1f042fd85fa1c021acc4f30f650d3624e8732834f069c3094335802a02643dd432f8b320fd2139c0c707e1036619780d884c718042ca41bb834606ea0a4c64b15fd051e1258149028e321a125cd351d82051465f424187b645ea0e2c18f066904ce12d8d8e824315bc7af4115a16606b432887a2814f029c12081150cb633fa08ac26704ca3432053c1c50b42372c1398cfc814b19041c64071814e0f5412280770a2204cc2ab917f0a6e14ec1018a130076023c052807100de1bac17081150241029e12580a701f9092e0548245803207aa0d8c4b50f7905f60d8817c848309a4131826b1a8d08c61258245049106c60d88d2704ca39520d8c26704da34620bece371c9209cc68b4037806e091a053c2bf014e05f205dc0bb0b6e197455d417d8032118461440a78152029c191830d00ee1444180855705622d6c1a68a9107aa0bec0be80df0f6200f408181b1045b0a2c0e7c019185106c62eb83fd06ba0d4408a8879122a27a43308181897a0902070c1cf185d029e03b803d014e284c08140a780ee144401e8add0206005c07080a700ee02a45ad834d061a0054288854f082a108c33b81810a0610d41c18407065213bc0b584f103623d7c11841b183f2056c37282be82fb09241888287056103c613a8c0e815301dc07881fd08fe02a4099820102fa0d644aa8077058603c40fe847f036202a40be83590a220f5406f917f02660d7c1a08447002a0c0c810838f045a2454545438f8b523d7c1fc850d02e227421afc3d5026614447fb800b0606137c81080bd08260e720bec51102fa0d7c1c7435988fe01dc0788133098e10ec199c333060502a6099851106c60fac1ae917f01be3f6c1e480a9095903c603b851109b2155c29d853722fe04cc24982c30362005410190870076111c0268f770aea1d4c07883850b6e0d6421244d9892612562e682c2892701dc288847f0aae14ec06f81330406421c01d843b002a43f426c84c488ff01dc28882c3002a1eda053c47f0aad003e2ab80df07aa1a14053800e80a3337431a8050884b369c00f439d873a3cc42128d5c883f0d742db439d9ac23ccc20f8f38814b00541ae80a507d506c6161801900ee142421f803d16b60054875910d00ca04cc24982b902062b740cc85cb01c20a5c01e810301c62b7409985110aae037c8bc80e90a761a6c1ce829a827b194c24a81b10279142657580768a0b311c0ed8d9e89e313c427cc35d0cd513c6375811512a905f600a83d5153e05f408a44eb8d1213bc5004077803201da215c42b07b20f6c42544df8dea131c54544d9827a0dda118c1ff0bca08c443f4367802a284c1b343cf864619fa14dc29b036d090625489e483ff273c4a083cf10d906fe0df86a703fd04ee120813a89a730a4141833a8977146c6fd8a03184d0d6e2c98a6106b512b60db8c28871f04543c58c28849f06d4614407780ee093c180832103fa080406f836f073a30a47f181b68677420408942ef8c72160a0dfc1bf123e0bbc47241ff871e0bb44bb409d83c207546104077849e0c342568a831f36190c320819712e2136415f807703fe022c046901702960dac1b78cd9017e2b8c19d84d280ef080c01f8f750a3a12ec29d8077013a1ddc0fc44d9849e0c3426c847906dd136612784ad12e212ec5038c2889773dd425d44d386b2117a25dcf9b0c7e080c28e8bb30a7601dc8a644ad86de30a42428283049e0adc1f591770bca21fc11b8256890b0dac66e8c2888db246c48c838f11710f3e231846f10cd0ef67ca8222857707840ea8c16849f121415d846d077a07b40fe81ff019e0f946148f670a76155c12783ce84af27e412b8d8f04b63692236c36f057611b487d836a894b365472e81db187911b6236848586d63364614446d948a0dac15d8f9303da11b40ff81fd079f053c1e7446d85760ef62aa81a50a7611b219dc44d08921ae419d42bb98520aec1de81a900820f54100814b06de0dac7f18479090a284c344804c890b06a402083e5018e02fc3cc8fe101d622b48a344798bd611de8bc80e101c6291a1dec477057502f629a83bd017911de2a785550402052c236c5c705851186141804c88a70944229445780c221a208ac8af0229114e2d484ef095910d63e285f50b5904ee09d83c687370e6c8048e70873710d4656839b19610aee61482c305720a0c10182bb08a50b3e0b782cf052d114e181845308ab33641b5445397b23d7c0b8910d05c5) (ReplayFast.packedGroup 6 0x2640d24121837213bc0d184e3024206ca240c1cd08f111fe2f784a108f511ce1cc85f288db026410581a5040511860b08158879b12f48aa42d797ea0fd40e98c9e80f70b5c1ec807a85770aec1ec83cd11f5069629d81a50aae0ea412241a58aaa14ec0d285c700322a0c193424b8752155a0a3c147049633140a18d3a88b7027c1c144258c4e0ffa209c6df0a150c360cb830d003230a47ba8bb31625069e4ac81a6878f02e434c8a5682af2c1424084f502ae104c58380ea87630ec41a543559a1a35b40ea8d2684a7094c212435387323c8a18dc35306aa0c6a151c3a70545073687581cc852f0f1c14b808d17c91046054841088a7325c5f781d31955038e071810288a308041228f9f092a112612284438c4a2a0c1ff43f98c92190419683f8886b27ec4214427a0ea1cc2212cdbb1c6a075475c442383f63d7a20ec0ad000910561fb807680cf2a1c2a1806685e317c41788450847308e430c8782881f380466c845a876f0dac1db836e8613455c18444079b820e446e440f39aa203cc6a683951a91100e6f981e1183d0ffe51182c2851b04fc532828d02fd0fde04c8004878b139c27183c50d110da67bb90d9213d010604c804086b70dcc49243138712090a0fbc2b707ed026e00c80ce800f065c04d867b065200d401c82b704860da418680cf1eea00f40048007040e1ed40fb84ed0b920c4a04dc369061a00d401c8bb3032e2f9457980cb1eea002404c820b040e1ed404d82bf06460bec27684f5057a0d6c1fdc035007a0daa1b4c03d06d107de29f81f7166d0d7e226835f08910fe614581b487eb324c5f581db19690fc666e8a4b02de334215ec28b05790f8684c857114210f4e8868c9487a3357c79e83cf84ea37ba1d4c51100ed0e7661181231a110e3e21d8ff68713192c0fd901683fb0e3c48981fc86fb02647bd4369813201da1aac6110b563a1218dce7d0c1e39fa189c3e522350c465f6808518b10b5e4d383cd13890b2e28986ae8137026c58e40f18e9203c20aec15d09490b262fd862c858f2b8475d8dfd04ba35ba02cc1a300b2007a162c4b10eb90af62b9823a8577459448b42b199363092150c489162d0a6e1c483991e090a1e0a7825684ff01dc1034257954a2ee204ec09d19ae33c41d38cec813b027478b83a91e8102761d683ab1e21003e04e800e849f426c6404243861a2ecc7ba8a4a84631e645f241fd895227820c2c57720b905d6213884482d7060c0c240418082060209dc1730605010609d804107a207f400283750cfa28340a485eb12b20afc143823b0ac2159c121404182d600141ba82bf003219f41b584c902ea0a24020422f83ea08120fec13b000a45e4105417582ea3f9c55d41a9800a082a0c0ca37058505d686e89f7052d04ee09d816b800a0dd4161413b800a04ec11784c88277001422680150a2604ea0b4c27f133e09d439f4165891e0dfa09dc4c902761e5a0aec2bb18e103ce1d383911aad03c66398c6f07322fc2054c5b702e901a65fe80f11899019625980f28083194435f829702361c0a008c2c50605001600c800503d5003e5908c7c800b00440208069002200142888019002a037c03280a9056e003c1274069860202a2032c00500820afc0089057062200641e782b1051630a202bc1d503c20a82008c015073a004200dc01b00a712f425a884680371fbc25987f280230b0c33e804105f60afc2a680050a2200445758ff7000e002c0ae83110b0e103c00d4011858619f40208165057e15340028511003200541a08065209a1ea42b2856317260db438180110026015c029838116320b1a032c04105860c8433e8165002a0014288854d057e173c1888553003208042c383e306ba107c39d801b102e164c0348aef00e201920b2c00516b602ee15f801909a5006e00c833a800b01dc002801507390016020820100ee153400282bf020e006401f80150aa2173c0fe80770a9a154400c836b0176006c22940bb8176117a002c077002a0e7403b854d0aa6154402081fd002a0afc16185cf02ca159c3ab8283035e1e841188005088505960b4807700820b0c19082fb002a15442a682bf0b9e00640b28b930302004458085930702112c2ba816a830313bc00c84ac82d72e4c277831114f2112c2c383ff057a0a6c08d829682d301dc2a982c3098a19f400a85510a9a0afc00c81650bfa0c4c2c3836e82cb01dc00c80150f4204f4614415ba10e080a09ec52706d503ce24f899680e3060448a891b094e2442032c0f30bc9010603280410aa601c209dcb47098d04e60cf87fc81e70e7c057910681c3216485f885c815f074c0f080af193d006e00d82ca8083006402080e106aa059403282bf20c205ac0b4867d035215342a8801502720d0407990fd011e01d409e904d06da1ea44d183fa81e706a400a806501c215442a683550cfa059415f804102720d042e7906102d2059c101813d209a0db43d485650ace0fec079813b22d504f602081a9002a019407085510a9a0d5433e8165057e04e42e7830d0b0e0d74164413986de11342248587098a120c189404181c20d542c9906102d219f40d48551002a0104826836d0e0e1ea2020c0e106aa45e44ac80150aa215340b28065057e173c83081690cfa06a41e5858707c60c4c1c0815b140e0f4c02085b7068210fc2208103027a04e482985e503fe)))) (q (q (ReplayFast.packedGroup 6 0x2b9404c8aa7063201dc1358b0e86331dec1b18a0503b62c9a0c7cae50402063c55382711621063e00283f709a2132c18c83e5136208ac11a8931031e25ea18cc76315ca0804138843685e708cc114892a83b313442678b308383405c0da419587ca00120c5c31d21ba18720bccdbf07563722085c10b0fd100b63b5871f041a00b20b6c80f101220d441784b722a905563fd886502aa006403088cd020e03dc60481d517f1055606587fb126e0f6c46680cb0ff624dc432815500c202d20aac86501961fec30d893d096a062c52786950e32058c49c80051659049603b820a82030db4075ccd9039d032e01680ca817b079c0e7409f82321e62016c101005a0c5405e809f07ca3f6c2b880191ec61da450b81d90bf228f4161409f813e15c48198fdb003202641e5809b1ec61da40fd8a170bf228f456382c315ea0e1c0bc40bd813201ec0168101013205540ca80bd0812240a05ec02d0032055415980eb020e040418a823502da127405e85f9024a0b0c15c8673070a156419c8c94832b0acc0838099138a24044d2866f046a03dc1798319043a011417f896a82ab22942048852820300b408384c70dea040411a81951a42053645280f71201040604c88a7120627344e282b30202199c0aa83cb0299065637a802d046a05b4455885305ee1d620b6c02d046a0acc8cd414d8106026a075c195031a2292065c937005a0264432893905520f6436e88cc806f08ec2fc816c805b00b43938037227224ea01bc02d029a19ec0cb832b0652248401688cd005a1c9c07b8183029a2a0c17d893d079a248a016c14d032e1c9c04c809f005a03ac33d832b00320ca406590531506080401b81c10f2644cc07b890711be152c11e8e3318b2074c6dc41c180321bd42638d21180e074c68341ad80aa0d4a016c02d006a00e406540eb829a027c0cb801d0032032c07589d303f60cda075c197013e032c15f81ad0f3203ac1e0418f950602640d283790496274a0a6c927130a0d441e58099130626043368727031e027c00c88eb020e2ba425a90410e2a17dc0a6808317660cbc4ae9033081a15ac0e084c71ad2415c03b8dd8865f0bb41f4414d8e4205344c3812b065d0d4604c8983130219b439388eb15d200647c080d301060f64390814d130e0cbe096840d12b907362e485711e260d4431a8119065e0dea0a2cbe9028a30820abc1cd02ad02160e68084879f073423b402d839a00b2146c1cd05190f160e683f0876307341f042bd839a0af201bc1cd006d0e760e68b1286cb07341b2429d839a0a721cac1cd15650e3e0e6896682db07340b6438b839a29a2139c1cd04e50dd60e68a4686a70734519434f839a292a02ac1cd00a90d0e0e684d4865f073423a430f839a1172075c1cd01d509e60e682788477073411d417f839a05fa184c26b06a903a628880e8807f0d0401f41ad832e2e840d68643179207ec1944101896e040216dc67307fd0b6604c800521b90b5e04c800506e9018e8668c08804f009c01182d8804f009c07a81f2804f368416b8e5d06c631240028e811a4613840318e7b143a009c599406385ae39740028e811b420eb44f8806285af0b5c16cc0051d010b5e6d083ab196a28743b9429b8312053a12cc2090c8e070a10ec01904b1075e04f81ed043a1d2c04680191765072e2a983088383261c2a58982831307b416d8171084d037622780dc82170bb440640e987ee2a7a06ed11521e502a6054841881b70e1c17340d9876e3d9a061c52f01b102161448a4a80db19a42c84045825a072c1d69142805300645fe4027804e0d0c26181d71a7a07041e28d10804f008c0748ff9004e037406d8084804f3fe40228043015a00a40cd8023004e0d546b180c30b320cbc227806d07e6344c37e8f670dce0ec2074c43b0d69009e013808584ea3cfa022c0ad074a0eb4085804501d200f40c4835d1e6a11040428dee83130eb41d2810b008a03a401e8f1d0882378c042d08304be0212085cf3d06ba3c7a022c275074a01141e740e99abe0d746aa40ad80c6327a027c8db08763fdc004800b009d018e0318c8d007a33cc12f8add1979018e13a8cf280470a6c1c883990046335c0c4836305ad008e14d839100c63c6414d839100c6008c05682751a9d02b614d83910716018c78582d908f1018e14d838b0216018c01183d11fd602b400c8c7a815b01740e080e91c3d018e011806306c6146a031c0ad00c509b6039808e80c7042c031826d06c63022136c10b00c6037401140638076018a085c29b072a0e2c79a839919da2f3c23c829b072a3d0c14d83951ace02b613a802385360e546fa829b0722376c14d838b1bde008c1b18c2280470a6c1cc8c9f0076008c031c441039a11dc085402385363424011804586ba378a011c023008a37cc21d8dfb068e104485340459bf610c406d859915ee09b46e3844f07e61bf43738045078a3612011c02300ba0e6464f803b1fee0e3c1ae84171be637ec6f1839d089e036c2cc8043117a0fcc57b826d0d1a1bf46e380630dce02b4022834f21fa361428a8a008537151c1a98ce105360c3c7918de706c631dc0e98e6886a70c3c79184811ab2379c13a8f2c861f0e2c1d08f2710ae3cb46f3800304ea35620c4c189074a2aa20c4c35319d105ae1878a5282cb06240b5407d80fa05920a4c64f02910ea62a883a8834b) (q (ReplayFast.packedGroup 6 0x4ce01a8b56824300d45ab812100360afa090c2b902be00f40998039006a0482099c3f7007204ca0cecbd903dd066e8ab9034831f33744978cd882f317c4356888282cf0064222415b820e2ba402a414584ce09941aa4133807e026a085c10b06d503363cc80cc82433e64229889f03a605e208bcf8d064a190c211401d803a3d7a08ace4d1c960e4472940e984ea30d206fc6730f0902a61d280ac811f09bc1388354810314cc161404d84d6094a01fc245000a020401f80df031e0014040819700ee0d740d2801f02b60d0410180bf04f2111c054804c810300fc040867f07fd0206002803f075245fc0c0824b0a6e01dc1ae8a9f0532006400f83cb01020b94100813317ca12646688071073e01246168f7f08ca0df41158928810301dc002803f075245fc125853703020d7454f80df0a2e007c15c8081050606dc2c9804c810300140d2801900b6056c1a088b300e230c203cc117046100fe122800515061144212846c803f00142248005011e007c263843d16b60f9400c836b0a02303200fc01f011e029a00fc629003e03a41df401f8c5213142638121000a0064100803f0abe04cc1f2808f00f206940ce849b0f36020400f814505c63ddc08a817b018a012409181b2828b001400c862907ca023c03c8302824314dc302905706bd01e65418337032e3e342628517040204cc31f851d00f206741f38a6c811f001400c83a900ee2d6c04784490876131428b80df153e28e41bb848b033a0484099c201176504861ea824d0099023e22184c680e700ec047800500e503460c983c6815f0bdc15a40559a7a33f40ea8d1680a309c4099401b8032006c15b8b568037073c0cd80190cf60144068832d036a0c0417d8fa5092209141908055069e0c4c0b3819b039e01441dd80d1015e06d4180867b065a0bec7d280df0922123424382d119ba0064122832100aa04840fd837b061e018c00d831104ba309460c8403028a308c2bd844f121506d60cd81cf19ba014433d80191f36001410589f106d503460e7819b037206d47ed81c70cf603447cd90fd0415034600c819b039e06d47ed81eb03e21da482981b90b2637a402880af064207ec1b28055061a018c077844701a1071e0d28004815f066c2b2867b14b5006e0e981e1015e006c6fa41b383a6077467e419b8cf6066c0cb832903660adc00c81cf048607ec2f18bd9202e0fe20cdc67b033606cc15b81c706b23f9c0da81ce838f06cc15b8019112e073a0d9c01916ad03160d980c505d506ce6098b0317f1030e0618bf9037a2fea031c3c900c5066e1fb8005150625c406f818f84020c320c5c6732062114431540b39cbe02cc72b418585e616e20c0c1a5202d037628c80dc82cf1da40d941578242073a04fcbe5023a027a085c09921fa042c00282d702ae059c0c084c905f60afc08f87028303060408541678132001442d82c282af042c16b815702ce4184161415781320d740858005040a43ec58590fd07c60d84614813d1fc2280466c8c9d10b60c740c5903d00e20a6c576410b86c207aa07cc4071b7d031613483088187074c0e38cf6814b0b9405288e3046e08d408540a58e5a07b410240478a7e08ea00bc017047e07e2021cc391c82345c1c68e3a803b083400e856e8063266c023846508de263a010c021030900be01087248057346c68e83911a4900961418af080430094015802f004228ec018836313e500c6015802f03b6297a017c0250042029457284d100760314018841706c63fdc1ae84ff0dee1be44a1802f08622a6c5468a6b1502055c0cd851900862a142d780c28063009401880c500422b9456a80f906ba2a0207cc02500420d74572827515aa2afa018c0c50042009454b835d173a00c41b18a2a8063133c265812309ba0762017c3ed08360742012c031004a00bc53e80c589020082017c0250dc22b92012c0c50062008424080f9004a00bc4fa40f995ca10b40c7850b0dc61c2413189f515ca10b4017818f145503160108031006603141e78102818b0314572842d00420d845408ad5152d0316572842d004200c406280a5005e063c5ee839106ce2eaa018c02b149200ac51d802b15ca00c4216818f14bd0086572802b0ec21d8c13a802104be3dbc3b2402b80562b94052875f07561de41d6877501f2110401082750ec503e63b18275020e0082015c0a501f20a145c4802b014a2b940ef8bdc850b02941b18bdd1462076c56f40f995ca133c265828506ba0d8c19c81d101f2176c23887050d0643e41cc83ad063103e65158399075a03e20e8c4d1099e0d14374834b03a22e721a5c4cf0996176c87c847114c62e5a1a2c4cf09961a1c38483ef08e2176c5e3433988360ce450f8bc703b62b3a19cc42906722894027839914310ce6214839901f10c665c8804f173103e618c80f917a10c660278bab03b62b12142c28507562e12142cae5162a00ac0ef4263899e132c54b89432365077e216818e83a30d2c0218a2a831f133c2658284814b063c0e8809b03be14e41ae851106c61344265800507ca2f943d78b6f014a11620efc1d115ca063c04d851106c6134426684cb000a0f941ae8be517661ebc4d78b6f1f960ddc1318cd1080a1f144d283451365026e04d800483a3105418c81d1156207545b041d18632077c0e88ada83bf077c18cc31900090a16142850a8633) (ReplayFast.packedGroup 6 0x2172021c3cb1182230c44c8a830ab626fc44682350449000e1f283cb0132000c43f854b00962a0c4df8031046a010c0708057118222642ad822480af08d425a809b0609010e04c800310fe152c0258a83006208d44df83cb056609dc36c871b008611bc2329041096a2432021c099000621fc2a5804b150600c4159823504ee1b5c39783e50796010c233852b028626a2021c09910fe152c0258a83006219bc01f891900ae0b0c02140578c660bfc07b804512e9010e22f835d003210ec220804280970cc44ef827c800702642f38bd9221a000c1ab854b00ae012c060846b0525000e19f910d17b2000c450801b0cf6073c27d87110d5e2bc40f881c08007179c5ec910d00ae000c14c80190796026403a88c7117e0df4259808480eb179c5ec910d00ae000c14c83cb0a962254461823521760c1202bca830101000e1a085e7221a2f6403e80e3010201f42f3834101c60a641e580030a96225411a818d0cde466436c86d70e361cbc02b8465208212d448740578a9601f41ae83e500320f2c4da855b0b0a12ec6cb8c0f0002048c6ce881719f1000e2f3835d00320264001846513da047421981cf0c1a01d4007843b00ad047604c800308ca27b403e834101c600fc08e813708820c6a09bc1370bcd047603e85e70682038c1be818d0132000c23289ed0cce0a6418f83e513620d7408e81378032036415c411d85ca1b6436786d50d6e02644f6829901ea10fc220813704f62784305860d06e611ec6fa80011bc1038e8868019032e228400d867b039e3fbc07181ac8007179c14c807d00320f2c04c89dd13aa12cc042898d00363fbc001800e810b0c147bf860f086501f608e81d503b6006412284bb00fa021400c835d187e0004622801908be10fc0344085883e0afa03ecbd900fa04740ea801903b612ec1ae8c3f000231140e79125188210ec1cc83f5017e031c7a38f6b071e138c12a407d823a075400c81db09760d7461f8001188a073c12283e51ece01f402790170a0a0eb41fa80c7010a0dd208ec24500ea073a05bc24500320afc103848101b101d6011835d07ca00fc00c80991ece081c05f80c700762ea403a8ceb09023d7c08e84ed010a0e7405b807d088d06e66cc81db188104ce09990ce82e3327440b86c6814705c4051834e836f149c4568f95036d06d60028206836700b404c84e9130a08cc21741a981ee23c2006c17b1ede00320d3c0fb227d06963f0884708de21320cec00704f1050e2ad814282db08a43f441438cd2161205bc3eb05420dd2058c3891f0100a605888fd062a1c9c05b810701ee0c5401487268163041c05b83150e4e02c448080f7005102c605b83150e4e069c33d803502da02c40d48061028604640e688f7033a1a4437883b5068e4614668414387be19ec37f82b706162362058c16d016e041c18a8727003200d40d48061005230ec0a180b082db02dc18a8727034e0bec172803507be05b446f8301120e17c4026416d806a0c54393816d034a0c044b641a5806a19b417285c082db0f7c5c387170d4606d4451894f01ee0a7c0878a42816f0c5439381a7105e1fac0d28835020e195c05b821d036620b417d816d036b0adc6ee41b3862a27f20d2c1b30bf619ec083865720a604640d48b41034a0adc4048af1233d06ce40787eb020e195c1768301043902de17c87ea805306a40144035939600d441881a9114e086c083802980c200a203dc193016d00d6453803500f60aa44c14035806a260c03dc197019608344e5835703ee0f144ab81a90356086c0838d0e806b229c01a892d137900d648189c5066a00d403d86dc806b0f9401a41a9803600b2007c00f073d069e0b281c514fd0696083865700a906761eb8f0e8217042c1b740b38166270a068c0970ab60342059c2a30165060618081ca828305045c64005807e0012075c099009203dc41b403f848a006404c803f06da06741d4809922fe0604075419d8032026401f8451019d065604c888f01ee23ca0bfc4bd147d055647f80b482770be409d4149a17212e20a0c70d204d04ee33284611ead04e67ed897a82673bb40f081d5184904860d587f6823b0dac597838080a30144715408582de021208cc0cb02a9036626981ea819b065c12140ad87b60b7a050c57f02710276056809c81372a0c5634077825e0562026c4b32141011e332863c8083164c00381a6806b0064050901f0232047406640218cc600842dd85e2803f07948174009853a1cca003c0390012007c1038035007a036401c8009003e001c01e81c2803f001404d8099003d0026003803d007200241cd821515460654514400d94ba01340e48da4800f00f40998415008200e4103820b0266048400385cb056e00d401e800d0012100409d8439033a2aec39680cf07ca2a6414b40418242001c2e58a0e800f04cc1618133007a041c02080070ca2011c09981210516174c2ea83bd07f5001e0998039000e06a41908005008e081c0f68121007a002c00480770c9605240bb817f05aa0504248873282ef05dc10c417f84460a240bf40778266001c0028039035204841918047040e0ec415e81ce808f04cc01e80390012069403b812504fe10e40d980070e5a1ed41918046836704cc1168120800f001c16141a5826600e40048099000a06a41038439034a0b64103823b0a7e1ed416141a58ece))) (q (q (ReplayFast.packedGroup 6 0xae400b80190132073c14180110312036c016c045005a00aa008c037039d000e00c80030202091402a82b90006006400881fb01a60b944df8083000a0a6400b80990162405c5e48fdb0506402c15d821705c603dc1818a15093a19c40a985f70da60c5c03e84bf016d015600180191e1a040201bccd9006d012e4e383ad0f8101160158c1503aa30ea021c00307d500fe0c3821302820bdc1cc8aaa806f0064001836c805b0784547402b803237543478e50803b001486d40178006059a008c0190006033a004c2ef0c29000e0018057144e0202001c0110006002400e803f02d1004600e803f07ca16c2004c017003a002402b803f008200ac1f28f6700220822015c017000e3ebc02b803f003a002400184c5066628e41434017803a00fc0018733002e00fc0018512802f00b400c8003027a00fc00c8057005a00dc03f8043057213bc015801d229e005a021c01d00ae00fc001804302be0c1a021c02b003200745f2805701320a3c14a8041035e07e4166817d106e03ac0a38145043900de00e803f040d00b6015803f003a453c27e80191766002402b8003005a3e0c50b8209060617fc88e8041089500b600e8057007e000c04c8107024e00b410a402b803a002402b803f143500760048057017e031c0ce802b060607ec01b84e509ea13dc301801d02d61e64022804300e20164025815f00aa03ac721404b80960166004805700560c0c0fd80bf018e00dc27b860302d6022c046800300321e541ba82cf00b20daa022c05700120c0c00c84c5002204fc14680ed0686016a01bc02b03f6015c0048303017e031c0ce8003003200dc26284c7002204fc4f38375008a1d1c0764037805607ec02b80090606010c7c280368097015c15c4037817e031c0ce8057000602642268127005a00da021c019027e279c5328375008a0da2015c043017e031c0ce80a7029602fc063819d011602340048057007e000c15c879506ea00ac0a7813f098a3e1405980f301d6075c0c4402b811a052c045805705721e541ba8299017e031c0ce8009007e000c1e5821d0056012c24e8071089604fc0778990809702fc063819d043a02340a5808b00ae0ae43ca837502560a644df8083001200fc00183cb0132012c0ca80850efa136c38a85f7116e23d42a586b91df902160d4888c809702fc063819d043a015c4df8083001200fc1e580991efe299c8a486d90d56054448d854b046a394a015c1490055010e27a84e5017e010c1c180bf018e06740048057007e000c102854503ea053c10e80eb0229010e27680bf018e0674045808d0012015c01f8003040a08bc0f88545029e06ec35c8990806f00fc00180b2805701d47bf8ae88013002402b8ac705a600261f2803f00563d9c102802b1ece002402b80030132012c040867300860ae42e58037175209fa021c2e505fe0f2c7bf8f6700ae00fc0ad80df00860212040c05700f30b0c122404b8056015c01f8019093a28547e880370c7e02040f5402b807e015c04f82c301360ae400480030796028c02581c301660c14240802b15d212fc36d883d00f1028e01f8057013e0b0c15c80030db6028c24e818b0699028e00482e507963dfc01f809b0ce6015c04c80a312fa2594479888f065e1a94385813508d626543c2802c8147002417283cb1efe00fc04d8057137e19cc820822b0e261c5438585f701462214428887b0b0204d406587851115028e1e58057137e002482087150bee1c4c385866d05ca3dfc01f809b003219cc05188dd11d204d44778785016f041c06c40a39efe03dc19780d508ca257c4b0846b211606ca04fc03f00063b2476c848100aa09d407c408580ae00fc001801907963d441bf83490412256417280551efe048c37940098012015c16d82c280f3015c0018019013202fc0638395022609cc1078045823601e2004c00901ea00645ab87228013011401f8003001201544ac84811d920c1c25f83e506fd00260228057007e000c15c82c30b9619cc06f808501360b9c04f8009070a0ee40158481038500ae01f80030055002606f86730c46113424089590011027e01f80030c6618b410e848112b2152412b409b85fe0b22042c03f008a015c16180df013230b404282ff0335021602b8099185a0b9c03e888d12c623c44c9812d095242ac35286c30e1640bc09a81e5027101f611a891712e607f44f08fdf0d4a1b0c385902f026a07947ed89b0808b01d408380450032018a022c03f00ae01f416186730bc20bfc03a8107000602640428d25130200d44b589010cde0112042c5c300ea13041d9802a80fb041c02a8075834e053202bc057007e000c00c81cf07ca091415f828900ea0dd40ae8133074e0e4400782a100fa008c0ea81e1056101f60dc802280eb073c00180191eea115202bc1970656006400184848097000c24e80b28087376480b401797ca081c22d8a77002e2c92001c003007e00640994003839e0d74001804319a200640d1809e8087000c20f807d06ba006404c804313960d0419f804b058221dc5b281cf0f56088421d81fd1599012e1ae83fd0682107c00c8197039e028c06682bf022e079a021c003083e01f400c8043039e088415f881709ad010e2a583e50086012c29580231ece00fc05b404b91922a0c448404387ca152c0218003083e0f2c18a8235058221dc18284b50bba) (ReplayFast.packedGroup 6 0xc400083b681c7000410a40298a960072007c00f005100d6007803481b7003c0c640d9801e0492069c00f043502de007817c8163003c0c440a9801e061a053c00f02910296007877c8143003c43f4049801e012204fc00f02450276007886a811b003c069408b801e23ca040c00f133101c6007899480af003c4a5404f801e0202025c00f1289011600788d0807b003c4474033801e2632013c00f1299000601d8045008600046498043197209d4642803d0882420c53840018086009c02581db074a059c1cc80450002015c1b1804f188100061d2816700020d8c1ae8c3e80030e940b38043004e0004019405786c63112025c0450732015c1d281671b3a012c1ae8d9680af013c6cc404b8086009c0008da4804f02a40138166808b010c0228cb30742059c2a3809d06c62fac0ed8c92808b0e941d6816706c60e7a021c139008500e613a80388087003c0f5836302ce1774045403b800a007201cc17b00ce00e47308005003a0eac0318cb88073019c0bd8005003a018c65c83a502ce00ce1b184ba802705cc006c2830025002e005830100320c9c005801100c60032005c0b100660014039800b0bf212fc3188326801702c401c80a7001e02c401c803b0066002c002807306de455c0218677057e06341c59170808701cc1614031801e010a011c12b04f1007600e80191895007602e8fac80370f64065400f80320b644f180b7000a008c018820b00ae0074161867d03020bec00d804507ce1314038800e8063007405b80050386000c008801b0586008e00e8023009602dc0028ec905b2015c04f80030036416400880a50061012e00280b7011a012c77240238142078c050801d000a008c0ee8e80814302dc00e8019000a282405b80050142309200ec01d1ece02dc0da40bd896a0552049c093017102de00c810b00fa07aa018c0310466056a058c00503290296262861d02de0f9a050cbe90732306a04fce4719560e6471e408d893a012c4e383971dad022e2f38134810b00141e9407b8bce45dc15c402b896a0224015815880e7001436d406f88ae03ca01fc4a9007d01660028f7c80af001458540558d9a016a026c3d90099014e0c18a6e808b081c851858c8057058403d401b800a216a001c01b000a006401580030216082a015c005000601cc1054003800600ac114801103fe0bec08f82bf017900ae0018011058602f400883ae80070044001802b0199000e113804500060bec17f80368007004400d8227008a014c15782e500aa000c0c08675022e02c4090823d1de61aec3628fb5028a2bc40e740558022006c113804500a601540c082c3081e0544231818480ab0044001405380b2060405b4045844e0154008804500b20bec05f805301c611940754053817e060c07b811d0c1205d48aa811f01090116113805505ca011402980f70306119c05082fb022a12f40bc4053818e118c065404580a6011417d81070d3a047c060405388de014c17d818480a70154304818301ee11bc172811b00a605e202ac01b0202089c0b682fb0202089c0b6818100aa0044045809f0d3a023404c8467023e015a00dc01b00220574015822b029500ae067846f01e5006e008815d046e2ae2008c2d70022006c0a1401180de00148868bd9005619cc51e821f03e20042015c02b01b20014200402b81b2001416b80a50bce018c00c802a81b301bc00c836b06de179c15b8cdd2132036a03ec06300e501be2f38109056e0b5c0a4801900de04c40e7852701b2073c16b817100f904c62f38109056e0b5c03781490b6e01f2084c01b021101f6232807c81b70b5c0214013848e09240098a2e80fb04c403e823501b504c611982371319011603f822910c100ae02281e1005501b6157852b00da18ec2d9406f8316057c2054063803207ec09c816b00c612ec037819706d501be0e78005026604f40a38131004601bc0f081d502ae0a0c1308c10832f00640b581cf1f260cea09cc1971b4a05ac0cb8cf9027204f40e7826109d6363a0cbc16b003201a40ed81f28007000c0d24195800609b20b6c00302d904c600181308053000c0144121800604820c6c0030745004600882ca80e7000c03940538006014a052c003014906160018184804f000c013418b800610d20bac00302e9059600181648143000c0504189800609020c3c00309f105f6001842a82d7000c8bc4169800607120afc00313f5032600180c882bb000c424415b800617920a9c0030cad0546001819e829b000c4f5414b80061d420a4c0031211051e00189f0828b000c420414380061cb20a0c003055504f600190fc8273000c5094135800642d2095c0030331049e00187d48247000c3ee411d8006205208dc0031025045e001880c822b000c408410780061f3a080c0030fc503e600187f481eb000c40240f380061ffa077c0030fa503b600187e081d7000c42240e3800620ea070c0031031036e001883881a7000c41040cf80061f2a066c0031005032e00187da818f000c3eb40c180061f3205fc0030fbd02de001884c8163000c40340a380061fa204fc0030fcd026600187c8811b000c3f2408b80061fc2042c00310150206001880080ff000c3e8407d8006206a02dc003103d0166001882280af000c3f6405580061fca01bc0031049005e00187d8802b000c40e4011802a000e001824500aa)) (q (ReplayFast.packedGroup 6 0x19c07f80fb05ca217c257884e800b009401089050a56034a000c1cf000a002c00c8001003a0dbc1b58cdd0e523e4c41480150796018c01680db037d001600c80050002081c1b7836b21f6004a000c07d000a0074000800d0226005c1b19080803b01e400e8bd9000e009c00c81cf06d63f8c0c780e7036e008a00ec13700f1006e00d802514aa007400f859908360372013c10900f1005e1638017074a2be2001c20d000500260bb80088027004c39f402580263682010c01319f1007e0098da4803b004c6cb401b8026367200bc7910027005c009801903a6075412740178026006452a81db0f1a004e00c81eb0036005c0098043001b000c829800d039d006e122801b0571004e00981ce802f091400b801d0032023c3478066803b03942f580d8802f010400b401b8506073a00bc01b00c6005a00dc017003600740e98013003d0076002801d00720ab200fc01900d206f407480c28037006c0e9850e80370064602827518e9005e00c80c503a605ea009c005002500568298009802a000c00480170216006c013801f129206c446a401b803602742a580050006007200dc003000a002403080290006012c33283db005e011200bc021128e0084004805710da018400181b111a5002600b80f302d200840668015021603d4079804f00060f642a58771134212cc004863b0c721c5c02686bd114203e408782a5003500860158021002e11bc03740218006000401580210bb2005420e801d0a96007c012830100de09640058ad68057176401581ff22ee0afc122402b805614ac001803108de0f6400b80d110c500c643480f3052224c2015c09d08de012a012c0150cee20fc07e85fb004a073a010c04f00c2027200fc0f500c221ba00ac015054e007c010804b07b600540018a9d008900860018005003a152c01080150006007c05b816700560acc437402b929202dc002801d060a0eb402e4021803e0f7400a800500060a9c01088cf09560c1408c849d0075008600a801f032219bc00182a7063e1b6434b83dd153a01bc05a401f802a013c079810107b2102200dc25b0501005600a8035112a00ac00d801f0326029403c80110162019401880470e321a5402f803700c211947ad80b9131200cc3d38083010e008404880950a9602b44948371007d00de03c8011002a00d444a8005005200f201ac01b00f201ec018c0b10062059a015c0790022005400d801f0162029458f802b0276022401b402b8326029458f84db011623d42a58f870ee2232c31c8fbf05ca2ca40a7401f803e005600d8079000a01cc01580a305fe045c0968035002a02c4046866d00e60b9406a80f7002d00d6046866d00e60b9406f80b101d60382015c079003600440028049005601c406f803508d600f2015c005005623bc06f88eb08d62142015c3df0cda01cc172802a809301e400d8011016226fc03982e505fe0124045812f09460224354806100790126336807305ca0214818849d1f3a1c4c7c386c30de20d6c03b88dd119623a47da8571147a235a01bcf5b1125008686987130e1617bc1c983ab08fe409419e806b0842104a00fc037011a007c03c401b848a223414c805b003625ec04b80c911e2053404080790022018407b81a1057207a434983470d4616dc09481111315006e478808100b601e40088021133a0bd400d402185ba016c4468061048a0ae4478807900e60bfc4b19177010a262c02a81110041006e33183dd0a9612f400d403f8ae200147b1863501520d84078403b8016038a017c193017900863508052803f004401d401b82fe1cd43a7901a802f005c04f80cb07b2059a00bc03f0042012403f803101320594017809f0196058c38986c30036005c84481071fb60ba400f4049813e032c1ec809902ca00bc0678049020900860108059017d008601080ed01320594017809f0196058c38a85f70e261c2c002801b002e01cc04d82e5020e11cc4d64059807e01fc04c809f01960f642ec811a807f0084076810b017e032c018809902ca00bc04f81630e261b0c00d8017007e041c1768fb508c6016201fc02101da001417e4021813e032c1ec8099000a00bc00d86090a9600fc26282f117aa041c8298093004100fe04f854b005e006c00b809900fe0bdc01f9023009202ac077402f8036005c04c84a30195008600d80170bde05a404f866d01321b0423e871307da00bc03680bf002219ec8a8858300424272036c5bf0b7a030408680c680b303048bb80c68037027c00d80cb013e016407680a701322e1c38b87130e321d04358872f015e412c083813f0c0a0bec17081e5000602cc03680c1114202fa059c09f019e157400181ab042102be04c807f009202ba02cc09f01960f6402c8127022a042c0594115813e032c1ec8059024e029c04c807f009202cc08a83c2816711a405f40a7814e03b4059810701320594065809f07b212d40b180590e2a25a409340598196001404c80df00b201fc08dc1410db9029e05380ca815715c4055809f0cc602647ed903303ca181c08340a7813e0f6404c80a7015e046c03f40a78236029c03f411b8132414c8258106814f0c5405340938aba033a02fc05f012501662fc84bf00b10456172807282170c04039403b8a9600ea084c011000103ae07f82c4816704fc206405d879608e402e849d000a03ac00080b281d7) (ReplayFast.packedGroup 2 0xc800100060074450867b221a164c1a981ce800707ac000801d000e040c07381cf04420afc14580d7008212ec050815b046e014400d832104a21ca4004819c80030914005800300ce000400e82fb0009002e00580110175002e00e80150002001601080050216003c03a80d302a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24049 : (runProg 6 (evenMask 217) (s24049,get4 s24049 0) p24049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h108 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1122 86),Z5970,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2116,Z6736,Z2116,Z2116⟩,⟨(R u127 Z3164 127),(R Z7308 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z244,(R Z4999 u76 76),Z244,Z244⟩,⟨Z1364,Z6135,Z1364,Z1364⟩,⟨Z2326,(R (R Z6882 u116 116) u122 122),Z2326,Z2326⟩,⟨Z3317,(R (R Z7564 u88 88) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z481,(R (R Z5174 u78 78) u112 112),Z481,Z481⟩,⟨(R u86 Z1541 86),(R Z6284 u116 116),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2542 49),(R Z7043 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3704,Z7741,Z3704,Z3704⟩⟩,⟨⟨Z758,(R Z5734 u112 112),Z758,Z758⟩,⟨(R Z1920 u102 102),Z6556,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2880,(R Z7182 u82 82),Z2880,Z2880⟩,(R (R Z4175 u78 78) u112 112)⟩⟩,⟨⟨⟨Z35,Z4856,Z35,Z35⟩,⟨(R Z1179 u88 88),Z6008,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R Z6760 u82 82),Z2144,Z2144⟩,⟨Z3212,(R Z7385 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z335 79),(R Z5036 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1398 26),(R Z6172 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2351,(R Z6915 u82 82),Z2351,Z2351⟩,⟨Z3433,Z7605,Z3433,Z3433⟩⟩,⟨⟨(R Z562 u76 76),Z5436,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1644,(R Z6387 u88 88),Z1644,Z1644⟩,⟨(R u113 Z2633 113),(R Z7091 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3765,Z7799,Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5751,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1938 38),(R Z6600 u122 122),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2935,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2935,Z2935⟩,Z4486⟩⟩,⟨⟨⟨Z88,Z4896,Z88,Z88⟩,⟨Z1274,(R Z6048 u88 88),Z1274,Z1274⟩,⟨Z2180,(R Z6798 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3249 127),(R Z7506 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z386,(R (R Z5052 u76 76) u112 112),Z386,Z386⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6200 u82 82),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),Z6972,(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3579,Z7639,Z3579,Z3579⟩⟩,⟨⟨(R Z669 u78 78),Z5497,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u100 Z1753 100),Z6416,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2743 113),Z7118,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3860,(R Z7849 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u20 Z973 20),Z5842,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2024,(R Z6652 u122 122),Z2024,Z2024⟩,⟨(R u63 Z3031 63),(R Z7230 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4686⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4955 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u26 Z1298 26),(R Z6092 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2246 44),Z6822,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3265 63),(R (R Z7530 u88 88) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5134 u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R Z6228 u82 82),Z1497,Z1497⟩,⟨(R u49 Z2524 49),(R Z7013 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R Z7677 u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z732 15),Z5658,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1851 100),(R Z6483 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2834 127),(R Z7157 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4034 u112 112)⟩,⟨⟨(R u20 Z989 20),(R Z5863 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2055 u36 36),(R (R Z6706 u116 116) u122 122),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3093,(R Z7261 u82 82),Z3093,Z3093⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5978,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2125,(R Z6745 u116 116),Z2125,Z2125⟩,⟨Z3177,(R Z7313 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u38 Z262 38),(R Z5006 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1375,Z6143,Z1375,Z1375⟩,⟨Z2330,Z6891,Z2330,Z2330⟩,⟨Z3327,(R Z7577 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5179 u78 78) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6300,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3729,(R Z7747 u122 122),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z762 15),Z5738,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1926 38),Z6563,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2899,(R (R Z7187 u82 82) u122 122),Z2899,Z2899⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1188 20),(R Z6018 u116 116),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u44 Z2148 44),(R Z6765 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3223,(R Z7489 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z344 79),(R Z5040 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1406 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u38 Z2357 38),(R Z6946 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3455,Z7614,Z3455,Z3455⟩⟩,⟨⟨Z586,Z5458,Z586,Z586⟩,⟨(R Z1656 u88 88),(R (R Z6392 u88 88) u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2645 u116 116),Z7096,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3774,Z7813,Z3774,Z3774⟩⟩,⟨⟨Z917,(R Z5824 u112 112),Z917,Z917⟩,⟨(R u38 Z1942 38),(R Z6618 u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2956 113),(R Z7216 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4901,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1283 u90 90),Z6063,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6803 u88 88) u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3253 127),(R (R Z7511 u88 88) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z397,(R Z5056 u76 76),Z397,Z397⟩,⟨Z1470,(R Z6207 u82 82),Z1470,Z1470⟩,⟨Z2401,Z6982,Z2401,Z2401⟩,⟨Z3594,Z7644,Z3594,Z3594⟩⟩,⟨⟨Z691,(R Z5505 u112 112),Z691,Z691⟩,⟨(R Z1786 u36 36),Z6428,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,Z7129,Z2755,Z2755⟩,Z3873⟩,⟨⟨(R u20 Z977 20),(R Z5849 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2029,(R Z6664 u116 116),Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R Z7236 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4962 u76 76) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u26 Z1302 26),(R Z6102 u82 82),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 Z2254 44),(R Z6828 u122 122),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3269 63),(R (R Z7543 u88 88) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5140 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z6236,Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z7019 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3647,(R Z7687 u122 122),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z743 79),Z5684,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6503,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u127 Z2846 127),Z7168,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4094 u76 76)⟩,⟨⟨Z1038,Z5868,Z1038,Z1038⟩,⟨(R u100 Z2075 100),(R Z6714 u82 82),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7270 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4757 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,Z5992,Z1151,Z1151⟩,⟨Z2133,(R Z6751 u82 82),Z2133,Z2133⟩,⟨Z3196,(R Z7331 u122 122),Z3196,Z3196⟩⟩,⟨⟨Z300,(R Z5010 u76 76),Z300,Z300⟩,⟨Z1389,Z6155,Z1389,Z1389⟩,⟨Z2341,(R Z6901 u82 82),Z2341,Z2341⟩,⟨Z3392,Z7584,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5183 u78 78) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6359 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R Z7065 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3756,(R Z7763 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z766 15),Z5742,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1930 38),Z6571,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2909 u88 88),(R (R Z7203 u82 82) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1192,Z6023,Z1192,Z1192⟩,⟨(R u44 Z2152 44),Z6775,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3227,(R (R Z7498 u88 88) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z369,(R Z5044 u76 76),Z369,Z369⟩,⟨(R u26 Z1410 26),(R Z6187 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2361,(R Z6952 u88 88),Z2361,Z2361⟩,⟨Z3536,(R Z7620 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z630 15),(R Z5484 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6399 u88 88) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z7105,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3829,Z7819,Z3829,Z3829⟩⟩,⟨⟨Z963,(R Z5832 u112 112),Z963,Z963⟩,⟨Z1977,Z6624,Z1977,Z1977⟩,⟨Z2977,(R Z7220 u82 82),Z2977,Z2977⟩,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4910 u76 76) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1289 26),Z6071,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z5099 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1480,(R Z6212 u82 82),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6993,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3614,Z7650,Z3614,Z3614⟩⟩,⟨⟨Z695,Z5605,Z695,Z695⟩,⟨(R u100 Z1796 100),Z6452,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2792 86),Z7135,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3879⟩,⟨⟨(R u20 Z981 20),Z5855,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u38 Z2034 38),(R Z6691 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3061 127),(R Z7241 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4980 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1306 26),(R Z6114 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6845 u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3274 63),(R Z7548 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5144 u78 78) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z6255,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z7034 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3680,(R Z7696 u122 122),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z748 79),Z5695,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z6532 u122 122),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z7173 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u86 Z1053 86),(R Z5887 u82 82),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2105,Z6721,Z2105,Z2105⟩,⟨(R u63 Z3128 63),(R (R Z7277 u82 82) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4852,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z5999,Z1167,Z1167⟩,⟨(R u44 Z2138 44),(R Z6755 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3200,(R Z7350 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5032 u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z6160 u116 116),Z1394,Z1394⟩,⟨Z2345,(R Z6906 u82 82),Z2345,Z2345⟩,⟨Z3399,Z7598,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5188 u78 78) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1628,(R Z6368 u88 88),Z1628,Z1628⟩,⟨(R u49 Z2597 49),(R Z7084 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3761,(R (R Z7767 u116 116) u122 122),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5747 u112 112),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u38 Z1934 38),Z6587,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4891,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1202,(R Z6034 u82 82),Z1202,Z1202⟩,⟨Z2156,(R Z6794 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3238 63),(R Z7502 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z378,(R Z5048 u76 76),Z378,Z378⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6194 u82 82),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u38 Z2365 38),(R (R Z6958 u88 88) u122 122),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3572,(R (R Z7631 u116 116) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z657 79),Z5491,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6408,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z7111,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3841,(R Z7829 u122 122),Z3841,Z3841⟩⟩,⟨⟨(R Z967 u84 84),Z5838,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2006,(R Z6642 u116 116),Z2006,Z2006⟩,⟨Z2986,(R Z7225 u82 82),Z2986,Z2986⟩,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1294 26),Z6080,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2240 u108 108),Z6816,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7524 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5120 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,(R (R Z6222 u82 82) u116 116),Z1492,Z1492⟩,⟨(R u44 Z2465 44),Z6999,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3618,(R Z7666 u122 122),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z727 15),(R Z5643 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),Z6464,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,(R Z7149 u116 116),Z2806,Z2806⟩,Z3990⟩,⟨⟨(R u20 Z985 20),(R Z5859 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z2044 38),(R Z6700 u122 122),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3071,(R Z7249 u82 82),Z3071,Z3071⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4990 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1311 26),Z6124,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2300,Z6861,Z2300,Z2300⟩,⟨(R u127 Z3295 127),(R (R Z7556 u88 88) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z472,(R (R Z5168 u78 78) u112 112),Z472,Z472⟩,⟨(R u26 Z1519 26),Z6268,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2537 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3690,(R Z7717 u122 122),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z752 79),Z5707,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,Z6543,Z1912,Z1912⟩,⟨Z2871,(R Z7177 u82 82),Z2871,Z2871⟩,(R Z4130 u78 78)⟩,⟨⟨Z1075,(R Z5962 u82 82),Z1075,Z1075⟩,⟨Z2110,(R Z6731 u82 82),Z2110,Z2110⟩,⟨(R u127 Z3153 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5974 u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2119,Z6737,Z2119,Z2119⟩,⟨(R u127 Z3165 127),(R Z7309 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z247,(R Z5000 u76 76),Z247,Z247⟩,⟨Z1369,Z6136,Z1369,Z1369⟩,⟨Z2327,(R Z6884 u82 82),Z2327,Z2327⟩,⟨Z3318,(R (R (R Z7565 u88 88) u116 116) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5175 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1549 u78 78) u90 90),Z6288,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7045 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3706,Z7744,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z759 15),Z5735,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R Z6558 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2883,(R Z7184 u82 82),Z2883,Z2883⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4857,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1180 u88 88),Z6014,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,(R (R Z6761 u82 82) u116 116),Z2145,Z2145⟩,⟨Z3213,(R Z7392 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z340 79),(R Z5037 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1399 20),(R Z6174 u82 82),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2352,(R (R Z6916 u82 82) u122 122),Z2352,Z2352⟩,⟨Z3434,(R Z7609 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u44 Z580 44),Z5447,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1645,(R Z6388 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2634 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3767,(R Z7800 u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5818,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1939 38),Z6604,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2952 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4898 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1277,Z6051,Z1277,Z1277⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6799 u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3250 127),(R Z7508 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z390,(R (R Z5053 u76 76) u112 112),Z390,Z390⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6202 u82 82),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2397 u78 78) u112 112),Z6974,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3589,(R Z7640 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z688,(R Z5499 u112 112),Z688,Z688⟩,⟨(R u100 Z1754 100),Z6420,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2744 113),Z7121,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3861,(R (R Z7850 u116 116) u122 122),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z974 20),(R Z5843 u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2025,Z6659,Z2025,Z2025⟩,⟨(R u63 Z3036 63),(R Z7231 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4958 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u26 Z1299 26),Z6095,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2248 44),Z6825,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3266 63),(R Z7532 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5135 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R (R Z6230 u82 82) u122 122),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z7014,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3637,(R Z7682 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z734 15),(R Z5659 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1857 100),Z6488,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2837 127),(R Z7160 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4038⟩,⟨⟨(R u20 Z990 20),(R Z5864 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z2062 100),(R (R Z6707 u116 116) u122 122),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7262 u82 82) u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R Z4753 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4836,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5980,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2128,(R Z6747 u122 122),Z2128,Z2128⟩,⟨Z3182,(R (R Z7317 u88 88) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u86 Z276 86),(R Z5007 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1376,Z6144,Z1376,Z1376⟩,⟨Z2331,Z6893,Z2331,Z2331⟩,⟨Z3345,Z7578,Z3345,Z3345⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5180 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6302,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7051 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3733,(R Z7751 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z763 15),(R Z5739 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1927 38),Z6564,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2906 u116 116),(R Z7191 u82 82),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1189 20),(R Z6019 u116 116),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u44 Z2149 44),Z6766,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3224 u122 122),(R Z7490 u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5041 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1407 26),(R Z6182 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2358,(R Z6947 u88 88),Z2358,Z2358⟩,⟨Z3456,(R Z7615 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z618,(R Z5460 u112 112),Z618,Z618⟩,⟨(R Z1657 u88 88),(R Z6395 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u20 Z2665 20),Z7097,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3793,(R Z7815 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u20 Z922 20),Z5825,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1943 38),(R Z6619 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2958 113),(R Z7217 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4902,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1285 u90 90),Z6064,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2187 u122 122),(R Z6804 u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3254 127),(R Z7512 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5091 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1471,(R Z6208 u82 82),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6984,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3595,Z7646,Z3595,Z3595⟩⟩,⟨⟨Z692,Z5506,Z692,Z692⟩,⟨(R Z1787 u36 36),(R Z6438 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2767 38),Z7131,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3874⟩,⟨⟨(R u20 Z978 20),Z5850,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2030,Z6667,Z2030,Z2030⟩,⟨(R u127 Z3051 127),(R (R Z7237 u82 82) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4963 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1303 26),(R Z6103 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 Z2255 44),Z6835,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3270 63),(R Z7544 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5141 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,Z6242,Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z7020,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3649,Z7689,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z744 79),(R Z5689 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6507,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R Z7169 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4095 u76 76)⟩,⟨⟨(R Z1046 u22 22),(R Z5869 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6717 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7271 u82 82) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4845 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,Z5994,Z1153,Z1153⟩,⟨Z2134,(R Z6752 u82 82),Z2134,Z2134⟩,⟨Z3197,Z7332,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z305 15),(R Z5011 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1390,Z6156,Z1390,Z1390⟩,⟨Z2342,(R (R Z6903 u82 82) u88 88),Z2342,Z2342⟩,⟨Z3394,(R Z7587 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z524 15),(R Z5184 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z7079 u116 116),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3758,Z7764,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z767 15),(R Z5743 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),Z6572,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7204 u82 82) u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4887,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1199 20),Z6024,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2153,(R Z6776 u116 116),Z2153,Z2153⟩,⟨(R Z3228 u122 122),(R Z7499 u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z375,(R Z5045 u76 76),Z375,Z375⟩,⟨(R u20 Z1411 20),(R Z6188 u82 82),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u38 Z2362 38),(R Z6955 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3540,(R Z7622 u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z632 15),Z5485,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6400 u88 88) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7106 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3830,(R Z7822 u122 122),Z3830,Z3830⟩⟩,⟨⟨(R Z964 u84 84),(R Z5833 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2001,(R Z6628 u122 122),Z2001,Z2001⟩,⟨(R u26 Z2978 26),(R Z7221 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4914 u76 76) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1290 26),Z6072,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2236 u108 108),Z6812,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7520 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z5100 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1482,(R Z6218 u82 82),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3615,(R Z7651 u122 122),Z3615,Z3615⟩⟩,⟨⟨Z696,Z5606,Z696,Z696⟩,⟨(R u100 Z1797 100),Z6456,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u86 Z2794 86),(R Z7136 u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3880⟩,⟨⟨(R u20 Z982 20),Z5856,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2038,(R Z6692 u116 116),Z2038,Z2038⟩,⟨(R u127 Z3062 127),(R Z7244 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4984 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1307 26),(R Z6116 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6846,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3291 127),(R (R Z7549 u88 88) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z455,(R Z5145 u78 78),Z455,Z455⟩,⟨(R u26 Z1512 26),Z6256,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2533 113),(R (R Z7035 u116 116) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3682,Z7708,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z749 79),(R Z5702 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),Z6535,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2855,(R (R Z7174 u82 82) u88 88),Z2855,Z2855⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u86 Z1057 86),Z5955,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2107,Z6723,Z2107,Z2107⟩,⟨(R u63 Z3140 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4853,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1168,Z6004,Z1168,Z1168⟩,⟨(R u44 Z2139 44),(R Z6756 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3201,(R Z7359 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z328 79),(R Z5033 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1395 26),Z6163,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,(R Z6907 u82 82),Z2347,Z2347⟩,⟨Z3412,Z7599,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5189 u78 78) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R Z6371 u88 88),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z7085 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3762,(R Z7768 u122 122),Z3762,Z3762⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5748 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1935 38),Z6588,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2921 49),(R (R Z7208 u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4892,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z6035 u82 82),Z1235,Z1235⟩,⟨Z2167,(R Z6795 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3241 63),(R Z7503 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z379,(R Z5049 u76 76),Z379,Z379⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6195 u82 82),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u38 Z2366 38),Z6960,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3574,(R Z7632 u122 122),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z658 79),Z5492,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z7114,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3842,(R Z7830 u116 116),Z3842,Z3842⟩⟩,⟨⟨Z969,(R Z5839 u112 112),Z969,Z969⟩,⟨Z2007,(R Z6644 u116 116),Z2007,Z2007⟩,⟨Z3018,(R (R Z7226 u82 82) u122 122),Z3018,Z3018⟩,Z4662⟩⟩,⟨⟨⟨Z139,(R (R Z4918 u76 76) u78 78),Z139,Z139⟩,⟨(R u26 Z1295 26),Z6087,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2241,(R Z6817 u122 122),Z2241,Z2241⟩,⟨(R u127 Z3262 127),(R Z7527 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5123 u78 78) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R (R Z6223 u82 82) u116 116),Z1494,Z1494⟩,⟨Z2478,(R Z7000 u122 122),Z2478,Z2478⟩,⟨Z3619,(R Z7670 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z728 15),Z5650,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z6470,Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z7150,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3998⟩,⟨⟨(R u20 Z986 20),Z5860,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z2045 38),(R Z6702 u116 116),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u44 Z3085 44),(R (R Z7254 u82 82) u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4991 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1314 26),Z6128,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2316,(R Z6866 u116 116),Z2316,Z2316⟩,⟨(R u127 Z3297 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z5169 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u86 Z1528 86),Z6272,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2538 113),(R Z7040 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3697,(R Z7727 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z754 79),(R Z5728 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,Z6547,Z1917,Z1917⟩,⟨Z2872,(R Z7178 u82 82),Z2872,Z2872⟩,(R Z4138 u78 78)⟩,⟨⟨(R u86 Z1110 86),(R Z5963 u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2112,Z6732,Z2112,Z2112⟩,⟨(R u127 Z3154 127),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4812,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5975 u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2121,Z6738,Z2121,Z2121⟩,⟨(R u127 Z3166 127),(R Z7310 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z249,(R Z5004 u76 76),Z249,Z249⟩,⟨Z1370,Z6139,Z1370,Z1370⟩,⟨Z2328,(R Z6887 u88 88),Z2328,Z2328⟩,⟨Z3320,(R (R Z7566 u88 88) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5176 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6290 u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z7046 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3725,(R Z7745 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z760 15),Z5736,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R Z6559 u116 116),Z1923,Z1923⟩,⟨Z2884,(R (R Z7185 u82 82) u116 116),Z2884,Z2884⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,Z6015,Z1181,Z1181⟩,⟨Z2146,(R Z6762 u82 82),Z2146,Z2146⟩,⟨Z3217,(R Z7395 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5038 u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1402 20),(R Z6176 u82 82),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2353 38),(R Z6918 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3451,(R Z7611 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u44 Z581 44),Z5456,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1653 u88 88),(R (R Z6390 u88 88) u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2635 113),(R Z7093 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3771,Z7801,Z3771,Z3771⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5819 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1940 38),Z6608,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z7214 u82 82) u88 88) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4899 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1280,Z6056,Z1280,Z1280⟩,⟨(R Z2184 u108 108),(R Z6800 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3251 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z392,(R Z5054 u76 76),Z392,Z392⟩,⟨Z1452,(R Z6203 u82 82),Z1452,Z1452⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),Z6978,(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z5503 u112 112),Z689,Z689⟩,⟨(R Z1763 u102 102),Z6423,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2745 113),(R Z7125 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3866⟩,⟨⟨(R u20 Z975 20),(R Z5847 u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2027,Z6660,Z2027,Z2027⟩,⟨(R u127 Z3045 127),(R Z7234 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4959 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u26 Z1300 26),Z6096,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2249 44),(R Z6826 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3267 63),(R Z7539 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5136 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z6231 u82 82) u122 122),Z1500,Z1500⟩,⟨(R u113 Z2526 113),(R Z7015 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3642,Z7683,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z735 15),Z5660,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6490 u122 122),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),(R Z7162 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1023,(R Z5865 u112 112),Z1023,Z1023⟩,⟨(R u100 Z2063 100),(R (R Z6708 u116 116) u122 122),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7265 u82 82),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4755 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4838,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨Z2130,(R Z6748 u82 82),Z2130,Z2130⟩,⟨Z3194,(R (R Z7319 u88 88) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z5008 u76 76) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1381,Z6147,Z1381,Z1381⟩,⟨Z2338,(R Z6898 u116 116),Z2338,Z2338⟩,⟨Z3351,Z7580,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5181 u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z7052 u82 82) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3735,Z7752,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z764 15),Z5740,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1928 38),(R Z6566 u122 122),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7199 u82 82) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,(R Z6020 u116 116),Z1190,Z1190⟩,⟨(R u44 Z2150 44),Z6767,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3225 u122 122),(R Z7491 u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z353,(R Z5042 u76 76),Z353,Z353⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z6184 u82 82),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R u38 Z2359 38),(R Z6949 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3458,(R Z7617 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z5461,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6396 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z7100,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3794,(R (R Z7816 u116 116) u122 122),Z3794,Z3794⟩⟩,⟨⟨Z960,Z5826,Z960,Z960⟩,⟨(R u38 Z1944 38),(R Z6620 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2961 u122 122),(R Z7218 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4630⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4903,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),Z6067,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6805 u88 88) u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3255 127),(R Z7514 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z401,(R Z5095 u78 78),Z401,Z401⟩,⟨Z1478,(R Z6210 u82 82),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3596,Z7648,Z3596,Z3596⟩⟩,⟨⟨Z693,Z5507,Z693,Z693⟩,⟨(R Z1788 u36 36),Z6444,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2783 86),Z7133,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3875⟩,⟨⟨(R u20 Z979 20),Z5851,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u38 Z2032 38),(R Z6672 u122 122),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3056 127),(R Z7238 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4964 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1304 26),(R Z6104 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 Z2258 44),(R Z6836 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3272 63),(R (R Z7545 u88 88) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5142 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1506 26),Z6244,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),(R Z7031 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3651,Z7693,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z745 79),Z5692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6511,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R (R Z7171 u116 116) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4096 u76 76)⟩,⟨⟨(R u86 Z1051 86),(R Z5870 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨Z3124,(R Z7274 u82 82),Z3124,Z3124⟩,(R Z4762 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z5996,Z1154,Z1154⟩,⟨Z2135,(R Z6753 u82 82),Z2135,Z2135⟩,⟨Z3198,Z7336,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z308 15),(R Z5029 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,(R Z6158 u116 116),Z1392,Z1392⟩,⟨Z2343,(R Z6904 u82 82),Z2343,Z2343⟩,⟨Z3395,(R Z7594 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z529 15),(R Z5186 u78 78),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1606,(R Z6363 u88 88),Z1606,Z1606⟩,⟨Z2594,(R Z7082 u88 88),Z2594,Z2594⟩,⟨Z3759,(R Z7765 u122 122),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z768 15),Z5744,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1932 38),Z6576,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7205 u82 82) u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1200 20),(R Z6028 u122 122),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2154,(R Z6778 u122 122),Z2154,Z2154⟩,⟨(R Z3229 u122 122),(R (R Z7500 u88 88) u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z376,(R Z5046 u76 76),Z376,Z376⟩,⟨(R u20 Z1412 20),(R Z6190 u82 82),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u38 Z2363 38),(R (R Z6956 u88 88) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3563,(R Z7627 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z634 15),Z5488,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6402,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z7107,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3831,(R Z7827 u116 116),Z3831,Z3831⟩⟩,⟨⟨(R Z965 u84 84),(R Z5834 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2002,Z6632,Z2002,Z2002⟩,⟨(R u26 Z2981 26),(R Z7223 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4915 u76 76) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1292 26),Z6075,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2237 u108 108),Z6814,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7521 u88 88) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z5101 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1483,(R Z6219 u82 82),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6997,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩,⟨⟨Z697,Z5607,Z697,Z697⟩,⟨(R u100 Z1798 100),Z6458,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2797 86),(R Z7142 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3881⟩,⟨⟨(R u20 Z983 20),(R Z5857 u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2039,Z6693,Z2039,Z2039⟩,⟨(R u127 Z3063 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4988 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1308 26),Z6120,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6847 u122 122),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3292 127),(R Z7550 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z459,(R Z5147 u78 78),Z459,Z459⟩,⟨(R u26 Z1513 26),Z6260,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2534 113),(R Z7036 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3686,Z7710,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z750 79),(R Z5703 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z6539,Z1886,Z1886⟩,⟨Z2859,(R Z7175 u82 82),Z2859,Z2859⟩,(R Z4110 u76 76)⟩,⟨⟨(R u86 Z1058 86),Z5959,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2108,(R Z6728 u116 116),Z2108,Z2108⟩,⟨(R u127 Z3151 127),(R (R Z7287 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1176 u88 88),Z6006,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2140 44),(R Z6757 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3203,(R Z7374 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z331 79),(R Z5034 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z6168 u122 122),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2348,(R Z6909 u82 82),Z2348,Z2348⟩,⟨Z3413,Z7601,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z556 79),(R Z5191 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1630,(R Z6372 u88 88),Z1630,Z1630⟩,⟨(R u49 Z2610 49),(R Z7087 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3763,(R Z7791 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5749 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1936 38),(R Z6591 u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2929 49),(R (R Z7209 u82 82) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4894 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1236 26),(R Z6036 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2169,(R Z6796 u88 88),Z2169,Z2169⟩,⟨(R u63 Z3247 63),(R Z7504 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z380,(R Z5050 u76 76),Z380,Z380⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6196 u82 82),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u38 Z2368 38),(R Z6968 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3575,Z7635,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z659 79),Z5493,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),Z6412,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),(R Z7115 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3847,(R (R Z7831 u116 116) u122 122),Z3847,Z3847⟩⟩,⟨⟨(R u20 Z971 20),Z5840,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2015,Z6647,Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z7227 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4668⟩⟩,⟨⟨⟨Z141,(R (R Z4919 u76 76) u78 78),Z141,Z141⟩,⟨(R u26 Z1296 26),(R Z6090 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2243 44),Z6818,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3263 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5127 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1495,(R Z6226 u82 82),Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z7009,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3620,Z7671,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z730 15),Z5656,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1845 100),Z6472,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2815 63),Z7154,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4002⟩,⟨⟨(R u20 Z987 20),Z5861,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u38 Z2046 38),(R Z6703 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u44 Z3087 44),(R Z7255 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4995 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1362,Z6131,Z1362,Z1362⟩,⟨Z2318,(R Z6878 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3299 127),(R Z7562 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z5172 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1530,Z6280,Z1530,Z1530⟩,⟨(R u113 Z2540 113),(R Z7041 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3699,Z7728,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z755 79),Z5729,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),Z6548,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2875,(R Z7180 u82 82),Z2875,Z2875⟩,(R Z4142 u78 78)⟩,⟨⟨(R u86 Z1111 86),(R Z5964 u82 82),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2113,(R Z6734 u88 88),Z2113,Z2113⟩,⟨(R u127 Z3162 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5976 u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2122,Z6744,Z2122,Z2122⟩,⟨Z3175,(R Z7312 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u38 Z260 38),(R Z5005 u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1371,Z6140,Z1371,Z1371⟩,⟨Z2329,Z6889,Z2329,Z2329⟩,⟨Z3324,Z7567,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5177 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6292 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z7049 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3726,Z7746,Z3726,Z3726⟩⟩,⟨⟨(R u15 Z761 15),Z5737,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1925 38),(R Z6560 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2888,(R Z7186 u82 82),Z2888,Z2888⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4879 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1187 20),Z6016,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u44 Z2147 44),(R (R Z6763 u82 82) u122 122),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3218,(R (R Z7396 u116 116) u122 122),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z343 79),(R Z5039 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R u20 Z1405 20) 26),(R (R Z6179 u82 82) u88 88),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u38 Z2356 38),(R Z6929 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3452,Z7612,Z3452,Z3452⟩⟩,⟨⟨(R u44 Z585 44),Z5457,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1654 u88 88),(R (R Z6391 u88 88) u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2636 113),(R (R Z7094 u88 88) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3773,(R Z7812 u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5820,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1941 38),Z6616,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2955 113),(R Z7215 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4529⟩⟩,⟨⟨⟨Z113,(R Z4900 u112 112),Z113,Z113⟩,⟨(R Z1282 u90 90),Z6060,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6802 u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3252 127),(R Z7510 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z394,(R Z5055 u76 76),Z394,Z394⟩,⟨Z1469,(R Z6204 u82 82),Z1469,Z1469⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6980,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3593,(R Z7642 u122 122),Z3593,Z3593⟩⟩,⟨⟨Z690,(R Z5504 u112 112),Z690,Z690⟩,⟨Z1765,Z6424,Z1765,Z1765⟩,⟨Z2753,(R Z7127 u122 122),Z2753,Z2753⟩,Z3868⟩,⟨⟨(R u20 Z976 20),(R Z5848 u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2028,(R Z6663 u116 116),Z2028,Z2028⟩,⟨(R u127 Z3049 127),(R (R Z7235 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4714 u112 112)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4960 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u26 Z1301 26),(R Z6100 u122 122),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2252 44),Z6827,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3268 63),(R Z7542 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5137 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1501 26),(R (R Z6232 u82 82) u122 122),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2527 113),Z7018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3644,(R Z7685 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z742 79),Z5662,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6492 u122 122),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u127 Z2841 127),(R Z7167 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4093 u76 76)⟩,⟨⟨Z1037,Z5866,Z1037,Z1037⟩,⟨Z2066,(R Z6712 u122 122),Z2066,Z2066⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7269 u82 82) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,(R Z4756 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,Z5990,Z1130,Z1130⟩,⟨Z2131,(R (R Z6750 u82 82) u88 88),Z2131,Z2131⟩,⟨Z3195,(R Z7329 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5009 u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1388,Z6148,Z1388,Z1388⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z518 15),(R Z5182 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6355 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z7054 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3739,(R Z7758 u122 122),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z765 15),Z5741,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1929 38),(R Z6568 u122 122),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7202 u82 82) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4885 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,Z6022,Z1191,Z1191⟩,⟨(R u44 Z2151 44),Z6768,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3226 u122 122),(R Z7494 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z365,(R (R Z5043 u76 76) u112 112),Z365,Z365⟩,⟨(R u26 (R u20 Z1409 20) 26),(R Z6186 u82 82),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2360,(R Z6951 u88 88),Z2360,Z2360⟩,⟨Z3525,Z7619,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z622 15),Z5462,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6398 u88 88) u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7104 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3823,(R Z7817 u122 122),Z3823,Z3823⟩⟩,⟨⟨Z961,(R Z5828 u112 112),Z961,Z961⟩,⟨(R u38 Z1945 38),Z6623,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u26 Z2975 26),(R Z7219 u82 82),(R u26 Z2975 26),(R u26 Z2975 26)⟩,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4909 u76 76) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,Z6068,Z1287,Z1287⟩,⟨(R u44 Z2191 44),Z6809,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3256 127),(R Z7518 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5098 u78 78) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1479,(R Z6211 u82 82),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6991 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3613,(R Z7649 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z694,Z5591,Z694,Z694⟩,⟨(R Z1789 u36 36),(R Z6448 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),(R Z7134 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3878⟩,⟨⟨(R u20 Z980 20),(R Z5853 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z2033 38),(R Z6690 u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3057 127),(R Z7240 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4965 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1305 26),Z6106,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u44 Z2261 44),Z6840,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3273 63),(R Z7546 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5143 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1507 26),Z6248,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),Z7032,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3672,Z7695,Z3672,Z3672⟩⟩,⟨⟨(R u79 Z747 79),(R Z5694 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6519,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2850 127),(R Z7172 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R Z5871 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2104,Z6719,Z2104,Z2104⟩,⟨(R u63 Z3127 63),(R (R Z7275 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4764 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4851,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5998,Z1155,Z1155⟩,⟨Z2136,(R Z6754 u82 82),Z2136,Z2136⟩,⟨Z3199,(R Z7340 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z309 15),(R Z5030 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R Z6159 u116 116),Z1393,Z1393⟩,⟨Z2344,(R Z6905 u82 82),Z2344,Z2344⟩,⟨Z3397,(R Z7596 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5187 u78 78) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1627,(R Z6364 u88 88),Z1627,Z1627⟩,⟨(R u49 Z2595 49),(R Z7083 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3760,(R Z7766 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z792 79),Z5746,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1933 38),Z6579,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2912,(R (R Z7206 u82 82) u88 88),Z2912,Z2912⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4890 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1201 20),Z6031,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2155,(R Z6793 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3233 63),(R Z7501 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z377,(R (R Z5047 u76 76) u112 112),Z377,Z377⟩,⟨Z1427,(R Z6192 u82 82),Z1427,Z1427⟩,⟨Z2364,(R Z6957 u88 88),Z2364,Z2364⟩,⟨Z3566,(R Z7629 u122 122),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z656 79),(R Z5490 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6404,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z7108,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3832,Z7828,Z3832,Z3832⟩⟩,⟨⟨(R Z966 u84 84),Z5836,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2004,Z6639,Z2004,Z2004⟩,⟨(R u26 Z2984 26),(R (R Z7224 u82 82) u116 116),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4916 u76 76) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1293 26),Z6079,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2238 u108 108),(R Z6815 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7523 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,(R Z5116 u78 78),Z406,Z406⟩,⟨Z1491,(R Z6220 u82 82),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6998 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z726 15),Z5635,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),Z6460,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2800 u102 102),Z7148,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3886⟩,⟨⟨(R u20 Z984 20),(R Z5858 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2040,Z6695,Z2040,Z2040⟩,⟨Z3068,(R (R Z7247 u82 82) u122 122),Z3068,Z3068⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4989 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1310 26),Z6122,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2295,(R Z6860 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3294 127),(R (R Z7551 u88 88) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z5165 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1516,Z6264,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z7037 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3689,(R Z7711 u122 122),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z751 79),(R Z5704 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z6540,Z1911,Z1911⟩,⟨Z2860,(R Z7176 u82 82),Z2860,Z2860⟩,(R Z4114 u76 76)⟩,⟨⟨(R u86 Z1059 86),Z5960,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2109,Z6729,Z2109,Z2109⟩,⟨(R u127 Z3152 127),(R (R Z7289 u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4855 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1177 u88 88),Z6007,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,(R Z6758 u82 82),Z2143,Z2143⟩,⟨Z3211,(R Z7380 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z334 79),(R Z5035 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1397 26),(R Z6170 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u38 Z2350 38),(R (R Z6914 u82 82) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3420,(R Z7602 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z557 79),(R Z5192 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1631,(R Z6375 u88 88),Z1631,Z1631⟩,⟨(R u113 Z2632 113),(R Z7088 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3764,(R (R Z7795 u116 116) u122 122),Z3764,Z3764⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5750,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1937 38),(R Z6592 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2932 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4470⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4895,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1273,Z6040,Z1273,Z1273⟩,⟨Z2171,(R Z6797 u88 88),Z2171,Z2171⟩,⟨(R u127 Z3248 127),(R Z7505 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z383,(R (R Z5051 u76 76) u112 112),Z383,Z383⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6199 u82 82),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2380,Z6971,Z2380,Z2380⟩,⟨Z3577,Z7636,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z660 79),(R Z5495 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1752 100),Z6415,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2739 113),(R Z7117 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3858,(R (R Z7841 u116 116) u122 122),Z3858,Z3858⟩⟩,⟨⟨(R u20 Z972 20),Z5841,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2016,Z6648,Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R Z7228 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4678 u112 112)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4920 u76 76) u78 78),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u26 Z1297 26),(R Z6091 u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2245 44),Z6819,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3264,(R Z7529 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z426 1),(R Z5131 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,(R Z6227 u82 82),Z1496,Z1496⟩,⟨(R u49 Z2522 49),Z7012,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3632,(R Z7672 u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z731 15),Z5657,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1848 100),(R Z6482 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z7155 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4018⟩,⟨⟨(R u20 Z988 20),Z5862,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2050,(R Z6704 u116 116),Z2050,Z2050⟩,⟨(R u44 Z3091 44),(R (R Z7256 u82 82) u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4996 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1363,Z6132,Z1363,Z1363⟩,⟨Z2319,(R Z6881 u116 116),Z2319,Z2319⟩,⟨(R Z3316 u112 112),(R (R Z7563 u88 88) u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u26 Z478 26),(R Z5173 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u86 Z1535 86),(R Z6283 u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2541,(R Z7042 u82 82),Z2541,Z2541⟩,⟨Z3703,(R Z7729 u122 122),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z757 79),Z5732,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),Z6555,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2878,(R Z7181 u82 82),Z2878,Z2878⟩,(R Z4146 u78 78)⟩,⟨⟨(R u86 Z1112 86),Z5968,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2115,Z6735,Z2115,Z2115⟩,⟨(R u127 Z3163 127),(R Z7307 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4809 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24049 ok24049)
