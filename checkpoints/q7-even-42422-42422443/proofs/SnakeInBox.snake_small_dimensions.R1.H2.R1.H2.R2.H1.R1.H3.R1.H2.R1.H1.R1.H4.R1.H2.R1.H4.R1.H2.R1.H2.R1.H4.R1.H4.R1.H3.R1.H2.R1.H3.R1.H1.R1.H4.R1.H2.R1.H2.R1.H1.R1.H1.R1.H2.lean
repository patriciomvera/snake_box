import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s27206 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539321) (lf 891820486144081988) (lf 90117)) (node (lf 57728185999399) (lf 85767544438812) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315497029) (lf 105014769303588) (lf 7315497029) (lf 7315497029)) (node (lf 7449927727) (lf 97859890610196) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 1080971123422527516) (lf 11476885643) (lf 11476885643)) (node (lf 3422855189) (lf 131948912214056) (lf 3422855189) (lf 3422855189)) (node (lf 981902380672499858) (lf 107759924928580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136904835801273) (lf 1044943972181000212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 1135009371618508858) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 8855365009061525962828) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 747672307484622856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 972886377069330468) (lf 8658067569) (lf 8658067569))) (node (node (lf 990895282853224588) (lf 1117024662070427760) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840311429) (lf 882780300131205128) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 8117540244724680163336) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 846774593728774194) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 10939293736) (lf 1044942872938086468) (lf 1597579)) (node (lf 8633913991695749628042) (lf 918820091528314908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960038027404) (lf 115455096930340) (lf 120960038027404) (lf 120960038027404)) (node (lf 17248952553) (lf 972868784883023892) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 10939531304) (lf 10537279629) (lf 10537279629)) (node (lf 11363716799950965997588) (lf 864791189650931766) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 64327403610181) (lf 111058459811914) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599003) (lf 7785512980) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416458889) (lf 112155823800355) (lf 12416458889) (lf 12416458889)) (node (lf 4362575901) (lf 963883575726997582) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057749) (lf 6936723444023752441864) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 6936741474914936373286) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 927820693310341136) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 76972189450252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 990868890009632780) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 8560136028093227171896) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 918823943845543952) (lf 990902975944425546) (lf 13221568645)) (node (lf 16040452263) (lf 1080949679992864796) (lf 16040452263) (lf 16040452263)) (node (lf 6510207053) (lf 882796792805621798) (lf 6510207053) (lf 6510207053)) (node (lf 8121131093) (lf 1044932977064558612) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892722831) (lf 95668451147822) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 918836584202731578) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 120959097798748) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 828760191729549348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 113260637192270) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 138546787385428) (lf 516155) (lf 516155)) (node (lf 138553297944732) (lf 6936804508817045258248) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326229) (lf 846767996659007526) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 7600977371862391160848) (lf 10805813393) (lf 10805813393)) (node (lf 7046995977) (lf 6375637012) (lf 7046995977) (lf 7046995977)) (node (lf 8121032745) (lf 7231925394598193938444) (lf 8121032745) (lf 8121032745)) (node (lf 3490135) (lf 8560235107285029503032) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541129293831) (lf 783715955829489692) (lf 22541129293831) (lf 22541129293831)) (node (lf 3959840787) (lf 918839882200645672) (lf 3959840787) (lf 3959840787)) (node (lf 794641) (lf 105015709433912) (lf 794641) (lf 794641)) (node (lf 16577880247) (lf 945859281344233492) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 963875879145603136) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 630578721870413832) (lf 8120967257) (lf 8120967257)) (node (lf 2105595) (lf 101162854842404) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 117658683703382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559289) (lf 105012756471820) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 7748515291257270468616) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 801734199945347114) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 1134986279256752144) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 111057050353684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 8117459182130410602508) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 882808888305942588) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 909834884653596740) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1134992876326158364) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315496973) (lf 122607894986788) (lf 7315496973) (lf 7315496973)) (node (lf 16175194319) (lf 108856349065236) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 95668450738216) (lf 1155085) (lf 1155085)) (node (lf 4094107669) (lf 1117010363385823272) (lf 4094107669) (lf 4094107669)) (node (lf 48933972369477) (lf 972886377539240006) (lf 48933972369477) (lf 48933972369477)) (node (lf 1121531562716496056) (lf 972892974139195412) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1237139) (lf 105564055699520) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 1117004865827668044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 846751500763168776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034785) (lf 990907372917112868) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 125357547602052) (lf 909801897895477256) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 8560280116893024223240) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 7969885250431186681906) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 702640711203520528) (lf 909835984165224518) (lf 1089541)) (node (lf 12617859212) (lf 9298077833243826683932) (lf 12617859212) (lf 12617859212)) (node (lf 5302214727) (lf 122610042732580) (lf 5302214727) (lf 5302214727)) (node (lf 7852679219) (lf 801734195516096532) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093893) (lf 136350381572136) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 9150503894947532996662) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 115455969452114) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 846767993437601828) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402568) (lf 981896879892283468) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953559227) (lf 981897974907617358) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057693) (lf 8560036922513145774088) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 8117369124431514189862) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 1116971880478474256) (lf 1237135) (lf 1237135)) (node (lf 4765294601) (lf 860288693293219852) (lf 4765294601) (lf 4765294601)) (node (lf 16040911047) (lf 747674506507878412) (lf 16040911047) (lf 16040911047)) (node (lf 3260747) (lf 7748515317645549535288) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 107212048072720) (lf 972892976018292818) (lf 4765048839)) (node (lf 1581231) (lf 95663954444328) (lf 1581231) (lf 1581231)) (node (lf 925775) (lf 1004411579963850794) (lf 925775) (lf 925775)) (node (lf 2023543) (lf 882806686598234132) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1135009369000935482) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 127558315049064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468946140) (lf 972875381952888868) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698127515) (lf 1135020366734786638) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 8855419057754612645974) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 7969876236634862157862) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 8855355968876922372112) (lf 1335331) (lf 1335331)) (node (lf 7047159817) (lf 105015306240020) (lf 7047159817) (lf 7047159817)) (node (lf 1117024664621465828) (lf 8117396131735627300876) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539291) (lf 8560280143281303289912) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9731907719) (lf 918823944650850332) (lf 9731907719) (lf 9731907719)) (node (lf 837769598262853778) (lf 1116998268757737512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 105015977869372) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 103361341259796) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 918836589504331834) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1116998268757901376) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 765686706262409224) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 945859281344233508) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 119857706958938) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 127556167467103) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 882780301003620360) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 8560136020396645777450) (lf 3457327) (lf 3457327))) (node (node (lf 88858040197222780681601030) (lf 8855419019271705673744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 118753631862804) (lf 1679437) (lf 1679437)) (node (lf 1126030764498567338) (lf 909804098328018956) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3244397) (lf 909830486070214716) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 945863681672626244) (lf 1335429)) (node (lf 10920940896786378440712) (lf 7084387479601361141788) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468941) (lf 107758515421220) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 127550328438804) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797112474236461060) (lf 107214866432040) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7852204053) (lf 136347495694376) (lf 7852204053) (lf 7852204053)) (node (lf 64327672045651) (lf 108858899685446) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615731) (lf 990910671452045332) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 105564055797824) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 981896875395989580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 945830694041714696) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 118755041148964) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 702640712344371216) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 1044940126038065160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 74774576201736) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 945853786067976242) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 972886378948526150) (lf 4630585349)) (node (lf 61026049810447) (lf 981870486714220572) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 127558314950692) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 1044928579017981972) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1080963973644025910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 990910671653404760) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 1044926379994693668) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320429704) (lf 1080976071694614604) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16980091067) (lf 9150666037728258162766) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 6936741458422261956616) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195149) (lf 7305739406784581795878) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 837748701971038224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047159879) (lf 1004411577950584844) (lf 7047159879) (lf 7047159879)) (node (lf 15503777959) (lf 972854491231846412) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 882806689282687032) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 89619862126608) (lf 990910673062690904) (lf 13355786375)) (node (lf 16174669969) (lf 100062001020968) (lf 16174669969) (lf 16174669969)) (node (lf 7583948817) (lf 122607492825138) (lf 7583948817) (lf 7583948817)) (node (lf 7986896951) (lf 972878680487821332) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035172900632860393480) (lf 918834390481076278) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 9298276008120105762874) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 630578717038575624) (lf 5973401685) (lf 5973401685)) (node (lf 140754468700348) (lf 846777889042399268) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 14698111115) (lf 119859854393428) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 9150666042126304673878) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827035) (lf 7305757404690416893960) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 945847188998209574) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 927820694518611984) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 122607894986772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 846753703544717324) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408225) (lf 1044936276405190712) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033271307) (lf 89620667334684) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 1080976068271767592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 945863680263340100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445145505848) (lf 945863679390810132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 107214866645050) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 981890278326222912) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139091) (lf 882780298318872584) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 103361341259812) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 1135026965952036954) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 122604673466376) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 8117459179931387346952) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 1044928579823796266) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531652258) (lf 1116971880478933008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167996941) (lf 127550328922132) (lf 5167996941) (lf 5167996941)) (node (lf 13429788193594314408012) (lf 972854492574449676) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3539313) (lf 972880881390387260) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 972885279436898372) (lf 1335431)) (node (lf 10994736874783047434250) (lf 7527136358968959959068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121509793800333) (lf 122608834625572) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211053) (lf 828753594659684372) (lf 7584211053) (lf 7584211053))) (node (node (lf 112710479093899) (lf 113262784528424) (lf 112710479093899) (lf 112710479093899)) (node (lf 7852040213) (lf 95663954755630) (lf 7852040213) (lf 7852040213)) (node (lf 64327135158293) (lf 945866978798223434) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332411) (lf 1044956066809085972) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 1117004865827766348) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 74774038741000) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018097) (lf 127551134302244) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 9297861653864642740240) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 105012488208392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 882782497342128140) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 1044932977870307378) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 108859436662854) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 1134992876326518812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 14966226980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566579) (lf 882803388063301652) (lf 8389566579) (lf 8389566579))) (node (node (lf 5301985295) (lf 107214061338670) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 8043645209526441345082) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 118755041206360) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 828755793682972708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378251) (lf 1135019269370642508) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472861) (lf 119853210615892) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053766813) (lf 7305712368694143107080) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408145) (lf 828753598686363686) (lf 3408145) (lf 3408145))) (node (node (lf 4362346513) (lf 864770299735310352) (lf 4362346513) (lf 4362346513)) (node (lf 860229) (lf 76973062479884) (lf 860229) (lf 860229)) (node (lf 66527500738601) (lf 8560036924712169029644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293523) (lf 8560181064089500958776) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 1044956067614490716) (lf 13355901063)) (node (lf 16174817425) (lf 918836583665713192) (lf 16174817425) (lf 16174817425)) (node (lf 7584096333) (lf 1004411580903374904) (lf 7584096333) (lf 7584096333)) (node (lf 16712130791) (lf 101162854842388) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520417976457) (lf 981884785264377910) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 9150503900445091135552) (lf 8120705081) (lf 8120705081)) (node (lf 8120901719) (lf 7748263089678137262088) (lf 8120901719) (lf 8120901719)) (node (lf 1007727) (lf 972878680487821348) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 136352529055828) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 1117024657037197408) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 846751503984590856) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 1044926380263669798) (lf 3162407) (lf 3162407))) (node (node (lf 2751766533) (lf 963849490866536464) (lf 2751766533) (lf 2751766533)) (node (lf 113813212455051) (lf 107758515421204) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 8117450174931155845132) (lf 7315742763) (lf 7315742763)) (node (lf 3539297) (lf 7748515319844572790844) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476770955) (lf 981891931620196380) (lf 11476770955) (lf 11476770955)) (node (lf 7852204083) (lf 113256140750888) (lf 7852204083) (lf 7852204083)) (node (lf 120410953375891) (lf 1044942872669577284) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775325369) (lf 107759387836436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1946329093) (lf 107214866743354) (lf 1946329093) (lf 1946329093)) (node (lf 94905178124558541550600218) (lf 1135012667535917120) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139035) (lf 990866690986377224) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958079) (lf 972885277557686308) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084556) (lf 136352529055840) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5704884293) (lf 1004393985495842824) (lf 5704884293) (lf 5704884293)) (node (lf 1990851) (lf 909801898767892488) (lf 1990851) (lf 1990851)) (node (lf 3473719) (lf 828760195219259442) (lf 3473719) (lf 3473719))) (node (node (lf 31338833174565) (lf 9298275985030361579536) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625469003) (lf 12818743316) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 1044912087149379596) (lf 7584211047) (lf 7584211047)) (node (lf 3408249) (lf 7748524331441874059332) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 7748542345840383574084) (lf 155653)) (node (lf 57727112241161) (lf 981870486713860124) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167947789) (lf 105015306240036) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 101158828146708) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 1116982328255512604) (lf 13624369291) (lf 13624369291)) (node (lf 7852154917) (lf 136347495596072) (lf 7852154917) (lf 7852154917)) (node (lf 1089988771729391762) (lf 122608700784708) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315186392) (lf 108859436351508) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3691175955) (lf 1135014320964337722) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 981896874993287244) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 765686706262540296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067553) (lf 1044943972181000228) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 1135039058432458864) (lf 270363) (lf 270363)) (node (lf 125358017388738) (lf 891817738707189768) (lf 125358017388738) (lf 125358017388738)) (node (lf 7852597349) (lf 8560262102494514708488) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 846774594265645106) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 102265520676922) (lf 1044942873474957380) (lf 1335443)) (node (lf 1548459) (lf 8043699236229295472668) (lf 1548459) (lf 1548459)) (node (lf 990904631520952460) (lf 122609640030244) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663541480) (lf 990883183660941332) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112710479126669) (lf 13087014952) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 864791190456238134) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 972892974609006674) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980598971) (lf 765703198936973348) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563942537) (lf 112161125466188) (lf 14563942537) (lf 14563942537)) (node (lf 8389140541) (lf 113256140800078) (lf 8389140541) (lf 8389140541)) (node (lf 53332555767837) (lf 7231871349203642138632) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 8560054953404329705510) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 79170474672144) (lf 1269903) (lf 1269903)) (node (lf 581701) (lf 105012755988492) (lf 581701) (lf 581701)) (node (lf 16577798375) (lf 1044912086343385100) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 846777892263657528) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 918841536031588368) (lf 990902976481296458) (lf 13221601413)) (node (lf 16040452239) (lf 1116978477548699676) (lf 16040452239) (lf 16040452239)) (node (lf 7583948877) (lf 1004411579695415334) (lf 7583948877) (lf 7583948877)) (node (lf 8389566565) (lf 97863783038996) (lf 8389566565) (lf 8389566565))) (node (node (lf 13892706443) (lf 107214061436974) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 918836585008037946) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 120954064461916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 846774590507466788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 113262784675918) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 1117024657037197396) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 7231952413996934955016) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3375389) (lf 846767997195878438) (lf 3375389) (lf 3375389))) (node (node (lf 12953329821) (lf 918813494458548240) (lf 12953329821) (lf 12953329821)) (node (lf 860249) (lf 14965571604) (lf 860249) (lf 860249)) (node (lf 108807751488355205487820840) (lf 801717707270930444) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359067) (lf 945857084602859576) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541129293829) (lf 819744752848519196) (lf 22541129293829) (lf 22541129293829)) (node (lf 7718002739) (lf 105558753935400) (lf 7718002739) (lf 7718002739)) (node (lf 925713) (lf 122607895478328) (lf 925713) (lf 925713)) (node (lf 16577781975) (lf 972880879511109652) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 1116992774085738550) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 981890277923520576) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 630578722407284744) (lf 16711885015) (lf 16711885015)) (node (lf 2105591) (lf 882808885621522468) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 117660831187030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445602264933595545760) (lf 107764958093380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 7969876220142187741192) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 7231952432688632627242) (lf 3326251) (lf 3326251))) (node (node (lf 25841275035655) (lf 8043744265628499492880) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634004080183119200394) (lf 115455096930324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 7969903243938975268876) (lf 16846250187) (lf 16846250187)) (node (lf 3211625) (lf 882808888842813500) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 7969939303522319876164) (lf 1106053)) (node (lf 57728185999369) (lf 783712102706954268) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625468997) (lf 105015977410596) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 115454224138260) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 107214597963816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852236857) (lf 119853210615848) (lf 7852236857) (lf 7852236857)) (node (lf 64327403610195) (lf 990900776048754758) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302006923448) (lf 990907372917112852) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237127) (lf 963875884313002048) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029098) (lf 1135019264605585484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 882780298319003656) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 1044950569250865188) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 702640709391581200) (lf 221207) (lf 221207)) (node (lf 1026932878448541828) (lf 945830694914506760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 990866692597579784) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 8560181060790966075442) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 8560235114981610897478) (lf 872488965)) (node (lf 1433647) (lf 927827291588378652) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 120959097602084) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 828755793682972692) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758472325) (lf 138549404860456) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 981884780365381686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327672045589) (lf 115461539659858) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 882796790993436708) (lf 16846250171) (lf 16846250171))) (node (node (lf 118757994446984) (lf 981896882039767116) (lf 118757994446984) (lf 118757994446984)) (node (lf 106115557187741) (lf 1080977167783559246) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718556749) (lf 747672312182259720) (lf 68725718556749) (lf 68725718556749)) (node (lf 3318163) (lf 801732000922091558) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 1134986279256391696) (lf 1564823) (lf 1564823)) (node (lf 729159) (lf 882782499154460684) (lf 729159) (lf 729159)) (node (lf 16040911015) (lf 828739301008506892) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 7969876246530466807864) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 990907374527807570) (lf 9597689991)) (node (lf 1433745) (lf 864791188308672552) (lf 1433745) (lf 1433745)) (node (lf 647185) (lf 105014769909802) (lf 647185) (lf 647185)) (node (lf 8121147495) (lf 891813885987192852) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1135002774548742190) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 981886979791339578) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 12818743404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754468946108) (lf 1044932977064558628) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12550627475) (lf 1135020368882270286) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1080981565830070358) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 828737105475076104) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 8560172046994641551398) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 9298077826646756917264) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 122607492284436) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 8560117989505461846028) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244381) (lf 990893080339775544) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9731907717) (lf 918841536836894748) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376620322978) (lf 1135012667535654952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 50033618231379) (lf 122608163913788) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 103361878130708) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 918841538850160698) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 1135012667535818816) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961242) (lf 801715503818244104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 972880879511109668) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 119859854442586) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 12818677855) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 882780301540491272) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 882798993238163498) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 9150566924451595370512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996997) (lf 122610042732564) (lf 5167996997) (lf 5167996997)) (node (lf 68727060930637) (lf 8560235083095773691916) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309933) (lf 909830486607085628) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 8117540277710028996676) (lf 1597573)) (node (lf 32438747488267) (lf 837755298235498524) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793849541) (lf 122608700391460) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 7248052244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 105564055535656) (lf 86321394720907) (lf 86321394720907)) (node (lf 4093943829) (lf 138546787385384) (lf 4093943829) (lf 4093943829)) (node (lf 51132995624981) (lf 122608834936902) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615723) (lf 1044953867785797652) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 105559559266368) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8855419052257054507084) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 972852292208590856) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 1044956066809085988) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 8043483056850111528976) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 1044909887320743944) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 76968230027276) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 8560262125584258891826) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 990900777458040902) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 85768350105628) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131405532684431) (lf 12818677796) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 93466273333268) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 918829992434565166) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 1116992771199860790) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1044953867785855064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 91266713174052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118759605141640) (lf 1080976073842098252) (lf 118759605141640) (lf 118759605141640)) (node (lf 139100906021021) (lf 981902372551442516) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726983244) (lf 8560054936911655288840) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3244301) (lf 8117396146029278461990) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 7527136352371890192400) (lf 2214830097) (lf 2214830097)) (node (lf 5973270537) (lf 945832893937762316) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266164902) (lf 990868890009763852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195219) (lf 882806689819557944) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 107212048171024) (lf 1044953868054364248) (lf 11208351879)) (node (lf 1581201) (lf 1080963973643681832) (lf 1581201) (lf 1581201)) (node (lf 794701) (lf 860290895269298232) (lf 794701) (lf 794701)) (node (lf 7986798647) (lf 990893079265738772) (lf 7986798647) (lf 7986798647))) (node (node (lf 79724190736521) (lf 918841538581725238) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 918839882737614912) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 6124949611188743929864) (lf 66526426882133) (lf 66526426882133)) (node (lf 1056887) (lf 882806686598234148) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 10939531348) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 1080983764853325914) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 7969840191345168711688) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 972868786762481702) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 8855364976076177129488) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 105015977410580) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136355549880548) (lf 7453367388276404027404) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440993) (lf 101162855268408) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033517067) (lf 107212853379100) (lf 5033517067) (lf 5033517067)) (node (lf 4094107699) (lf 1117004865827602472) (lf 4094107699) (lf 4094107699)) (node (lf 102158438020455122562727954) (lf 972885278027612228) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955257345633878072) (lf 972885277557686292) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 981886984287633466) (lf 14161436819) (lf 14161436819)) (node (lf 67623924883483) (lf 9298140903429819285568) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733439131) (lf 891787497707831304) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 103361878130724) (lf 2023647) (lf 2023647))) (node (node (lf 121508719763613) (lf 131952334995552) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663171) (lf 105012487553032) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8560181037701221892104) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 6936804531906789441586) (lf 3359031) (lf 3359031))) (node (node (lf 1035923583015338118) (lf 1134986279256850448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 127558314950676) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 972854493111320588) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178869) (lf 990895279899902012) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 8560280149878373056580) (lf 1597575)) (node (lf 10994736881380117200906) (lf 864776895999770652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960038027460) (lf 111063492804644) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584194665) (lf 846767993437601812) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321394720901) (lf 10939433000) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363464596172407341076) (lf 981880382721572910) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51133264076869) (lf 972888576562495562) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255135803) (lf 120954064437268) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416376969) (lf 1116998271643877440) (lf 12416376969) (lf 12416376969)) (node (lf 4094124061) (lf 1135019264605683788) (lf 4094124061) (lf 4094124061)) (node (lf 51133398229021) (lf 74774575611912) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018049) (lf 7785512996) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319055) (lf 837748699420753936) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 74774576095240) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 909804095509004300) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 97864320385074) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 878304191582781456) (lf 945866980207509578) (lf 4630683653)) (node (lf 11745452199) (lf 963856088607408156) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 801731999512805414) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 891810587452260372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 963865988708352046) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 864793389479493690) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 122610042962008) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329235005) (lf 846770192460890148) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 113262784577614) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 1135026961187029076) (lf 16980091037) (lf 16980091037)) (node (lf 139103053652125) (lf 7969795155348894924808) (lf 139103053652125) (lf 139103053652125)) (node (lf 3457297) (lf 7453331373773036159014) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 8855301925681393827856) (lf 6509830161) (lf 6509830161)) (node (lf 565257) (lf 105012756643852) (lf 565257) (lf 565257)) (node (lf 8121098345) (lf 6789167508031340363788) (lf 8121098345) (lf 8121098345)) (node (lf 3342675) (lf 891813888537444408) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 1135014318145765392) (lf 120954064568412) (lf 13356032135)) (node (lf 131954281660560) (lf 102261024309288) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510190609) (lf 945860937456959544) (lf 6510190609) (lf 6510190609)) (node (lf 16712130775) (lf 882808885621522452) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 100066497658934) (lf 9731940489) (lf 9731940489)) (node (lf 8120639529) (lf 9298077853035035983936) (lf 8120639529) (lf 8120639529)) (node (lf 6510288981) (lf 7969624018563054534664) (lf 6510288981) (lf 6510288981)) (node (lf 1007711) (lf 990893079265738788) (lf 1007711) (lf 1007711))) (node (node (lf 51129237020685) (lf 138549404860500) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559225) (lf 1135039055815114848) (lf 12953559225) (lf 12953559225)) (node (lf 843811) (lf 846751504521461768) (lf 843811) (lf 843811)) (node (lf 3424553) (lf 1044926380800540710) (lf 3424553) (lf 3424553))) (node (node (lf 6778331173) (lf 981863889644453904) (lf 6778331173) (lf 6778331173)) (node (lf 129207314784459) (lf 122608700391444) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266859) (lf 8560172032700990390284) (lf 8255266859) (lf 8255266859)) (node (lf 3162467) (lf 7969876248729490063420) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624254603) (lf 89620667432988) (lf 13624254603) (lf 13624254603)) (node (lf 4094058533) (lf 1080977167783411752) (lf 4094058533) (lf 4094058533)) (node (lf 133605092909203) (lf 107764958199876) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956185305) (lf 107759924707348) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5704491029) (lf 1080966176089964602) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648939) (lf 9150666030031676768320) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 1044909887320129544) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 1044942872669356068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990895282853224602) (lf 138549404860512) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 55531042086981) (lf 860288693024784392) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 8560235080896750436360) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 828760195756130354) (lf 3522871) (lf 3522871))) (node (node (lf 22542605918217) (lf 837755296490520604) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 7785406484) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 76973599457292) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 7969885260326791331908) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 8117477227315245695044) (lf 286725)) (node (lf 31338833158153) (lf 85768349745180) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315628109) (lf 122607492284452) (lf 7315628109) (lf 7315628109)) (node (lf 16175194347) (lf 103358119837716) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 138546787287080) (lf 7852154901) (lf 7852154901)) (node (lf 1089990970752647314) (lf 909835989198389318) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315186360) (lf 972888576092618772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691175943) (lf 918839888039215168) (lf 3691175943) (lf 3691175943)) (node (lf 138001260109995) (lf 112156629172300) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 801715503818375176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 108859436351524) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 112163408068740) (lf 891787499385962504) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047258181) (lf 972852293551194120) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 882803390747803698) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 112161125400643) (lf 107759925035076) (lf 1597587)) (node (lf 1400973) (lf 918820092333621276) (lf 1400973) (lf 1400973)) (node (lf 120960037978252) (lf 118760074313764) (lf 120960037978252) (lf 120960037978252)) (node (lf 1990771) (lf 1044926379994693652) (lf 1990771) (lf 1990771))) (node (node (lf 13758505101) (lf 131952334995496) (lf 13758505101) (lf 13758505101)) (node (lf 31339772796967) (lf 8855301946572114755638) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 990907373118521426) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315739) (lf 801731996492808228) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139169) (lf 112163272949836) (lf 14564139169) (lf 14564139169)) (node (lf 68723839311901) (lf 1080977167783460942) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 7305658325498614562824) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227907) (lf 6936777503711955402790) (lf 3227907) (lf 3227907))) (node (node (lf 1564827) (lf 79171279978512) (lf 1564827) (lf 1564827)) (node (lf 5973270597) (lf 1004393985764278284) (lf 5973270597) (lf 5973270597)) (node (lf 15638257863) (lf 76973061865484) (lf 15638257863) (lf 15638257863)) (node (lf 3195211) (lf 846777892800528440) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 927848735286345744) (lf 111058459918410) (lf 2617319431)) (node (lf 131403384938639) (lf 1134992876326617116) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231057) (lf 1044957720237375526) (lf 5302231057) (lf 5302231057)) (node (lf 8389566549) (lf 97864319909908) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706439) (lf 1080959579020197934) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 981886979388637242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 127550597431391) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067049149) (lf 882803388063301668) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 1135043453861691476) (lf 516143) (lf 516143)) (node (lf 138553297830044) (lf 7305739390291907379208) (lf 138553297830044) (lf 138553297830044)) (node (lf 3391773) (lf 7305793449980110340134) (lf 3391773) (lf 3391773))) (node (node (lf 1319057) (lf 8043699229632225706000) (lf 1319057) (lf 1319057)) (node (lf 729097) (lf 105014500835348) (lf 729097) (lf 729097)) (node (lf 136905372803303) (lf 7231952416195958210572) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 8560262128882793775160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2751602697) (lf 837759151358033948) (lf 2751602697) (lf 2751602697)) (node (lf 102816619585683) (lf 105559559241768) (lf 102816619585683) (lf 102816619585683)) (node (lf 7584096273) (lf 1004411581171810364) (lf 7584096273) (lf 7584096273)) (node (lf 16577781943) (lf 990895278289027092) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 105559559405632) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776150) (lf 74769206771720) (lf 16644776150) (lf 16644776150)) (node (lf 2105583) (lf 891816085010481188) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 1080981571400237142) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 118760074371160) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 8117450172732132589576) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8117396148228301717546) (lf 3359023) (lf 3359023))) (node (node (lf 56628003282983) (lf 963849491537641488) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058123378647646346) (lf 122609640030228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 8117477196528920117260) (lf 16846250155) (lf 16846250155)) (node (lf 3342697) (lf 7969885255928744820796) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 8117513256112264724548) (lf 1138821)) (node (lf 10920724715757726105608) (lf 819740899725983772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 51132458639373) (lf 122608163455012) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 118753161674772) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474236461066) (lf 102265520603176) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825508373) (lf 1135026961187029032) (lf 3825508373) (lf 3825508373)) (node (lf 48933972369429) (lf 1044943978019749958) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058409375531192) (lf 1044950569250865172) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1499287) (lf 981890282822516800) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029082) (lf 963882476886474828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 891787497707962376) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 115456506216484) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 972852292678778888) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1044909887589253128) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 891810590539431986) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 89619861667856) (lf 945864781184254022) (lf 1409359877)) (node (lf 25841409253391) (lf 8855364982673246896156) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 127556167467044) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 846770192460890132) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 819750800632234030) (lf 13758603405) (lf 13758603405)) (node (lf 93696104730989123407855654) (lf 1116992771199762486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 115456506323026) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 891803990382395428) (lf 16846119099) (lf 16846119099))) (node (node (lf 118759605141654) (lf 112161125564492) (lf 118759605141654) (lf 118759605141654)) (node (lf 139101174472891) (lf 1117005965339394126) (lf 139101174472891) (lf 139101174472891)) (node (lf 51132995575837) (lf 747672312719130632) (lf 51132995575837) (lf 51132995575837)) (node (lf 3211529) (lf 6936804525309719674918) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 783705505637187600) (lf 1826967) (lf 1826967)) (node (lf 860231) (lf 891817738975625228) (lf 860231) (lf 860231)) (node (lf 16577781959) (lf 846753699786424332) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 8117450199120411656248) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 981874338628845584) (lf 1044950569519480914) (lf 10134560903)) (node (lf 1974447) (lf 918834384642424872) (lf 1974447) (lf 1974447)) (node (lf 7584096335) (lf 860290894866645042) (lf 7584096335) (lf 7584096335)) (node (lf 8121147479) (lf 909828284765110292) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 837769597188259894) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825655849) (lf 1080966172667281466) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 7785513055) (lf 1777753) (lf 1777753)) (node (lf 1153060609606779068) (lf 97863783039012) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 117660831105108) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1117010363385905238) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 828737106011947016) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 882796794214907942) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 927820693713305616) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 101159298072596) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582820) (lf 828739304498331660) (lf 131957033582820) (lf 131957033582820)) (node (lf 3318163) (lf 990893080876646456) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 927831143905607708) (lf 79174032212100) (lf 79174032212100)) (node (lf 1089971177395601554) (lf 112155823800360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102158438020456222141603906) (lf 891820491177246788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950812216) (lf 891820483057057812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232299) (lf 963875879816708160) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825608357357895706) (lf 828737101985120264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 990895278289027108) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 1080983770423492698) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 105012487421960) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 7748524298456525225992) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 8560235099588448108586) (lf 3522863) (lf 3522863))) (node (node (lf 88859811120682653817520134) (lf 9298140877041540218896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241755211) (lf 120952655151124) (lf 6241755211) (lf 6241755211)) (node (lf 110016824881924623630630988) (lf 945832895347048460) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342701) (lf 8560235109484052758588) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 8560262135479863541828) (lf 1138823)) (node (lf 58827831894059) (lf 837755299040804892) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 108864469516324) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7784923156) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 107215269134376) (lf 9731940491) (lf 9731940491)) (node (lf 7852236837) (lf 1117024657037197352) (lf 7852236837) (lf 7852236837)) (node (lf 64327135158341) (lf 108859436556358) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 118754504278036) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 107215269396544) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 9298140910026889052236) (lf 4362575931) (lf 4362575931)) (node (lf 51133398294605) (lf 990866690986508296) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050865) (lf 120954064437284) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 702640713149677584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 105012488142856) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 828739301008375820) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 972875383832248370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 819744752043212816) (lf 1044943972449714246) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 1080949679992766492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998051014) (lf 7248535588) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 828760191729549332) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 927848737299611694) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957911) (lf 9150666024534118629430) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 118754504335448) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926889558125) (lf 91267250044964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 1117004870861127756) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 117654187327572) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766861) (lf 765686711228645384) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453))) (node (node (lf 4362346525) (lf 7600923328666862616592) (lf 4362346525) (lf 4362346525)) (node (lf 7047012361) (lf 1044912086343999500) (lf 7047012361) (lf 7047012361)) (node (lf 1908841) (lf 1044912086343516172) (lf 1908841) (lf 1908841)) (node (lf 3227987) (lf 7969885253729721565240) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 1044953868591235160) (lf 13355835527)) (node (lf 1974465) (lf 1116992771199516712) (lf 1974465) (lf 1974465)) (node (lf 925773) (lf 882810542673657912) (lf 925773) (lf 925773)) (node (lf 7986667575) (lf 1044936275599491092) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 927848737836482614) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 918839883542921280) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288983) (lf 6789032397843495747592) (lf 6510288983) (lf 6510288983)) (node (lf 1056879) (lf 891813885987192868) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 13087014996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 1117012562409160794) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 8117414143935113560072) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 8560280133385698639910) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 9150512881256066826256) (lf 1400995) (lf 1400995)) (node (lf 120410416455883) (lf 122608163454996) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 7748515293456293724172) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 7305793462074738245692) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597722763) (lf 963859940924637212) (lf 9597722763) (lf 9597722763)) (node (lf 3825623077) (lf 1135019264605519912) (lf 3825623077) (lf 3825623077)) (node (lf 102158438020456222074355730) (lf 990899676537126980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775456473) (lf 990899676335603732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 945853788618670227) (lf 981891933633462330) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94902964506261946789871642) (lf 1080969471202164800) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003542139083) (lf 945830694041583624) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 891820483057057828) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 131954482479200) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 74773166325768) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 891787500258377736) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 7231952437086679138354) (lf 3408183) (lf 3408183))) (node (node (lf 1035927981061849222) (lf 9150666003643397701648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 12818677780) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 8560280119092047478796) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3252619) (lf 1044938474891575356) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 89619861889040) (lf 990899677409542212) (lf 1204363)) (node (lf 12550791339) (lf 864776896805077020) (lf 12550791339) (lf 12550791339)) (node (lf 990904631520952460) (lf 111057050353700) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242088) (lf 882796790993436692) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940485) (lf 117660831105064) (lf 9731940485) (lf 9731940485)) (node (lf 11363716799950966112292) (lf 1080959575597514798) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 64327672078421) (lf 111063493083210) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599027) (lf 127550597431316) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563860617) (lf 1135012670153392192) (lf 14563860617) (lf 14563860617)) (node (lf 8389107771) (lf 9150666036628746534988) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 6272640657369000624136) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 6567806593440074252326) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564833) (lf 864770297587630096) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 122604674252808) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 945832893064839180) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 7231970454783723536440) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 864780748316999696) (lf 972888577434910794) (lf 4630814725)) (node (lf 11745452175) (lf 981870487116922908) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 945853783786012692) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956871) (lf 981880387217866798) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 9150449853951027707962) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1044956066809110620) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 1044928579017981988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 963883583041880142) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 131948912312404) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138553297944780) (lf 8560090965708674318344) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490065) (lf 8117414160427787976742) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 9150449830861283524624) (lf 6510092321) (lf 6510092321)) (node (lf 7047159877) (lf 76973599350796) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642281) (lf 6936741460621285212172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408215) (lf 891813889074315320) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7305658333200028598407) (lf 89620666974236) (lf 127551134335080) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1080966172666970152) (lf 1466419) (lf 1466419)) (node (lf 7583932433) (lf 1044940129259290680) (lf 7583932433) (lf 7583932433)) (node (lf 16712130743) (lf 891816085010481172) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 107214598307894) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023593) (lf 927847082797678656) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769429) (lf 8117197971152999383048) (lf 66526963769429) (lf 66526963769429)) (node (lf 974959) (lf 1044936275599491108) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 138551552344148) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197728441) (lf 1135043453861691488) (lf 141300197728441) (lf 141300197728441)) (node (lf 942187) (lf 7305793433487435923464) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 6789203553321033809962) (lf 3162411) (lf 3162411))) (node (node (lf 10773348921001831055364) (lf 79171280338960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 108858027065364) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 882782500026875916) (lf 7181262891) (lf 7181262891)) (node (lf 3228003) (lf 8117450201319434911804) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11476787339) (lf 107212853477404) (lf 11476787339) (lf 11476787339)) (node (lf 4094058517) (lf 117653516222504) (lf 4094058517) (lf 4094058517)) (node (lf 133605361344659) (lf 107759388057668) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956185273) (lf 945864778902454292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704425477) (lf 1080971125435793466) (lf 5704425477) (lf 5704425477)) (node (lf 103916399648923) (lf 9298276011418640646208) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 74774038609928) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 107759387836452) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 138551552344160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412128261) (lf 860290892048072712) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 945830695786921992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 7231970451485188653106) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241189) (lf 864776894657396764) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 14966226964) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 91262015537172) (lf 7584210991) (lf 7584210991)) (node (lf 3449251) (lf 8117459212916736180292) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3375485) (lf 909834884116725828) (lf 155659)) (node (lf 57728185999397) (lf 1080949679992406044) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241755149) (lf 105015708942372) (lf 6241755149) (lf 6241755149)) (node (lf 16175194343) (lf 107756703219732) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107685) (lf 117654187327528) (lf 4094107685) (lf 4094107685)) (node (lf 8929206034056095482002) (lf 909835982755938374) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315055288) (lf 111057922768916) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838921751) (lf 927848738507571264) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 1080976068271833164) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 828737101985251336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 972892974139195428) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 1135043456478969976) (lf 270351) (lf 270351)) (node (lf 1026932878448541828) (lf 1004411577682149384) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 972852294088065032) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 882803391284674610) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 734172510832263184) (lf 7748542346939895201862) (lf 7158066364012550996100)) (node (lf 1548429) (lf 8855355975473992138780) (lf 1548429) (lf 1548429)) (node (lf 1695823) (lf 118753631862820) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 91267250044948) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 131954482479144) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 9150449851752004452406) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045637) (lf 1044950569250971730) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 828753594659684388) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139145) (lf 963882483530252364) (lf 14564139145) (lf 14564139145)) (node (lf 8389107741) (lf 963883576398102606) (lf 8389107741) (lf 8389107741)) (node (lf 53332555702301) (lf 8117315064743311228936) (lf 53332555702301) (lf 53332555702301)) (node (lf 3285391) (lf 7453286337776762372134) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 1080943082922639376) (lf 1826971) (lf 1826971)) (node (lf 7047012421) (lf 860285394758287372) (lf 7047012421) (lf 7047012421)) (node (lf 15638257831) (lf 76973598736396) (lf 15638257831) (lf 15638257831)) (node (lf 3244363) (lf 7305793459875714990136) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 89619862028304) (lf 8117540285406610391122) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 9298275991627431346204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794703) (lf 105014501474342) (lf 794703) (lf 794703)) (node (lf 112434676557187077582389332) (lf 846777889042399252) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 1080971124630487086) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 102261024522298) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 127551134302303) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224522429) (lf 891810587452260388) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 1117005970372755534) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 981902372954128470) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 8117396129536604045320) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7748515307749944885286) (lf 3490077) (lf 3490077))) (node (node (lf 1581217) (lf 918813495263854608) (lf 1581217) (lf 1581217)) (node (lf 860169) (lf 105014769303572) (lf 860169) (lf 860169)) (node (lf 136905372803301) (lf 7305739392490930634764) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490139) (lf 972878682367131704) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061023700435124228) (lf 864780749122306076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213631667) (lf 1080969471201902632) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716473472877428752) (lf 103361341546556) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16577650871) (lf 1044938474622779412) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 864793393975787578) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 1080969471202066496) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 747672307484491784) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 909830483788398628) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 1135024766928781398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 120959097626716) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163)) (node (lf 3440943) (lf 8560118005998136262698) (lf 3440943) (lf 3440943))) (node (node (lf 56628540203047) (lf 981863890047156240) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 118760074313748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 909804097791148044) (lf 15772246187) (lf 15772246187)) (node (lf 3178861) (lf 8117477222917199183932) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8560235113882099269700) (lf 1204357)) (node (lf 10920940896786378440740) (lf 819740900531290140) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928551661581) (lf 107764957872164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 120952453365780) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474035109892) (lf 102259078152232) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7852204069) (lf 131948912312360) (lf 7852204069) (lf 7852204069)) (node (lf 51132995625029) (lf 1044943972181205062) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 115456506216468) (lf 2056315) (lf 2056315))) (node (node (lf 1761431) (lf 105559559241763) (lf 1761431) (lf 1761431)) (node (lf 9224227824150619963546) (lf 9150548943038434689100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817037) (lf 909801896485879816) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969217) (lf 1044953867785797668) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 7526974222785304559632) (lf 778267) (lf 778267)) (node (lf 5839052807) (lf 990866691188293640) (lf 5839052807) (lf 5839052807)) (node (lf 7852564549) (lf 1044909888126124040) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 909824989048946738) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 107212047712272) (lf 8560262136579375169606) (lf 2483101701)) (node (lf 61026049810471) (lf 963856087936303132) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 127550328922148) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 882798990016725012) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 837765199141748782) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 981884780768084022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 122609640308818) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 990883183660941348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118759605059720) (lf 112163273048140) (lf 118759605059720) (lf 118759605059720)) (node (lf 12685107357) (lf 1135020364117311566) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556701) (lf 6789167505832317108232) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178765) (lf 7231952430489609371686) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 819734302656217104) (lf 1564815) (lf 1564815)) (node (lf 581641) (lf 891789698409218060) (lf 581641) (lf 581641)) (node (lf 16577781927) (lf 882782497342259212) (lf 16577781927) (lf 16577781927)) (node (lf 3260753) (lf 8560172056890246201400) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208302727) (lf 981891930814890000) (lf 1044950570056351826) (lf 11208302727)) (node (lf 16174817455) (lf 100061195714600) (lf 16174817455) (lf 16174817455)) (node (lf 6510206993) (lf 1004411580500721714) (lf 6510206993) (lf 6510206993)) (node (lf 8121147447) (lf 945857082320945172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 864791194952532022) (lf 1140957193) (lf 1140957193)) (node (lf 8120639543) (lf 1135009369001033786) (lf 8120639543) (lf 8120639543)) (node (lf 53332287348821) (lf 630578715964833800) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104999932092) (lf 97864319909924) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12550627467) (lf 119857706909780) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1135024762163822678) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 7231970428395444469768) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8560181054193896308774) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 8043708236831480463376) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 105015708942356) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355080093924) (lf 828739305035202572) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375457) (lf 1044936275868319800) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885787659) (lf 927848736091652124) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 112156629106728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102157552558725185994768402) (lf 891820484734795844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643491687329514818043960) (lf 909834881834975252) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 9150548936441364922432) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 846751500763037704) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 1044938474622779428) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 1135026963804553306) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 74773166194696) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 7969885227341442498568) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 990885384295252010) (lf 3375413) (lf 3375413))) (node (node (lf 819750800901554310) (lf 1080943082923098128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315497035) (lf 127556167467028) (lf 7315497035) (lf 7315497035)) (node (lf 13429734148749317144652) (lf 8560262104693537964044) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3482023) (lf 945859283626115132) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 972885278900027460) (lf 1204359)) (node (lf 10994736881380318601250) (lf 9297996768450533867548) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793849485) (lf 108858027065380) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856946281) (lf 801731996492808212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246859) (lf 112161125400616) (lf 10537246859) (lf 10537246859)) (node (lf 7852236821) (lf 864786792409727022) (lf 7852236821) (lf 7852236821)) (node (lf 46734814781461) (lf 122608835002438) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 118755041148948) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1080969474624847936) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 1080976068271931468) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 1044909887320260616) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 127550597431332) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 8855139796094808195088) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 74774039224328) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 846753699786293260) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 990889782341763122) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 878301992559493136) (lf 1044943972986585158) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1116978477548601372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 12818743332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1126035163082014898) (lf 846774590507466772) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3154239495) (lf 95668451049518) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669491) (lf 864793388674187322) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 118760074543192) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 801734195516096548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 1135019267223158860) (lf 1946378259) (lf 1946378259)) (node (lf 16980123837) (lf 1117010363385823316) (lf 16980123837) (lf 16980123837)) (node (lf 121510733389981) (lf 7231925392399170682888) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326221) (lf 828753598149492774) (lf 3326221) (lf 3326221))) (node (node (lf 6509830173) (lf 864770298930003984) (lf 6509830173) (lf 6509830173)) (node (lf 729157) (lf 105012756578316) (lf 729157) (lf 729157)) (node (lf 8121032807) (lf 6789149493632830849036) (lf 8121032807) (lf 8121032807)) (node (lf 3277139) (lf 8117459206319666413624) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 1116999919636250640) (lf 118755041312856) (lf 11208417415)) (node (lf 1974417) (lf 864793387331960872) (lf 1974417) (lf 1974417)) (node (lf 630801) (lf 891817741928415288) (lf 630801) (lf 630801)) (node (lf 16712130803) (lf 101162317971476) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956873) (lf 107214598209590) (lf 9731956873) (lf 9731956873)) (node (lf 4362543145) (lf 8855355995265201438784) (lf 4362543145) (lf 4362543145)) (node (lf 66526963769431) (lf 7231754255613330292744) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007735) (lf 945857082320945188) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 131954482479188) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 1135026961187078234) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095537184) (lf 8560136001704948105224) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326245) (lf 990883185271996454) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 9298086833846011674640) (lf 1466531) (lf 1466531)) (node (lf 129206509478091) (lf 107764957872148) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 7969876222341210996748) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 7453367414664683094076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 981874339434151964) (lf 10403029131) (lf 10403029131)) (node (lf 3825623061) (lf 113255335444520) (lf 3825623061) (lf 3825623061)) (node (lf 133605361377491) (lf 1044942878508122180) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456441) (lf 1044942872669356052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704425491) (lf 102265520914490) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665754) (lf 1116998268757999680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733373595) (lf 972852292208459784) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 945863679390810148) (lf 1958111) (lf 1958111))) (node (node (lf 846764701413228684) (lf 136350381572192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 122604673597448) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 891787500795248648) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8560118010396182773810) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 7248535572) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 990868891083964428) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1044938475428446268) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 89620667195420) (lf 990899677946413124) (lf 1335435)) (node (lf 15772115115) (lf 9298023790048298139676) (lf 15772115115) (lf 15772115115)) (node (lf 112713499443340) (lf 115461539381284) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194345) (lf 945847186716147732) (lf 16175194345) (lf 16175194345))) (node (node (lf 112709673787525) (lf 119857706909736) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716799950966112276) (lf 7527136373262611120182) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133264076821) (lf 111057922941002) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599019) (lf 127551134302228) (lf 16980599019) (lf 16980599019))) (node (node (lf 14564139159) (lf 927853686511222860) (lf 14564139159) (lf 14564139159)) (node (lf 68723570860061) (lf 9298276018015710412876) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767885) (lf 6789149491433807593480) (lf 53332555767885) (lf 53332555767885)) (node (lf 1157563659344281792) (lf 6789167522324991524902) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1826977) (lf 918813493921382416) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 105012755857420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 972854491231715340) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 8117414170323392626744) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 878307490117713936) (lf 972888577971781706) (lf 9463472261)) (node (lf 11745419407) (lf 9298140883638609985564) (lf 11745419407) (lf 11745419407)) (node (lf 647245) (lf 1004403883113906214) (lf 647245) (lf 647245)) (node (lf 8121131109) (lf 972875381952888852) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745239183) (lf 981891932828155950) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 9298023806540972556346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 120953527591004) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419772) (lf 93466273333284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644179) (lf 981897981551394894) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 136347495694420) (lf 532543) (lf 532543)) (node (lf 121510666272924) (lf 801715508247674888) (lf 121510666272924) (lf 121510666272924)) (node (lf 3293461) (lf 8560136018197622521894) (lf 3293461) (lf 3293461))) (node (node (lf 1319069) (lf 9298023783451228373008) (lf 1319069) (lf 1319069)) (node (lf 5973254153) (lf 12818087956) (lf 5973254153) (lf 5973254153)) (node (lf 7584161833) (lf 6789203536828359393292) (lf 7584161833) (lf 7584161833)) (node (lf 3424599) (lf 909828287583830072) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 107212853018652) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 1135009369000722472) (lf 3959873587) (lf 3959873587)) (node (lf 925793) (lf 101162318291000) (lf 925793) (lf 925793)) (node (lf 16577880279) (lf 909830483788398612) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 1080963977066709046) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526455) (lf 8855365002464456196160) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 8559919828922833928200) (lf 8120901717) (lf 8120901717)) (node (lf 115457138689183988937637950) (lf 101162317971492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 981902379597906006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559293) (lf 105012488036360) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 7453367386077380771848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 6936777505910978658346) (lf 3244331) (lf 3244331))) (node (node (lf 1368103) (lf 1080943082922999824) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 122608834625556) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 882782500563746828) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 8560172059089269456956) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624270987) (lf 1080953531236483100) (lf 13624270987) (lf 13624270987)) (node (lf 7852236851) (lf 6443139112) (lf 7852236851) (lf 7852236851)) (node (lf 1089990970954113218) (lf 107764958265412) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956054201) (lf 972886377069330452) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981046450943836164) (lf 1116994973108994106) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393267) (lf 927853679867445324) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 74774575480840) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 107759924707364) (lf 8658067577) (lf 8658067577))) (node (node (lf 990895282651873420) (lf 1117024659922944112) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115943859833552900) (lf 882810539452432392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 945830696323792904) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8560136024794692288562) (lf 3391803) (lf 3391803))) (node (node (lf 31338833174537) (lf 918820090991149084) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755205) (lf 105014500835364) (lf 6241755205) (lf 6241755205)) (node (lf 7449960495) (lf 93461307228180) (lf 7449960495) (lf 7449960495)) (node (lf 3506553) (lf 8560181070686570725444) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p27206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb02162c34b05890b1e1a582c688ff0dd423f431186920c42185c34906150c261a4830883eb074c0fa41f183a607c20fbc1d303ed09a60eb826884db075c136448786ea121a240c375090107be0e981ee873f0dc41cf44cb8aa6132a264c5530991131e2a984c6857f0d2c15f42c386960b0a138c1d704e109ae0eb826a84df075c137422183aa08821d0c37107410e761b8839c87330dc41cc439b86e20e6a1f1c37307c50f961b983e4890b0dd424244c38aa6130a262c55309890d8e1a38362a2a3182455345098aa21422282c5510a09140e2a885028a0f1544283506986e641a28a4c3712291451617091448f47154c3d1418183ae060284cc34b21310ae60e982b8a29f3b4c2568ee083e716c40f9514d9e8e389c7a984a31e991d6e3fe875a8f831f5c3e047778ffa1dda7a8c14702ed387e70f8f50a29716bc2d38684848b1bec12281b0a293016c2d883a0a28f15bc00d90c0a28b0d2c32e810d0585402e2a487110aad3d267a4848b094a12847384f499e92126424a8e729e933a24256900a89070dd42414f479e8e3d242568e209e8f12942508e1c9c3f451470f84ad1e8d451624c84951c39450e291911ca28306d418b913f8276058289ec4992019403e2568499201d44ee0a880bb036144e6384854d226e11ac3e187c5102a202c3e787bd21b6061425947d98e1213742918891036e1f640b087498f2a1d2288ec1bd223944de0a0869b08d613aa89ac1c5025144ce351830a89a713742698aec871301041c451318b4e173a897c34b021a0afa896c7d30ff71ff43fd48918a9206dc291855690bf217c44a88a311220c5c88e512b8b4e172a6f4c3f5081e37a2894ce7b2032123480851279d36407c24b904aa24b1b8c37586c8890718d42415123828a025c0bb51218e2a1b2a7a8ce271ea2125c7a6511f9cd63fbc24b8fe2890703cc241511d8a921c442ab90b706ad446e1b985e70af90e2e021838a861b0d241865119832e068409447638f0e1d8a88bc1bf034205ea88ac04f03e9444e2d785ab0df5444610e830aa21f06fc094510d8d460c32857c715215d442e38b8362a2130dd42415107821a0b12882d00108524022881c1d30b4e07c2880c0b304710c3e1a4830ea1ff0d24351830ea1fb051c0be50fb8dfe18f436050f9a1ea37960e7806f04350fce6f283f31bb20fd46fb43f39bca43e41f98ddca1f30fe46f2cde71bca102c6e950f78bb2073c03790d7043643d6840872ea1e71bac370868aa1e31c0436050ef821e131a83fc36b0bba41fc87443fb87f60fdc80e50ed806e439a875c197034204aa874c1cf00e6086a873c58b06fd4396207858b0bb20d9c0e7806f006e086c3ae837e8f3b1f343ce473f8f9a1cfa871c6210c3e1bea870c1d7021603ac0fa856d04d91d063cf87870e81437e2b5856d0d5d41ae2d8906aa1bb03ec0b050db89ba155a86cc70506a9435e03790a0a1ab42043a750d38d3a1c4c37d50d18cee19f437d50cf838a433606080dea197432c10281ff1d55432e79781fb1da504ce09985910b1a4092099cefd0b123bfa097c12f033204ca864c0f3090d0abe1a182aea1670cfc85941f383a6016c12081f2a18f0acc83543e1829205141f050c58f121d9640a8764a18706740d780de8e8b202c3a241918c9e064234ec69f0d3a15f2860c1d303e542fe03d83e2a0d7074c83550bd8d4214e436650bb8bfa078411c44398aaa031c21c50b980f60f9285bc7910fab1f5c3ea50b586860b44859c1bd06b106461a181e10bfa08e40c882b0a1631a6c0a082f6a15f181437d50ad8aa20d2435686fa830318d4079826c82ff05fc0cb81809db3157c76c85f2a157071406f50a98ea21cb6402872c8d1b1a8c37d46898d1a1b8c34450a78e2a1b22852c7e90ea5428e10481dca14300ac20480cf01153f1e2af8ed98fce200c3ed4e519f8e394476c509f8bb217ba84ec1bf0259425e3cc87e98fea1fa27d5c3a71f551d7684b875ca1371f9c2f74e518532394284cc66702320b0a84bc8030f2d425600a800d00d9424e2c7803b095a0dfa1c5c4190715424631986ad04dd1e8e3338119098d1b463d188030e5d0e1e02183868beb19d433d86fa8be30dcc36842b98b4e0ae402b81f48ab317d42ac85f0a11f175c1fc85f28da3179c04283e28873184421c438586de0e12367c6cf0dc21b42846c5550871422e2f790898c2a1732843c8030f4542161b7838aa103200c3ae47e38bb24202002c0050002176410c47b7821e06c2393c7270f6d1c8e39187e28f431c8c3d0508386de0e22840c7e70be541fe1e8907d8e561d8283dc5f320f31e8c40187e68f57165477f472b8e561eaa83bcdaf0b2a36d23acc8030eb11d7e3fa875e8e771fbc39d50758226045c0135073822a0444013507182160424013506d8d420524282506b80b607d2553c55107aa10e21abc33f06ad295655382d905960b5c52a4aa7a0d62a9c1668a68a0d70b3c16d8a4aa0d305140a483e483bb072c0ee427384e641ac8368ef304ea3e0a139d069051609cc1438ecea0df11ac493506d84f20a3c761506b9ee641a6834827f052a3b02834cee104f63dea7b9ced11ee60a0c7d2506788be112457f506588a6115c21f89d0a0c3010c8305063a0c64194015802f1b2541968318ce5006a333a831c02d006600e46685061882a0e2a82fc1bd06a9) (q (ReplayFast.packedGroup 6 0x214110522f978a0d2c1a6922f0ac207c291cc3ef0bdd48de2ec87daa46b48a45e2523380164212918c00f210948be9178bc4a15342a40ee522f86960d34842800b03dd48b60048754a4570d2c1a685b100b607da914c34b069a440a913c5650711489600a80aea4471d3c3aa8753210e1cd43f483d1011611442f75221896e487e028839e87a701cc2ee83d2a43b0c5c1928ac8a437186c2f75219880217ca90bc56d0b9d48562ca8382a4270d241a580f30c6a09c2908c0412109483e2ca8386811f01bc047520d8bb23792399c7330ea5482e25b8c478b4a0e7a5ffc59507112f165e28c4705322ffa904c34b069a481e02781eea40b0c8c3e6520386821a5c3ee51cb8336068c8e552018632041c32a825f05960abc3e691ff8ee61e228c4d18903b91d4631987508d871a5c36151fd834214228fdc10f025547e603f8075083d47de0a986ad0a0944463819110a3eb02ec05e8026a3e705140a191f180d601a401351ef827647b634b82f6a3d70cc487f51e98cca0b1a158c655020e0ac28f3c52902c547963bb8780a3c714a454251e18a3a14645a04b3188be2cc2516c45f088e28b28efc11909954776326866ca083050c0bb500587e60fec802840f208103b607880ed0361476e29285270a3e28e28ecc349028e06c28ebc147061d2cc62238b30a3ab1844063843aa37f041c8df519f8666467a8b1c1bd22c5474e34d917c93ab27544f8844b16592756230844713a944360a3910c8ba704f428c90dc8ba317442b085d2a39f473c0a68268a3a301140f651cf8302473c13551b9a37205828e7c6330a09424637590910585473615f866104dd472e0568176a393097c85851c78efa42c28e2c1190991470e08784c8a223155c88886c0a3830dd41b98502a37f195415751bd829a06c2283c5072377068c84651b98e8e1e0a8dbc1a30a0d46d639b879ea36700243b05199869246628d8cff11cc612b47ed51af80820e128b4c6a122d146b67a081fb1de146ae086812ca3530d5c0b191a78e8e1e428d2c21d0451468e08784caa32304ec8c851a1828605140135191863e46428cfc14721fd467637186eb0d9943f62f9869f8e6e1fb20bec0ad21fa05f436681450d3e0884114519b8cbe1bea8ccc6a7061a1d4631786fa8e471c8c3a8474ba0d210f2395c72b0e95465e2f28220a32b1aac187519382760c5c0b15173864a45ca8c8c69705f11ede2a987b6a31f0d5c361918d8fea1e2a8c5c043070946263ab879ea30f06a409443cd8d360f3427651858d5a14228c1c09d012a009a8c0c5450a0d45fe08682c28e931d24408517d828213b28bdc19b035204aa8bcc5a722ef013c86051758b4e43028b9c70506ad45c62d8839ea2df068c06f516d827a14748b5c69509d945a61ea8506a2cf0f5421c51658e1e0d5a8b1c71106ad4586097915f821a0b928aec22708491fc63c987f0a2b7013403651598c0608e28abc5a7222944ee2d285cea2731c9c3cd5137865209ba894c69509d544463fa87d0a20f028c0bc474d8bb237943b1874ca203109420f83d50a8143b63ee87ce809b012c02681b0a1cf00243a550e1832a1f7a86dc609087543663048622a16b339424c8d1aa15f1df417b507f81e618d4137505f8d8216243614245869a091240dc64d227120661a5910683230b540c848179e9244a240ac70921b5204e2a8913a9017152c89b43fb87fa0fea404c40f21d9201634f90ae900701cc83f47fd868a44023f7c34d22211f5e08690e08f9b0cfc86c47c786ce439a1acc71121690d0e19f8358846f0d1411b4217839e085a10dc1cf043508660e7821885630d0c15841ed839a07b20f5c1cd03d507a60e681e884730d1411c4233868a08ca1e8c36b07a10ab61a182ac85570d0c1554235868a08d23cac33f20bd0d5619f835486a70cfc1a94351867e0d421bfc36706fd11c61b6847087230da41c8446d86da11b223ac36d08e911be1b6846e89db152c27647938f2a1e4a3c2c7950f091dee3ca877a8edb1e543b641958fae06523a3c7d70e8d1e1e3eb87c68e7b1f5c39e47578f0e1d5a39bc7870e6d00263e680088e6b1f3439a47b98f9a1ee23b4c7ef0ed11dc63fe87708f7f1ff43df47f5901620223e2c80b0f891dfe405877e8fbb20543ee4729902a1ca23e1c8150f851df640a877c8ee720543b947cb8fea1f2a3d3c7f50f4d1cce3fa87328f5b20143d647db90061f6a390c8030e411ec640187b08dbf206c36f47e1902e1b7a3efc8190dbd1f7640986de8abf1f742af47db8fb6157a3a6c7e10abd1d2e3ef855e832b1d340ca47298e960652004c72900111c9639280088e431c840045155884a0f9217ac34105e90bde1a082f685f30d0417c44eb8a9613aa259c54d096512d62a684b4a0cf115483343d386d60f4a1e7c36b079d11ce1b684728aaf15242ab500b837a402a899c34922650e261b78388a2170d1c885511583a644521c5c36f071543be2a990eea237075488d510d86924432863c5b1218d42ce38890b2a1d3177487443e186e60f82864c635219142e61b990b8a1270d9c849509183ae4242858c341216142fe1b990be870f0dbc1c351538b2a420a836c53920d9091e1a68246887b155421e506186e64182280c5510a010e0e1b7838287cf0dcc1f343df86e60f7a21bc555086d10d62aa84348877155421d42c18696) (ReplayFast.packedGroup 6 0x301614c82851809484e28989daa3d70c4c0bb514994ee29fc2268a80a147484c5194c9386b630f2592cb25167a113c4ef4c658aca003c8414c4986b60b92621c21d23d52de61d68b78974b48f41cd4b79974a2de261fc02f214530f615982e4974b30f45d292392292089c6324c3da472310c8a48c651832161c02785b52496324c1118c4900de176483b87e7210208641158281051a07bc61e82b3187d452691c8c190b6a452292ec04f18b14526149924a98b300fc06d806c989f0acc13680171c6130f62a98555189e452461e4b79878e2de25c3c5530aaa0e625bcc5530aaa2e1c8a48b78987f154c2aa8c59229230fa5d2c5530aaa2e9292dc043210548de0e78581246d49662948b38a4af10a43f39255a10e1662929d239183107ae2cd8045040607aa851c587214549460de8711068642dc805524d875a2fca925cbf3075a2f7c91c83c716e146d604791b50f8d491e39287a70b3149060ba86caa473154c2aa9218a44715b41364c3185ce0cf25f9cc3117e5332604285e707cd03fe01980e506da125c07f88089863332414c8c30a31300f48c4837e96430b1413547418aa615545908447166903fe3a080fea437039431390e6a31b1c3c1a950c9a31a1b025d8c37521912e965d8914917494866028839aa42728e42888a30a41b1ab40a9830ea31f1c1434a918ea3bf162c923517180b645c28e8c7190d151a3638a868ca2df065c8b751b38b4e38c2682c77f05ed33ae6758283050a3392675cceb053234128d4c0710bae488a86ac5a507391cfe39f80fea117421c3f3908aa16b0e3c1c1507b8e321a0c687c6f10c45300e350850088e7179c1f2438f80860104014800f06ee15fc2b283810b2a0e3c23984991806343c6c890b5189a338a83bc40924353dc61d68d769a1f003c014847309320f1c6014c7f8812033c0484c0381ca15942bf836d1805302e03883fd011511ce2b2857f08e6302a63dc7190df531de092811f0361248629e81490a891eee29e85450ec7052428443d187e20f423a6c5d70c3648e21c7c00f18ee0e3c239c3c708e5166603885d718f511ce1b68cfd19ca33fc6678627039615942bf8283052a0a3c6758cef19da09b413782b305ce0bec6738ce90b361d321c7c5650ac615fc2b08029001e003400580e518fe189c1e382991a32334414b8d09071e1eec3b182851a0a09bc17382fb241a340a1c7c36d08e211cc25784e7073e0f946868d0f0b3201c42eb83fd12420e3c8734e31856607d2660c6a30d9532ae2cd91d098ff31fc1e38ce298ff31fc1e38d9098ff15942bf8029001e0f1c68d8c4d85020a4c69f8d5b18fe09bc69682e705f607f46268d3498ff0a3413682b31a9931ee1fe83d098ef15942bf8029001e0db460580e518f6300e78c8df91b1e072c014800f05020a4c1468c031f323fdc7e882b304de3d6c17d81fb008a3dc463b81dc98f700a40078c7b05323c5a63dc56518f60a6483b4c7b81ca0db414c8d17050a0a5c1488ecb1dde3b74136826f05660b9c17d8eb11d7a073402285d900de46cc6f24c69875e3c0a605ce9d1d3e384467d8da305060a541478c0b1c82399c72a826f05660b9c17d8e251c6207ec626c5d903ba43546f24c0b850609b47204c03850209b47cc4bc9821e13125d3c66723bd2e7e03885d707fa41ec1e8479d97922fbc1138b9f0f3a0a045d34bd3836a46a25e4cbef0f3a2f24626828117a52f265f7879d052609ec5e448018f2620025f7c79d18062fbc5df827d1815307e385834297df089c5d14bbb896e0e7a3dcc31f156d1e765dd8bef1746484c60f8c0f06920d2c1a6834704d209ac070801d177e18942b98221186e300463487b9067a05d43ce8c2b0d6e30ca3dccc37183e303c5df86b10f3b30cc2ec8c7b0f3a1ee41f4909298f71fac90c47b9892e1ee43ce84732126139c1fa90b9183531a661b8bbf052e302a5f7cbbb181e162c6194bbb9776164c2c68c7a977731fc5eb924117de2eec5eb8c7f24822fbc14c8b9e97df2fbc655829907d20d241a5829304d2492463481751982332a655c299007a484c1a6834719560dfc3cc87e904b608946658615213e312a655c49719554926007801d015d491e1bf90970bdd49161a5834705c92fbe1a4834b17de49145e7924704e2003c00b924b024e4922925c1ab033a01b40955247a48a2f3c90b8681076e2f9a90bc565242d4916113828717a549065eb924124962e7a920c28d17ae49149209247173d4906925924d05324902926d24b249a493e14c8c60a49b484c0d586f5024e131c9268299196d49362518a7d09aa29fa925c0db24930eec5b6524596fe07ec9228b9f01b62db2922d245248f0a645dd524596fe07ec14c80db1731490e12b85cca4830eec5cc4cc18816330263fc3b917af31fc14c8bd6a46b0d341a3825a978b42942f74b7f96fe2f1437c86e9246a188c1a68347247f029412d4bc5978a48d490486f90dd20d341a390c30c46096a91ec00b210548be1a683472186096a5bfcbc524522dfa916c573044148ae07180e51806484c60f4b7f978a48bc5bf4aad85a22ab2646c4ef08fd31de037922c8e471c8c2e14c6d86920d2c1a68b9184d609a42b6801703ed2dfe9158b7f18ee323490483a917212e0e037808a96ff31b45c1920916fd2e0e91583a724122e0a636d22b076a0f04636523b8bce))) (q (q (ReplayFast.packedGroup 6 0x6c2802c3410c9e0b3c12f86df0ef61e14208d285081b062c17b43fb8c761374290911087e70fcc80283fb082210348034801900219ba9a0c327137d3ed683f8ba69a0b0cec37686e50a761b323bacd050ee9287e18d831d143d2af6191831d15791de63858fb48ed31da43bc52fb8a2a4bea902c63d0dfe06e416c92051002477255cc69515714cfe0a3832f06194cc69988026a67b03cc242533ba632132a99cc3230642266299bc39500b9275e22389d6a4e349c44dc53358022007c057522580164892982d305088e114c48f52e78dda1bc4973533384be46e27e2ce0d006a367a7dac6ff15f13eae7da8fab1f894cc637c86f701d64b3a997c08126414cb62f5905a874316a41d0532b87ee39e2994ce13050a3b32993c0c1086d4c96384870b15e94c8e1418e42a5631c2c95853218bc2088298fc5a90731184e2b08612942f0c541908323142d184e2b18612a60b24bc21f8942a53f0c8c94f51a7836a0c8498291a702bd01de03b807503614c76005800d019126864d2844713414c6e07782fd04d14c6602a839ca62f097c8df4aef952213545444ae195de137c5704b5189c213545a853158af612123e9c4e10fa5336e1e08cda811b152404687b495971a54565531386ea47dc4b8531183ae0b1a2e9c3210ba54c3e0f082b0a61b16842e6530b80320e72984c1e11a514c1e0b383af1c114c160da832106a94c0e2b685730c254bee2a783cd0d364bea980c2c30582045486047498a5e1d223e9c6ff036e1f4a86ec13b0636437297fd12d0cdd1f4e19385290c7a1f4c2ab52fda4061a5c18f88070d814bee3e287e0a37345cc18f813b23714be62d085c8a4d7183c93552f78dfe18ec33652f5898e130c08b839ca5e70a5c7884ec9850a3b22369c69b028213aa339cf0307523bea337c6730da619ba978c3190d2e4bbe31d86c0a5db06dc4c652eb8c8218f454247d38fa61f443fd87f50cda1b5c87d52d989924b6426152e98c822c7a973c5090342132a972c695027a1d26360874902c14b8631e92e0a5c749bc7a55273a4e6408c1d690008ff31fe433652b3803a005c0644ecb82320b1a720ce3b1c120ed40b34107820e12ca71dce411c763b2c78c416782ce4aca970c6bf0dae19b296fc051086d3b2e14282991d954b761d18efa9a7b345c1418d3ca5b714a41928090a5b3044c24252d783420b1a96ac641223d1fe63fa87f89c7739047084e099c763822969c3c1076a3bd2968c03d06fd2b762248adca59f03bc0d846b98d7a1ae47e652cd82a6052c24252cb82320b12964c4df0c7619ca002c7e70fda42043ab800503b9385e70b82831c4d4aa607792a8a58f1f143c54733806a1ccc5c152c5806a0004399c73303b933ae34085d082cf33ac67f82811a7d05960b2818302cd4b0e37686e50d951f6607d87d8954b0b545524a5394ce0b4c52952c180ae07d295fced30776341a95ec2e30ba13c1620c83849d8f0a146ff4e099e0a38241428ec6a57741fc16352b98a6a1b2295bc15306214ad602d90c095bf2b7c2238af48f571eac1dd8d1aa56733ac68d52b186aa4abe400867095cf2b9c0488b3ca55b35dc6c783a71ad54aae02c84bf073d4aa617e826ea54f1bfc31e866ca54b37f4876c2851d4942de68d83a91e091e560168d0a8ebb4a2c3ae83668123402c85b8794811b1a6c87640018122000404652a380a24352950c417217d4a7e31e82d91f494a76812904507ee37ea94dc0eb04d94a660e08176a52f01441ce4e318aca15841598e31002e09c27f3c02f1fcd46a61f791a88e9b16343a64c7f805631fa83bc58120ed479e0db91e69037135c40d47b5836e1ed2931c51324c54a5601a81dc8d1b0d2434651ef8b021d328f0c51323c10f360a083cc902b152440a50bb868a42ea655c203195545ce18f91eea2d306d48b948098a6a45a21b3c36710111e563888794a527030486d506d8aa241b2622cb7918894a46948929312020c5c442529386320c94432529191ce247418f8866a51f0eb41dc8ef4a51b3ad46fe84ad1d554a2e03785d904314a2627783e4a38b199c8e252878b42168c37d52118b2a4842942c64f055d4a0e10e920ca503052428249cf939e11842258b28939f279c22389cea4ff0a341488d1aa05715bc2b385c89adb40ac1e383ad1ad940ae81583af1af549f602c839a9adf35bc1dd83af1ff535be6b783a31ac5274e0d0819902f127464e989d10896118c59549d193a6274422489eea4f7177c1f349d388c2117c22389d2a4f314dc24252778b520e7293ac0550361270683289c1138e112c57f49c188c2111c4e049c9a4ea118422f8453139149d693a89ef08aa271a93ac46308ae2c5a938c44b15b935ce93892751ae60eb46b35275a4ea49c61dd9270a4eb35cc6ae527387460ee481b4e3b9c760a0c1408e829c7738ec14c8f8c9c8349cc7cc82991c8149ce14182811d3d49c61e383af1ffd35ce1dc83a31ae549be1e083a91e9d42a65bf81fd03f231727f3c1fb2152019a7eec75104dd1f2e2aa80c103611ed6289855688171f2c3da43f987f2102c1fa8fe687f33f741fc8fd6853f097c14f526d8bce021429d853907c949ae306857ca4d3020c27b83e4a4cf1b9437686c8a4cb1c4c3414813838a204c8f891bd8aa246f2931c13d24bd49860db8160a4bf06dc0b15193836a464a918c5652461) (ReplayFast.packedGroup 6 0x15765fd8041199a15745de93cd1972420c2b08595198e0eb430d8c9500a2487c25b8cad24aa1c9c3d753cd8aba2ef40208ccd0a9e152c2a483c30756331c64a859524224f3420a8ca10bae0f3c3d287ad08ce032c9ca525588de124c1c28419198515765fd8041199a153c2a5854d17fe420c1c28cc70ac20eb41e1861b192a32e4028921f096e32b407287af0e4e11bc23a84930aba330c83b84130fce495465047af8a9e15243d78467019601b2237c54b0a9a039423753cfa10e1f9c8f753cd8c2a4e0a9e5c53b25314f1e27984850902197c8e153b989c64ee29e2d23b211911ce1a5865d0df502160428472a77f016c9e352d38b8e17142be4e39a77e0a641418e388ce74f149698672a793049c72053c78b620e729e2cd171a160e9c68653c38cc613229e0c3b31c114efe70382851d8945662b585630b9d26263a8826a92b325644ae864113112566322863d12b118b6318862d0df52c26585863d1611179e2d381f4861f42e435585e7061d02e605c915895bf0c9456f53bd8e8a1e2c1a853bb8cb2195c2be4c0b85c22062368cc0b0da21662763c7130d913ade7638eb6803f007c1f24c5581121e725d4cba9080631529dcc65b099111f623e8508a36b103c8da53b78086454a9dac399263e4ece2d686faa7634a1c2e453af8b7a38ea9d6c1d3048d4eae008801900d94ea602a839a956f0c741918ab6a74f06e41ab53a58aca420a9d1c10d02514e860dc8800a73f15849cb8434a73b16ec3385377a6ee408a985c57126154e6e036804b00a210ea9ccc399272f0e7c02a908ca72b01440365393950616ec54052afa55e0d0a94cc33b0d9d1bde0509298881b178c1ef4183830a060c37b42af8f1a1e243bb877d081a0aba9c8c1c706c54e3e37686e10c454aee08c91c50f46422c95d538d838e0cdc885538b8a76279c22c89c4a7134cf416353878b8e171434e5385821a0b1a5bccb7917e54e0e2d285cca70341541da903093f70c644fd535b93fa29ac18f8a56a64b2a2c549851d1409280e2918a029f4f3e9c7d783a31f71206e286881aa597164c9ad47798e121de295ac70726494a562c69294a21b199c965508b8b624ad2199c3332219313601a8c4c953f1634845417d8a7605f2526ca4d15522a7c56c4aa985a20b745544a9f85aa2a7a6e9cfa7076e3eba580cdd3160137366e68401081237126e6cfb1080637329bfc7090aad3abe10082071d5d419e79c81fd1dc13cce7998fc903fa3b6a803c5a10b2a17326f3c1d504512cae1088b178eb61e3252cc9ff14b20c5c5304b0196020fc42019006960337741f58de6887f2c5c833843f088e2c02244c8171e92128c2448e8e95c72b9450d851315c52c5e8338b17087f419c229843f16554df60278fa88a37146c2938b38a6f7020c27e8154a6f328340f08a0a9bab12646ea5377a09e125c74f4d33a6ee34cc70a5377892a12b470553759fee3d0c0fe8ef2a6e7408c0fe8f4ca6e3381c70e81fd1ced4db61698a4e9e2b4db4559c2d105ba2aca693cd271e2a08240fd8f548b5716ac0f84a5d94ba299a9b7cf471ea529365398a6105a62932695cd2b1dbe4dbc68c4d2ba6e24dbc0fc8d2aa6e3352c0fd8f36a6df08140ff8eb29ba70fbc20484011ba5378e20483ef1bc543d686b90f525153a9e7538f591e2e07ec6c64ea79d4e34640fe8d2a9d4f0824753536d95ee0b54551536b94ca29441698a90a6d306f40db89fca6cf0f041d49036968717042df8b42a6cb123424f904a9d17129424e848b1d154d8e2528cf09a4f349c68a81fd1b114d866da81fb1b71280e2868a02a6bf08140fd8f38a6bb07fc75a4cd399a607f466f53599b6a080c6d44f159e26080c7574f099e12383c24c8f149d63387c0fd93589d5b41c489a4ea79d66080c78b4e4f808a011c75648959c92396424a8e4e90bf217c45181bd1129347e2c3905c9a033a9c68f8d171a0208046834d1f9a3e081c0fc8d289a3f347c6a44ea79d4e082c0ff82051d613a9e9ae8ea704063b729aec20903f63cd26bcc3eb080235e29adc58b0b0a3c5a7e1c5870b1a164c8104fa98b56430268fc1fd1a3d35fe6bf84ad092e3f0a6bfcfb309323ea2024c049039a01cc8734d619ac233c467a849519fd35866b084ad092e35fa6b0cd6b09323582699c4971e19347669981fd1a3934869ad8d571a1207f4690535ba6b63bbc1018ea8a6b707ec1048f3ea6b3387c1018f19201e384277bcef71c0e126477f4a5d94ba0c5c5034fe7808a3f9a8d1d1a309c94d2e18b934aa6af294c54a4931a6ae114c22f8930a6af24b422a897295df2bbc9aac4d909c22a1a791cf2308a6117c5384f23951e11545374b1d8b8216fc58e4ebd9cee0eec67d4ea39d7a080c1048ea29d7b3af40fd8f229fbf3f7c6ab83b91a9d3f7e1e383bb1fbd4cc60eb9330a67b18d499e5353807233c287ec5d900de43f404553518b1604ca9a7c31711f12b5e56b845508be2b529a6c51316054d2e09d8bd2a69304a4097810f09c93e9e1dc83ad1f4d2006385880106854d1e0768480a68b3a2c24a8e7495bf04f4289926095bb2b7c22f8adca2cb2c5c1bc8b3c95af2b5c2298af48fe31b9437886848c3b1c3c30e87f122c94d0e0cc81a901bd4446052841e95a30c545684b3196622d642248b2c8eeb0cec85e46f78eea4a122f0c6f90dee1784110932f00fa)) (q (ReplayFast.packedGroup 6 0xb45a48b2f0d42429c2e84b498a920f542a7863b1645278e2a585490f372ce42a4854b005a1e6c3208b548fe7030421d479b89c62ef2393c38916de2f8c1d784b717b911b62378cbc88cf152c2a6854908ce11b45a3854f0a9a191e2a483d5164d11b6233846d0a67153c2a68549161a2c9c22a845716964a4c4f2446d88ce15342a48b0d08ce0dcc2a7854d0a9211b427a8533164e10b4323872708aa2d2a393c54d0a922584070854709ca4eec63d46478f5a038437487270706487c3238b628e4f151c2d285ad16d21bea299c56b07ba0e62236c4670a96153422a84571692095c4f1446781c2152c2a48bc10a6611b423390b907ca00348428bab1622102463e4467882611b43d68c790a6603842a7854b0a92119c5948b5308c6279c060872688cf11b4209853317820dcc3d68c7901c2153c2a5854912d22ca45f086091516119c2d285a718de475421d8c41075e2a6c0d48b8103c2132c0938aaf267a42622e4d2f90b92169421d4727a7064c3421d446d8a662f04393846d01060f9c016854b0a922ce425684950f3612dc5f1479b834610ec30487ad01c21e6a393c533005a152c2a48727182e2ce2393c0e10f5a14cc2a7854b0a922ca40cd84b708761b943768609005a2ce425687268f370e8c9868c8e8e4f06742a384e327622fc2236c53308da12dc016854b0a922ce425683a317b911b6016858f0a662f043f983e9082e2d7c24a846d0e4e1e6c849837f006e2e825afc533005a152c2a48be3095a2ce23f9c54b21720f9403f87f317c62ecc256840316051fce2c7849508da1c9c3cd87f3080600dc1bf47f38a8e2d840d884bf07462eba323c3bb16bd14ce016853309de305c01687ad0a6630742a48b0508022dac66285490a6600b460e8b05080213bc65480e106e62f042a4895317c214cc0168c1d160a100c2008be91772191c2a2817518ce0a5c5fb46478a922c142018401177211b43d887f30c4e163c27785470d6241b432386690776468c5cb810f19012fa60168bc10a663074277854f0a9242fc5f48403176612545914c1d89de153c2a483d51646305e256849517c514ce277802d0a9e1524299841307aa31c46508b2298234a1c2be45338a6613bc070802d07061eba299c4f70a652f862d1865f0af914ce0708549160a153c5918383021e2d8c22b853313b92f065e083db07ba13dc5f08be9081210040709065070607145b18bab01aa1eda5f4c54f0a922bfa5f0c7ad01c233141c18c7d07460eec64892a3172d2f065f48bc101c20e0c63e802d0a96152459c84ad17ed2f065f480e117820e0c5f04be98a9e152c2a483d716512f862a58549162214f429f8401081211749c580a117552f062f180e10a9e152c2a48b5316520f5c588840108120e0c5d5853d0a7e1c549204bbd8a9615342a48b46977708ec84547ad977600b41dc8c1107721eb25ddc02d01c20e241e38b6f05322dd25cdc38917092e2e35b85588f5f328463847a9993e31d23a6c49d18e917b65f684a51961157624e84ab17d10386016855d0b2a038466283c707862e5c65a8c35051e049c62f40e18b2a038465c8c2e88df12ac5f8438f89322fc2070c57f075a0f1c1e1861b01c21d341c7838507d211bc60e829917c111be23785ed0f521c9c322846c8e9b15845cd87af07d22e2c5dd846f210e1f9c3a64bbb9712326c9108c868bdb175c23790790bd92e2e1f48c99279e11ba3d7c561171503861e183c7075a158407087af17170e148d7800b170a2e345dd8b8a8f5f15845cd85650f5d2e6e5ba8c17184e488461047af97822e3c1ea87ae971f0e6494b8b8d096e2e2a3d7c7af171a32545c547afa43e2ef45cd40e18c360f1c1d685690ace15842a5854d0c4e0e3c8de838507d2104c5c78c8b00a24a5c3d783d90e4e038401351bd880a102a89cc609211f1c6431150898e32196c3414ccd8c124e6a070c0e108e9331e0209394998710bc98c4cb985322fc2656c7e7211d328624c8bd8973f19145cf4c9f89562f622aec55d0059325625b847e88db152c2a6862708d9320601f90b9085e01ec27b81b101b202ba299c1c50f95102e2a5854d0c4e1244299840b08d914ce2a585490d6e124429947ad85322f622aec55d0f5a2f623d9c463213d01e603c80268f5b157414c8c108abb0eec1db83a30aba1ecc3d68c2717370a645f447ad8aca15845cd8b75170a00f43d68b8b096e0e7c5fdc01722111eb62a5854d0f592e6e5cd8bc1182d1eb624a86270f5a1f1a5e0c29917b92e6e2b0921f096e2e6c6108561243e2ef625b829917c52e6e2bf854b0a9a1254313846d0e4e1e6c1bf9093007a2f023d9c57f0ac2152c2a68c91186a2e5c65a921f007a12dc65484950c4e0dfc3d6d13908d915762b485670ac615841f4840307fe10041f58bb9197e2dac6488b97196a327c950842f007e014495590b900f6009c09191bc805b00b42ae8c80805b00b42008ccc8abb00b41f48ccd0812462c5de407580ea01ec846446f8a9e152c2eb83ce805b2fec0168c8100760eec1dc83b707462e6c6638cb9192a169490f84b7195a125c23787270f360dfc2bf846789c6173a016cbfb0a9e15745cd83c7075e0f140168cc7192a32e42ca85a52106002c021839f177a12dc0678cad08ce11bc24992151986104c66686d11941119e2ca854f0a921ecc3d6908908cd) (ReplayFast.packedGroup 6 0x14cc5c783bb18e50e3e1c7843308aa11dc1ba809f01c2151c323838321060f54008926b0869191e3238c7307463222323c3ab076e31ba2a3c38f0866115423b8375013e038401685490726151c1ea83dd09de0e0c2be892d12a60de43a68c728a8f11541c9838f086611dc1ba809f0f5a03842a7854b0a8e0e0c1c4908307d200442be85d50db60f146598c9b184e191c65a46db8a9e152c5c48b9316ea2e5c323ca9f079d151e22a8393071e1304219837501c211b436d83b70a66157484680c10b9a2d8c2a386468db711b422a8393071e13042198375013e03842a38b6518e60eec5c6855d211a03042e686478b9e17b638c86fb2756119a2aec60926191156219809f08aa0f5436d85ed08da169490f855c8bdb10cc22a83d50db6027c3d680e10bda32cc2d286468db715342a48b608bdb03841d583c517361eb407085ed0c8f48f41cf45ed8b4a13261c48b9288ab15342a48454871f10cc2a6854909920e3c1ea8455961a115422b8b4b04ae27922aec53318e60eec5c64533878a0edc5c0438f8a9a152426484330f5a038401685330a12068c8468609166a4c341c74533886615342a484c912c2258c3d680e1005a1bb423384350b4a0e3c59a44c98866027c25f84c90de21bb421691fd098d1326087809f097e0e4c1b8843301c2131c375865f08f642341ee83d50afa0044842846d013e12fc1c980e1098e196c2e7447b834610bc2844433813e03842a7854b0a9a15242198b47165212fc1c9847b0992157426380c10dc6196c4f384630a6511ee04f843308f515762a4854b013e10cc2a68b470a9e2ca425f839312d225ac070908d0992131c371865f0cb615f41eb8b1108aa14ce5a985038b9e188a264c54b0a9215340878b46897f131426181a90de210ea23dc54b0a9215345a386f121dd007e00f857c88db027c3d6846c88df18249c386fa88db32cc1db8c788867027c070802d0a9e152c2a68549168e2ca4219839507261304237846d033606bc06080c3085e279c22b846316222d4c264847b001e12142a585470a9212fc316871916a911ee2a4854b12d215345a383750a8e009c23d857d1672157440285ed083e02b42a044c9a106152c2a4854d168e01048fd446d8a96152404f80e1005a11b45888b3906f20e0c63984a517b111b62a7854b0a922ca4237908d0a9a2d1c21984c1072625a41ba809f0f5a0384016854707ae15f43188b3908da173425f8b550e321bec2398a8b069a2dfc55781e1153512fe2a585491672151c31d84df16ae2d9438a862c88db11b46598413094231e2237c54b0a9215345a384330982153c594809f0f5a0384372860916724c342a585490d0632cc26f8b54886715242a5854f165215345a38375013e10cc21d86f1238510ce2a4854b12d2153c594854d168e027c07081a901824f0c26489e70de2197c22b84350afa0f5c588438f871e329a04fc54b0a92027c3cd43db886a10dc378818f8352132a04fcaff07b603842a6854916ce027c1ba818f08662d3c4bd87a888672bfc1ed8b67013e063c304837501c210cc5af85350a6624c43d4443387b62bfc5b3809f031e182430780e10a9a152425b839f1696002c22a9083161a14d420d418f8a9a152484684350346030425b89e5169e115c4048b0c813f2d9c57f83db01c215245b4846f06e2027c8468647034625ec0c4c6a10a11027e1ed86ed0a121d8c57f8b6716d211bc21986f9072a12fc25e83710a062d242a487af08aa118c0c4853513e625ec04f41898c121bb4285872701c21b6c0c781890a9224c45128ac324d618dc12e90dd063642bc3a147af87b62bfc3048b670a061c9c070802d0a922d6c29a838322ca1eba5b4c5030a9a15245a786a10a6a142458681a308aa42343048b4a96cf1c9c322802c813f05340a8819706e2009c04f881321992d8621a93270c1227942318b4a96bf10d421b86ed236d140e28085030dda46ea5a4c15323092bfe01687270a92153c2a68b2709c6190459647278a96152459c854f0a922c8c07083db0e4e152457f843506e2254c3234aff8c121bb437880e107b61c9c2a4895312aa2cf4935845508c611dc58289dd25ce142431b80c1072a065c0a89331013e43344f1c389083d1ea623b926a8e4f15342a48b348c8f10d484684b70726068c233850888df4b9c21a44678d4a1aa42be440b8c1242321edc3db08ce1eb40168549081632f42378c7907fe129c582446f88161eb4070872708ce1eb42058cbd07b600b42a4840708de2c12205c3db01c20e0c3d4840b0a920f6c233802d160a2d7c2538bec881700b423383db0c8e1ea42a7854915fe152c5888c7518fa1adc2058b1b18e21a8493386c9096e1c5421d8941818227223d4c3db0f520ffc20284071772483c63e47a987b603841c1846718ea100465f4727a0c22ed2323c5490a9a2cd41ed8b0d08ce0384016838306f21ea21edc54f0a9a0f6c32389e287b72d845a489e307aa0f6c23380e1005a153c2a3854912822cb433d8b230e4e2d9c5b48ca509322fb25b4c37316d11c9e2a7854913c60f545a48b2d16462d8433d894107b60dcc070802d0a8e129c24884ab0e4e2d8c6388b6989f611dc6084b6193c60f5423387ad16c200b25a4c9e307aa119c3d6802d16922d862a7854908da2c8a5afc4ad095631d25a4c9e30a92153c1ea866908ce)))) (q (q (q (ReplayFast.packedGroup 6 0x46e6214836f06e23a0c24a8e6ca36f111c22f89449c53250c22489748f6b1c243da4dff9bfe38a41418e3286570cac7c151aba356117c4c251b18ace15bc2e751ab888e32cc4a5519b9966326a652c37106ea19343278ca492bf15342a5895ea27f0c7c89f493d86e20dd446a8ba712794626129883e913b0dc41ba889d174e222a85ac2552169461612c8852a2cb0b34987513b86de0dc406d8d72a2174d3c43e4fff834204b2647c3c31ffd2f265e48c8f12a932462fd85fd128632444614bc989aa13345e4896309b6253285fc3f71fd542e643e853b125d42d618c883ea15f1174429503d92ae1194424502f88ca116c6598932a00b0b7c1a78c95228e44ba7e1c6950e0a1b027dac1b323712f261b883751791069e0d386fa858319741604f83828e0c2277ecf8306e23bf47c8c3a3077240ba77ecddd0036159c2b780131df93e0e1b78ef920320a647394efda48601b2765c06d1bb93a562c991889ceb3be41d18f009c7f228c71ec447113138e614a82931d2d37ee12a883e9bef029420e4df189d232244954de384a601b25e2c02f0b1a2f140ee4ddd86de0dc46b74cc5849a33068a38b8c997f1bac3708686997b0dbc1ba8f49203232e674b84972091245637586ca920f01b46b9483f922a20fc1b88373264e111c48340a386de14ec0518424996f14d4601491986e20dcc993483f923220fa0c4c37306ea062248cc9191229122626684889233119422789191966241a65ac0a3083d32ce1b8837318f932561258c9499632e4c5c74ca9857607d2653d35904124d82652c8dd174e258a596c3731659328e291850d1056321c4274ca1994225e4386898099431c1c3848974993f252c4be844112711af67538d270d7a348219cc1c30672442a64ac2491929300e1b983751805326e22d84451285326664c852f0a52255264cc8730a4221f264ac24d19291d2607d86450e91325664889071232114441f4c918c220dc41b980c70879323e1ba84db09be13444bc8c8b9782258a644c0ad0845321e0a491c0990314ac28a897098fb182421a4c7b91ae2e9c4a64c79837e05ea63ad18b02f131ce17091aa98e306fc8ec4c6f8a5e2892633cc671522137c53f4c6789c2136c5414c5f86320fea620c00f001a05b40aa4c35978241fc8a24c2f985e0a545c74c2f985e385413f8e00985f09f414b8ece9407280c9924c278df613ec5cd4c25865e3d42610c2c5183b16b4333921e94630b7c897451f8a1e149c28f8a30982f020c1f34c118b5a196c90f4bb59c722ed2607d2db1315302e74b8e0d050638fa5fbc4ef0a812fc65dc80f30f452fb608984c697d33f0c9658efd0b023bea55fd1b1157e396c2508e6a957f128c2528fe295130c9c55f44cf89ba133c5444be78e2e330224ece7b093a39d25f1cbe31d2a12847504be3894612b482b407983aa01441b8803f00f1131e32d84c697c339dc252902297bb01c40454bd994ca0b4c52843a18c120e825ebd0b507092f06087865b09c6131a237c71308dd2ef68b891d49773199c7654bb595fe3bfa5d9c4ef26792ebe0e393a297570c7412f91c923ca46fa5d0c5e309ea0f925cdc62d09092e5e277848497270a0c14a82991c6d2e3e5c7828105263e0a5c7ce6b04f639125c6c65d18152e2632684d927392e1609d831f02c514ce38d853297033ed484c4b6f996e2dbc6124a11942e287c5084b758ae612125b7c29917cd2dae2a9919a96d31d441384b67847e43025b1c705027a14745e942358bfa07845b1823496cb0c740c14b638ed20ab25b0c2dd21652d4e278847e912b35fc44a4b29965237ec2008dde96132c2432292e8968f4cf45d34b1f8e0a1c2c58f4b2d86de2c02203c407080a3772594c40308124092593c6f126fa0b121ffc40107fd2c76078931523412bfe71c8f87050239ea538cb1d14e616ec5384ac39bc637c41f8903c955f15c42b485ca953f07549d64a9b8696044496789418cba0b0a498c595227520468d081768fef2f5c60747818b1a2f1494a43ff88060ffc6fb476f8bb217ca39fca21161614a458247218d3e023a35fc1cf00de1c8230bc5530aaa05422fbc5a70b9910460678732855f0abc72284951c790abe25684971f210a7e20a8043015d064e1ad8ec283070b3c12f864f0d2e1bfc31e84110ede1fdc403829f053a4a9c33586c10d7e127c2c081830f0245cc17b813f0b8200e40ee873f0ea9060e31e86970dfe097c1678411100e1afc32787f70cd616d43b792a7053a0abc0c187cd0eee0ab494281fd032640142fb861709c22a3c532871d0c45060e167825f030510463b9877d0821201684580c7277d1f1628b880a8f7b1f143de41518b4a0e6204fc151013d1ebe08787ad837e04aa3d4c149037e05e23cdc94121191d3659e846313b91c9e5208463132911ee21a847b2119063e0c7843a8db7089490646478ff64bda2a7c6a10d99151e0a986ad061914ce1719390899320443c9835688ef169490f446d925a115c4284455807e107a219c41721710e3e06d841c81c30b8c12d409f829a009a016c09f01c200b43238389071e0eac1e28b84871f32241d78b8c805b00b404f87ad01c21694659846d078a1322016c5490a9e0e3c2a68b27013e0384016839d001610cc97a865b165a15242a78b232106137c651849518e510ce1ce800b252e027c07084692106) (ReplayFast.packedGroup 6 0x4c12024c6a306624482010c02112ea00841f48441128a2464817885480432cb40128049004240ac89d402187d2008400980af044a467c47c846510750126024885706de0dcc046863b0bd641141f59024811b02341f4802506e20dcc1ba89031692150c59681750886252c21a86ed044a475a046c04910ae0dbc1b982d307e606240468227004a240c18f814718f10c7e1b9836f07e60fa4010801306e202bc9938c9e83130fa40c4852b069e221a169c36f06e60fcc113919d17920dc41ba91a31df907de11386ce8307215c18987d8811b18ec9964049811a32cc49d8257009102364ab837106e6110c1e64049888a2122012c02503060d0418f808d12b22554292887306de01240fb902506de0dcc2f580e912ae05d485a8fe283ef0dcc1f581f70bd637a44ab8175216a3faa0fbc373208901261b783730aad00961a0831f0af20b9c42b8025003600842ba836506de15bc1b8837306ea18ec295850104e20b4c64a822103ee0dec02442d3896a329437f8bc9096a4bc446e880d05a6191a1bdc34107d202342a2831f10ae18ec2a540e9a53a37a480483fd1bbd0126821904b203e40cc7cb8f6f1eae18ac074837b06fa167c2ee80488a972cb41b7837502ea0c7488f45018a960dc41ba8ba706820c7c29588570c760fa437f808d1792009428085fb107e12d49788963101a1fec8ee82dd1145152e1a0831f0a56215c31d836f06e6152c2abd043203e0fd482d454b86820fa4046853c87f70dbc1b891b124e50d061a0818310ae0c7c43e8873096a20fc12a8253110211944154341863e152c643834112aa25ac28b83fa8683152c643831f10ae155c4a8851106822d9446b455790ae0c7c1b783750c761484893454b86e60dd4046854b0a7a1d8c42b831f124a24bc25a883f004a155c2fdc10d05be42422abc54b10ae0c7c5b288d28a970dbc1b980ad083d12d634b81bd18bd0fee18f885706822d9446e434190ae0c7c37f869706822f241b88375174e257c1fd85fb12aa25444a68141085624ec25a87df0c0622e464a8319223912d63ea87c10f0e155c8b58185085212d2215c919196640f21fdc37106ea2e9c4af8857063e1bfc34b834106e618ec1fd8963194a25ac3e2846b0f0e40ec81687df085632444a18cb312e90fee1b88375174e152c18f869710ae0c741fd81bb037a4624425454b92be0c7c42b831d1036193431d86ff0d2e0fec36081bb037a201c4278c952406246445f8603127d0d3e2858c8719010c7e046897d011a46aa152cc891271060e0c1808d10ae2574152897d036e2f24384854a854b148c4be418382ae326418f88570dfe1a5c04682e7179215e401282a50bf6256413786c10306203446b87fb0cda0b64802883e854b023434b88570dfe0c7c31d86c1100e1df48b9880d0ff6055c173836f06ea447c19e834f192a1f3c1b78375112a09748a3912f1c3e0a9416d888a8f9f0d3c64a8bc9197a0dbc1ba82c9024e19b433791dd1ac2451c32785b51d6222723dac3db129506260c485310a5a25720c4c9390a5e2492046c85717920234601850b0f6a06243e7825704a620fc0da831705ba447465289750b7a4ac23e7c7b5011a300c285837520da0b9c5e4825310bd0626046818903460dd48368cb710fa21ac1b88373088210dc43747b5811a0dd48368cb70f6a21f4435845b10551ed60468cb71806142c42b8bc90f6a1f3c4978709036e152e2a588908f9f02340c481a306e20dcc21b8c9b10a6110442247b5811a32dc4aa892508b621222fdc85706e20dd449943cd92764c9c22e8848811b02341e6825712d6213c659844f127d0f363da808d0bf637ec4218bc920161f3c3e1891f079a32cc3e8491f9086215c5e4837106ea249440d8927174e24d446948438a1a143c49247d190ae2f2449d881b12791ed62fd808d125e1ed442b870b1966250c4a38603049a230a3dac92f107e466c8c245fb811a215c2fd83e902820b9c1b783730836107c28590b90a7602246fd870b22162f4a2fdc85717920dbc1b985fb108621cc3da85130fa21d1420f8089232637ea421c36f06e6210a2fdc36f06e617ec421c53b083517ee65985fb088e21ba2fdc50d036e2f2442b87b50a971f443a290dc811b215c046895712ea25b440d896506e20dcc1ba83db236d0236421808d12d6113449f891908ca213a046cca10682215c2a5869b011a32944aa8c910fbe1e1c2fd8e28820f11ac08345fb86de0dc41b9837507b6106c4b1850b1015023642b8bc908ca247c48c808d0bf617f449d88b51036143464a893d927a24d61699250811b3284232891f089a0232499c64d0c9e31ea046c9190682215c5e4893b103624f4327808d014621ba48fc85706e20dcc1ba88491036212c22683db1089210e4bc891f125e24cc2328842923f215c1b8837306ea24d448f898112ae25d44b6881b07b625924c0c459215d24d6221893492f3246448f8979049626042fd8603118d26066508947088225aa4bcc92f089a24ca4a3c4410682215c65292fb12a924d62208974923f250c4a28459123d215e42b91bb126a25e41b88981252611044a34857a382215a280c37306ea14244908500a38325e48dd845b126926064c091c112f146ee4bc91bb130247062328857089a24644a351bd86de0dcc88851bb9966251c4bc836f06e6113c20f80a510ad)) (q (ReplayFast.packedGroup 6 0xd4a1bac6090e32188c0098609018203140d785550cee1a0486885c50b8e0e7c21a85e3003e4b4c2f68011210a0d966b783b706e9062e00980af0c121c6406081a90336188c34085c506820f5c1e740af8182066c27180af275647ea057c01303524ee41c98bc10e3215540d786090cb61bec27180c10336188c2e391fb08ce4e6c00784848047182438c80c1035e066c2aa818b0cb62f04271862d06ca02bc01183fb01564e6c8fd402380461212057c18b0aaa182438c81af178218b4271865b0182030c0cd80af07e60fec496846110810fee00987190aaa06bc30486fb05c6188c1e692d308de0cf42f2822886cb004c0c585550c121c640d78bc10c5a196c37d84e306ca1aa4969908887e7066c06180c10316138c057860903524ee41f9842f160102be057803f23f50fce38c862309c648448fd43dd864628a21edc22306210f3600986a70d564b4a0c5c0130c121c6406081af0352066c2aa818b0c4619dc34083cd08dd0dce446806510710966413806510b9062e30487190c46004c1b982590c120b8406282e3018206bc0d4819b0aaa1a0486885c506820e7c1eb818b0d4e0f3e96983cda75604aa1c7c8ab00ca21621bac3c5075635720c5c609067a031c91d80c10452105420b80ab2736062c1e28d6e83170cf41ba818b06fa28446a7849b1aa50df628c852f0a462d5a0c5c18b06de47845718aab16662cec9008ac486eb36041d58d7086e7096430480c5018606bc2aa913921a217141cf84350bc60f9212cc01306ca096435486a525a644e212cc2590c121c640d785550df619641a0436f836e06d40d989b886cb09641b7836486e3075c0ea86ad06210dbe00880c10352066c27193b9272a47ea1b2c57106810d3e0da81b310790d0630480c5073e10d212cc6090e3206bc2aa825921a2188a12cc3dd07aa182438c82e301821a9435086ad067a0964311431f920a116c41e42b1926e116c42c425980264b4c128d3351bcd062e5198a0b145e28345008a1b22ca47fc1ac418386460c8451c40a394fe280453192db1509004e009845f08c6028c42940219d62358200dc3a31c11004e18f83db03060f3400d8341002609641e7837125260944010836511b900860c581e10041062e4618447116900860c580211185062e0c58bc906de0dcc92893050a160e3c1a74021831600841ba894301721d9c3bb82b11915096641f8c95003615bc0fa802117920dbc009837104b220dc03688331bba0df40f086811a4a34a41d38d22863f0f6c42a897506e20dcc18f43db879a004c00d80cb079f01b41a7cbc91bba062c010836f06e235cc340834e8307229c0c18371252638fa1e6c371079a229c4518183252638f20c1c183105d0f3600d83410ade07d41e683db07e60f3c5e4805f1bba00841b783750d023ac21f9c06510910f3e0c58bc900ca0f3c429884903c220cc64a92510a16328a1edc065106d0f3612b801b068215bc0fa856706de0dc42e688e1079a078412588c6879f062c1b783711e620ea479743cda5c649bc1da8f4486fb062c1b78371069f350c1d18d4486830d04662802086830084170818b06de0dd444a895683170d3c1a080211982062a1a0c45f06810d3e2b3834f0ade173400d836f00260dc41be4341869e008400d856706de15bc00983710b9a0d045c6914706fb092c48341078caa041a0c5c34f0316229c16888e086f71cac1e7434f996600840c5824d228e2e341a0834f05a20d9622388d4869f00848a38b8d1c7a0d060c588a305a2237218fd327236d0b4e29190dc831720fc00d80131bc6159c6fd856f0b9a0dbc1b88d728307112c659889881470dc41b9844908be4c9c4a1408d8e261a12012c65d05890086010802506e20dcc1ba808d014623ac497818b10d62d244218182814746f4169408d85a6023405182d30042009447582cf8382028461241838a7e0b3c08784cb0dc6062c09e808d0042009447586a3125e24940c186cc859f2f241ba84e5059e411a169cbc90036004c16984e51d950b4e169902b00360dbc0098371120d0b4e1b88375021e132c37886e30ace15bc28142cf80422494837818a854b193c16792f683170084012837306ea23ac5a4892a831311ac259818b22510236010802506de0dcc1ba808d124a23c45a48955085624ec2278189109215046fb418986e60dbc2278cb51091023604682a503120e8c24b83711d050626046837103120a96046837106ea125425683a31cf906261ba83a320590236010802506e60dd416982a50312023442b836f06e20dd41fd863b12e225f418f8ff90852252c48c8cb310b611944c2431f8c760dc41b98375093211ac4b383db2372252a152c2d3011a00841b7837306ea321c152901f1be24042152c02110ae0dbc1b9863b05490b4e046885706de0dc41b9837505a60c7c1a0834f0c76221c9898519201a3ff423584290f6a259a1a7c36f06ea407c80884e910f214bc9894341804a215c1b7890311ea18ec28b901e863f009442b836f06e20dcc1ba8b4916be240c477863b22090b4e012836f06e20dcc1ba82d3220a15045a488ef11f22464659883b08ca23f2169c02510ae0dcc1ba863b12062d242a0408d86de0dcc1ba808d2006402424c8e6e831314dc5a488ea811b0dc41b98375011a12541d19026811b0dc41b983a3205100860108cb307d2) (ReplayFast.packedGroup 6 0x1b0414293330c7a233c5c6891a8d531d1c195837102ae4a4405c81d50d521cac48846a98e8e075435488f70e5713a48f345679726159c76146a98a8614a429789528d1f058411581d5247e08a2128c56903a615c40ea82510452036c2e68d208cb314bc48445438e0a04ec0ea84ec81730cac1b881572522240405c813b065624740ea897b0e2213b62748bd28173075c0e980b911ca2ee44bd85130a4e25bc49b84ed1292113c226885904ae260a276c50b003215c41ea839f16bd02e6195891d036a22ac0b081d303c20b4479d83510f121d9405c89490e0225bc1ea89370a5a256a1b8c32b03ae07541b8830b061219643478135028e150c48e88ab11ca25bc44282d10d521cac38084ec8e571f243c990b312f51aa60b085431156196447281e10656247416881d703aa0c240a38885026a0b9c114808906421aa2380c51312f51aa60da81d303aa0d447908ea91e821e44874858d0e8e420465681628a87075c0ea8309028e04d432c832b02c21c04395874903c21d8c43382d11bce1ed40eb81d506161bb418481470656219c38283cb06e2068c35487bd02c2150c1a187890eca02e4846886c8a8706e42a188268f7b075c0e98f2904fa388a3dac37110ee21ec2888359258e45aa354c6a910ed023e01b808e8ec70c9c3804749919e0c94431472b91260c9442e470186560584380874903c21caa380c1d703aa0c240a3865906e2233c46c870110c51d260e98ea903ae3c941408e1a8e57075c0ea8309028e0dc4449889f10ba1c062748b628d53145c4384543814a150a336c25f1e4919660eb81d303aa0c2c18486eb25ad191e31b88628bf720b423288a489d30224114432b84aa14cc31b8aaf0bf622ac454863d065613a22fdc1d70bf6261c9d789828bf705840eb81d3185e4dd431e8b930bf6238a31bc1d703a628c2315c1d303aa3c840fd8eba8bf7078475445ed88ba225a195c1d703aa0c74193888d065621722f5d3350451176e450816103ae074c0f08a3111b515e6168912f11b515d60eb81d3225d15be08793b88aaf24242908523123a0cec43342a99c2609dc76642a785e20a9c15490e08a9f1c54311454b90f60c5c47b4501907a20e418b882688df3cdc7e781fd1dbd0a6e2378969053621ea237c46f10ee1434438446f8a26148c4a7429b8a32254a0b0c1610496058412685690ae2173414d930b0ad2004484193ab1ae50bd66538cd319a10b4e6db8dab03f6335214dc0c70c222a7a10cc7bd1015064e140815e82c323040b0829b10c208640c988b103aa1c4416988cb0bd61c54457822901124d2c28585130d9a1a8445e42d3832622c4388816105362184192852905a622bc1b888bd16c602246f342d382c2064c458829b10c2379c044934a82c3064c458829b10c206d41898161119617ac457857906a21e443a382d31181058614d86b1119621840c9833d02c20dc445e429b91820a6c285821905ea141c45985250a1e232c45e87150a9d0bd614d833b0aea232a14dc54b115e086414d83130676232c17a825710610bd634b819311621c140dc85570f161fd428086c08537086412b88311182379c056845b11650866460821910c2231423793cb08b222ca10cc21901f622da10cc19311620c840da88c50e1e15e41aa87890efa1e443a3878d0ee211bc2f588af027645042b791a705ee0a6c17a85db006a01bc10c88c10ec2149c39a8465170517ae0eb81d5066244ca2b7c19311620c840da88c50e1e15e41aa87910e8e450412f88ad03ae074c285846f021a4494163446f832622c4465856f10c206d419285570f221e243a3877d02c222f41b888af067a45cc2b3846f1181159e14284e882c3064c45881b50aae1e2c3fa87910f0e1d1c3c687770af20c940e9813d0a3a1a542b390fb02c213ac464828508d22e345e088ad237e22ea2b7c56f0af3064c45881d305b20b2c4648b8d115915be2b7878b0fea2314465854b115e23042808697032622c418c90f10aeb148445b456f9196064c458854b115e0c648c688c48acf14747e14557832622c419181d703a61f3416482cb225e22b22a5c1d703aa0cbc7c142d385a622da283c0ad1bcd12ce0ea8337814208a20c9c1d703a6064c51888ac83270cdc1718533032612cc457938d04aa0cd412988cb118a218441886970e0204ec0d98749116d0cde19b825511890cde25988af11922d94465825f1112064c0eb86150b7a2abc19b8f7e8327064c25988af03ae0c4c2838255118a222429982df11922abc45685bd04be3e62283c4b3115e0c6c18e88610672232a0c9c193062614cc45b86411191064e28088cb271a140446584b3115e075c16f88ad04be064c19b8b928327075c0c945018c8a22da259c1d703aa0cac430832922660c2418588cb032e1b841938363096613a60eb8b8f1de512d67a18ef303f6356a259c63d05c623221b8c15306e111be1928529036e44fc56f9261115e22f409a8370888b0f54283444380264e1c871426584ca0c42220c4b722e110ae8b883fb983a20621a0c60b164d02be37886e50d05008e00980c5018606bc0d481a30aaa1c643048023015e15b42b2857b0cae18b43a886370d3a119c5e080f5004e062c29e8341085e104c00dc01b17690dd67a48817091232e20c5c19b0346029c0bc40af815e062c1ba43f3808201b21e7c7052192))) (q (q (ReplayFast.packedGroup 6 0x8c60eb81d5001244cc1ab41878c6e058414d80b3030e20f412b82b083cb1a3c11b418782c20a6c0598637030e209c12b81e4830f05840c9829b22c61e443a387890e2208b405a80b70166061c2a481d502be08c429384ec8463074c0c98161045a075c792823103aa0024899834511d20bc43ee86492709057e0e98ea903ae3c9400486b1039207541f482291e82022405285d90b1a057c40e85f301c600e41a7c7e90e490a6e31b81d703aa0024899834f10ca239c388837111d208a4044868f17a61c5414d437183ae0754004913308b60d5e41c825708b223ea1a7c5490c6e075c0e98bb9001205841a2822b03aa0d3c1b8825b0e2a08a4044933505360d5c1c781b702c61ca43a281010f160b1c8b1919d0cba242c29a891b121a206c484438f83ae074c5dc886710ea447426b8b8d11050d5e3a1878924be0d5a14dc0090a161b34350829a86e7116443f437184ae15a40e9857103aa08a406d8d21171a172a1abd16310cd0d3e449871126d221742a4800902c20d140eb81d303aa458c3c88229032a0224080934b063f0b1c285919c8327064c12a8193063e2284452825308ca20b218fc19303ae07540049133063e23dc43d831b03a607542ed8f20863f064c0eb81d5001244cc129831f065723ec2328838863f05840eb81d303aa14cc31b8aaf063e078412f8f1c863f075447181e311be16f47b441e38636218a0c9c1931222078c158c68f122e08de22c890483c7095c230883c8327078c0eb81d5001244cc0c9831710f608dc12b84610a0108de0f18193062e21ec0f2c68f03c9064e0f181610456074c0ea8f211d7608dc43d88a1027606d431581f903fa34c41a887910f121d1c3be819305f2096c34789730db2036c496861d081236f211bc1d51d76074c7908161045615a42b881bd22c61e443a3819304b61a3c11b81fd24863da211bc8a508b2225a0c9c1d51d76075c7af82570452022411b885d0276064a11bc1d500320044315806d1a61078e0eb81d5001244cc47b81d703aa002489981e311ce075c0ea8009226622340b08839016621940db8229011208dc11981e1119a0ac43c8873d01a20c8431542b183ae074c8598b6105920b0447f423782c220e4059876b04371cf41b980d083c7075c0ea80092266095c47d84590d1e23a209cc16103c2224a039d163274e2142004c13900120cac12b868e801304e41b8832b02c207542839291045202240048867110a209c38280b303720d5c3c8873d046d00261b8816104560cac12d81390a0e078c0ea822901124a4430a83e900120d3c03988590166086c15880d10c56157c1e990790ab10ac6195891d0e761e3c16b835084370584039885901660dc4480832b123a0d3c0ea82290112086c06887390e8a1c048c9421b871e01ce19583710272141c0f18073107a01940b0883d0166239c1a781d50452022406887390e8a19645c2407386560d3c1b881610272141c0f181d50452022494883e9001245a45b187910e7a0ac441c80b301a218ac2ee807307a641f410d42b1a2d21e243be87910e7a1d1c5b1832b069e0dac0b081c90a8604ec8b991910a52057c03983d310a2038c3d380b301a2018c030872483c70cac94888931156223442e85430a5222820b2c1d307de0fac7788f4102ca3f840fe92111fe904e61b88139065624140f1883d04a3116c48841e38656224c0ea825703c504e600483710656058411581d50272096c11480a125220944455888d112e21741f6854284a30cac0b0822b04b607540f1c22901424a4412841658abe356209cc139126e095c42c845b12f504e61b8800904ae0ac40ea87050452022499a815702720c640b287910f161cf43fa81e3125a159c1f786c283c71a5c18c87050a4a078c3604139827223da158c82d112e116c45042a19fae10047f442598ad215c42e6423784b2034205cc78722f900261b88009046e02e44bd831911ed02e611b832b2522075415082570a0e08a4158831901710a8619581610456096c19584b3252108de195929103aa08dc488413784ae117c48b400980120cac09b886712220cac0ea8237845202b4050831e826f002409b888512f6379c05680a1056104de004870502ca1e443c5873d0fea04dc11b82a1011211b405680a10ace149629285211245159e0b08851125a02cc0dc80d1080a157e0e991ac8543002438281650f161fd409b82a108db21ec290887085431c140b2878b0fea04dc285817e846f217445085250a0e225a0b2c1d703a60d4c8b182c90af2228209bc70500120dc40ea81370d8208a40b2887b015a0284236416583aa08a40de91630f221cf40f1816504ae02940f2c87f08b221a20b2c85d011205840e98827266a02cc0688165082e3cec0fd8ee683c7075411480ad0142078c22d86451245078e322884682cb00640e980111e7a3bb40fd806d1aa904e605c8864826f075434b80f991ee219411480b9815a0284474845b107100261b8832b02c207240ab929101721aa40c6813b027204dc473888d104623dc8b485290f1a1e443c4878b0ee21d1c3b287f502ca1b643498691047208dc0f081e503c6086c46687610ebe15d4004855f0592076432180f90541059638281d703aa1b0411480890ace0592354c32b06e2055c94880b903a61aa43c18791101e45a447389110d2e45cc38181b70a52) (ReplayFast.packedGroup 6 0x660c281d303ae043416386f10c92095c5c68bb9030e0b240048313003215c41cf87f316621c2c1a9878d0ff6170433884d909c225820c2c16103c206140c641918c8a148436041878aea061c0c6c16103c2236c2308834830f05840f08575030b095c46f845f11b505f6113800882cb3a8c68e8d028023004420f416396fe30b41008c0682bf3c7c0fe8f66829b36dc0fe8dca828306940d3413d862630ba09dc707171104e60a58264820718c45a9410185be2eba03dc07b053d03e60a6847c81cf195c93240d18b0e313205cc6ff25c102de28e92e4816b1bfc96440058b1a0012059c52d0a3501ce252936480c70c5450f401f836a174a008c4250a6e0f9a004c013001201cc05a81030e2a02dc2bd85690aee15c40ea8229217a007c031892d114200441c58165054100460098063016a002403988a1020624b42bd85710ad215dc38a90bd003e02dc0b2801080c7040c00480b50e2a01cc85e825504ae03e405b81010d36018c287845b107a20b48b1879102ca02e2031c0f9016e040c00480b50e2a01cc85e825704aa0754114808902021a6c0a085490c2a1ac40b08345039221044828825112e02cc0dd91630f221e2439e81950efa034485882f900c601842af80e704260d3c2ac4101909a116c4944011816e3fa42b48011210a0fe205ac101027203e405b816103ae074c45280b5027a237a05ac637016904e605a8637020604e4468845911b504e609c80f9016e05840eb81d304be3c940f08465114104e607c80b5016e05840eb81d3105a18dc09e8834820b3e142048dc0816f040405b40c181824232080c1d5066e01ca05bc101016e01cc082850704a22412082c31501f1040e2838072820302dc07c8315107903e6039815703ae0754004913301f102de12a80b5016e05840eb81d5001244cc41c88fb00e6070c38b822b02fa117447440b7816a02dc45281010c6e237a080c16103ae074c08040b7816a05840eb81d3016e20b431b88350203097c0f08ea5052a3caa05bc16100e608ac00480b503861c5c85e817d016e18dc22e88d0816f004c0b080b30af615c42b48577003e002403983390592097c05b81010206225c22c88a08207097c0b0834503ae07240e981d503c242ec61d8f1d1d4a3c9c3b3876b042a084c17581db03b20dac3bb8195055a041408186530ca2439a080c1610166002403983390592061408081e121761da415541018a6622a205bc64f020200b405b410182c21a6c1768235113d02de327870702c217f41a286df0ef61db40c885ec816b0584115825a80e7075c0ea8009226601cc09c80b704a601cc0eb81d5001244cc05a846510720c6c41340b5816a01cc0eb81d5001244cc47d831b10fd02de05a80b7122e079448840b783aa08a40eb81d5001244cc039854b016a02dc18b88fb02021194280410183ae07540049133014a116447440b783ae0754004913300e6152c05a80b710fd02d605a80730326075c0ea80092266058412a82570452140404481010a9604ec432885d05d2078416883590f1a1e243bb8765055a1b743fe413b837205840598317111a0d6410d879082030754004825500e6075c899815e816b01cc0eb81d5001244cc05a813b020209540afc8670636239a09dc07303ae07540049133027323dc18d887a820302d403981d703aa0024899810102720c6c47d4139816a079403981d703aa0024899863703c62332080c64710cd02de22c846510d2029428040b583aa002403981d7226602d418a8864816b0c84039c1d703aa0024899810102c601cc4668863016a233c38880b70e2a08a4044934b0a16144c36686a111b102de46f84590d1e234205ac25304aa20d423288de80e7058c0db819303ae075400491330272219403980b511ce094c12a832a816b075c0ea80092266058405a81e1111902d60eb81d5001244cc0b0818711f6458c22c813b0f2223a40c680b3016e02d43a3815e830f075c0ea80092266058412b8839016604ea039c1d703aa0024899886502c6064c0b081d30daa17f4301822f11f623b412a825711ce08a40398089266a1e441f487471006498c79d83d511e504e60eb81d3027219b209dd163218a08e209cc19302c208540b181b70a920024358834503ae072411781e7030e3b0c11681390e22458c3c48237046204ec17983e9103e1f747c086510b1a3b6211bd1630f121df40b081e703c20bdc34c871103ae3b0c00486b1039207541148f810112163442e88212696149c76c422d82c2078412982550bf5061e0b081e1045a08bc2a4834505de0a9c388818704aa224a0dbc1bd037606dc4338253104d061e38887090e1a245c299897e82c7040446d816103ae0754004913311ee074c450813d83c219b2080c1d50c6e04f4488887b02c6214412b89730e1e13a4080892d03ae0754004913311ee4d2c296895282c704f431b891110f604040ea80cb0bd504060eb81d3177225842a681b503aa002489988f7027605841148089014a214405981010f224e9c1a8870b05920b044bb4101801205841a281d703a61d1c0ca816302020c7a09ec1d703aa00248998187026a08c411480a5027a21944138141089e21dc404886c827b04d40eb81d5001244cc09d813d107223cc227880911d908c60eb81d5001244cc11888e9027621a2118c45b046204ec413825706e5)) (q (ReplayFast.packedGroup 6 0x127e25684ab20250ea625184a5093e407a1cec21907390e9e1d38e7719f60ea474043a78eee0f041d38cf28eef33c41da8e6c8cc3199433081848edb06340d8476b8bc6135a3b4c2811ef11d9e5f190168ec73c3c77c83a71e011d7e6898f0f07823be23a8c6790cfe135a3a4c6330d5d1d1e3a38d510746353a3a3c3af07763f523a2c3bb1f611d0e6a083bb1f391d0669783bb1ec51cf60df81768e773d8c1dc8f668e7337bc66d8dd68e5716bc65447298e261b2a38bd271088e26d2388c1a3033605ea387c6eb0dc21a12380c7011a160f1c77d470187720eec68b46fb82e205ac0d843d19dce1b9c03883d08de706fc3db42159f4a0a6472341a7842a069a373cee708523b9236ec121023606c236cc11d024606c206ec2911de5035606e80d503611b5602592de8d9b43e45c141958e26065436446c3831a4272354c28d05223c4234ec15b0b1a4b1234cd2950d2742945c546918b1a1644750468f806a2f72346cb830d7e1cba338c2fd060608a2336c2991fe1197e281826c8cb320645c685a30b9d194e2248a2a8ca3187c98646478bc60f9a321cb2b0685112e3218b2f089627ca321c46113ad18de35081548c5b0d241e684d68c57035c0d8462789ae1b241a4833c8c3b302c14c82811f29185e0a7814b004d180e32b826c8bf72684225846114f117d66a983a91fc917ce04183e48027052400945ed8336461a2f5c34b021a06c22eec1c5017e06c214dccb1053638122edc3bb2195174e3f9939a8b97172c22f8449134a1fcc53c45cb951e269c22387f314f50bee17d907e8b7b14bc267457d94a60b74552457b8b264b422bcc05700a606c21f0c1a307c241a4306843a891f196c2718686855b0ab42478e8f094e39c2247c48f092239ea156d3451d350466333811925762fc401381c3029e06c20cfc19f055908660cf82188887067c2214577833e26222bac19f184d159e0cf8b9a8abf067c6384557833e17d22aac19f18ed154e0cf8b688aa3067c54d454d833e4d1a2a5c19f1fb901de0cf80768a93067c3164543833e4ed2292c19f22b511ce0cf84728a37067c943450f833e438a283c19f0d19140e0cf87508a03067c8ec40ed833e03b2276c19f233101360cf804c848b067c12244e9833e43420d3c19f034d135e0cf86fa8363067c0d844cf8dfe4bba00fc1b506424ef400f44b1837e274c096408b85ba13749284007842a1a1a001c0070006022a23ec0350066380a236c61b213d119e12b89c0889f15b42b285cc871f135459b438d847608a21c5c419241d06b63139236833f067c23381ad07161a04926438b835a0e340cf846d0de6468a1b9c2a3189106b6227838b0c2e48e45f98373071e0f040d6438f8aa615541c7444f8aa6155460c861724722fcc5bb83c118260e3e5c3856117490e2e5ef8299192d0dce5ce829916e106b6641829917b5067e0d6819f02560dcc5f5838f06e60e2c5fe848b0e810e3e1b98beb0aaa0e2c92584b125462f7a1b9c46d0aaa0e3c23e83732546113c2588c9705323062227c46d071e12343a0437388fa1b9c379868306e6113a23eccbb053230a21b9c6e70de61a0c1b9847d08ce133c6498c44899f2fcc0fe8c290762494a23ec47d187231ac1498bfc88fb11f4606829917a912ce02791b288fb0a5414b8bc288db11a41c5446788ce318c604829917a1113e2a9844f26aa133c548446788ce30e41488bc288cf0a341478bfc87b70f6c19e438b8aa2154c1c58bb1071e2f9222ec999132614444ca44598446091a228c2dd15590cae1958b22889f154c9aa8a8287f3136459a43ed93b614844f643d387a62c4458d851716090fae589850d160d0f4e1e985210a1a2c521e9cb0b0a222c0a1c7ccaf0532308a1c5c37317fa2f0c1418bca86e73014628828118710dc61b8852326990dc6511850d14410d66549863d15210d5e26e8890869f09bc1634345815a05fa0b1d0a902c506264078787101a1efc0c443398632024219bd32905324c8a195c44f08a22cf211cd08b2389044e11c811309890c7e0c08b4885f30064416846111410bce6d58dcf050636fa178c2991c690bbe35092b885db196c34342eb8032226a160c3d3210e1f8a158c18d02550a9e29b8149054d0ab602c9274845b08b40bc42ab8dc21bb41e68622854f070488342a184de09ca14fc1df2226169c5bc429b9de60a147614265818a009a04dc093013606320c3c0a7012e061a128d08b08724efa11cc4c3238a197c1364237849a48ea11ac6a10d9508662d493b2820f0864083401380262c72118c01308cd027e009809e845f004c408422d8026468210dc013270d085600993ba83cf004c96941e580263ab20f1c01326610786009926a83b7004c40941d9802647c20e4c01323e5070e00991f4836f004c8c141a78026434a0cac0130d39064e0099072831b004c8384187802641d2013c013004d0616009857c803300640c281d703a6061c75a82811e55061e0eb81d3053243b20c2c1d703a6385c6fe4161a1ae1a7c2f7413798d2345a00cc009030e0d6c00c8911026e00240c3835b003224440e981d7030a2ee448582c902c208ac12d883d021a2e3416386490dc61bc448d84d70e1206ec00486230b6a19c43ff87d50aae4dfa00cc185030e0064004835b02c208ac12d81d303ae15a42b8810d171a0b1c37186f10a05) (ReplayFast.packedGroup 6 0x3bda245c48b094a382a059c0b3146523067838e0d09323c421d0c3a10c4521ee15a82fd036109ee43d829504f63e1a43dceff04fe3b1214dc13d05350f761ee8adb064e28621eec32107b9202686f8218900721ec20f462d834218b23eec23704511a0e0b9816d036105be37a86e90d0505a60b781690361036637880d881d703ac46045b38c0e16ca345c6f50dd21a2a156c803055a12ac40447638fba1d8a47eceb71d7d23ae17e816d067922b6456861c91b3236447547bd9ba63eaa1fece551dba0a047bb43f587ea1ef41fe840f1cdd23ee9448573172d215e07780eb10ae09aa47cc5df07c91dae940833c8bbf177c3b548f7946a26442328a3291eb2a0422f8a7e88e7191c93d847291e7040c07a48f187463a02477d219243e183c06048ed88e6204208cc11903ae2ee22f0c437086a47540cd81a90bc1238601e88e091b3170446c8afa91d7236453348e9a2120dd245ec3491179239e181922d04e11996332917691cb15ac2b185cc91c7405474984ad20a9217e01b885e91c300d401c8d988ca728b43298a4091bf284c51c8319143523764db925113b9236e0f0843a91b316fc2dd8a6891af437c14f42398f464cf411c47039f8a00cc6d8462d833205da298c7190c5911b62c0846c869f04341a741898a2e06220c8c703032108be004822e8a4f149c298449f894a127a46ac58d0edd22ae01b91b48e0f18cc45546a780863c12352c7070d4d17761a685dc8be718cc2f940f98d4a03e2469c4ef0826158c1f2801d0aca121214fc1df053d034614c80d091a303c49e348cf8cce4aea295c52b14891d1645985311465127614982951cb1126e24d87448753233c1d4849c919f404c80c84ab1ce511467a38f4c85ab114455082d515d11d1625087449197003c29244f789ee107a464c8c90646232a466c8cd05b20b5c53948cd94c20b6c56c48098926202480848cb864e2872464ca4506422be2463caeb064e286a462c635259a41fa413c82715f1230e541936d14c5230607781b087f30fe459f48bf94d2292c52b8b6514d522f645e935b064a0c5c52f48bd941227ec4fe45318a5a14c45a048bb94a22a4c5488b6514b522e636782350a7d22de37f863d0cd5018e0318a88916b02041104803a24e200c89e82ac9167476c459438f89b613841c748b38e7e14842918a288cc7198c26b48b1843613a2457c60b0b5522b670483a5176922ae17f826a915315e486048a787de357a384c2ff0a950d5e384864125fe0d5a451c6a32241227e44f88a31dde08146ab48a3840e082c684489f9f423b441048d4090ef21dc7688ea904023bba43bc877040e07e479f489d895a12647ec489b99de386c0fd8e0483b31c2c1a9411986960462076c0ed0909052e0a581d89087210c1e283af1fc922465bf889103fe07e45b94899875e3bd244bc5eb0106076243ac34910e9224e69181f91a1522465bf8b7b03f6301a446d0cb1a85222e8458c20813704a404d93429113199c272488783be07c414fcb7f053d22163fb84030f39220e1db87f690fb49f443e48818c7a1a541e7487f8432208a43ed08b23d20e6243dc62321b249ea43cc7190c3e19dc316423984722ee243bcf2d03fa3e8243ac6170db121ce8f18a0090e3120c1ba486fa68604aa2f9c30701de09c20c9c34b0326009c0d880ef058d027e04f85f290db351c7e482091db521ae8b781c090d31a1409392648a3f0dc45888b050a3228921b8c51f06e1219e5328a9114b62814432c70b2695218e4318f911ff60eb480a4863876e0eac6474861807a36aa42fc03b1b2521767978ed303fa3eba42dc201040e3aaa42cc1f91eb505360a68daa90af0d240d848258a06209242ac6e90df2188a429c50d147d213642683c707763eba428c6e31a1d213e582911d15a521366a183b91a9113de1f384f70849212e041809f07cd21261e38d0c908f0eb41d78d16908b211481a83c71ae921161d683af1b19210e6a883ab1aa5210691e90d4907f0634096483d9cea0eac1db8ef490770fa490a48398c3a2ed41df8166906f19848bf4835857204aa419c661058d20c600590d48edb06740d58128888f29dc2238a7e8d57296c34b8a928d4f1c2437f8b5a8b1f163c2c993511e350c4618886a70d551d161d48e9a8bd31d146a540d98dd617a2049c0d301b200fc0e480930ed90c0618084f9188117a62f48660905f1ab495b482da51e4b74781482b8a9244221ecc3d92119209e31e8af6904b0a9c3574823833e0e7a410c57903dd07060e08178903f1bac17f82c68f7f1b143df481d9dc23b041428e029037067c1cd47699dbe1da472b48179b0a405c1e0905280bb042c02e481395f2114c56d4811853e07d2089c1810225202625482ac90070ab4256912688f311e429e466396d6198c0c247ff9c762ed41de861d981618747648f108fc738ec1dc8bb48fbf0f0c77d47dd8fba3bd41d88efa8fbb0ef41d28f028fb312b46f947d5932226dc4ee92db13c11f4628b8af08a2314342908af287db0fb4286851113c11aae3558184889b273422689dc8f9f3a7473c83c119f91f3624b84ad1bd91f1607691088f8336646d384951b391efe36384d68f7b4cac74343f59b3236941fa8d9a8f6b15145fb841e8f1f1e3c25484ab1f651e3e7d684ad1f991e0e2538e528ef72cfc5a28529146d1dde52385211485))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc291852f16b9269e23f837492ff25fc7f14031806200ec67249a1812e029c0134371812e029c1b8451585662e421b8c1bf056102ce1b885150165267e33084de933710dc21a80c51f510c2625b8482860f060c0318309055905de0d1819b02ed0bf60d082fd058d0ad615a82b7060e05040d8499383fa348a4c5cd8f03f63d6a4c4c20903fa34b24c3cd6b078e408a4c2c1fd19cd018e5088a1700c50996230845f134d030e0618264930703ac2a944dfa70a0b92268c4df09a22d324c0c0f904d125fe85f8dd0924b24941e283b70786359a4bec2e10ba125ee14982951cf525e60678b7292ef3b8c7be82831fc50c1e0d88307120525d625b893c91af235c8604973819e36b2439cab715d60c54564452d848e096a18ec31d06460c54567451f90e629fa059c3710166147a185cbc10f460b92184d20d267a0c2c18486312599145628f85150a5a28f23e8c7d115f11d165228517147917ce63685f28e7f1d1439f49718d4615da4b7ceff1ad607ec7a6496b92d64cf24b6c3c120a925ae906907e8be707c441085f3053d03c6078937a92cf346c78c82031d69247690f886290af384414b8f18909b09ac98185768cc71bac37886f50cc51db61db8b6e8e87215c1364723a3aa41ac48f46379782487a1fcc38f07f117a67768e0502b636b2105c1f1053e1a8c0ef8b7f03e207bc410829f002a005c31b4151840a082c789413d82a204f438c812f09c6259a2edc59b0e4512569bb900f1d1a125473b4447a55a4d9c80083b5204505463b68151027a04bc33a825705f2187c29884e304aa1c645c6884d12de06fc30f85e90e85054648e813d025e19d412b82f90c3e14c412684e30b8e17142ed87191122143c2218231088e311c0a88937255610bc00a85df2476455411486830a81213630f896a8bb721344b6813d0b8a446409784e30eda06fc41182570bda187c21d85db0bf525b64b6876d04aa04f4097867512df095c17c861f088614c419e496d8eda04f40978675171a095c17c87190c3e14c44b5c57704e524763b6813d025e19d438c8b8d04ae0be430f85310aee257a3e6c61f0a6104f609e8255125e24723e0c7c10f9a37546ef48c385aa230a4b4c1a3035e21fa4a8d269081525165308a6f14ea27fc53683252285250e4598c6f163524be428881914a9247609e884c91332c6426c8b0c89db005c623421f89da087c44c407d833e06c403e802691270f94061843a8bd344642f6892e888f02a41478893040a256a09ec12f099a09542da8615242e04f422384e5221a29546e68943009209ac1398223067617a42ed8a7314de0d5c4ff4741933e11845374447825e1394886825514aa485c087813d084a107c126861f0eda443c2238049247609ac11487bf097a4c1a223c425083e1ed42a0889507aa176c22345e98bd21d042ec894512391d0e12b85fa827b04bc310861f04ae04f4272910d044e0be43b689512492197c139413d84aa04bc272910d14aa02b411380890c42187c3a1804902791d0e09784e5221a295412b895d0e8525460538097031a443a48ecdcd257e17a43c08950913313b448e40a98152226468540a987460eec6864099815202640c649439b9a2c244a14967a71e436442a85431ae51ce639c896719be0ef466b4967877e0f246ed4965867a1f724a1cd4d07763eca09ec79d128615dc09e46bb874633ca35cc6b91fa61aec7e543199356267418c899a8bcb0c142f249638a8e14f24b0c7f1211d255638c825705f214c42a54117822e25524afc22704e525764a984611191256e1d18d76929f103c4a7495999ee12b46c347d98fb2367a19cc9a5133a26ac19c899a92af26744d28c0f13552556062933692a74ce49a0898c8f1f26744c5832513551e0e3c78e490f0639624a8ccd51b8a36ec018894c929f00dc8ef494d8bb2477a4a5c07f07c9176e2ed890c9293115c22989a4928b22342ed8401128a477a206d1d7241a10324a3ca6324a229fa449d0cb1125251601e8d0692873dcc6298576927f0934845493d8a9211fa26dc4db18cd24ee7ba8ed305063eca10fc21f030917d62fa8fda9273002c1cf46938b1a1a4c0ee4055873e054402a83d7211924de9cb8150926b2a4416c8a6482c317640b049338b1a427a357ceb91e3e07ec6974579802e15e22f2c5e50d5d22a614f88a8858b4efc16242cb949e0b2c531492f887624b62d2882289b70b5426d84df15662bda495c43b018a45d2494c9191c9212947d949278b2a44aa162d10d073249f42d682c4923f184448f4925924a360c1dc8d62924b0f1c1dd90149247344c1da8f00923f031c123491da32a06122bcc01502aa15e248dd301220516162c2858b1f9d246625084a31cb1245e21a84390b5509c6075827092233f4c76f82991cad2436683890b9a9a0a6467649099a9a241e9af8ee0804b044401249058af245d228ec51d13cd13168b887a320d6130c26285af2581085610a8ed0920703ac137490184da06045f648fda11a27020f0c1e10869231e548846513511426209850890a70df429088528307060c46348df9bfe23f414082991ec11dae8fb876a8937126c1d444f5884a107c27a86468f73240446f87b915d52026404839e905f20bc1118546880f2b741908652863b2aec18e8af887ff0ffc2034901a43a237a203c407203a10246ec48ff9a66) (ReplayFast.packedGroup 6 0x1fc42b085630aca212c8bb88b508422e34114850b0c9e0c4c2df82cd15cd0c1e06b811d0032076c035806910ea138c12980d50b52304490f91710ac20e24183844d0f7221da24ed171052d0c1e183915c8857112406b811d01e2138c12980d508561a9412b88f5023a01ac03484cd10ea076c083442b84ae032c2158b270b95041e083811708be297208bc45f10d903c6224811d04a6035412b84e503ea28a427f863f01e2127422f857d022e2bea078c0d50892035c08e882509ca07d451484ff0c7e01ac03488750db2194c44a80f12221194e12b85d1014a0fa40658a071caa3ebc6e58f351fa200cc9bc909302b21e7c7d0873704462e0c39d463f81aa047427281f51452035c412825304ae18fc450889511e918fe035806910ea1b6408e8257019612dc07880ed0b964c9c98144ff81aa112408e84e503ea28a406b882503b601ac03488750db2095c2e88253014a0fa426681c501960e242b188b5045219b452a8313067a1ac427f847d88fa053227fc8f510da117c5028a65003e2a2a224c0a5069f071406f80d50bd90c1e3df85408283020c27f8140859b0b5c1668aa085a323642e085bf022f0b4455a40d5822e0b8c340811f024e071422484f90b0e089411380d5069e2484183434f8e520d3c36744f9838a462c2c344498496045c17182e10cfe1a0409384cd038a095c1f480a5219e45bc917882104ae48bc56e865309f20c84690844889f3095c831824b01960c4c111844905ea3a9c0b285d917061b3439b82e70fda213483b8e3a8893194c56e88f510da450c2248a78880f1a8c394434f89f214fa0ebc00f069d06de5eb8d6c822f045c08f81b703ae0356044918b0f3a03520ebc1b7024e07142c341b783ae049c05290cf04a6095c266840704ae0a6c2e88c3d1a42194c59888f5036e03ec73341d7824e029486783e904a6095c2e882c9099a032c189822320c6075c61e8add0ca62cc40da81b7100218f4320863f146e45220ebc313024e0294867825304ae17442668b311c7606de50385c10b7621b208bca2f1462094c61e81a3038a069407581d7024e139408b81b701bd28be5178257087d28de17a8ea721fa0592183c3071fbd28c65188a35844e0a6a518c1a3024e42aa517c1a3024e071405280de945b225470f81f911fd28ae7d381f91059281e5a1939283eb035c90481d300d2076c50381f520d615b42d780ed0995281e90481d3038a42642fe80eb0e120942450c49d08be4d5a412c0190d4b209422f88a08c9f1d0c71d40ed838a076c07645fd968e42622c7c3c71fa10cde19b8f9b1e360a0475041338b1e04ca297ca4914a2296c5488a93151e28142fe864f0d4a18ec297486d951e299c8a18a06820f2a1c5028a511516296c28c81068c27184c986415182a221b227fc4ff07c928a68868b8d09c92496272839d0cc7198c2654193a622064a477c925188e0d9204fd21f11de15ac2b8809e9443035c2f54a1f81ae1b622c3c2570b0d280e0fc8f4a91cf342c1e48efa917b15cc1a74247a2e2091c48f931e903745bc861881a8b0f433421f45818d1215940968109021e04341368a551ca2244471d861b16a2239a23ec47d1c76237c3b4858121f9053e0a78f3282fb05f40db4517917a145a2c1c5811e2e162478c45818b0e160c2c08f1a938f271c68648bd940628841d98a1e8a2f145c51488bd1e1d28a649182831a760ed47c44a2389d21742510cd3d1b1d287e781903705063e2a501c3b10792248c4e3cd39050635da45ec2831f25020618982290d9e22f4040492392460f241d88d0c930f363c67d82991a2d02060d880eb0101021e2098223010d25de501861c829f3c4c0fc8f548297053c0a548e795de16fc5a584d916b1151e85682b70a8d22fe142810491772c6456a8b0d240a2c6a453c9b324a2271a452c40119c1225e4538d6882274714089427b84f625da32fc9870cbd14be29792fc812322fc52a8091117521a634b8aca90a7066c370c1a9025905460a88d89040e345222dc45b119117c603f88da8937133424d440d8be21032040c08111cd137637084dc88db1024236432d865a2f9a412c2f904ae22923a2c6ef10491c260e2889689bb1bb4384435789ba0d5a24ecf1526d5113638988688657428c4298744850f2c94143844c852f225424a82011c3d0a1e232832a842b125447f82091ac1037610a8287052e0374702429785160a2470a4215842a127477082971c05198e3718662837706ec9764287851a0a1c1478e6a8cdb03ac134448d8cda38e49798e0c8917122c786848d1c29286e0d786f9211925a60cd89689433399477682991fe519b6731866d1dd5285e84684370c1e0e7a509c16727821872508ccd1199e0a646714a0d809e0fca505c1a3013e10da48bd06b122d280e1e18e3a933710e4845899a940338ec1e3816693ff388414c8f5293f73a448288499208d145e9c08d8687db0fb428b48cba636232c134499f933e0b924ebc34b02de0b92478c3b911e1056e615815b177d212e0d1843b1095273615b82ff09ad26d6061843a9357396c14c8fe2930f0d24134441d8a8210721ecc02701860f622d4c5a9243d206e3e5881a86bb0d7438f451f9406147a1d3c299074d21f62bc90c08ef72ee443e4777930e0ee41dd8d8e863f0c7c13545e1a476178228bc9dd13e6145c4f345238ef6)) (q (ReplayFast.packedGroup 6 0x6048fb91ce80ab095c17c86210b2a16942a481850bbe13041cf8055246503b61b681ac8103140404040e991c2217a06fc3f71f7d036e26b82b70aed035e1fc838f09a1034e29d817e8197003c00b806c817f012c06440bd857607c2043c923010e345a05dccdd1bea0ed46f040b3a1161dea04ec713258625c4394409b93563b8a04ac6d725ed024e04983c71ee1024e81b83af1b1d02461d38446810f0ecc781408192060b1a035c4bb0f8901a628185e509ad00662cd81ec80270bbc32386c88003004c0d280190dee000400981ab038a04b4095834716de275c5ff8882800301a406d801900d60a9c1f4833b002606940e0850b00d2049c2668313035e1ba41a586f502ae071412b80cb0102138c342844f0e8611fc08b87f70f3a04cc01b80010e6e1e7c1bf80f5055e09d4699408186920d2c1a385d102c60242035c069235e004c093806b0df21ba437a82570166138c34284770ba610fa034c0190142430c009c01901420064034801304ae09640e48081010e024c0e285eb0f6e0252049c1c50dc1021e00c82570026096403481c900d617440e2811b05c21cf40e081b10bba1f2c0e18613254613a42b7809c8103006412b801304b201a40e48a1e80d3095c0098019038a4d0c06f917b19d6443a009c08101b6020403481c5003201ac117809300260e248d78569039208b406b86d9010e20fa009c08101ae01a40e2801900d608bc1678093038a004c0968109021a09a43f14013810201ac0348019023a1b6434181c900260ab417540938102006408d809b01a6024c0b480088137020403481c5003201ac117811b024e035c1ad81b10392004c2b8856906160e2448e40818176020400c910f025e026c2b892aa8103006405080bb0032071412b90cd01be4d0c435930b277e02f498c817722f6206c93b85610ad616b41ad84e3096e1efc0408925133e0b3c3a285868177006405081c501be17b400c886b038a037c8b780bd0e7a45ec05f9343219a095c16780bb054e03a4170867f109a3902074c0190676095c62484e50102199c5d388d7271102ee27c8d72814b0ccc4b1409b8032071404d409d8e0e23ca00dc0e907ea12b445f4019813a05f400d8bff0fee00643b6409d8032006c5b7834b068e027434584db0786317204ec019003605bc922801b8496006a04ac477089e2ffc3a188ac8037029400c81c5003616545ff925b10dd006e052809522f2095c2e88b8d0032096422781c501ae1d0c07684770035025600c81c50216029400c81c504ae096405d8095013a0ac205dc0a504ae071486680df0c26288c05d84f50b0d046615f866522fd0296129817d01ae05f40528019038a04b4086810f0342095c08c85810711046643188230ada04c2052c17d014a0e240e285650032046417081e3034604c63a18976823305f40528389038a094c2b4856500320b9408c81a30296240c4bb4119826205f2052c17d01b6094c0528009038a092c0be811b00d601a400c886301ae422c0d8814b02320b940f28229265e4f1208ccc1d0232064c90c8083142d029612981c5049605f408d806b00d2006443180d7211606c405282e5182220940a5844d0679079690c9297261615b407640a5823202941cf41e382fa071408d862a82630714510410b821604c20bec019038a04ac085c109021605f49a140ed821e03b426341db82ce38ec1048203254a259a083c219073d03561df83bd1a2d02962b692a923d1027e2c6858281031b1c1ae401981aa020400c81ab014a027c03586f904ae036c05984e31e4610fc2e9847702c502ce3fb85d1016631745d48a7081670d2c1a3810706f2293204fc7f716fe0d241a380cb21860224113889117de164c7f38b7d172a100452c40198102078c03580690166138c12b80d70db2027c0ed8019087e282c30685d283c703540ed8019069e025404e81e483b70204078c2571e4502ce12580b301b603540e293488167094c06a80f1069e047427281f5145202048d782570ba2209406b81db0a7e02cc56b81e305aa0b4455483792035078e7d683b91f9103c604080d509ca043c052863f069d02968d791348103035412b80a5049603c41a386f50dd21be4861808103c6138c08b87f702c611dc3f98add05ae0e8c62b41e3849603c404080d504ae17440b141078ba20d2c1a38a0711863172040c0a5049603c486183490df206bc1a58347099a095c065808109c623d42e58107154e486208bcbff0d0903d65e78c610932316a040c25701aa02940e2824b01e2430c0358069005a06ac37783490df206bc37481a506960d1c065882509ca23d42e584b701021fdc07a8bcf092e316a07ac34b068e2282040c4e5096e23d426683890ac24a5c84683d9082603d43648081022e14ba078c0a5038a095c07884e3089201a403580d70db210ac00c829717fe239423b841f0106212c0f1801a852f071407884e30892035c08e842b0032076c2a6806b00d221d436c8253014a0354183849d08fa0a5c20e920688fb01ac03480a507d2035412b80cb07121fc42b085630aca1fcc8bb88b510962b7411484212552150435882d708f9127690f849d0ac20e22183c44901ae0474215801903b61b640788253014a03540e2830709fe15f420ec5510cba1c24226841c8afb094c1668fa689ff01ac0348875014a13340e282570712) (ReplayFast.packedGroup 6 0x1f60ea807c843f002410f43a18a221f421cbc5a5126d0e4e9e48516871f0f942f883de826f04dc4238848870f0e1c7dc83af1a910e1e1d683c71a890de678483791c2a124c7864379892212ac70541c3838629ac1908a08845b06fc116437199f60ee4678435d8bae0fbc2cc86d1210e118c84d419b94063bea060c60f086a0e5c62c819b0c1e10d42d28397072603043cd871907410d3e4a1873e833715844f140c18c1e42340d4819b086a0e4c060831589ca04b2060c60f211a066c0d1843507260e5c2d285b10182286c2b68525198e00fc18a841f0a9e272218ac525007e032c6638127083e272412a83a1083e2c04164817104de21c4612873f062a2bbc1db83c326e21f7c199c29920450c56453846111750c3e03989fa85d33b741d68ed484970c3c18a82e9069e33ac18a824b0bda0c541258cff05d20d3c8a980431b4e033c199800b000216544e885c909c6285c623841307aa10ec74d926707d90d3e18a824b19fe0f1474b4333a42a0c561b88cff00823a7c1ae806c85d30ba4187c3151cf50ba61748ea1069e33fc12b8615066638cc1878da70056385434881dd0eaa1d4c39a87e918fe102406781570ab21ac412a82230f1e39aa187c30f06673a842ec82e9069e33fc30a83331b4e10245e28e1486670ba475085d9069e33fc30a8e15078e2f141998e9e85d30d3c67f82e91cb2081470a42e986f23a7c1a78cff05d2389c0fd8e1486f30d3c67f82091c290dc61e38e9e869f092c74f834f06bb01441d68e82869f095c18a83f31cf50ba61a7824d05d10d3e8458e8304960ebc67f42e997f2090411d8e3306ba0b9c1a781d305d239ac750822b049633fc11390f51b4d0d76750835d0b4e25f40f8435d847638cc1ae8da70bee042451a435d849643dc67f434f856646cc71880170aa619f4310912a866710141c58e9a863f013c036431587760ee467f824b1d3d0c1e020806c849738545ff8e7b04961004750424b97fe39ec2c98ea1062a078c01f8da7060e389c8bc8bbb045638cc945876121021cd43f387b304950c1e000831508ee043c0658bff1cf6077c1db8e97024e138c72c8c21242e09b4183431597fe39ec1d18e82861f0894719430784ea074a175c5450a82104c0c0831f1692260216acbcf249e301a168c1a3033605e2123d171123e4ea412342cf8a521472166c7190d0d0b2e1a68347058b000412d42bf8002032a15ac6b91f4a3e7c35b8fa28563139c99e42a78226120a070c00101c109ce00082e304e50a7e43483ce84e7031c12d40a5800206fc0528253828e0d2461280a70a49029605281bf00020be41b88c24814b09cc2718147037e0cbc0bd80a50906094c2068b49080e14f2129c00105f206fc1979123184a029c0c6855f09c6051c0bd8273014a120c14f82530db614f2129c1470e2614e4351830f04a50a7e37286ed08621b2c3dd4273837e000417c82730a02026461242978cea1f32139c32f2395096642d885c84a725a421a410b8a06042a125c035170508be2ec8fc7213d086630d8edc83eb185c87f40bd8dd61b8c14f80bc83db1c2c16e92ae82bb057492841e5800211944c741d383a63e640f68ecf03a63e641e18f95024e39141468f7a83c700049ca41d39c8a074c7958ecf03ca3e3c0f18d3f03f601141dd8f870b2a07d41c38dc3019e0fc403341f58b2a3e3c0fa925b1b8507d61f481d31e56011476781fb019e019a0f1c1e503c600040fa8cc708aa4e520f2c1e31c8a3b3c10c8d3f0002331c0f2421984320fa472281d31e563b3c0fd83bb1f0e165483084131b863e6c7cb80cf0d3908660fa8d3f077648547c341f59c8a3b3c90881e59f0e0a347bd8127076e3e52033c0390d1e1cc4396806683c73e341d18f871f1a2ffc1d78d3e83a7074c0f18f99049a07d469f81e51b86089c0a78f8704e633ac1df8f9483eb074c0f18f99049a455c8a285d083c7078c0f6c3c71a7d078e7cd81d304763d8411581ed03c6257c6e141ed83a6092c0938f95141a0ef47c341e3a51642043f3846c83a7422c7c681e31f320ed469f81d322ee1584903856b106e049c1d88f9483c745e40f18d3e83cb078c7cd822b047643d47b041e3a1160ebc7c641c98c3e26d2036c00100d907160e28d8f1ad60ef46c341c5838a0efc4b641c5a0460f2480c41c3864e0c8c4fe41c185ca2e9c83f8bb882e31b8c38e84de825702142a740d3a3ba2bb2050c33b258602849e5822902ee1b3c9368085211a153c21f40a1a796462a04bc2250a59021619d808501a6028405386cf02d605c40048097031a04ac2e841ad8dc62452095c7290dde14940958681025106ae9e589c883270b3416540d3810a0cec069818780022722042d3cb04ae02144e0414ba5b2269a042c6090e2a1dd419d814b02ee08a4042908c82970cec8909299242a02243ce817102d6025c053850b0c121c543ba825506760024351821b1742052c0d8843d030e24b20a5c2570a4a485430480c7120a04f4164843522f613344ba814a82fb358447f81fb1c3d05be4e184611609052e0b7817d0296213a0becd6111fe0eec4bd809a82df115c22988dd13e24b544dc8315136105a61c183850ac224e20b1c4bd10fd053e2ca85f682972b4c18a8ac080d701ac0d8408f8d3e023a098c2c5174d045e7998eaf029d042e15a8742821315942b08c4e81eb))) (q (q (ReplayFast.packedGroup 6 0x18ae241910d0301150e1008eb484b320b40cd820707460962088c4811762150c00b81111f520b1a313c223123d05667f681591bd5185e32e888687930ef41e489928c27184c1df83bd1b19184e81083c91ad1035606a88e68c1f38342568f108c1b226426a84e1161d144621f82310a2117d612f81d2805f00bc9a945f1a0020ebc6b5447b8c120f5423d84b718f911768a88540859f117416789ed0a2627ca1a3c28d068d17960aa84708bbf425c46a45dd8cba110a24dc3710e020a4c7ef402d805a1b7a1fac02d0fc10ea68ab88348597126c1d483f505963a420b7c16f08a6115c4ee45cb8566221a2e4c10b053516c60e391fa8b5b119c2e744f38b122e7a035c4f300d516a634b8ab88b17140428d4587987a09042244583a16e3bfa2c0c269246209aa2bad38f214d06de0db8d7288eb15d41cc8475028e437a2bed1610f5915e66c583b5206515de01f816b08e115d60cf839a8ae3113c32b82cc8ad7043c84e415b8372056a2b3c001135a118454c449180a226d2039c49100e63a2c12542f1903a0bc4125828103a50bc614182f08abf16342c48ee0883b373c20e8daa892301cc4fd824b09223a22222c2b30e0d0fde304844484b328ac7a7414d87ee05320cdc85d04b2066a2acc55903f2081c7ac43f787ee07e41038db88ab33c5c1008eb287ef36d41008da880cf019c1fb455780ce1b72138c06704e1058e03381628103019c040409d80ce027206dc06701b5041e03381068217019c085455580ce21ea034c06700d1154e033866c8aa3019c4e6454d80ce21f22a5c0671195152603389828a87019c49e452f80ce1bea03ec06700f914a603388a88a4b019c404451d80ce20aa28dc0671205145e033892c8a2b019c2bc451180ce23e2075c06701d5143e03386828a07019c2ef44ff80ce23b227cc067116113a603387be89bb019c36c439d80ce0e7226dc0671021135e033875089a3019c41044c780ce1bca0d3c067034d067e033819e8887019c22144bb80ce15da253c0670ae9128e03385668943019c2ab449f80ce155224ec0670aa5125e033854c8927019c2a5407780ce01da23ec0670a9111d6033854288e3019c292446d80ce1eda233c0670a351136033850e809b019c026444980ce13a221fc06709ad06c603381b0847b08f498e43b984824df2035c06700d50ece1269178874b1c5c230927086fb014462c432b865647841be925916750d360008264859712a41654349a212019c9818548868f0a3c125427f83524cea132c265134a118c547427d84fa09fc12542d588ce10fa15cc0670c3e25520d9c1b3036a098600089b2843f01040f141c98942128c12541af8bea06bc1d983a51a9d06be7ea83bf1aa10026310861f0012072463e843b007e068c114821f046d015630491d51255000e16a8e5b035e399c2ca925b035e399c16a8e5b1b2e000c5ff8cee8007019c0d78e6700be39a47028003252a226c1028e4705720b5472d82611cba094449881ed03e645c43408055098d09867028e6900064a541028e4700be226c0d78e6704c20d1c7164261808e0da40678e69081238140019295040a391c02f889b006a176487b90f504c20b9c11585151c6d0d1e11d910305660a6a001c7550e6a39a486b8e2d1c0a163401a91a91cbe1024067800318fe1d3c3d882d51cb606bc7338595078a398c1d78e5d0b4a446c312923d035e399c16a8e5b188e482c2578e6108e211d428c9215082639920d7c1af05aa396c0008cc7075a397216ac3bb19de0edc731812701b90b2e253824a83db16549c141af878e33ba0d2c24122e90676304839718f9056e2e081ec80cf0b2c42a83b90892430c224815b00ce2db414c8b9880cf067416a844d00ce0ee416a85950df206bc84683af10822eb2033c15b00ce16345bf81fb033a11241dc906305aa165437c81af252a06948d48413075e420c84688311909019e1dc82d5176e20ec5bf815b03f601140ce82d5019e06942098bf500ce32720d2d21505a9067616a921507720d341a48421247608a40ce81a502f21ba437786f90dea0d1c313444d882648520adcc3308920ee416a859516fe073437c81af2106056c5df906317462dcc005908d183648ac02290d5089a10a460a444d86d601c4923444997fe0b520adc34d069248ec1dc82d516fe06740d29215174625e45b98c01177e418c1f48413008a48ac0bc815b10521a321dcd3b705a9025e00080968697104c1dc408f8b16023c84f42618d9a098434642d580020b5437c86e90c4648d216ac2d518aa0d2437c81af069a0004114923b083e23f216ac7f718aa03a41118001246a221430a82d5177e30046198c370bb212b48ef42d5910a1fdc3ce822316fe0d2c224844d0bb21e041db81f916de0b543408c48889b2f1c14c8c4a8893332c14c8bf4888f48a4482442b8b4e246a20ec2991b2910367038e1d024e07ec67840c3818610da202cc1708410fe6961854e861f227488f4073861e01cc255849320910fde000939511a214921fac3a9093e126c254905087e7050c27e8b7520d10dc675e83c706e10fc61dd86ba87df47ac14e43eda1ca22ac7da8b8287bf010418f43d98712158491043a788120e9c6da43b991a64214006800f11f50e9e6fc82991b4507d600481f483ab014c5b340e986ee03a20dec6ef09b906ee0de80010375) (ReplayFast.packedGroup 6 0x11ae572873d029205fc28581bf20823d4418e846b21d6044c55f446b95ca2be4322831d15e22aec34184e315da12042358fee8d072be434d8af721f6201c3be90b104ba0a6a332cabd15a22bf231fc805174d14062808552866b0cd406e81bf066a18fc0bb82df1ea2154c14d463f84aa000405689c88af3473440c45598af24162047c40f011d058e37581628283140c0a040e981d21a0a017c03d005d08be12b8664839f073c117446f8ab211ba0b1c6e302c5021e26680868233043408c40d581aa1d7a318c1c90fb1188e2a18201095a066a15ec65f057a0fb213cc279052238022bdc3d51335150e31f857b040e150a100c0570c46081c1008dfc8c4738440fc8e248c07092c0e9827705e1148653f8461134514364a487408433086476f43eb80020fac28589c90a1a1a84853450d88c2114c4e5852113850fae286825708a6117c1f5450d88a611844e2850d138506660cc81a90a3515ee42c8f188ad300044638a951522095c23089a88a5746bc09745278a4e095c05d452784ae04bc02086308a234edc09e449d844e044a248c9191ca10c465cb841e85ef465c11442f38a4e14ac39f42cd8e32113a116c9291ca1064e3b38be31cf212948124029976a0bc41a38d33032500260048675000242545ff844d05e61c6400080cb0012138c2e386510a3a0be414b85c5243e1a0433a909517fe185402a939b05ee06745c680290a2212741f48bb505e20cdc46f83471a662532004c001212a032c5ff85c7045a19dc328844d059a0024179c4f51381002633b85c70b8a1c6400482f308ee129c5e042cd8b8a171c00082f9045a19dc226844310f2194408d82e3212a2ffc38c833d059a14444e082f38046102a166c42509ea008c287422d81ba000432780cb0b8e171417c8651049a088c8bc8b8d045a14c43018310845b171c3288001049a45e45c687190196127400085c704aa214c0658bff0e32185417c8007059a15c417685d5182223a446d85fb074a0b5c1798911129e24ea061d32705f2030a060c0c5085e03041cf40358052418c07486830c461a243428035070a104c8418bff0ac21fc4116857b086908b6311906301d21a0c5ff80398fe2423c2f0403581d21a0c831862300522ffc8d787f10e1e3b1c01a8421211e00e41ea85e080730e242b4832b0bc208b400b8490806b1a2c01c80351b411a2e6d980331c1d1a2626686230d1203a43418bff20c51a167e280390e05188e342862301d21a0c8318bff005202bc2f0800127351a1609390628c47418c07486830c462ffc09380ae8c47418c07486830e322ffc311468391c236bc0198e0689f713ec8d141b1a2ea3ea43114083a3f2020c0d8466d939231f44e046658c161824959463b801e128a264c70509923f0a31cc6ff0ff21b0231bd08b0b5610ea318c2d5139217e612b8ccc8bc300044e843e1882a0f822e4c25505c915fe1eb81e08227000410f80dd024e15fc14d81130b3b035c246457f81ba0b8402090830aca032c136829a8af70f6431b455d8d122ffc097424f83e2093c17245238b4a12dc9058399002e44242b28631242e157425044118b4a4aaa200c29900050e0e086929a851706ec1b78a1c85130a2c144824a869716548984031807a00c201dc03b00721e520dbd0df08cd05664e9910e817746bc90a918b01a213341c281b70706024c00785610aca211424282d51392436463e86090e2a1c6438e834b087605bc0ea87a9017618ec0ac845708a627ca05dc5231a4e02ec204894482b719340ad43f58aaa146a1f6c43f05fe124a1d3c5c901b905a61b0871e81a348540b480d1235e2f5c6be83c720990ac614982b082d312dc0b4415984ae15d44e58461163503461c2800b070615841cf84b70aca46bc8c5921517ae0fd40ac800f07da0824068415997ae48548d7838500160e0c2b0839f096e0fd400785650afe462c20083a71bd63a346bd80cf08224b147b6822302b110061e380d199b2034467a43f59a220f1c78543ed9d1a0a6482742f7a3aa1782160c5a3089904fe271910880df1c8484f4057827e39240378057276e3652037c13f0582392202bc06f1caa015c676813f1c92087c1d68e4a80df015c676813f17fe392202bce571c06163420483c71caa033c02f813f1c920bdc1118e2b21ae43d43998737045607ec3f68e19213e45d4881861500ae249c037894085ef380c72382b1852a092a09fc13f1c560ac41128d94827f0ddc72b8401027d0ac672b840306ee037409f82b0858339541e383ad19da087c72542b1844638aa09fce030496164417882b1112a1e0c09f8bb31c990ac61258e031c9200f4178825d01ba15ec3cf87990e6e1fa446a86b707da19920e5c22701b904fe322889505620b02037c24b0b220974676806f0822102472b406f80de092c2c88ced07763924067803503962f3418981fb0412386472a866d1c960da40238e570bb2102485090f721fa1a3439787370c721acc35a813f0fda1f6c17b909f0bf216743bf83f48cdb24fc0f64665844e365222ec45d0a890ae615682b90595194e32983471215194e683927f19c917c62f883bb12b50ae690584b7002e147433d84e4804b187c12b82f90a62188425d802505710796512865303ca289a329c2570ca6263a32bc21b0941194e2308a248c9f065c7ff4647a4ae47ba31fd0671fa1)) (q (ReplayFast.packedGroup 6 0x4c38a85ad00fe1a8c35086eb0c3e1c549e5810e80ff173c2d287150b5a1a848ac861f04ae0be40d3838f0cd9003638a86cb114601fc00687dd083d00368a9800d049a0bda087d15904ae0be4272810f0256165449891530c76198a095c257027a107c84a80cb09ea0554253818f09ba1694661407f9146004c12b82f90c3e069c90a813d01960a82009c013242a01fc095801302b611a430f825705f213e438a86c50b5a16541f1861f04ae0be427c87150d8a16b42ca84e90b4613bc235851d01ae4e640658d6e88d7187c12b82f909f211aa234c61f04ae0be427c8715002604ac0ad86c50b5a165427481a708d211ae3338c4888d3095c1f18487002e032c47743e386ea0de20add21507c504ae009921502b601fe38a823500fe004c30f812b0a7d0706934894b093d056e03f80130c3e095c17c84f909d2168c09391591892199c15b8125260e058c934939880ff004c30f825705f213e48ac87150d921a8430f825700fe0ae41bc407f85aa224c33640138c3e004c03f40dba0fe137a009c25705f213e438a85950b5a1a84375893117fe069c8a9800d001e128c8d184c301ae12342748421002645ec46d407f8c3e095c17c84f905921c54212841f0a1614d403f80db0196049c251825506ea070425f80d70a4223742308b3f15ca056c59a41c184aa049c185847681b7109420f861f038211a438a8049046e08a436280db107111a630f825705f213e427284bd0a0e13a43ee41c18c3e095c17c84f906ca139412a8049038101fe8ac83e7182e005403f909521aa127c1b24431911213a20d3c56d0ae615940d3921687e312b41f840b181622d021f9c3ef08c6117c4ee43ef967a000423089de84b7096c1ad822887c70b2c1bc43b185c21c8c070420f896e083a1d0c2b30be506ae33080691065041e028810682df24fc15240f181e2143200ec1ab05f205bc29d801c82df0be400e82d50c120be429c816f0a9e13e42218657242a15c432d89a687370cc43f74399843a247a1bcc00102dd00b630c86b3005907be0d1874a80a707bc0298636869f13c4226422f845e12ea179c3290a650a966b98863024e20b47d3828d05490bc6126917684b335cc4318001024e3e9c01f925d04b2098a152c8f11cda0eb473b422f84d208bc2a94289a1160152110c57304ce088213ec66f225a205213cc25705f219dc29842778232481a12fcf1b04be049c1a38fd284bf097c5ff905d20ae0ec410f903884c7099466685fa84bf40941db90568467163468f421399ca12b468d420f87320e6c2b68bfa841b277490989908313229466b410585661c1c2c340f985e2180c147827881bf22cc179834e81a7262c4b340b1a2d24b1c8b640a19702139200dc01b015a2b54030c00108ae26e200ed0a7043615d200dc01b06262b9403087c90f0a00740528abb01422bc43d4853915f2191406940a1a162472412e91451545007603087c90f0a007400d8313037e02840bc87a90962051c5788abb2162472412e8aa321321392050caf700c21f0c403801b0626142c0508af901f243ea050cae50c8214ec56a80a11651018600d806106762be2030cae50c8a018428580b1014a2aec06f80d315e103de08784e30259034e29b80a5003a2b940df824b01a60d1c13b81d320fe03dc9d191af11fd03de83f858111fd037e40586d315da11a45e040d38496029455d801d15ca034c551825f03a606042c0889481a702940df810d274625048d7907f1afd02c60308ae50c8a007400d81bf15ee092c058853715aa0cbc55d8b6515464e8c8d780d31afe373c7d984ef01bd034e16d8a6481632bdc00d806102da142c572831315e21a5487d880d0ff602c42698aed0c9a0622058caf715ca00740df810f098e04b426682a5154628a440285fc80c32b9432286b1003a06fc0bc87a9026a051c57883a10b5229942758abb101611a45768bc115ee0b6c7e6401d95ca006c18981bf04fa2be4322801d02f21ea40a38af1074216a455d824b020a0b8457b84cf101e201c3c3877d0da642c4234828106f10076572827d15f2191412580fd01ee006c0b6850b05920c4c00081bf051214dc00e82e10bd62bdc05880d303a60a041f181df065e2aec34b8263099e2034403875b0eca08fc53289b9121e244c54b87fd0c0217fc106820f046601842dc821321cd0f8e57b864505920c4c5dc84df09a6192431c80f98d2e0fca069c01b065e0a2429b801d0566097413e82e115ee1de4532801b02da142c5728af90c8a0b2418981bf157641fc34b84cf101a1dc43fd83ef01f20c2c26980d281f30b242668127131219ba00ecae504fa2be4322801b037e2a8c17280a51576097c0e982690aa6060413587070b0200742b980f906ea0f8c21884d685132b9413e8af90c8a0b24578828915460b940528abb04be2eac0e98aed267a2f02144c27d15f22bc434a801b0a162b9418982e115ee133c403877d0512097485883f3865e2aea144c01b062609f457c8ae515e21a5428582e115ee133c4078787037e05b42f5832f1576202c3698aed08d218fc5dc427d8676006a082caa3263617d200dc73d037e3d44572846b02fe14ec56a80a109020214820828904fa006c1ba8895024e041413482b300422992082c2af0209006e1f988c5003512060bf853b0006120414c84ad1dc512064bf83f3223d) (ReplayFast.packedGroup 6 0x417c8657079a17141188541037e4e8c2a480f88073138c01c80e90bda1fc407e843b08260342074c7f101d103f62f6908c81d346bc1c48413273d033606b84e51ca102f624588c080270dd447f8347112a0d6c05e80cd01fa040c70f8013058a04cc11380e911fe07743a7875906ea08ac0938d61008a07ac0f4844306e5040e1ad82b3187a1c1c98d867f0cf2049408f824501c103f61578bb4819b0a0c08840bd91fe0d1c44a8375049a03340938e1f1ac20bdc1dd8bb4804302f401040cd85921854113801311fe04cc07480cd03ba19a42ed844280430dd409380210d0205f406640219c3e0dd40938d610c2a12545f4802101fa166c2e187e50eae30fc47f40bd86ea040c12680bd127e468a07ec6690b8203362b4825505ca0a8c320824b01f603f408881d30566387c06680a9052623fa066c375024e358416482ad0a16122411388ff02661f040ee8fe70e9e03343ac8cab274209f400d89fc8223092c14088fe82070b841ba8255022209348818103053504461268c3d0e3204941d04103927e125412a8375024e358412683b51c120acc61e85ab0e0e135a054c30f0005019e274850f0a8100f601e801303fe453409f820900ce040c2d381d506ea0b2c0b4814b03260aec8e280a904820694088801709de10dc1a4419382d2052c1ba91030bce090400b80a90a3a19dc2d881b482d3169c310861f01520aec33b824e820724fc0ff813f0412019c081814b8cfa04540b4410383e6016c39581ff027e08240338375059610fc08184f10f5e04542a0413f840635ac67884a51ac500f60098127229a00f486381ac807b004c093803d054902a61ba82cb08fa10fc278814a80cf238c0e48be0807b019c0e4803d26dd019e228803d896606b2009c1df015207ec01e813f00260b2c1ba8193040a4dcc0338213030e00041be80cb089e0c42109c00106ea032c2e8844f0ade4422033c37500ce0b2a102c1df03f6004c0c98375059607f414c8e77040a019e30f862108fa000406580670a3a128c260834e840b0dd40008aff052a026c15382fb044e4a8c48f825a80cf032c0908b9700ce115433641939ac64d8c4b74013826607f40fd81df024e10340be8d6712de12ac6b28ceb03f607f46b385231aba167c1b48d69039a187c310847d0326120c23f8c8d1a6e139c6af80130c52175c214837a832707ec0fe8d6709721134278933d050a34da09fc03d03be225411687830c4604fc000888d0c3e18840658204807b02a40fe81fb03be0e8c01e8057112a08b431184ad0a463ef201ec3a30b2600f40e4821305960dd4471819304060004065812100ce00fc31882cd095a39fc23b92a30982109c27982a91d090b3600080cb206211dc95184c1084e0d7481f82a9885a2e5c25382cd242d084e093817d0426148c1f885f084271ddc2568370840707244ac40a9855207fc0938213040623fc23980a91df511ce0ff81270426080c47f81df08e6034c291858288e707fc0938213040623fc2568e110153148c05442a9a29e015a102c51d094612e41a741ff8552183c77c413f8c4628b4240847303fe04fc102821303f2348c2568ce68427084c685413f889e00040658187027e214c3279109090a0b2c263865b238614d41be87b4840b07fc24b896e83ff08140ff928c892f084c243c1f91a5911ce3118a2d0902113c02b822d000211cc09fc0cb027d12062e8862288e72234256890887d70fac88e446b862621cc7a8818288d315b42d38b2088870dd43408494880f0cc420344338c820de206fc54501be349a035c06b090910c62dd85bf0ad1021e49180871e1d0f8e2ca85ce871f19dc1ad887908860cf21c5c61f0c420fb217bc35b056630f488185ab211e0382161c00104b509e638c827921b10aa60e48e07094a3bfa150c33d0225025604a85bc851f0aa476f4275851a09d4721421b8a1215020daca5505ca08b20d6cbb5039218720d3d35d120d063e24b8072831b140c20f415b90a610ea0a7c1b9036a265a01dc03b1c0d04ae32e9102822b00340a785a7001a17443898115000242540c3925d22ee455c17082ef083e123c5de8472822b00342e88713022a45c4835805b03e613fc3518c350ba10456006836519d6043e2f880a9051e01fe14c8056801b00342d3861f0e2a09348bb908b00fe44c42ca8365220645d408a801700920214249810f0586449421881ac821f0aec21f81250d42145203fc00d049a440c12b82f90bb900568ba8289002a13d2009cd79112d003600680130c3e095c17c8657044e1b3c1c5850b035a012412a808500fe049c16484cd0112036c0998257025605f4087412b928e219c6b08e1f11fe11847f3410f91ba11845638b3f15ca2194519407f801a004c1138511010a1c5412b9095019600fc0918049046a1792009c61f001a01fc288800d03ee095438a810f087e1a84283807f00264564006838b06ca16940958433273104ae06d90ee821f003411381ac80ff00340098c590096095c84a82f9007e063438a82270196485c11a86cf114614bc0aa85570541004e006825705f2086c38a82270d95003612b82f90c3e004c0068657001204ba006c013001a165409e861f04ae0be40d380cb01f20124137400d801a004c38a85ad0b9e1b142d2807f084a2ffc08782550dd6206452a87071ca20eac1e289c6821f)))) (q (q (q (ReplayFast.packedGroup 6 0x2372147c0012129036641280d8850f209443c428580021f52141c8250a6109fe000836e80f7000403d4231904a08c20f3c82503cd09f6000931c84eb000491242738002273a138c00120c9032600080c8804f2094013426b80022672132c00113610616412818484b700044f842598002279212bc00113dd094e00089ba849f00044fc424580022632121c001132d08ee0008994845b00044fa421b800227da109c0011371083e00089bc840b00044f94203800226fa0ffc00113d107de00089e683e700044f541eb8296032c104802a80e301c40a541d19da60a647d941a7834e35342438d1a834f4d7c0d341cd8ed209d414741a599f20f1c74c412b825610aa0a5cd090802356a042c71923a243cc126861680b7003404281f70e2a095c0d29225083243640a582a50e0217ec113805b1a420a4c1b841a583ee1c54098841921b24e3c1ce82a482631c540b440f785ae0b642b4408583ee05d404283f881c7071c07b40898656150469340479d2a3b72015c02b1dd6044c1e28d08805700ac6d68047276e032a038c3c7019500ae01580cb008f044c1e38d0880574854779808902263424778802b082625cc776817f0bd21b3c35b8001133100ae7798ef10b12000c2ca81131a1200ac0448ee7008e0dac03885d71dd2038c2e7834b1262165c7548e4f039a486a071cef30d020a4476840479de23b9c2eb8dad008e1664213820f07a1011e0238dad1dce01c401587a50f4e1e8409880e31d86120c25b83af1dc9011e02280471d52110477241319dce0dac39281cd03a2156c7548ec30882120c77284af0dce0e42096c1210aae0c0c28d40cb9dde000c14c8ff6811f177c3e34039811e00e41f4825705aa18249cd819300823732047c03907d2062c04781bf04ae094a047c257011e093413b91770ada032c137408f84ae023c08680cb0af1023e12a8a54807306fc12b80cb025a094c134810d0682095c065812d026200e4047857909264974506871d084a2332098c1bf0e3202941178493021a0d02096c12d031602b40048960825b023c12a8a55049a046201cc08f037e00e4096825514aa043484c8314825b06fc12b8577184a095c065826904de04342bc856d05e100e60c58719037e095c2bb8009212a00e429b8802811f06fc12b808f212a04b40d285370aee07ac0988719001200e44014131823a095c06581bf019a03e499e813104da14042b6862f04fd07ae0df82570aee04b408e80cb0c124e6c020841f01ba0cbc30480dd01f2143c249907f085e1b8c38c91a2834b023c12b81a50c124e6c01f80410849069612b80cb212a17ec05693cb034a1ea4210844b17fe283493d908f0a8618f44ea41a5837e02b461287a908460f9c2b9826f01f104b612b9095037e0be4327812d1ca21b0c026856b0132274c02080d70a7614dc38c8009014a14943de408f837e062c047864f10a60692047c1e904ae032c06e811d05aa18240c581bf184a149c04781a5018e03e42a5849311161884152408f8676149c0ab814902da0f4c30a8fad1b923f2c111808f1ec907a60c982d483ab494414f41c98b82190a0dac71505dd06b686d82d4834b1374236860d1ca106568d1847909c9064e01f85f883170b54304818b007e0df42e9418b80121c640b4d0d905a905464b081cb0011052e01f939504b103be15b838a81d717b421d407384da2404276402d80e60004016822307622742074c21f01c247542f0402d805a0a6a039c0f9005b005c016807305c21a04093867f023e03d407480eb06560294280818b274a09aa075c6c90e0e1b3a074c017000227441328d2701c208ec1d84073805a138c000807300820e242b0921f08e22ffc3f88001034610ec4e840e7800211c2039c01700020be4094911900e605e404c8c7480e7005c01684e3090617b488c93a301d203ac00080e700e6165433d930d0cbd039e075801701ce0caa074c50523ee18cc138407382a20992016c55d18e6005c171818100e600b40008273050d00b600b80010e9a0fbc3868181178203d417c87430aa615b42b280a5032a06ec195818311ee11944ed89e1136e26bc4ec918f099245a419f86550f2600b2073c6cf037a3b1a00bc03901d20b8400b80a504d23194135401781fa03a400b803905c2052c0b480e704d609b40778c4301c105a601c80e905c20baa0a5c0fd01d200e417082eb0cf20b8404e84e92636127c12180e081fb00e417080e90302005c38c90d920f64e3c09286a7045e0b5405284070ce2086a074c01701d2423c07e41118b2208ca07ec00101fa03a44e889c9082610d4846821f22f503f600b803905c200042718127022245c44e88053a3aa014a074c01700720b8400086e50dda03a4057812701fa002c26d811183b6099207ec039002e02bc09380e905c200041c2841313a2099448b81da81d300e400b860905c222bc00080e9024e076c2fd40e9815e005e2ca865100721a045ff917b0cfa0b84171800105f21124074865f0976005c18282ab0bce14b2074c03900020be407484f900020be401c84490b2a03a42e282310d022ffc8bd90eb01fa1504081c1bf098e145a07ecbff260d03a601c868117fe16548bd800105f2113c0f688db13a100e62ae80390cea03a4376844d200d03a6271803917fe17b48a9800b242a104c50b85950002274425085ed0cf6) (ReplayFast.packedGroup 6 0xd72081c68101b902763948cbf05c2027414d40fd8e26007445c40ef860a153a073c2550671038e0df934881b704342bc40c98c1209e203dc3e100f5030617180e281731a8c1cd408b8ac6022a059c2552579029e12f8d90811715cc1874011804206fc2e88ceb002101760df802100ba022c2e8801185c200b407080a70cfa0ea441c88e5030e0a3c05680110c4e031c30883a6811700840c3805d004206fc045802d0ffe029e05282e1037e154c13482bf22f5022e01081bf279602b4612871f014e022c16282bf092618442f040a79c76008402884310b822d64230822c811715f402ec05d00424f2c0c340778d4e1b3a02ec021030e02b4010812700ba01dc045871f0bc206fc0bc814705a20084500810b0c224cbc161408b804233aa03bc68109c600840df802d054a03841238223044a05fa02ec127004206fc02e802d0d02138c15280e1048e088c24d405d80421784093811f0ba2017428780c70589017601081870bc2126c2098439058901461a68021803601dc02e80b304aa01442be85c909ca199c1bc80f10176022c1a78020811702ec10a84b70549014602880b300360b54304853d09d201dc02e82550b9222242be401b816614ec12a80510592142c02e80770a6e0c4c197857d099a006c04580a724a22d743208b408117191414a863d08c22cfa00dc0b903aa022c00d8461052902e60539251152608145ae80b58b824e82053c01b08c2080a045c1d50036073c2d484610322083c40685c10ff602d203bc0b300a205b42ab812700ba095403b921717fe0afc04582d5018e45e4172837911d2199c1c58bb8811701dc15f805d242e049c059805124f2022c3d180d701de1872045c05d0b9101de093805d00a2172419780b302da155c03b80c7119e06fc02683070182218a03bc051037e02cc0b6804d051e155c12680c880bb02cc028816d037e01742ab80e7049a008c13e405d80ee1a04059805102da45ec08181bf05c20ea402e87af01fa23ba03bc051016603f4170817502da18540df8157049a134403b8271055e088c753802f17d20bd4037816480a302cc02880fd0e3206fc04582fb00120a3c39e81690292200a045c05105c202940df8719045e02cc07e801d04aa01dc17c83190646052c1dd827a80ef1c64011860921b210ec34090eb02050146059850b04aa06fc03b853b0a6e01440568f5102ee029c4398665063a1184155808b21b60be2053c50b0592020686d831105f209cc440831880a301dc0568177037e3d442e4810d04aa02040938051183a05c41148bbb01b5020639e814502ee06fc2e4810d016601dc12a90eb09ca199c25b80a7082608a4128824d09be088404040a7816601dc29d81bf0e7a43ac266850b04aa0b240108295128e11ac032814a80ef09548af8143014e02e416a8143016614bc217899b02d606fc0f487ad02c6462c03b819f04aa009c07884df01e605ee0be837882e306fc18584c5073e15b4040414382ee1cf416a80b312a21cf416a8609016645642a789208173095417282d50c1202cc05c873d02ee07bc21e85e32242248205cc10d05aa02cc29780c5060602cc02d810d037e0bec3d684e50cce0652059c1bf02f602cc0bf8c790e2202e41708171068a029c16a824d0c12050c42882d90816422c45e906882e3445c38892170b160a6a05cc0b302f606fc2e48719045e0a6a059c24d04aa063c09384cd037e089c0bc8145026a1ea4168833b036e0c4c0bd86150592055c13f82e1016609741fa82b30c4a15cc1108171081641a483183e90172059417a8ea7013e01ba05cc569039e07643c4877d0172297c8588a8c839f006c230826a817318f43c687890f161dc43fd877d0fea0a7495380b90cde47b4119864b078e223c0e78d3485170bc42308a6506b22a4c35583ce82e3101416a40b382e209fc059818f024e06dc720417184fe089c16881b70c1210ec170908b02e2436213fc18f024e06fc1138179028606dc0bd85c904d21c6427190d9037e1ea438c833b08ea39020c7c1b720f6089c12a857d05ca1ea4168817b037e093446780d7031e0de430e915d244e0fd20dbc62102f606fc19d822702f20b443d48145036e09fc8ac83e322ba0b541f2840a84ff002434090ea82f706fc0a3817b044e05e2121c3110c7a0c620ddc2ef08be090a018c27f037600c4145435f86be0fb21b7c48311fd011e0238fae86d71aa41a38e0c86d31c8c2f0435d858a10e42f0424388c2090a029d06b00a50d26092802c81630a142308b3915ca02c451940cf819e37220afc15f1d71053e1ee845b055103660a785c909be0f5c06c41b98c9211320c4c1b9031210246b44341849a0052120c41f010613da0dcc403031100ee12082c4806306e411d402f806200bc01d414f904a267a000c001029d0cfe412838e867300041f943198002112a0d5c82503550076000801c841b000410642638002098a18ac0010cd90c4600089d4861f20942bf428b80020a2a003c825000d02ee00080ba859f00041674305904a195a181c82513410bee0008576847b000411e42f980020e9214bc825052d0bde00088a6817f000405f42f180020ce2177c0010e4d0bae000854a85b320944da42cd80022572165c00112ad02664128098855f00042fd42ab80020c62154c00112a5078641281e0853f209427c42958002)) (q (ReplayFast.packedGroup 6 0x1a0418280230e92093409540238cea1c6402080270319002e38c860921b217142e38053089208c402a80610046014c02a871921b217142e38609089208c414f82870e32454c0058bc10a49008e029860900450156304805300aa008e011843a80ab182438c804121b2009c20f83d703ce11f402982870b8a171c2248231046e109433b8cc31782311c02c806700b5014e01387190082436400485c70b8a182404a830509420a5c1188075083e04f41eb805500a61d24208894080eb01d404ac719008243642e382ed000e0f5c0ce40758e3243642e285c70c1212841188297060a009c00491530016123c2f68525087501b60208931082631f2030c63b22a50106020806d099a018416a917b081501b6030802700da2c0405d806100da009c561406d80da1c6403a816880db02d403682c904aa03f401081e5016203240d98b1f06861e343fd878b0fea2c6458d8325012a0de2064c075026102d60368021016a032458c84330495032612a83eb01f902d60f28255064203f203ad2150082187c0368061062a03c4128839706f20b2401e84b702f901b6030806d13360b52036c04102050186020806100da01d449f806d00aa0b52054c4cd15de15a48e284e117b101b60368061008203d2036c0610a56018416a80410c120344075406185aa1824030908f05aa0184020860900da0954078938f0a9e1724010814f03d6037c03fc609127e0acc21d81a307b501b616a8061008218242a780f1054a24fc01080de80c30b54304802704aa008403080c9053e2592030d2150c4203c403682d5049a0a2401082550062018407891590b6a0b243048027099a02a41ff80b50c9244940a7807e816b10fc0a0849f085e13ec4a540a9a2b201040e084ef02f5018603080fc80eb485409e40638b5e45da020c02700c6010403a80a91b9a095405480b500c3114c03040b58152114c0c580a9016a115c12d40b585ba03c2058c15d07d502a6058807505aa18240ad80750152015c02f804d031613341bc84a9095a095407e82f724a22c6405a8a6e816302c41bc82d50c12062c01c80630082139425e84b7055a14fc2a2871509d208d2058c07500be02a405183788153062c12a88cc81471244026406d859201b203ac0630082049c16480f100db00f41bc406380da012c0f181ac80b7009c1144039804200e2013c05b004e089c12a812700f1016e03180750622016c18c825505f2089c94f4063804e0954031812702a101d60c9802680c7089c03c4027822a4edc08a8027022e072c34084cd00b60c6418885b505920954008803105f218f44004027822a187c0e581170d0201d408e8255024a028c0d18225018a031c03184470ac216942d180ab01b2009c07991a28147072c08b8255022a004408e861f099a0b2402d840b08762a9c1e58417057202c2031c1cb022e049412a81150022047411382c900b6089403182cd0e8d018e0d184cd0a2e330c25b841b0a824834031814b01520a1403280a2823b045431082270396045c02d801104ea09340d8825500220474078814f096a19141bc411d81e2095400884cd1026053c0a583eb00ca081208bc255044e072c08a805b0022047403193b7022d04760e581150022016c1668287108624c408bc14b078a0eec7ed41158396008412a805b059a089c03840858e32093404291030cba1a1a085c065059d033618880cd055d03d60b7813c819b0b7417c40998042030c04c81588187008488740bd8812058204dc4210a8211ec272407f87d64ac458c407d849209da03cc29b01ba046c090807f054e18d483f933d01e625ac462821f0d5a026c03c812d00fa44847a8823d085e44048c0407f8536037403f82e10f46167203fc2bf01ba0b940418181061609a4052807f056202f40c1409ba5060b1203fc29b01ba167404d807f1431026e041850b0136445c38882e1037e140204dc50b06560b8407a407f8b3a123400b83b7013501ae11582491862085a01bc03710c1013602681d100ad00fe486804d007e01ac2f083b924ba014c0868187084a15ec152880517763074033822880d7066c1a6403f807205bc0cd80f1055e098c86c803f0e2a4402026c90d02160134035407b80da1b542f0406b921a39441e1821f17fe0eac7dc404d80d6030c5ff804d00fe3b72026c0c317fe087c1ef83070246013403d861b01760eb417483e908263cc40fe82e91b8e1a647db40c380822ffc7e883ad03c63ef2035c06b1f7e030c24e8dce81872ffc7e88647043e3ef2035c0cd235e0f640208bff00d61084061857518fa0c6411382b48187178406180f301f101ae1c48565057e0c1c091804b00d5033602b8bff0082045408e80170532086476b849907de033442881e3099504560208bff235e108408a821f057e0f7c06181170bc21adc02d8318822b0104131410b921a2ffc7e7821f075a3eea081c527027903f6130846115a903be1ed830c813b09142308a1c811b1c4c95c401d803a023404e846104890276046801d099a020c189911d0a16499c07781ba811b00740188a1d003a020c189808d0ee61e2404e8350811b0074046809d85ae2812046c01d09c628ec0418331142a4c5c507865d05c228a408a808c81074b0c04e80ef01fa1ca404e86cf0e264b0c081870f023e049429982c5002e042c20b808309ea031c1d3410b8a66) (ReplayFast.packedGroup 6 0x6c1a583410899006e126801504aa010400d8031001a001c2e482b30592077c00f831321164e3c00e86fd0e2a0cf403f83db105e0be415783110346020408581c8803b003484581b1009e001c00a85c9001a0acc1c9401584aa007c0108029003a0cf4126800d044600940038041004e00d41a5861f0066005488c83da806b0934006908b004a008400390d9019a0e1a019c2bd05fe04e4443401d849a003400e88af2206153a00ec01d049a007c198800d2116001c0504025849a0092014c00701c50096006908b0dca00840038621070e03ac066401d801a00740974021801a00761ef83b302dd00360068021025e0034010813d06ee009412a800710a2206452a804d0082340415786090a9e4e3c00f8313004e133400e850b08260a2c197809a803b0abc020802707ee0074165851f019d009600f800d004204f401280070b2a095432c8a54804b001c09e893106ee01041f480270c2a01340129063055e0ebc0368fbb1daa3ef43498fb6804b04f41bb804d004e185469582d30446157c05e86ae8043003402f8029004201341db8024804300a45ff802104aa003400f8313000e01040138a55126a0fec054842508c2142c88e826a8053001c12a800d125e003402f804d0b0a009c01b8377000e00842b4801f00820fa407c82230c562254023837f1d2a16dc3cb8edf1dc23ae40768ed68043017c006801f00820fa40138615004205342378223040200cc014804d02be0ddc311894c8053008400682010522150a010c02104aa001c01282d705b600e2012cbff000e485c12a82bf001a01040138e51083e1094272910d04da2e5c014402180be00340108023876e0132010c255001a001c16b82db14aa2bdc88684d515c1003612a8021000e1724008810d003e0104013800d067a207c0118025083e10941e583d50a16182400f800d067a001c2e482c90626188422685ad0aa2192433383db026a068c21d8c1d006216d401a809d00721de4024882715f22bc40e987ab050202da024c4610fa6080a01ccaf708c2083a01ac3510f1a1e443fd8787006a00e48b58b5508c207ca01ccb5d08c2093a01ad2b1116e138426c8b4e804b001c2e4801f021a0084008833d103e0b041f14023800e172400f810d0042004419e881f006216d4164831305f20c44121870b06aa1e343fd81b90cd500860108023004a1c043bb829906e1009601280070046007c02080270c2a088c01a841300720c4415785c11d4e0bd40b28987013e02f201cd38f000e010401386090816153c04d917a806b001c00f85c910a24e3c12a824d004601040138421214e0cf417e803507aa10bc24f82390656022406b905125d615a201ac2af0486002a012c255000e17240868023003e0104012841310a2088c16385b3271e007c0038041214e024c19e813904ce090c30482d901160e040c24025803e088c0118007004e185409b884518fa163418882af0b820bd40b280bd130d008e0138041051e093400f80070b9200e415f811b10a20b1c01180bf0c12153c06283072201008e12a8121008215542ab833d036a055200fc041004e009400f86090a9e008c01a8113220100d6012801f0c12153c86c871d00460b34038401f804a0fe412a8023055e001c188801f004a0c64166863d26e9008e01c8022803f0a6c00f82b301b90096012893f0082009c00380251262107c310861f003e08a412a824d2476012401a813d0a8e014c15b829a80a701a426f40358082001c01285a51262009c20f824d045248ec0248cc3084a00e422e9296804b001c01283e30b46181c2ca834b242e007c01a850703ae420a01ac2550c42001c01283e30c0e16541a58bff242e456400f803506220abc17c83190c7a0c8c25a40358082009c0f0843b07aa06a40d58228804b003430f86210082009c20f824d045248ec003801f04aa009421d81a30e7a4402012c31105f20c646648547253d008e013862d0185007e00385c901b9001e12a80068013452c0f84007800e0024847401d808200e404c400b92ce2624069400980160abc17c82d70c161bb400387190012007418c8323003e0b9c01280ef00460a3c05f84dd20f5008e157860b0dda01041f480270c2a008c111803505ea3a9c0b285d91bca43dc84087e7126641dc68b40358c161bb49df85cb070d009630586ed00724cfc1978023913e172c690401f803a001c00582af05f20c64191801f067a00e4020800905ae1c141a9878b0fea088c04c803902ae002c17c8705055e182c37680070e3201041f480270c2a142c0b98537006a14a413982f51d4e059434a905f00dd007e3058041004e08a411b9321083e0a3c0f5401d80160abc17c82d70c16181c37686f1000e01043f88d0501064994203801d1d8e02340188313099a049c285812504e615341a8911d003e076c3c48ac704ba471a004c1a1001618140208027032e090417c82af0dda001c00b84211d8e305c18c87a909fa054c191876b054207aa003c61f001617142e380230e320be4003844904620a7c33b800900d2088c14d400980160be40118007004e08a402e833e800f0abc01380090b8e1c6402083e90c2a021400381a71a5617542c485ef0fd61cd416b80dd083a243411190d70d5d008e01186810cea009407c40238b8e1c64011824d247a06c2011c5c50b8e128411886750506))) (q (q (ReplayFast.packedGroup 6 0x41ad80028017002c000800f00420ac4038400b8022088c00d8019002e0acc04b8001001e0084014800b055d00a600882230036006400b82b3012e00040078299005e0aba00bc001001e00840c082e526361c1c01680af22f6005c28281bf08b23b1c19590c70ab20a640d24019800200440148021001e006414c800b00190066007802f0019004e04582e480230004001c00f0042194c1a380570532163a000c0110032000c009800101b9000e00080210562000c14c84b48023006402980010106006429980dd0022070c17086810042019c03981ae805f0084017401980020062017c0370412261200cc02105623f7a000c2270001004e0848068800300e41ad80130592006402980610036088c000822b007a00bc1df81fb05c21c1c2c389fe805f008403d8a1106ce1e5c840928b19d20a6469a401980420124863801900661ce40e2840f053200bc1e083bf1d2500be01081c5053204fc67b898707923a5200cc049077600840c4898700323a5400581fd0532339a00cc3091ac1004e01c8019002500a61ad803a80330d6c020820903f6006c0148105005d004e01c801900030d6c164831300a600d41708011000247fc009403b807630f422284d6805f3d3414c8e1c803300e40148021005e04cc0ee874f0eb2010402490c700860a646ef8f4d008a006415181812022088c1b680e50d7e3daa021c049218e00a4010802f026607743a780410f9e092c0218e1c8093008404840438eb201142cd801905460604738822301da38ba020c02119e20a646b540398042194c1a3805707760742009c25d03022f040098a4f237e29f2010c00d007200d416b8043009a014c02c8041084a019c2da801b0092017c07c80dd00ee0ac4010805507062e34063850f03be012a026c04900b600e400d804100ae0a4c026838d10ed0136024805b00ae0a0402f804f0146013401c801b045601041118063039a3d743ae8dbe80c7012402d805f009a013c02b82990072150c0ef82931ca200d43eb909d077a012a027c05b009200e4021804100ae0a642a1801b009e0ee411f831f071a1374031842500b1018e180801d09fe1c4c47580f880b700e416b80348093012401c801b057e0074170805b043a09a202dc2e100410126093861d00860edc5da40398072011e171801c8073011c0fe820700ae0a6479c8039057e01f49119114808f0d1c02b82990502074c15f8fd10136019c89b4043808e012402f83df001e0ddc1ad804d040e07e4021404b84222c5c0004049807e011e02380890039011e01a837700be0b5c026400186a246340004041844e00fc00d925d18b2012c037861100a900fe299801c8073092401840379c2238940fd8cfa8013002400a801c8013002400d81c7006203e401b81290bda4a6c2a982f3242d00de06e832905d5002601b801b066a003400e871b0ace01b407d8009040100de00d8031821a040408c8b27057e00c4031835f01b900c60e3881901b61b8c1948362804f088c010c0850035003e0108bff025e00845ff800f00ea284a007c0530cfa165400a80670092119c9db9083001e06f48d2826e804b0dac72840218b2a012403080dd01f215b42d0802105fe128402940218b460664234401f8c4e015200ec0390042007c00d8035001a0b7401284e124a2118422f806d00aa0164289916700390096010801f006a003416e805b003600e4018809300a601b402a80c70c22009402080650c86077c22c839901960c5c013402580b2015400f801b08720f2c8b391d5007201b40108031001a00d416e8c1f0f221e1c3c687fb0276118c12c81f7072a45b4102802504ca474c28c820c804b0164198821d03ea02e462180ab0ce1007e00680210126014c00f80cb0562215a00fc01f007e0084049835b044e017c026803700a601641f48edd1f9e088c7b38fd10c8218f4047401f807e014c00f835b049234048458386803f00fc01c80210126007c036835708be020200fc03900da00fc01080930072014c065809f00ca243416f8361038e0c9c0508047003e092410593090049028601080930072014c0658463013f08ec193831b040a0cb4132403f80420b6c0064039866a008404980530072055c0df805d00b23f3c0568c251b96038c02b805f007e03fc7e0907f07f901ee0538cfd0532346201cc0f7006b00e403d8463006901ee23080398426117c01c40338c26205a010c07b00421184019409d81f217b42a9409b8a66014a04cc31301062324052831c812f247c03f40958c4e006a049c5c1001901de11180dc80873cd41468e2480530ccc73b4007a316105420c804300aa01dc1138007001a4edc4cd86bd005101de1138076811b08ac00d402980521184231801e805300a422f820480f7118c22f825a800f001c03d408b800e0d22044c00701d100ee003803a810b001c1b4402d800e00b2000c0070001020600383ee80ff001c1614075800e07b2037c007012d01b600381ba80d3001c2fb4067800e113a030c00719d5016e00392b480b3001c0c34055800e1782029c0070ba1012600385cc808f001c5584041800e095a01cc00704a500d60038af48067001c1164029800e086a013c007159900960038a9c8043001c5ac401f800e2d6a00ec00703fd006e00382c4802b001c070400d869a001e00680070082009c00a85c90576) (ReplayFast.packedGroup 3 0x56001805305c202cc013401380e60d92008c22b0061002612380088003000409b400b800220f2003d1d500110016000836f01f1000e0018127003a0b8c03c8001003a0b8409380890ec600541118247178206043ff4003808e0174001849b000200ac00e80830132118415440038002007400a82230006035433984e3048d000e000801d05c20054009808720d6007a000c0590006089c000400380060014000c001053500160028061001e00040108838800b088c03f83e90456088c000802102ce38ec08888df066e082461f80050ede1764028874f0d624204035400381f200060008007000600fc00540038016)) (q (ReplayFast.packedGroup 2 0xc06e801d0006088c00584e3024600b4003800501cd001e0468006801700740018cbf001a03040e3871b020e00b4005400d80be000c01a800d004a0b5c01140078012001c02a40038006019c02980b300c2003c1708013057e455c1368079012a4a8c45640138006014c0338061002a0b8400780130535) (ReplayFast.packedGroup 1 0xc06e8005003a000c111800709c60004046801105e6071c04e400180120004007810e800f0014001812e800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27206 : (runProg 6 (evenMask 217) (s27206,get4 s27206 0) p27206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27206 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R Z7740 u122 122),(R u1 Z4 1)⟩,⟨Z979,(R (R Z5066 u84 84) u106 106),Z979,Z979⟩,⟨(R u40 Z1936 40),(R Z6174 u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2824 63),(R (R Z7040 u74 74) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4180,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1296 26),(R (R Z5295 u84 84) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2131 u106 106),(R Z6567 u122 122),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3117,(R Z7142 u74 74),Z3117,Z3117⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨Z1483,Z5793,Z1483,Z1483⟩,⟨Z2342,(R Z6748 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R Z7260 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z723 u74 74),Z4724,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1757,Z5991,Z1757,Z1757⟩,⟨(R u49 Z2542 49),Z6874,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3593,(R Z7586 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3907 u84 84),(R Z7766 u118 118),(R u65 Z30 65)⟩,⟨Z1075,(R Z5158 u106 106),Z1075,Z1075⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6211 u82 82),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z7063 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4238 u84 84) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1314 26),(R Z5601 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2150,(R Z6627 u122 122),Z2150,Z2150⟩,⟨(R u127 Z3153 127),(R (R (R Z7172 u74 74) u118 118) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4593 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1512 26),(R Z5817 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2360,Z6768,Z2360,Z2360⟩,⟨Z3317,Z7296,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4776 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R Z6031 u74 74),Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R Z6897 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,Z7640,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R Z7813 u118 118),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),(R Z5187 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2032 40),Z6255,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u26 Z2981 26),(R Z7104 u74 74),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4354 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5673 u106 106),Z1389,Z1389⟩,⟨Z2229,(R Z6698 u122 122),Z2229,Z2229⟩,⟨Z3200,(R Z7215 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R Z4634 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5849 u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6818,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3420,(R Z7351 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z786 79),Z4868,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1834 36),(R (R Z6103 u74 74) u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2667 36),Z6961,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3722,Z7675,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z147,Z4130,Z147,Z147⟩,⟨(R u26 Z1241 26),(R Z5259 u84 84),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z6490 u122 122),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u127 Z3057 127),(R Z7122 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4460,Z406,Z406⟩,⟨(R u76 Z1430 76),(R Z5732 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u36 Z2259 36),(R Z6729 u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3248 127),(R (R Z7237 u82 82) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,(R Z4678 u112 112),Z694,Z694⟩,⟨(R u88 Z1650 88),Z5879,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2525 113),Z6842,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3524,(R Z7422 u122 122),Z3524,Z3524⟩⟩,⟨⟨Z922,(R Z4888 u106 106),Z922,Z922⟩,⟨Z1919,(R Z6139 u74 74),Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z7005,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3774,(R Z7695 u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7747 u122 122),(R u1 Z18 1)⟩,⟨Z986,(R Z5072 u84 84),Z986,Z986⟩,⟨(R u40 Z1940 40),(R Z6188 u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2840 127),(R (R Z7044 u74 74) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,(R Z4194 u84 84),Z247,Z247⟩,⟨(R u26 Z1300 26),(R Z5301 u84 84),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2138,Z6583,Z2138,Z2138⟩,⟨(R Z3121 u122 122),(R Z7158 u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4526 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,(R Z5800 u106 106),Z1494,Z1494⟩,⟨Z2347,(R Z6753 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3270 63),(R Z7279 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5999,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2546 49),Z6878,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3614,Z7600,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3979,(R Z7775 u122 122),Z35⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5164,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u40 Z1978 40),(R Z6216 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2921 49),(R Z7069 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z291,(R Z4246 u84 84),Z291,Z291⟩,⟨Z1356,Z5623,Z1356,Z1356⟩,⟨Z2154,(R Z6667 u118 118),Z2154,Z2154⟩,⟨(R u127 Z3164 127),(R Z7177 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4602,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u86 Z1528 86),(R Z5828 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2364,Z6776,Z2364,Z2364⟩,⟨Z3325,Z7328,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R Z4782 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1822 36),Z6054,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2632 113),(R Z6901 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3666,Z7646,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u106 106),(R Z7836 u122 122),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5218 u84 84) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6316,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3018,(R Z7108 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z349,Z4362,Z349,Z349⟩,⟨Z1394,(R Z5692 u106 106),Z1394,Z1394⟩,⟨Z2240,(R Z6708 u122 122),Z2240,Z2240⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7222 u82 82),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4646,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5854,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6826,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,Z7357,Z3458,Z3458⟩⟩,⟨⟨Z811,Z4873,Z811,Z811⟩,⟨(R u36 Z1838 36),(R Z6118 u74 74),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2694 u100 100),Z6978,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3741,Z7682,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4154,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1282 u90 90),(R Z5266 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,(R Z6530 u122 122),Z2083,Z2083⟩,⟨Z3071,(R (R Z7126 u74 74) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4478,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5736 u106 106),Z1452,Z1452⟩,⟨Z2300,(R Z6733 u74 74),Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7242 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R Z4694 u112 112),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5943,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6846 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3540,Z7441,Z3540,Z3540⟩⟩,⟨⟨Z938,Z4895,Z938,Z938⟩,⟨Z1924,(R Z6151 u74 74),Z1924,Z1924⟩,⟨(R Z2750 u118 118),(R Z7015 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3813,(R Z7710 u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z7758 u122 122),(R u65 Z22 65)⟩,⟨(R Z995 u24 24),Z5127,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1944,(R Z6195 u82 82),Z1944,Z1944⟩,⟨(R u127 Z2852 127),(R (R Z7050 u74 74) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4208 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u26 Z1304 26),(R (R Z5308 u84 84) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2142,(R Z6595 u118 118),Z2142,Z2142⟩,⟨(R u63 Z3125 63),(R Z7163 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4538 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z5807 u112 112),Z1499,Z1499⟩,⟨Z2351,(R Z6758 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R (R Z7286 u82 82) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4761 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z6018,Z1791,Z1791⟩,⟨(R u49 Z2550 49),(R (R Z6883 u118 118) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R Z7622 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R Z7790 u122 122),(R u1 Z39 1)⟩,⟨Z1145,(R Z5173 u106 106),Z1145,Z1145⟩,⟨Z2019,(R Z6224 u82 82),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z7079 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨Z1366,(R Z5647 u112 112),Z1366,Z1366⟩,⟨Z2191,Z6675,Z2191,Z2191⟩,⟨Z3177,(R Z7185 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z616 76),Z4610,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u86 Z1535 86),Z5835,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2368,Z6782,Z2368,Z2368⟩,⟨Z3373,Z7334,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R Z4845 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1826 36),Z6068,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2636 113),(R Z6912 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,(R Z7650 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4034 u112 112),(R Z7845 u122 122),(R u65 Z118 65)⟩,⟨(R u88 Z1218 88),(R (R Z5243 u84 84) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2040 40),(R Z6448 u122 122),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3031 63),(R Z7113 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4434,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1399,Z5707,Z1399,Z1399⟩,⟨(R u36 Z2244 36),(R Z6714 u82 82),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7227 u82 82),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4656 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z5860,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6830,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,(R Z7387 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4879 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,(R Z6124 u74 74),Z1894,Z1894⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6991 u122 122),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3759,(R Z7686 u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4162 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5282 u84 84),Z1287,Z1287⟩,⟨Z2107,Z6547,Z2107,Z2107⟩,⟨Z3096,(R Z7131 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R Z4488 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,(R Z5743 u112 112),Z1465,Z1465⟩,⟨Z2327,(R Z6738 u74 74),Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4708,Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5960 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6852,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3566,(R Z7487 u122 122),Z3566,Z3566⟩⟩,⟨⟨(R Z965 u84 84),(R Z4899 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1928 40),(R Z6159 u74 74),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2777 u22 22),(R Z7029 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3832,(R Z7726 u122 122),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7762 u122 122),(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),Z5139,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1968,(R Z6200 u82 82),Z1968,Z1968⟩,⟨(R u40 Z2862 40),(R Z7056 u74 74),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z282,(R Z4224 u84 84),Z282,Z282⟩,⟨(R u26 Z1308 26),(R (R Z5490 u106 106) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2146,Z6607,Z2146,Z2146⟩,⟨(R u63 Z3137 63),(R Z7167 u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R Z5812 u112 112),Z1504,Z1504⟩,⟨Z2355,(R (R Z6762 u82 82) u118 118),Z2355,Z2355⟩,⟨(R u127 Z3295 127),(R (R Z7291 u82 82) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4767,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),(R Z6026 u122 122),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6891 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7631 u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R (R Z7796 u118 118) u122 122),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),(R Z5177 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6232 u82 82) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2972 26),(R Z7097 u74 74),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4344 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,Z5658,Z1375,Z1375⟩,⟨Z2218,(R Z6687 u122 122),Z2218,Z2218⟩,⟨Z3195,(R Z7190 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z620 15),Z4620,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1542,(R (R Z5843 u106 106) u112 112),Z1542,Z1542⟩,⟨Z2384,Z6809,Z2384,Z2384⟩,⟨Z3393,(R Z7342 u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z766 15),(R Z4855 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6095 u118 118),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2662,Z6929,Z2662,Z2662⟩,⟨Z3704,Z7657,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R Z7850 u122 122),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R Z5249 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2044 40),Z6460,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z3049 127),(R (R Z7117 u74 74) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z390,Z4450,Z390,Z390⟩,⟨(R u26 Z1407 26),Z5723,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u36 Z2250 36),Z6725,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3238 63),(R Z7233 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,(R Z4668 u106 106),Z688,Z688⟩,⟨(R Z1631 u24 24),(R Z5869 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6837 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R Z7395 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z878 26),(R Z4883 u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1901,(R Z6131 u74 74),Z1901,Z1901⟩,⟨(R u49 Z2707 49),Z6997,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3764,Z7691,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4172,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1292 26),(R (R Z5288 u84 84) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2122,Z6559,Z2122,Z2122⟩,⟨Z3107,(R (R Z7135 u74 74) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u26 Z476 26),(R Z4500 u112 112),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1471,(R Z5749 u112 112),Z1471,Z1471⟩,⟨Z2331,(R Z6744 u74 74),Z2331,Z2331⟩,⟨(R u127 Z3261 127),(R Z7252 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4716 u112 112),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u36 Z1723 36),Z5968,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2537 113),(R Z6861 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3577,(R Z7576 u118 118),Z3577,Z3577⟩⟩,⟨⟨Z972,Z4903,Z972,Z972⟩,⟨Z1932,(R (R Z6166 u74 74) u122 122),Z1932,Z1932⟩,⟨(R u63 Z2811 63),(R Z7035 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3859,Z7735,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,Z7742,(R u1 Z5 1)⟩,⟨Z980,(R Z5068 u84 84),Z980,Z980⟩,⟨(R u40 Z1937 40),(R Z6182 u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2826 63),(R (R Z7041 u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4182,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1297 26),(R (R Z5296 u84 84) u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2133 u106 106),(R Z6568 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3118 u122 122),(R (R Z7144 u74 74) u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4512,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,(R Z5797 u106 106),Z1490,Z1490⟩,⟨Z2343,(R Z6749 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3267 63),(R Z7262 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4726,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5994,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2543 49),Z6875,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3595,(R Z7587 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3927,(R Z7767 u122 122),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5160,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z1975 u118 118),(R Z6212 u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7064 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z288,(R (R Z4240 u84 84) u112 112),Z288,Z288⟩,⟨Z1341,(R Z5604 u112 112),Z1341,Z1341⟩,⟨Z2151,Z6655,Z2151,Z2151⟩,⟨(R u127 Z3154 127),(R Z7173 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4594 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u26 Z1513 26),(R (R Z5819 u106 106) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2361,Z6769,Z2361,Z2361⟩,⟨Z3320,Z7304,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4777 u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6034 u82 82),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u113 Z2622 113),(R Z6898 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3661,(R Z7641 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R Z7814 u122 122),(R u65 Z68 65)⟩,⟨(R u88 Z1165 88),(R Z5188 u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2033 40),Z6260,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u26 Z2983 26),(R (R Z7105 u74 74) u118 118),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4356 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R Z5676 u112 112),Z1390,Z1390⟩,⟨Z2236,(R Z6699 u122 122),Z2236,Z2236⟩,⟨Z3201,(R Z7216 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R Z4636 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u106 106),Z6819,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3451,(R Z7352 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z787 79),(R Z4869 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R Z6104 u74 74) u82 82),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2669,(R Z6970 u122 122),Z2669,Z2669⟩,⟨Z3733,(R Z7677 u122 122),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z153,Z4138,Z153,Z153⟩,⟨(R u26 Z1242 26),(R (R Z5261 u84 84) u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6492 u122 122),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3061 127),(R Z7123 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1439 76),(R Z5733 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2278 76),(R Z6730 u122 122),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3249 127),(R Z7238 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R Z4680 u112 112),Z695,Z695⟩,⟨Z1655,Z5915,Z1655,Z1655⟩,⟨(R u113 Z2526 113),Z6843,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3525,Z7424,Z3525,Z3525⟩⟩,⟨⟨Z923,Z4889,Z923,Z923⟩,⟨Z1920,(R Z6147 u74 74),Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z7011,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3794,(R Z7696 u122 122),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7754,(R u65 Z19 65)⟩,⟨Z990,(R Z5095 u106 106),Z990,Z990⟩,⟨Z1941,(R Z6190 u82 82),Z1941,Z1941⟩,⟨(R u127 Z2841 127),(R (R Z7047 u74 74) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4204 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1301 26),(R (R Z5303 u84 84) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2139,Z6587,Z2139,Z2139⟩,⟨Z3122,(R Z7159 u74 74),Z3122,Z3122⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4530,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,(R Z5801 u106 106),Z1495,Z1495⟩,⟨Z2348,(R Z6754 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3271 63),(R Z7280 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),Z6007,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2547 49),(R Z6880 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,Z7602,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,Z7784,(R u1 Z36 1)⟩,⟨Z1129,(R Z5168 u112 112),Z1129,Z1129⟩,⟨Z1989,(R Z6218 u82 82),Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R Z7070 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4250 u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1362,(R Z5633 u106 106),Z1362,Z1362⟩,⟨Z2155,(R Z6670 u122 122),Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R Z7178 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4604,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1529,(R Z5832 u112 112),Z1529,Z1529⟩,⟨Z2365,(R Z6777 u118 118),Z2365,Z2365⟩,⟨Z3326,(R Z7331 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),(R Z4783 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6063,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2633 113),(R Z6905 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3668,Z7647,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R Z7839 u122 122),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5236 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6346 u122 122),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3023 63),(R Z7109 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4366,Z353,Z353⟩,⟨(R u26 Z1395 26),(R Z5698 u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2241,(R (R Z6710 u118 118) u122 122),Z2241,Z2241⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7224 u82 82),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4648,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5857 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6827 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,Z7359,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4875,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R Z6120 u74 74),Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6979,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3745,(R Z7683 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4156,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1283 u90 90),(R Z5267 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2084,(R Z6532 u122 122),Z2084,Z2084⟩,⟨Z3093,(R (R Z7127 u74 74) u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4480,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1455,(R Z5737 u106 106),Z1455,Z1455⟩,⟨Z2318,(R Z6735 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R Z7243 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R Z4696 u112 112),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5947 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6847 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3542,(R Z7452 u122 122),Z3542,Z3542⟩⟩,⟨⟨Z940,Z4896,Z940,Z940⟩,⟨(R u40 Z1925 40),(R Z6152 u74 74),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2767,Z7024,Z2767,Z2767⟩,⟨Z3816,(R Z7711 u122 122),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7759,(R u65 Z23 65)⟩,⟨Z1037,(R Z5131 u106 106),Z1037,Z1037⟩,⟨Z1955,(R Z6196 u82 82),Z1955,Z1955⟩,⟨Z2855,(R (R (R Z7051 u74 74) u82 82) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z275,(R Z4210 u84 84),Z275,Z275⟩,⟨(R u26 Z1305 26),(R (R Z5309 u84 84) u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2143,(R Z6596 u118 118),Z2143,Z2143⟩,⟨(R u63 Z3126 63),(R Z7164 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4539 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z5808,Z1500,Z1500⟩,⟨Z2352,(R Z6759 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3291 127),(R Z7287 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4763,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,Z6019,Z1808,Z1808⟩,⟨(R u49 Z2551 49),(R (R Z6884 u74 74) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,Z7624,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R Z7793 u122 122),(R u1 Z40 1)⟩,⟨(R Z1150 u24 24),(R (R Z5174 u106 106) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2022,(R (R Z6226 u82 82) u118 118),Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R (R Z7081 u74 74) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4334,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z5648 u112 112),Z1369,Z1369⟩,⟨Z2212,Z6679,Z2212,Z2212⟩,⟨Z3182,(R (R Z7186 u82 82) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4612,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1536,(R Z5838 u106 106),Z1536,Z1536⟩,⟨Z2369,Z6790,Z2369,Z2369⟩,⟨Z3375,Z7339,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),Z4850,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1827 36),Z6079,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2645,(R Z6913 u82 82),Z2645,Z2645⟩,⟨Z3699,(R Z7651 u122 122),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4036 u112 112),(R Z7846 u118 118),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5244 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6450,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u63 Z3036 63),(R Z7114 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z380,Z4436,Z380,Z380⟩,⟨Z1401,(R Z5718 u106 106),Z1401,Z1401⟩,⟨Z2245,Z6715,Z2245,Z2245⟩,⟨(R u63 Z3233 63),(R Z7228 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4658 u106 106) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R Z5863 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6834,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3491,(R Z7391 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4880,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,(R Z6126 u74 74),Z1896,Z1896⟩,⟨(R (R Z2699 u84 84) u100 100),Z6993,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3760,(R (R Z7687 u118 118) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4164 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1289 26),(R Z5283 u84 84),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2108,Z6551,Z2108,Z2108⟩,⟨Z3097,(R Z7132 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),Z4494,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1467,Z5746,Z1467,Z1467⟩,⟨Z2328,(R Z6739 u74 74),Z2328,Z2328⟩,⟨(R u127 Z3258 127),(R (R Z7247 u82 82) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z713,(R Z4710 u112 112),Z713,Z713⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6853,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z7567,Z3572,Z3572⟩⟩,⟨⟨(R Z966 u84 84),(R Z4900 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R Z6160 u74 74),Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R Z7030 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3842,(R Z7729 u122 122),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,Z7763,(R u65 Z27 65)⟩,⟨(R Z1048 u22 22),(R Z5141 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6202 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u40 Z2871 40),(R Z7057 u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z284,(R (R Z4226 u84 84) u106 106),Z284,Z284⟩,⟨(R u26 Z1309 26),(R Z5499 u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2147,Z6611,Z2147,Z2147⟩,⟨(R u63 Z3140 63),(R (R Z7169 u74 74) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4546,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1506 26),(R Z5813 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2357,(R (R Z6763 u82 82) u122 122),Z2357,Z2357⟩,⟨(R u127 Z3297 127),(R (R (R Z7292 u82 82) u118 118) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4772 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),(R Z6027 u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6893 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,(R (R Z7632 u118 118) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R Z7807 u122 122),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),(R Z5179 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),Z6243,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,(R Z7098 u74 74),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),Z4346,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R Z5659 u112 112),Z1376,Z1376⟩,⟨Z2219,(R Z6688 u122 122),Z2219,Z2219⟩,⟨Z3196,(R Z7191 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R Z4624 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),(R Z5846 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2394,Z6813,Z2394,Z2394⟩,⟨Z3395,Z7345,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),Z4856,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6098 u122 122),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u36 Z2664 36),Z6934,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3706,(R Z7658 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R (R Z7851 u118 118) u122 122),(R u65 Z130 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5254 u84 84) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2045 40),Z6470,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z3050 127),(R Z7118 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4454 u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1409 26),Z5724,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u36 Z2253 36),Z6726,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3239 63),(R Z7234 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z689,(R Z4670 u106 106),Z689,Z689⟩,⟨(R u88 Z1643 88),(R Z5870 u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2517 49),(R Z6838 u122 122),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3510,(R Z7396 u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u26 Z879 26),(R Z4884 u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1905,(R Z6132 u74 74),Z1905,Z1905⟩,⟨(R u49 Z2718 49),Z6998,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3765,Z7692,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4174 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1293 26),(R Z5289 u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2125,(R Z6562 u118 118),Z2125,Z2125⟩,⟨Z3114,(R (R Z7136 u74 74) u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u26 Z478 26),Z4502,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1478,Z5750,Z1478,Z1478⟩,⟨Z2338,(R Z6745 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3263 127),(R Z7254 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4718 u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨(R u113 Z2538 113),Z6871,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3579,(R Z7577 u122 122),Z3579,Z3579⟩⟩,⟨⟨Z973,(R Z5061 u84 84),Z973,Z973⟩,⟨Z1933,(R (R Z6167 u74 74) u122 122),Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R (R Z7036 u118 118) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3860,Z7736,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,Z7744,(R u1 Z6 1)⟩,⟨Z984,(R (R Z5069 u84 84) u112 112),Z984,Z984⟩,⟨(R u40 Z1938 40),(R Z6184 u82 82),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2834 127),(R (R Z7042 u74 74) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),(R (R Z5297 u84 84) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2134 u106 106),Z6570,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3119 u122 122),(R Z7147 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z529 15),Z4518,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1491,(R (R Z5798 u106 106) u112 112),Z1491,Z1491⟩,⟨Z2344,(R Z6751 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3268 63),(R (R Z7264 u82 82) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5995,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2544 49),(R Z6876 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3596,(R Z7595 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,(R (R Z7768 u118 118) u122 122),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5161 u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6214 u82 82),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2912,(R Z7065 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z289 86),(R Z4242 u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1343,Z5605,Z1343,Z1343⟩,⟨Z2152,Z6659,Z2152,Z2152⟩,⟨(R u127 Z3162 127),(R Z7175 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4596 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1516,(R Z5820 u106 106),Z1516,Z1516⟩,⟨Z2362,Z6770,Z2362,Z2362⟩,⟨Z3321,Z7321,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4780 u84 84) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1820 36),Z6040,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2623 113),(R (R Z6899 u74 74) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3663,(R Z7642 u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R (R Z7817 u118 118) u122 122),(R u1 Z91 1)⟩,⟨Z1174,(R Z5189 u112 112),Z1174,Z1174⟩,⟨(R u40 Z2034 40),Z6284,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u26 Z2984 26),(R (R Z7106 u74 74) u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4358,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R Z5688 u106 106),Z1392,Z1392⟩,⟨Z2237,(R Z6703 u118 118),Z2237,Z2237⟩,⟨Z3213,(R Z7217 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6820,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3452,Z7353,Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4871,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6106 u74 74),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2678,Z6972,Z2678,Z2678⟩,⟨Z3735,Z7679,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4142,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1273,(R (R Z5264 u84 84) u112 112),Z1273,Z1273⟩,⟨(R u40 Z2050 40),Z6500,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3062 127),(R Z7124 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5734 u106 106) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z6731 u74 74) u82 82),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7239 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,Z4684,Z696,Z696⟩,⟨Z1659,Z5935,Z1659,Z1659⟩,⟨(R u113 Z2527 113),Z6844,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,Z7430,Z3536,Z3536⟩⟩,⟨⟨Z924,(R Z4890 u112 112),Z924,Z924⟩,⟨Z1922,(R Z6148 u74 74),Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z7012,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3800,Z7700,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7755,(R u65 Z20 65)⟩,⟨(R Z991 u24 24),(R Z5120 u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1942,(R Z6192 u82 82),Z1942,Z1942⟩,⟨(R u127 Z2846 127),(R (R Z7048 u74 74) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4206 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u26 Z1302 26),(R Z5306 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2140,Z6590,Z2140,Z2140⟩,⟨(R Z3123 u122 122),(R Z7160 u74 74),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4534,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,(R Z5803 u112 112),Z1496,Z1496⟩,⟨Z2349,(R Z6755 u82 82),Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R (R Z7282 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z6011,Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6881 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,(R Z7604 u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u84 84),(R Z7786 u122 122),(R u1 Z37 1)⟩,⟨Z1141,Z5169,Z1141,Z1141⟩,⟨Z2015,(R Z6222 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z7071 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z293 86),Z4318,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1363,(R Z5636 u106 106),Z1363,Z1363⟩,⟨Z2156,(R Z6671 u122 122),Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R Z7179 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4606 u112 112),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1530,(R Z5833 u112 112),Z1530,Z1530⟩,⟨Z2366,(R Z6778 u122 122),Z2366,Z2366⟩,⟨Z3352,Z7332,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),(R Z4806 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6066,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2634 113),(R Z6906 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3690,Z7648,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R Z7840 u118 118),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5238 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2038 40),Z6406,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3024 63),(R Z7110 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,Z4422,Z364,Z364⟩,⟨(R u26 Z1396 26),(R Z5702 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2242,(R (R Z6711 u118 118) u122 122),Z2242,Z2242⟩,⟨(R Z3227 u118 118),(R (R Z7225 u82 82) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4652 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5858 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6828 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,(R Z7361 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4876 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,(R Z6121 u74 74),Z1873,Z1873⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6980 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3756,(R Z7684 u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4158,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1285 u90 90),(R (R Z5278 u84 84) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2104,Z6534,Z2104,Z2104⟩,⟨Z3094,(R Z7128 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),Z4482,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1456,(R Z5739 u112 112),Z1456,Z1456⟩,⟨Z2319,(R Z6736 u74 74),Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z7244 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,Z4700,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5958 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6850,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3543,Z7476,Z3543,Z3543⟩⟩,⟨⟨Z941,Z4897,Z941,Z941⟩,⟨(R u40 Z1926 40),(R Z6155 u74 74),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2774,(R Z7026 u122 122),Z2774,Z2774⟩,⟨Z3817,Z7720,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7760,(R u65 Z24 65)⟩,⟨Z1038,(R Z5134 u112 112),Z1038,Z1038⟩,⟨Z1957,(R Z6198 u82 82),Z1957,Z1957⟩,⟨Z2859,(R (R (R Z7052 u74 74) u82 82) u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z276 86),(R Z4212 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1306 26),(R Z5310 u84 84),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2144,(R Z6599 u122 122),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R (R Z7165 u74 74) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4540 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1501 26),Z5810,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2353,(R Z6760 u82 82),Z2353,Z2353⟩,⟨(R u127 Z3292 127),(R (R Z7289 u82 82) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4764 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,(R Z6022 u118 118),Z1809,Z1809⟩,⟨(R u113 Z2570 113),(R Z6889 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3620,(R Z7626 u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R Z7794 u118 118),(R u1 Z41 1)⟩,⟨(R Z1151 u24 24),(R Z5175 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z6227 u82 82) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7095 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4340,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1370,Z5650,Z1370,Z1370⟩,⟨Z2214,(R Z6683 u118 118),Z2214,Z2214⟩,⟨Z3188,(R (R Z7187 u82 82) u122 122),Z3188,Z3188⟩⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u86 Z1540 86),(R (R Z5839 u106 106) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2382,(R Z6792 u122 122),Z2382,Z2382⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z761 15),Z4851,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1828 36),Z6091,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2647,(R Z6914 u82 82),Z2647,Z2647⟩,⟨Z3701,Z7655,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R Z7847 u122 122),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5245 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6454,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u63 Z3037 63),(R Z7115 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4440,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1403,(R Z5721 u112 112),Z1403,Z1403⟩,⟨(R u36 Z2247 36),Z6719,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3234 63),(R Z7229 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,(R (R Z4660 u106 106) u112 112),Z669,Z669⟩,⟨Z1629,(R Z5864 u112 112),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6835,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z7392,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4881,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R Z6128 u74 74),Z1899,Z1899⟩,⟨Z2700,Z6995,Z2700,Z2700⟩,⟨Z3762,Z7688,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1290 26),(R Z5284 u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2109,Z6555,Z2109,Z2109⟩,⟨Z3105,(R Z7133 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z455 u74 74),Z4496,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1468,(R Z5747 u112 112),Z1468,Z1468⟩,⟨Z2329,(R Z6742 u74 74),Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R Z7248 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,(R Z4712 u112 112),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6854 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3574,Z7568,Z3574,Z3574⟩⟩,⟨⟨(R Z967 u84 84),Z4901,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1930,(R (R Z6162 u74 74) u118 118),Z1930,Z1930⟩,⟨(R Z2779 u22 22),Z7031,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3854,(R Z7730 u118 118),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3895,(R Z7764 u118 118),(R u65 Z28 65)⟩,⟨(R u86 Z1051 86),(R Z5144 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1972 u104 104),(R Z6203 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2881 u24 24),(R Z7058 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4232 u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1310 26),(R Z5503 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2148,(R Z6622 u118 118),Z2148,Z2148⟩,⟨(R u127 Z3151 127),(R (R Z7170 u74 74) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4550,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1507 26),Z5814,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2358,Z6764,Z2358,Z2358⟩,⟨(R u127 Z3299 127),Z7294,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4773 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),(R Z6028 u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),(R Z6895 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3639,Z7633,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R Z7810 u118 118),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),(R Z5183 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R u26 Z2978 26),(R Z7101 u74 74),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4350,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,Z5661,Z1382,Z1382⟩,⟨Z2223,Z6691,Z2223,Z2223⟩,⟨Z3197,(R Z7199 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),Z4628,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1549 u90 90),(R (R Z5847 u106 106) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6815,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3397,Z7349,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),Z4857,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1832 36),(R Z6099 u122 122),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2665,Z6935,Z2665,Z2665⟩,⟨Z3718,(R Z7659 u122 122),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,(R Z4122 u84 84),(R (R Z7852 u118 118) u122 122),Z139⟩,⟨Z1235,(R Z5255 u84 84),Z1235,Z1235⟩,⟨(R u40 Z2046 40),Z6482,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3051 127),(R Z7119 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4456 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1412,(R Z5728 u112 112),Z1412,Z1412⟩,⟨Z2254,Z6727,Z2254,Z2254⟩,⟨(R u63 Z3241 63),(R Z7235 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R Z4672 u106 106),Z690,Z690⟩,⟨Z1645,(R Z5871 u112 112),Z1645,Z1645⟩,⟨(R u49 Z2518 49),Z6839,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,Z7411,Z3517,Z3517⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4885 u106 106) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1911,(R Z6135 u74 74),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6999 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3769,Z7693,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4176 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1294 26),(R (R Z5292 u84 84) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2128,(R Z6563 u118 118),Z2128,Z2128⟩,⟨Z3115,(R Z7139 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z479 26),Z4504,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1479,Z5752,Z1479,Z1479⟩,⟨Z2339,(R (R Z6746 u74 74) u118 118),Z2339,Z2339⟩,⟨Z3264,(R (R Z7255 u82 82) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z721,(R Z4720 u112 112),Z721,Z721⟩,⟨Z1730,Z5986,Z1730,Z1730⟩,⟨(R u113 Z2540 113),(R Z6872 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,Z7578,Z3589,Z3589⟩⟩,⟨⟨Z974,(R Z5062 u84 84),Z974,Z974⟩,⟨Z1934,(R (R Z6168 u74 74) u122 122),Z1934,Z1934⟩,⟨(R u63 Z2815 63),(R (R Z7037 u74 74) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3861,Z7737,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R Z7746 u118 118),(R u1 Z12 1)⟩,⟨Z985,(R Z5070 u84 84),Z985,Z985⟩,⟨(R u40 Z1939 40),(R Z6186 u82 82),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2837 127),(R (R Z7043 u74 74) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z4188,Z244,Z244⟩,⟨(R u26 Z1299 26),(R (R Z5299 u84 84) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2135,Z6571,Z2135,Z2135⟩,⟨(R Z3120 u122 122),(R (R Z7150 u74 74) u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4524,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5799 u106 106),Z1492,Z1492⟩,⟨Z2345,(R Z6752 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3269 63),(R Z7278 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4730,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u100 100),Z5996,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6877 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3613,(R Z7596 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3978,Z7770,(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5162,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1977,(R Z6215 u82 82),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R Z7067 u74 74) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4244 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨Z2153,Z6663,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z7176 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4600,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u26 Z1519 26),(R Z5824 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2363,Z6775,Z2363,Z2363⟩,⟨Z3324,Z7324,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4781 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1821 36),Z6050,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2624 113),(R (R Z6900 u74 74) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3665,Z7643,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4022 u106 106),Z7833,(R u1 Z92 1)⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6290 u122 122),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2986,(R Z7107 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),Z4360,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R (R Z5689 u106 106) u112 112),Z1393,Z1393⟩,⟨Z2238,(R Z6707 u122 122),Z2238,Z2238⟩,⟨Z3219,(R Z7218 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),Z4644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5853 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,Z6825,Z2401,Z2401⟩,⟨Z3456,Z7356,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4872 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6110 u74 74),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2684,Z6973,Z2684,Z2684⟩,⟨Z3739,(R Z7681 u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4146,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1274,(R Z5265 u84 84),Z1274,Z1274⟩,⟨(R u40 Z2054 40),(R Z6527 u118 118),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u127 Z3063 127),(R Z7125 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4470,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,(R Z5735 u106 106),Z1447,Z1447⟩,⟨Z2295,(R Z6732 u74 74),Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7240 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4692,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5939,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6845,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3539,Z7431,Z3539,Z3539⟩⟩,⟨⟨Z935,(R Z4894 u112 112),Z935,Z935⟩,⟨Z1923,(R Z6150 u74 74),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z7014 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3810,Z7708,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7756,(R u65 Z21 65)⟩,⟨(R Z992 u24 24),(R Z5123 u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1943,(R Z6194 u82 82),Z1943,Z1943⟩,⟨(R u127 Z2849 127),(R (R Z7049 u74 74) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4207 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1303 26),(R (R Z5307 u84 84) u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2141,Z6591,Z2141,Z2141⟩,⟨Z3124,(R (R Z7162 u74 74) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4537 u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,Z5805,Z1497,Z1497⟩,⟨Z2350,(R Z6756 u82 82),Z2350,Z2350⟩,⟨(R u63 Z3273 63),(R Z7284 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4759,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1774 36),Z6015,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2549 49),(R Z6882 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3617,(R Z7611 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u84 84),Z7788,(R u1 Z38 1)⟩,⟨Z1142,(R Z5172 u106 106),Z1142,Z1142⟩,⟨Z2016,(R Z6223 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z7072 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z295,Z4322,Z295,Z295⟩,⟨Z1364,(R Z5643 u112 112),Z1364,Z1364⟩,⟨Z2189,(R Z6672 u122 122),Z2189,Z2189⟩,⟨Z3175,(R Z7184 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4608 u112 112),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u86 Z1534 86),(R Z5834 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2367,Z6781,Z2367,Z2367⟩,⟨Z3372,Z7333,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R Z4831 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6067,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2635 113),(R Z6907 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3692,Z7649,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R Z7841 u122 122),(R u65 Z117 65)⟩,⟨(R u88 Z1217 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2039 40),Z6416,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3025 63),(R Z7112 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4426,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1398 26),(R Z5704 u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2243,(R Z6713 u74 74),Z2243,Z2243⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7226 u82 82) u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4654 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z5859 u112 112),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6829,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,Z7367,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4878,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,(R Z6122 u74 74),Z1892,Z1892⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6981 u122 122),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3758,(R Z7685 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4160,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),(R (R Z5281 u84 84) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2105,Z6535,Z2105,Z2105⟩,⟨Z3095,(R Z7129 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),Z4484,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,Z5741,Z1464,Z1464⟩,⟨Z2326,(R Z6737 u74 74),Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R Z7245 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,Z4706,Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5959 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6851,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3563,(R Z7485 u122 122),Z3563,Z3563⟩⟩,⟨⟨(R Z964 u84 84),(R Z4898 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1927 40),(R Z6158 u74 74),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2776 u22 22),Z7028,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3830,(R Z7722 u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7761 u118 118),(R u65 Z25 65)⟩,⟨(R Z1045 u22 22),Z5137,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1959,(R Z6199 u82 82),Z1959,Z1959⟩,⟨Z2860,(R Z7055 u74 74),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z281 86),(R Z4218 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1307 26),(R Z5460 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2145,(R Z6600 u122 122),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R (R Z7166 u74 74) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4542,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R Z5811 u112 112),Z1503,Z1503⟩,⟨Z2354,(R Z6761 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3294 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4765,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,(R Z6023 u118 118),Z1810,Z1810⟩,⟨Z2594,(R Z6890 u74 74),Z2594,Z2594⟩,⟨Z3632,(R Z7629 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R Z7795 u122 122),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),(R Z5176 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z6230 u82 82) u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2961 u122 122),(R Z7096 u74 74),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4342 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1371,(R Z5656 u106 106),Z1371,Z1371⟩,⟨Z2217,(R Z6686 u122 122),Z2217,Z2217⟩,⟨Z3194,(R Z7189 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),Z4618,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1541 86),(R Z5841 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2383,Z6808,Z2383,Z2383⟩,⟨Z3380,(R Z7341 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z762 15),(R Z4852 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6094 u118 118),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u36 Z2655 36),Z6920,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3703,Z7656,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R (R Z7848 u118 118) u122 122),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5247 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6458,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u127 Z3045 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4444 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1405 26),Z5722,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2248,Z6721,Z2248,Z2248⟩,⟨(R u63 Z3237 63),(R Z7232 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R Z4664 u106 106),Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z5865 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2477,Z6836,Z2477,Z2477⟩,⟨Z3496,(R Z7394 u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4882,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,(R Z6130 u74 74),Z1900,Z1900⟩,⟨(R u49 Z2706 49),Z6996,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3763,Z7689,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4170,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1291 26),(R (R Z5285 u84 84) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2121,Z6558,Z2121,Z2121⟩,⟨Z3106,(R Z7134 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R u26 Z469 26),(R Z4498 u112 112),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1470,(R Z5748 u112 112),Z1470,Z1470⟩,⟨Z2330,(R Z6743 u74 74),Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R Z7251 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4714 u112 112),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1712,(R Z5964 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z6855 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z7575,Z3575,Z3575⟩⟩,⟨⟨Z969,Z4902,Z969,Z969⟩,⟨Z1931,(R (R Z6163 u74 74) u118 118),Z1931,Z1931⟩,⟨Z2806,(R Z7032 u118 118),Z2806,Z2806⟩,⟨Z3858,(R Z7731 u122 122),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3903,(R Z7765 u122 122),(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),Z5147,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6210 u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u88 Z2892 88),(R Z7062 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z286,(R Z4234 u84 84),Z286,Z286⟩,⟨(R u26 Z1311 26),Z5599,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2149,(R Z6623 u118 118),Z2149,Z2149⟩,⟨(R u127 Z3152 127),(R (R Z7171 u74 74) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4592,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1510,Z5816,Z1510,Z1510⟩,⟨Z2359,Z6767,Z2359,Z2359⟩,⟨(R Z3316 u112 112),Z7295,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4775 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),(R Z6030 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6896 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,Z7639,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R Z7811 u122 122),(R u65 Z62 65)⟩,⟨(R u88 Z1161 88),Z5186,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6248,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u26 Z2980 26),(R Z7102 u74 74),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4352,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,Z5662,Z1388,Z1388⟩,⟨Z2224,(R Z6695 u118 118),Z2224,Z2224⟩,⟨Z3199,(R (R Z7201 u82 82) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z630 15),Z4632,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5848 u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6817 u122 122),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3418,Z7350,Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4858,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1833 36),(R (R Z6102 u74 74) u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2666 36),Z6959,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3719,(R Z7666 u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨(R u26 Z1236 26),(R Z5257 u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6487 u118 118),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u127 Z3056 127),(R Z7120 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4458,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u76 Z1426 76),Z5729,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u36 Z2256 36),Z6728,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3247 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4676,Z692,Z692⟩,⟨(R u88 Z1647 88),Z5875,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,Z7412,Z3521,Z3521⟩⟩,⟨⟨Z917,(R Z4886 u106 106),Z917,Z917⟩,⟨Z1918,(R Z6136 u74 74),Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z7000 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3773,Z7694,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4178,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1295 26),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2130 u106 106),(R Z6566 u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3116,(R Z7140 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R Z481 u12 12),Z4506,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1480,(R Z5792 u112 112),Z1480,Z1480⟩,⟨Z2341,(R (R Z6747 u74 74) u122 122),Z2341,Z2341⟩,⟨(R u63 Z3265 63),(R (R Z7256 u82 82) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z722 u74 74),Z4722,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1737,Z5990,Z1737,Z1737⟩,⟨Z2541,(R Z6873 u122 122),Z2541,Z2541⟩,⟨Z3591,Z7585,Z3591,Z3591⟩⟩,⟨⟨Z978,(R Z5064 u84 84),Z978,Z978⟩,⟨(R u40 Z1935 40),(R Z6170 u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2821 63),(R (R Z7038 u74 74) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3863,Z7738,Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27206 ok27206)
