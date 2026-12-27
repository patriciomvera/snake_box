import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s22363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898683830009896) (lf 57349) (lf 57349)) (node (lf 26941189349415) (lf 1044957722250641476) (lf 26941189349415) (lf 26941189349415)) (node (lf 778327) (lf 1044956066809085994) (lf 778327) (lf 778327)) (lf 3490073)) (node (node (lf 5033271307) (lf 954876376337989704) (lf 5033271307) (lf 5033271307)) (node (lf 136351858475176) (lf 747672308155727880) (lf 136351858475176) (lf 136351858475176)) (node (lf 1908841) (lf 9003056051943247773766) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 1237015) (lf 107758515421196) (lf 1237015) (lf 1237015)) (node (lf 5033730061) (lf 1044926379994693644) (lf 5033730061) (lf 5033730061)) (lf 7852679251) (lf 92369915953192)) (node (node (lf 15033704592) (lf 945860936248999974) (lf 15033704592) (lf 15033704592)) (node (lf 14295802005) (lf 9002920916466635718676) (lf 14295802005) (lf 14295802005)) (lf 8389615675) (lf 13825064984))) (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1044957722653294666) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 1098986069003108400) (lf 843877) (lf 843877)) (lf 3309861)) (node (node (lf 5301985295) (lf 9150593986731289870426) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 990866690986606600) (lf 1630403) (lf 1630403)) (lf 132506789404841) (lf 3375457)) (node (node (lf 31337759285257) (lf 134153237331980) (lf 31337759285257) (lf 31337759285257)) (node (lf 16040714383) (lf 891813885987192844) (lf 16040714383) (lf 16040714383)) (lf 66528306159701) (lf 16644333688)) (node (node (lf 100617059377319) (lf 127556167467050) (lf 100617059377319) (lf 100617059377319)) (node (lf 16711868629) (lf 108856349163556) (lf 16711868629) (lf 16711868629)) (lf 2105595) (lf 11677319196))) (node (node (node (lf 2617319431) (lf 1015866) (lf 2617319431) (lf 2617319431)) (node (lf 16443138197) (lf 747672307484426248) (lf 16443138197) (lf 16443138197)) (node (lf 1925315) (lf 8117513246216660074546) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 82208726765350394861289480) (lf 105012487651336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 98531217785703672605851654) (lf 8117450172732132589576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925323) (lf 3441009)) (node (node (lf 51129237020685) (lf 990873288258060308) (lf 51129237020685) (lf 51129237020685)) (node (lf 102158438020455122562727954) (lf 1098999263142838284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147447) (lf 756683907067609104)) (node (node (lf 22542605918217) (lf 127550328922160) (lf 22542605918217) (lf 22542605918217)) (node (lf 138003542139035) (lf 1098986069003108388) (lf 138003542139035) (lf 138003542139035)) (lf 8658034801) (lf 123151745351708))) (node (node (node (lf 40133852209159) (lf 123159530176596) (lf 40133852209159) (lf 40133852209159)) (node (lf 135801968320663) (lf 7453151213295266594824) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876165) (lf 9003002001051137835064) (lf 1876165) (lf 1876165)) (lf 3342661)) (node (node (lf 14161207443) (lf 1098983321566609416) (lf 14161207443) (lf 14161207443)) (node (lf 1477237857281671176) (lf 81366276538380) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16040943791) (lf 3375485)) (node (node (lf 1269903) (lf 111063492804644) (lf 1269903) (lf 1269903)) (node (lf 46734814781461) (lf 990873288056373268) (lf 46734814781461) (lf 46734814781461)) (lf 13872528070710125199416) (lf 954842291477479440)) (node (node (lf 57727649128457) (lf 990893079467360312) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510321749) (lf 1098969576328527910) (lf 6510321749) (lf 6510321749)) (lf 3260681) (lf 819747499480105000)))) (node (node (node (node (lf 155659) (lf 11677417518) (lf 155659) (lf 155659)) (node (lf 130854635823270) (lf 945864786217418822) (lf 130854635823270) (lf 130854635823270)) (node (lf 1827031) (lf 882806686598234160) (lf 1827031) (lf 1827031)) (lf 3473693)) (node (node (lf 13624369291) (lf 1008923970718318664) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751532957843482) (lf 8560036922513145774088) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731273269289) (lf 9003002015344788996178) (lf 57731273269289) (lf 57731273269289)) (lf 3227987)) (node (node (lf 5838675991) (lf 111063492804620) (lf 5838675991) (lf 5838675991)) (node (lf 182523896823820) (lf 127550328487948) (lf 182523896823820) (lf 182523896823820)) (lf 7718199347) (lf 11678277678)) (node (node (lf 417827) (lf 1044940128051331110) (lf 417827) (lf 417827)) (node (lf 9003002017000365523092) (lf 8560280123490093989908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846250203) (lf 16107044888))) (node (node (node (lf 4630585349) (lf 131953610063926) (lf 4630585349) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 1044950575089516626) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942183) (lf 1098987168514752560) (lf 942183) (lf 942183)) (lf 3227943)) (node (node (lf 13892722831) (lf 12818571276) (lf 13892722831) (lf 13892722831)) (node (lf 5704851525) (lf 7748434226463977652232) (lf 5704851525) (lf 5704851525)) (lf 136905372803241) (lf 3490145)) (node (node (lf 10330428900450345598984) (lf 860278798225293332) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16174932113) (lf 1044936275599491084) (lf 16174932113) (lf 16174932113)) (lf 13724918087124272316500) (lf 123156241842248)) (node (node (lf 127004935774343) (lf 101161445556272) (lf 127004935774343) (lf 127004935774343)) (node (lf 136354475983060) (lf 134148203610148) (lf 136354475983060) (lf 136354475983060)) (lf 2056439) (lf 475164))) (node (node (node (lf 4764917767) (lf 14630469704) (lf 4764917767) (lf 4764917767)) (node (lf 2007189) (lf 882780298318807048) (lf 2007189) (lf 2007189)) (node (lf 8929278100447367282850) (lf 7748515317645549535288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 87970662170760) (lf 882810539452432392) (lf 87970662170760) (lf 87970662170760)) (node (lf 118211393151111) (lf 8117459179931387346952) (lf 118211393151111) (lf 118211393151111)) (lf 1974501) (lf 3277173)) (node (node (lf 270359) (lf 105014500835364) (lf 270359) (lf 270359)) (node (lf 133605361361107) (lf 882786895388770324) (lf 133605361361107) (lf 133605361361107)) (lf 16712130775) (lf 95667175669776)) (node (node (lf 57727649128487) (lf 909832140035276850) (lf 57727649128487) (lf 57727649128487)) (node (lf 138003407790235) (lf 990902974870536228) (lf 138003407790235) (lf 138003407790235)) (lf 17249018081) (lf 119855089664028))) (node (node (node (lf 40134926082057) (lf 123159664394326) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651826838) (lf 9002677715489687502856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 8117477227315245695044) (lf 7047274535) (lf 7047274535)) (lf 3424585)) (node (node (lf 7748434236364146507923) (lf 12818087948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5302214667) (lf 990873288056143884) (lf 5302214667) (lf 5302214667)) (lf 8855513644349823500462) (lf 3473789)) (node (node (lf 1564823) (lf 120952655151140) (lf 1564823) (lf 1564823)) (node (lf 64327672045589) (lf 7305739396888977145876) (lf 64327672045589) (lf 64327672045589)) (lf 16712130745) (lf 8855391997673941401616)) (node (node (lf 128104447402121) (lf 891820491177246788) (lf 128104447402121) (lf 128104447402121)) (node (lf 8389369941) (lf 8560172046994641551398) (lf 8389369941) (lf 8389369941)) (lf 3293453) (lf 113260972589096)))) (node (node (node (node (lf 1204357) (lf 117659421818926) (lf 1204357) (lf 1204357)) (node (lf 62125695688745) (lf 1044943978019749958) (lf 62125695688745) (lf 62125695688745)) (node (lf 1585320401457348640) (lf 990893079265738800) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3408159)) (node (node (lf 9887580933094851559428) (lf 8265105228598277226574) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516143) (lf 891787497708011528) (lf 516143) (lf 516143)) (lf 62129453998121) (lf 3424597)) (node (node (lf 12282159251) (lf 115455096930316) (lf 12282159251) (lf 12282159251)) (node (lf 12322920488879339945998) (lf 111055640854540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16443662515) (lf 589891)) (node (node (lf 1315106069458231330) (lf 107764957872170) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14430134471) (lf 828753594659684388) (lf 14430134471) (lf 14430134471)) (lf 1711438235534573660) (lf 113258019799064))) (node (node (node (lf 2483200005) (lf 1116992771199664182) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 1044956072647655516) (lf 16308953267) (lf 16308953267)) (node (lf 1925349) (lf 990907372917112880) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 13892706439) (lf 122610311200831) (lf 13892706439) (lf 13892706439)) (node (lf 116561454579844) (lf 7305739390291907379208) (lf 116561454579844) (lf 116561454579844)) (lf 1117024664621465768) (lf 3342691)) (node (node (lf 3959644179) (lf 882810540257738772) (lf 3959644179) (lf 3959644179)) (node (lf 16107815056) (lf 1044942872669356044) (lf 16107815056) (lf 16107815056)) (lf 16443662549) (lf 954842291477086224)) (node (node (lf 6715398561535624495238) (lf 108858027065392) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1794139) (lf 990893079265738788) (lf 1794139) (lf 1794139)) (lf 2023615) (lf 14362001436))) (node (node (node (lf 11208302727) (lf 1015880) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 990866690986311688) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258149) (lf 7748524324844804292664) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 3422724115) (lf 945860934235734024) (lf 3422724115) (lf 3422724115)) (node (lf 1035941177349128326) (lf 8560199052099731406856) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584211023) (lf 3375481)) (node (node (lf 778255) (lf 6375735332) (lf 778255) (lf 778255)) (node (lf 8929188018558074372242) (lf 1098959680723779604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781975) (lf 9664151568)) (node (node (lf 31339370061861) (lf 882810542673657912) (lf 31339370061861) (lf 31339370061861)) (node (lf 9224371956933029609626) (lf 1098993765584617508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3187075) (lf 136347764326428))) (node (node (node (lf 92918464454791) (lf 136354072559706) (lf 92918464454791) (lf 92918464454791)) (node (lf 66524279136297) (lf 828737101985251336) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257863) (lf 9002956971651933814852) (lf 15638257863) (lf 15638257863)) (lf 3244363)) (node (node (lf 46731190542357) (lf 12818137100) (lf 46731190542357) (lf 46731190542357)) (node (lf 120410416439435) (lf 101158828146700) (lf 120410416439435) (lf 120410416439435)) (lf 13577380161132323209264) (lf 3383707)) (node (node (lf 1318945) (lf 134153237332004) (lf 1318945) (lf 1318945)) (node (lf 14295916741) (lf 7305793440084505690132) (lf 14295916741) (lf 14295916741)) (lf 16712114361) (lf 819747494782369816)) (node (node (lf 127554691580040) (lf 1004413780731969604) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709890978005) (lf 111055640854570) (lf 123709890978005) (lf 123709890978005)) (lf 3195157) (lf 123156577386536)))) (node (node (node (node (lf 1335431) (lf 11677958190) (lf 1335431) (lf 1335431)) (node (lf 1369155862660497448) (lf 990902981514461258) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1843421) (lf 909834881834975280) (lf 1843421) (lf 1843421)) (lf 3178789)) (node (node (lf 3154255887) (lf 1008922873085821012) (lf 3154255887) (lf 3154255887)) (node (lf 581699) (lf 828737101985349640) (lf 581699) (lf 581699)) (lf 108807751456828358694338600) (lf 3490135)) (node (node (lf 14429905047) (lf 122610311200780) (lf 14429905047) (lf 14429905047)) (node (lf 16040714443) (lf 134148203610124) (lf 16040714443) (lf 16040714443)) (lf 16846315699) (lf 15033720928)) (node (node (lf 1368103) (lf 111057050353706) (lf 1368103) (lf 1368103)) (node (lf 14430036119) (lf 1044926379994693668) (lf 14430036119) (lf 14430036119)) (lf 1007727) (lf 1008898681950502940))) (node (node (node (lf 13221568645) (lf 14227767354) (lf 13221568645) (lf 13221568645)) (node (lf 12416606357) (lf 1099005865245966440) (lf 12416606357) (lf 12416606357)) (node (lf 1925351) (lf 1099005860212703280) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 26939175854093) (lf 860268901815189512) (lf 26939175854093) (lf 26939175854093)) (node (lf 47834058006599) (lf 8560117987306438590472) (lf 47834058006599) (lf 47834058006599)) (lf 8255266859) (lf 3309929)) (node (node (lf 14698111115) (lf 909832138022010900) (lf 14698111115) (lf 14698111115)) (node (lf 1728595) (lf 1044946171204288524) (lf 1728595) (lf 1728595)) (lf 1117027414004498644) (lf 6420223621556246741008)) (node (node (lf 8486322024707295297670) (lf 120959097602096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003542139091) (lf 909834881834975268) (lf 138003542139091) (lf 138003542139091)) (lf 2105473) (lf 16643981340))) (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 6567707497755597504520) (lf 101717107859607) (lf 101717107859607)) (node (lf 1908965) (lf 8117477220718175928376) (lf 1908965) (lf 1908965)) (lf 3178821)) (node (node (lf 10403094675) (lf 990866691188293640) (lf 10403094675) (lf 10403094675)) (node (lf 57729259986953) (lf 9002956938666584981512) (lf 57729259986953) (lf 57729259986953)) (lf 16175194343) (lf 3506553)) (node (node (lf 1319055) (lf 107764957872164) (lf 1319055) (lf 1319055)) (node (lf 51132995625029) (lf 828743699055116308) (lf 51132995625029) (lf 51132995625029)) (lf 2039929) (lf 123154966773776)) (node (node (lf 57728185999397) (lf 909832140437930040) (lf 57728185999397) (lf 57728185999397)) (node (lf 68725987057755) (lf 801731996492890150) (lf 68725987057755) (lf 68725987057755)) (lf 3285391) (lf 100066832859176))) (node (node (node (lf 92368641532038) (lf 15033401440) (lf 92368641532038) (lf 92368641532038)) (node (lf 12416639145) (lf 945830694041714696) (lf 12416639145) (lf 12416639145)) (node (lf 16577781959) (lf 8117477228414757322822) (lf 16577781959) (lf 16577781959)) (lf 3457357)) (node (node (lf 10182981046451145187332) (lf 105015306240012) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1053955576127045770) (lf 120952453365772) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1974505) (lf 13087408144)) (node (node (lf 2214797329) (lf 860288695038050342) (lf 2214797329) (lf 2214797329)) (node (lf 14832804037) (lf 9002893894868871446548) (lf 14832804037) (lf 14832804037)) (lf 16712016057) (lf 100060390408216)) (node (node (lf 58827831894059) (lf 990899676537126980) (lf 58827831894059) (lf 58827831894059)) (node (lf 15034196180) (lf 891820483057057834) (lf 15034196180) (lf 15034196180)) (lf 3375385) (lf 1008898681950765096))))) (node (node (node (node (node (lf 155653) (lf 1080956277868068904) (lf 155653) (lf 155653)) (node (lf 26941189349391) (lf 1098986074036666436) (lf 26941189349391) (lf 26941189349391)) (node (lf 778319) (lf 882803388063301680) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 5033287691) (lf 963883575726948424) (lf 5033287691) (lf 5033287691)) (node (lf 32439015923739) (lf 6789149491433807593480) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243913) (lf 8560280153176907939914) (lf 62129454243913) (lf 62129454243913)) (lf 3490127)) (node (node (lf 1677910035) (lf 122608700391436) (lf 1677910035) (lf 1677910035)) (node (lf 6241738765) (lf 3221569548) (lf 6241738765) (lf 6241738765)) (lf 7852679219) (lf 11275624488)) (node (node (lf 303139) (lf 990896932522786854) (lf 303139) (lf 303139)) (node (lf 16443416725) (lf 8117513229723985657876) (lf 16443416725) (lf 16443416725)) (lf 8255332411) (lf 14227767320))) (node (node (node (lf 872488965) (lf 117659958689846) (lf 872488965) (lf 872488965)) (node (lf 32439284424723) (lf 1098989367538212938) (lf 32439284424723) (lf 32439284424723)) (node (lf 876645) (lf 909835981346619440) (lf 876645) (lf 876645)) (lf 3326245)) (node (node (lf 9731956875) (lf 1008926171620704346) (lf 9731956875) (lf 9731956875)) (node (lf 1663171) (lf 1044909887320358920) (lf 1663171) (lf 1663171)) (lf 136904835915945) (lf 3408225)) (node (node (lf 84626873552489231146975240) (lf 134148203995148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781650092016033906830) (lf 909828284765110284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 1335420)) (node (node (lf 127005338443943) (lf 134148203995178) (lf 127005338443943) (lf 127005338443943)) (node (lf 16711950551) (lf 111055640854564) (lf 16711950551) (lf 16711950551)) (lf 2105591) (lf 95662343831580))) (node (node (node (lf 4764803079) (lf 116553870278714) (lf 4764803079) (lf 4764803079)) (node (lf 1515669) (lf 74769609359368) (lf 1515669) (lf 1515669)) (node (lf 1925283) (lf 8560280139982768406578) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 10035172900632860393480) (lf 74773166424072) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 98531217821732469624815622) (lf 8560172030501967134728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943819) (lf 3457393)) (node (node (lf 10477894764999764770828) (lf 1004423673115541524) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410953392339) (lf 1099005860212703244) (lf 120410953392339) (lf 120410953392339)) (lf 7986667575) (lf 8264898028930557345808)) (node (node (lf 57727112241189) (lf 134153237332016) (lf 57727112241189) (lf 57727112241189)) (node (lf 138003407855819) (lf 945864778902454308) (lf 138003407855819) (lf 138003407855819)) (lf 8658034785) (lf 1008922871206674460))) (node (node (node (lf 22541666230281) (lf 131955623329876) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010591510958326464662) (lf 7748299118475156291592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547845) (lf 7748524331441874059332) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 12013756563) (lf 1098953083654496264) (lf 12013756563) (lf 12013756563)) (node (lf 1663051) (lf 81367081844748) (lf 1663051) (lf 1663051)) (lf 16040911055) (lf 3391869)) (node (node (lf 1564827) (lf 111057050353700) (lf 1564827) (lf 1564827)) (node (lf 64327135158293) (lf 1044916484390125588) (lf 64327135158293) (lf 64327135158293)) (lf 16712130805) (lf 1008885487811231760)) (node (node (lf 57728185999369) (lf 1044940129259290680) (lf 57728185999369) (lf 57728185999369)) (node (lf 8389402717) (lf 8117369124431514189862) (lf 8389402717) (lf 8389402717)) (lf 3293449) (lf 11274764328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677532206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130854635823246) (lf 990900782491205702) (lf 130854635823246) (lf 130854635823246)) (node (lf 1827023) (lf 891813885987192880) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 111061010333835) (lf 1008926169741606984) (lf 111061010333835) (lf 111061010333835)) (node (lf 1564735) (lf 9002758780282980319240) (lf 1564735) (lf 1564735)) (node (lf 66527500738633) (lf 9003056058540317540434) (lf 66527500738633) (lf 66527500738633)) (lf 3277139)) (node (node (lf 5838659603) (lf 111057050353676) (lf 5838659603) (lf 5838659603)) (node (lf 182525104832524) (lf 101158828245004) (lf 182525104832524) (lf 182525104832524)) (lf 16577896691) (lf 13087653934)) (node (node (lf 1368227) (lf 1098983323579875366) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 9003001981259928535060) (lf 1761367) (lf 1761367)) (lf 138004951548122) (lf 16643981336))) (node (node (node (lf 1409392645) (lf 136351656640566) (lf 1409392645) (lf 1409392645)) (node (lf 11289920813158002606098) (lf 1044950569250971730) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942187) (lf 990902974870536240) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 11745222795) (lf 105014501302310) (lf 11745222795) (lf 11745222795)) (node (lf 4899512325) (lf 8117369107938839773192) (lf 4899512325) (lf 4899512325)) (lf 1117024664621465828) (lf 3514795)) (node (node (lf 1269787) (lf 105013292957716) (lf 1269787) (lf 1269787)) (node (lf 16175079569) (lf 1098979471933243404) (lf 16175079569) (lf 16175079569)) (lf 13724936101522781798484) (lf 131952334995528)) (node (node (lf 100617059360903) (lf 107764957872176) (lf 100617059360903) (lf 100617059360903)) (node (lf 16644751572) (lf 882806686598234148) (lf 16644751572) (lf 16644751572)) (lf 2056431) (lf 589852))) (node (node (node (lf 4765048839) (lf 15033172040) (lf 4765048839) (lf 4765048839)) (node (lf 134152768077972) (lf 891787497707765768) (lf 134152768077972) (lf 134152768077972)) (node (lf 1876069) (lf 8117450199120411656248) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 1204243) (lf 882780300131205128) (lf 1204243) (lf 1204243)) (node (lf 127007486173319) (lf 9002902895471056437256) (lf 127007486173319) (lf 127007486173319)) (lf 16108044516) (lf 3309941)) (node (node (lf 778273) (lf 12818137124) (lf 778273) (lf 778273)) (node (lf 120410819158163) (lf 945837291111481364) (lf 120410819158163) (lf 120410819158163)) (lf 16712130743) (lf 7895990169053459496976)) (node (node (lf 31338833174537) (lf 945860937054306354) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224371956933029675210) (lf 1044946171204288548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17248952545) (lf 1117015860944044060))) (node (node (node (lf 79790579942186610048679940) (lf 131955757547606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9076653868811560468630) (lf 747672307484622856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 8560199085085080240196) (lf 6912794663) (lf 6912794663)) (lf 3457353)) (node (node (lf 1220629) (lf 6375637004) (lf 1220629) (lf 1220629)) (node (lf 7181393995) (lf 1098959680723648524) (lf 7181393995) (lf 7181393995)) (lf 1974385) (lf 3506557)) (node (node (lf 1564815) (lf 122610311200804) (lf 1564815) (lf 1564815)) (node (lf 64327135043605) (lf 7453313349478921994260) (lf 64327135043605) (lf 64327135043605)) (lf 17249018101) (lf 9150539902853831098384)) (node (node (lf 128105521160329) (lf 891820484734795844) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820701) (lf 7748542329347709157414) (lf 6241820701) (lf 6241820701)) (lf 3457297) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 123156980039726) (lf 1335429) (lf 1335429)) (node (lf 62125695688721) (lf 1098987173548294214) (lf 62125695688721) (lf 62125695688721)) (node (lf 12987084341976450695200) (lf 1044936275599491120) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440927)) (node (node (lf 1171471) (lf 8265123242996786741326) (lf 1171471) (lf 1171471)) (node (lf 1564855) (lf 990866690986557448) (lf 1564855) (lf 1564855)) (lf 66527500509225) (lf 3359063)) (node (node (lf 14429642899) (lf 120952453586956) (lf 14429642899) (lf 14429642899)) (node (lf 12322920488879339913230) (lf 115454224236556) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577880275) (lf 1597512)) (node (node (lf 10773348921001831055364) (lf 107758515421226) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16577650899) (lf 882796790993436708) (lf 16577650899) (lf 16577650899)) (lf 1711438235534524508) (lf 117656066375704))) (node (node (node (lf 4630683653) (lf 8265123229802647207990) (lf 4630683653) (lf 4630683653)) (node (lf 133602945163411) (lf 1044956066809110620) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990885) (lf 1098993765584617520) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 13892968591) (lf 127556167467103) (lf 13892968591) (lf 13892968591)) (node (lf 125357547602052) (lf 7453313342881852227592) (lf 125357547602052) (lf 125357547602052)) (lf 1117024664621449384) (lf 3178857)) (node (node (lf 6107127819) (lf 882786897200971796) (lf 6107127819) (lf 6107127819)) (node (lf 131956429406352) (lf 990900775847247884) (lf 131956429406352) (lf 131956429406352)) (lf 16712114405) (lf 1008885487810838544)) (node (node (lf 8486322024707362447522) (lf 111063492804656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133398278219) (lf 1044936275599491108) (lf 51133398278219) (lf 51133398278219)) (lf 1958111) (lf 14630469660))) (node (node (node (lf 13355786375) (lf 116562057658446) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 1044909887320064008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 8117459206319666413624) (lf 7852564549) (lf 7852564549)) (lf 3522875)) (node (node (lf 5570207763) (lf 945830694914506760) (lf 5570207763) (lf 5570207763)) (node (lf 1035945575395639430) (lf 9002920909869565952008) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584210991) (lf 3424633)) (node (node (lf 86441664369572614215221262) (lf 105015306240036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206032956583854226) (lf 747678905225494548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577781943) (lf 9664266256)) (node (node (lf 26940786647049) (lf 882806688410271800) (lf 26940786647049) (lf 26940786647049)) (node (lf 9224371956382669815962) (lf 1044956066809085988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195139) (lf 95668786282536))) (node (node (node (lf 92918464454789) (lf 14630748250) (lf 92918464454789) (lf 92918464454789)) (node (lf 66524279136281) (lf 882780298319003656) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257831) (lf 8560280149878373056580) (lf 15638257831) (lf 15638257831)) (lf 3342667)) (node (node (lf 10182981046451145187346) (lf 6375686156) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129206509461643) (lf 107756703219724) (lf 129206509461643) (lf 129206509461643)) (lf 16175194345) (lf 3408255)) (node (node (lf 2214830105) (lf 134148203995172) (lf 2214830105) (lf 2214830105)) (node (lf 16443416787) (lf 7748515297854340235284) (lf 16443416787) (lf 16443416787)) (lf 17249018089) (lf 11274616856)) (node (node (lf 1044936279962468488) (lf 945863686705791044) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123160135155924) (lf 120952453464106) (lf 123160135155924) (lf 123160135155924)) (lf 3277077) (lf 131952670539816)))) (node (node (node (node (lf 1204363) (lf 954858784151896110) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795094032) (lf 990902975072010314) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 17248821469) (lf 945863679390810160) (lf 17248821469) (lf 17248821469)) (lf 3195173)) (node (node (lf 5301739535) (lf 8265123247394833252438) (lf 5301739535) (lf 5301739535)) (node (lf 614467) (lf 882780298319101960) (lf 614467) (lf 614467)) (lf 108807751488355205487591464) (lf 3391835)) (node (node (lf 963870385950048390) (lf 127556167467020) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13893197967) (lf 990889780730806284) (lf 13893197967) (lf 13893197967)) (lf 16309182643) (lf 15033983072)) (node (node (lf 88859811120685952419553314) (lf 115455096930346) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16577650839) (lf 97859890708516) (lf 16577650839) (lf 16577650839)) (lf 1007711) (lf 1080956277062172700))) (node (node (node (lf 13221666949) (lf 15033172026) (lf 13221666949) (lf 13221666949)) (node (lf 16443187379) (lf 1099005860212703327) (lf 16443187379) (lf 16443187379)) (node (lf 1990887) (lf 7231952437086679138354) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 26939175854089) (lf 105012487553032) (lf 26939175854089) (lf 26939175854089)) (node (lf 56630687883271) (lf 9002839845076273135624) (lf 56630687883271) (lf 56630687883271)) (lf 7181262891) (lf 3342697)) (node (node (lf 119857170497674) (lf 909808494965243924) (lf 119857170497674) (lf 119857170497674)) (node (lf 102158438020456222141603906) (lf 990907372917112844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147507) (lf 6715371526736136437776)) (node (node (lf 1384489) (lf 120952655151152) (lf 1384489) (lf 1384489)) (node (lf 121510733439131) (lf 945863679390810148) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577) (lf 1015836))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 6789068426640514777096) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443580645) (lf 8117513249515194957880) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 12013707411) (lf 1004423672310235144) (lf 12013707411) (lf 12013707411)) (node (lf 57729259970569) (lf 8560280116893024223240) (lf 57729259970569) (lf 57729259970569)) (lf 16175194319) (lf 3539321)) (node (node (lf 1564833) (lf 107758515421220) (lf 1564833) (lf 1564833)) (node (lf 64327672045651) (lf 882786895388868628) (lf 64327672045651) (lf 64327672045651)) (lf 66528306077753) (lf 131951059927056)) (node (node (lf 57727112224777) (lf 909828286174543928) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389369947) (lf 828753594659766310) (lf 8389369947) (lf 8389369947)) (lf 3293443) (lf 7896026211044618059816))) (node (node (node (lf 92368641532036) (lf 136355548954736) (lf 92368641532036) (lf 92368641532036)) (node (lf 16711622839) (lf 990866690986508296) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 8117513257211776352326) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 14295408787) (lf 105015708942348) (lf 14295408787) (lf 14295408787)) (node (lf 1053962173196812426) (lf 127550328438796) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2105585) (lf 92369915805724)) (node (node (lf 6509830169) (lf 882810541465698342) (lf 6509830169) (lf 6509830169)) (node (lf 16443482325) (lf 8117459186528457113620) (lf 16443482325) (lf 16443482325)) (lf 9445854497302812360888) (lf 100063880069144)) (node (node (lf 10994736874783047434250) (lf 1004423676336767044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1826911) (lf 990899676335603754) (lf 1826911) (lf 1826911)) (lf 3408153) (lf 92367298822184))))) (node (node (node (node (node (lf 548869) (lf 1116985074887098408) (lf 548869) (lf 548869)) (node (lf 91277957943850287122137102) (lf 1098986069003329604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1843423) (lf 945853783786012720) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 5033517067) (lf 1117005965339246664) (lf 5033517067) (lf 5033517067)) (node (lf 11584834533905444192282) (lf 7231871349203642138632) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66527500755017) (lf 9003002010946742485066) (lf 66527500755017) (lf 66527500755017)) (lf 3539279)) (node (node (lf 1677910023) (lf 108864469516300) (lf 1677910023) (lf 1677910023)) (node (lf 6241689613) (lf 108856349114380) (lf 6241689613) (lf 6241689613)) (lf 7986896947) (lf 1008898686447255592)) (node (node (lf 319523) (lf 990883183862710310) (lf 319523) (lf 319523)) (node (lf 134705007206597) (lf 8560235087493820203028) (lf 134705007206597) (lf 134705007206597)) (lf 8255135803) (lf 14362001432))) (node (node (node (lf 1409359877) (lf 119858981978166) (lf 1409359877) (lf 1409359877)) (node (lf 63225878470707) (lf 990907373118521426) (lf 63225878470707) (lf 63225878470707)) (node (lf 942181) (lf 990900775847247920) (lf 942181) (lf 942181)) (lf 3162407)) (node (node (lf 9731956871) (lf 1117015861212676192) (lf 9731956871) (lf 9731956871)) (node (lf 1728707) (lf 1098953083654111240) (lf 1728707) (lf 1728707)) (lf 136905372803301) (lf 3440993)) (node (node (lf 10330320810210796666888) (lf 105013292859412) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16175079631) (lf 945857082320945164) (lf 16175079631) (lf 16175079631)) (lf 13724936103172250681444) (lf 1015875)) (node (node (lf 100616656707719) (lf 105015306240048) (lf 100616656707719) (lf 100616656707719)) (node (lf 16711950549) (lf 120952453464100) (lf 16711950549) (lf 16711950549)) (lf 2105583) (lf 12214255644))) (node (node (node (lf 2617368583) (lf 13825065032) (lf 2617368583) (lf 2617368583)) (node (lf 2007225) (lf 74770012012552) (lf 2007225) (lf 2007225)) (node (lf 1990851) (lf 7305793459875714990136) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 9731956873) (lf 860285394489851912) (lf 9731956873) (lf 9731956873)) (node (lf 98531217821735768159698950) (lf 9002893888271801679880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846250187) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 1044940126843371540) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 133605092925651) (lf 81367081975828) (lf 133605092925651) (lf 133605092925651)) (lf 16712130803) (lf 9150341744470226436112)) (node (node (lf 31339370061863) (lf 134148203995184) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410684874907) (lf 990900775847247908) (lf 120410684874907) (lf 120410684874907)) (lf 8657969249) (lf 116556554731548))) (node (node (node (lf 40133852274697) (lf 136353669906516) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925158) (lf 8117233999950018412552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 8117459212916736180292) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 14161240211) (lf 105013292728332) (lf 14161240211) (lf 14161240211)) (node (lf 6107553867) (lf 828743699054886924) (lf 6107553867) (lf 6107553867)) (lf 16040911023) (lf 3416479)) (node (node (lf 1826971) (lf 115461539381284) (lf 1826971) (lf 1826971)) (node (lf 64327672045637) (lf 1098959680723877908) (lf 64327672045637) (lf 64327672045637)) (lf 16712130793) (lf 9150512881256066826256)) (node (node (lf 101716168335497) (lf 1044936275599810616) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510321693) (lf 8560118003799113007142) (lf 6510321693) (lf 6510321693)) (lf 3326217) (lf 1080956277062320168)))) (node (node (node (node (lf 1106053) (lf 113261375242286) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 990900776048754758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843297) (lf 909828284765110320) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 1946263563) (lf 8265096221399022469198) (lf 1946263563) (lf 1946263563)) (node (lf 516155) (lf 74770012258312) (lf 516155) (lf 516155)) (node (lf 66528037642313) (lf 9003056064037875679324) (lf 66528037642313) (lf 66528037642313)) (lf 3293523)) (node (node (lf 5838659591) (lf 122609103093772) (lf 5838659591) (lf 5838659591)) (node (lf 182525104783372) (lf 107756703318028) (lf 182525104783372) (lf 182525104783372)) (lf 16846332147) (lf 1335354)) (node (node (lf 1466531) (lf 1098969576328912934) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 9003056024455457079316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14020102025499227619420) (lf 1015832))) (node (node (node (lf 2483134469) (lf 12214829110) (lf 2483134469) (lf 2483134469)) (node (lf 11289920815357025861650) (lf 1098993770618060882) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106994141370981130044981282) (lf 1044946171204288560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 13892706443) (lf 12818571312) (lf 13892706443) (lf 13892706443)) (node (lf 97926681115941660810297348) (lf 9002812823478508863496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080992019110461608) (lf 3539297)) (node (node (lf 3959660571) (lf 81370236190740) (lf 3959660571) (lf 3959660571)) (node (lf 16107962574) (lf 891820483057057804) (lf 16107962574) (lf 16107962574)) (lf 13724936103172250566740) (lf 756683904919994384)) (node (node (lf 127005875364007) (lf 107758515421232) (lf 127005875364007) (lf 127005875364007)) (node (lf 16644833494) (lf 891813885987192868) (lf 16644833494) (lf 16644833494)) (lf 2056383) (lf 13825064988))) (node (node (node (lf 9597689991) (lf 16107044936) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 909801896485683208) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 8560172056890246201400) (lf 7852597349) (lf 7852597349)) (lf 3440955)) (node (node (lf 1543675923) (lf 891817738707189768) (lf 1543675923) (lf 1543675923)) (node (lf 1035945575865442498) (lf 7748542312855034740744) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1957999) (lf 3342709)) (node (node (lf 778267) (lf 6375686180) (lf 778267) (lf 778267)) (node (lf 8929206034056162730178) (lf 990873288056274964) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577880279) (lf 100065222246416)) (node (node (lf 57728185999399) (lf 1004423675128807474) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191345281055680184474) (lf 990907372917112868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141303889133792) (lf 123153624596508))) (node (node (node (lf 79791760605864921497911300) (lf 136353804124246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1515577) (lf 74769609555976) (lf 1515577) (lf 1515577)) (node (lf 16040927463) (lf 8117513256112264724548) (lf 16040927463) (lf 16040927463)) (lf 3490121)) (node (node (lf 15944596496403) (lf 105014500835340) (lf 15944596496403) (lf 15944596496403)) (node (lf 99740291233317385788735498) (lf 91262015537164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657395039200723048) (lf 3539325)) (node (node (lf 1826959) (lf 127556167467044) (lf 1826959) (lf 1826959)) (node (lf 12544200348022960848916) (lf 8117396136133673811988) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16712114409) (lf 8265105194513416765456)) (node (node (lf 101166412513416) (lf 909834889686761540) (lf 101166412513416) (lf 101166412513416)) (node (lf 68725718556701) (lf 8560199068592405823526) (lf 68725718556701) (lf 68725718556701)) (lf 3490065) (lf 117659019165736)))) (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (node (lf 62125695639569) (lf 1098987168514957382) (lf 62125695639569) (lf 62125695639569)) (node (lf 12987084341976450695200) (lf 1098979471933243440) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490079)) (node (node (lf 1140973579) (lf 8265123246295321624660) (lf 1140973579) (lf 1140973579)) (node (lf 1564847) (lf 1044909887320309768) (lf 1564847) (lf 1564847)) (lf 108807751488355205487820840) (lf 3424599)) (node (node (lf 12282159239) (lf 120959097602060) (lf 12282159239) (lf 12282159239)) (node (lf 100949364644899552838074382) (lf 120952453464076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880243) (lf 13826023502)) (node (node (lf 10773348921001831055364) (lf 108858027065386) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430134423) (lf 909818389160312868) (lf 14430134423) (lf 14430134423)) (lf 1056887) (lf 1008926169741606936))) (node (node (node (lf 4630814725) (lf 1008906380411404342) (lf 4630814725) (lf 4630814725)) (node (lf 1089971177395601554) (lf 1098999263142862940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1876163) (lf 1044956066809086000) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 7600842263877932630150) (lf 105012487356424) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1026937276495052932) (lf 7748461248061741924360) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1925227) (lf 3211625)) (node (node (lf 6107389979) (lf 1004410478975811604) (lf 6107389979) (lf 6107389979)) (node (lf 131956429406352) (lf 1044943972181000204) (lf 131956429406352) (lf 131956429406352)) (lf 16712114389) (lf 756683904920027152)) (node (node (lf 8486285992611741450374) (lf 111057050353712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104576584825608357357895706) (lf 1098979471933243428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958079) (lf 15033171996))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 666607514057605128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 8560181064089500958776) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 5570453523) (lf 990866690986729480) (lf 5570453523) (lf 5570453523)) (node (lf 57729259987013) (lf 8117513223126915891208) (lf 57729259987013) (lf 57729259987013)) (lf 7449731119) (lf 3449251)) (node (node (lf 1319067) (lf 105015708942372) (lf 1319067) (lf 1319067)) (node (lf 8929206034056095482002) (lf 9002758786880050085908) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577650871) (lf 116557896908816)) (node (node (lf 57727649128485) (lf 891817741928415288) (lf 57727649128485) (lf 57727649128485)) (node (lf 1810525) (lf 1098999263142838308) (lf 1810525) (lf 1810525)) (lf 3219847) (lf 7600842277067709333544))) (node (node (node (lf 79174032212100) (lf 131956428636256) (lf 79174032212100) (lf 79174032212100)) (node (lf 66524279021593) (lf 891787497707962376) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911047) (lf 9003002007648207601732) (lf 16040911047) (lf 16040911047)) (lf 3391821)) (node (node (lf 10182981044251920580612) (lf 12818186252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1053962173398212802) (lf 111055640756236) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1974511) (lf 3506559)) (node (node (lf 2214830097) (lf 105014500917286) (lf 2214830097) (lf 2214830097)) (node (lf 14295916693) (lf 8117450179329202356244) (lf 14295916693) (lf 14295916693)) (lf 141303956185273) (lf 11677319192)) (node (node (lf 127555698237576) (lf 945863680263340100) (lf 127555698237576) (lf 127555698237576)) (node (lf 15034196186) (lf 127550328537130) (lf 15034196186) (lf 15034196186)) (lf 3293461) (lf 136350717116456)))) (node (node (node (node (lf 1335435) (lf 12214288438) (lf 1335435) (lf 1335435)) (node (lf 1369155862660497424) (lf 1004423676739420234) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 2105569) (lf 990899676335603760) (lf 2105569) (lf 2105569)) (lf 3227941)) (node (node (lf 3154239499) (lf 8855446079352376918102) (lf 3154239499) (lf 3154239499)) (node (lf 680003) (lf 891787497708060680) (lf 680003) (lf 680003)) (lf 108807751488355205353373736) (lf 3490139)) (node (node (lf 31337759301653) (lf 127550328922124) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040714439) (lf 1044932977064558604) (lf 16040714439) (lf 16040714439)) (lf 9224480056519836713138) (lf 16107462768)) (node (node (lf 88859811084653856798556166) (lf 120952655151146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798001593970114710) (lf 101158828245028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 909407) (lf 1116985074618007580))) (node (node (node (lf 107762072748165) (lf 16107044922) (lf 107762072748165) (lf 107762072748165)) (node (lf 1466517) (lf 666607512983797768) (lf 1466517) (lf 1466517)) (node (lf 1892515) (lf 8560172053591711318066) (lf 1892515) (lf 1892515)) (lf 3309875)) (node (node (lf 26939175837705) (lf 860278797419986952) (lf 26939175837705) (lf 26939175837705)) (node (lf 98531217821735768226848834) (lf 7453367386077380771848) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1958123) (lf 3285391)) (node (node (lf 15944730714125) (lf 1004413777510744084) (lf 15944730714125) (lf 15944730714125)) (node (lf 102157552558725185994768402) (lf 1044950569250865164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121147495) (lf 756683906128085008)) (node (node (lf 26940786663461) (lf 122610311200816) (lf 26940786663461) (lf 26940786663461)) (node (lf 138003542139083) (lf 990899676335603748) (lf 138003542139083) (lf 138003542139083)) (lf 8658067569) (lf 113254932742172))) (node (node (node (lf 13356032135) (lf 13825441870) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 7231790284410349322248) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638241477) (lf 9002956965054864048184) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 14161191059) (lf 1044940126038065160) (lf 14161191059) (lf 14161191059)) (node (lf 1477220814650114056) (lf 9003001974662858768392) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16175194287) (lf 3187075)) (node (node (lf 1826977) (lf 108864469516324) (lf 1826977) (lf 1826977)) (node (lf 51132995624981) (lf 891794094777827348) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710259515448) (lf 136349106503696)) (node (node (lf 31339370061833) (lf 945860937456959544) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241869853) (lf 882796790993518630) (lf 6241869853) (lf 6241869853)) (lf 3482023) (lf 8264961092519480180776))) (node (node (node (lf 1138699) (lf 16107143280) (lf 1138699) (lf 1138699)) (node (lf 136901614297257) (lf 1044909887320260616) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 8560280150977884684358) (lf 15503777959) (lf 15503777959)) (lf 3408207)) (node (node (lf 14295408773) (lf 101161445556236) (lf 14295408773) (lf 14295408773)) (node (lf 8634058124478159274122) (lf 134148203511820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1990771) (lf 1335324)) (node (node (lf 6509830161) (lf 882796792805621798) (lf 6509830161) (lf 6509830161)) (node (lf 14832803989) (lf 8560181044298291658772) (lf 14832803989) (lf 14832803989)) (lf 2056315) (lf 475160)) (node (node (lf 10994736881380117200906) (lf 1044942878508122180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794719) (lf 1044942872669356074) (lf 794719) (lf 794719)) (lf 3424537) (lf 954855488301465640))))) (node (node (node (node (node (lf 155655) (lf 100067235512366) (lf 155655) (lf 155655)) (node (lf 104465350049934) (lf 909835989198389318) (lf 104465350049934) (lf 104465350049934)) (node (lf 1827035) (lf 1044932977064558640) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 13624270987) (lf 1008922871206674504) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957909018) (lf 8117315064743311228936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66527500754985) (lf 8560280157574954451026) (lf 66527500754985) (lf 66527500754985)) (lf 3162451)) (node (node (lf 3691192343) (lf 108858027065356) (lf 3691192343) (lf 3691192343)) (node (lf 182525104832580) (lf 120952453414924) (lf 182525104832580) (lf 182525104832580)) (lf 8255332435) (lf 92369916493864)) (node (node (lf 352291) (lf 1004423674323501094) (lf 352291) (lf 352291)) (node (lf 134704470204565) (lf 9002956945263654748180) (lf 134704470204565) (lf 134704470204565)) (lf 16846315739) (lf 15033171992))) (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (node (lf 63225878437907) (lf 1004423677276291154) (lf 63225878437907) (lf 63225878437907)) (node (lf 876647) (lf 1044943972181000240) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 11745239183) (lf 1117024657305698416) (lf 11745239183) (lf 11745239183)) (node (lf 1613893) (lf 7231925392399170682888) (lf 1613893) (lf 1613893)) (lf 136904835899561) (lf 3473761)) (node (node (lf 10330428900450345598996) (lf 81370236092436) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15101190289) (lf 990893079265738764) (lf 15101190289) (lf 15101190289)) (lf 13724936103172250681428) (lf 1597564)) (node (node (lf 127005875314855) (lf 105015708942384) (lf 127005875314855) (lf 127005875314855)) (node (lf 15034138836) (lf 127550328537124) (lf 15034138836) (lf 15034138836)) (lf 2105535) (lf 1008906378532012060))) (node (node (node (lf 4764852231) (lf 14227767368) (lf 4764852231) (lf 4764852231)) (node (lf 16443187349) (lf 828737101985054728) (lf 16443187349) (lf 16443187349)) (node (lf 1990819) (lf 7453367412465659838520) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 10805715081) (lf 860288693024784392) (lf 10805715081) (lf 10805715081)) (node (lf 127008023109831) (lf 7453376393276635529224) (lf 127008023109831) (lf 127008023109831)) (lf 1974507) (lf 3506545)) (node (node (lf 10478164982626875817996) (lf 1098983322371915796) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211795902611) (lf 828743699055018004) (lf 118211795902611) (lf 118211795902611)) (lf 16712130791) (lf 756683910557270032)) (node (node (lf 26940786663433) (lf 891817741525762098) (lf 26940786663433) (lf 26940786663433)) (node (lf 138003407855771) (lf 1044943972181000228) (lf 138003407855771) (lf 138003407855771)) (lf 17249018097) (lf 1008926169741606940))) (node (node (node (lf 40134926016521) (lf 14228095060) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925142) (lf 8559955857719852957704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 9002902928456405270596) (lf 7047274567) (lf 7047274567)) (lf 3342663)) (node (node (lf 14161436819) (lf 81370235961356) (lf 14161436819) (lf 14161436819)) (node (lf 7181295691) (lf 882786895388639244) (lf 7181295691) (lf 7181295691)) (lf 16040714415) (lf 3441021)) (node (node (lf 1237135) (lf 120959097602084) (lf 1237135) (lf 1237135)) (node (lf 51132995510293) (lf 7231952420594004721684) (lf 51132995510293) (lf 51132995510293)) (lf 136905775456441) (lf 8265096187314162008080)) (node (node (lf 128105521160359) (lf 1098983324787834936) (lf 128105521160359) (lf 128105521160359)) (node (lf 68725987057693) (lf 8117450189224807006246) (lf 68725987057693) (lf 68725987057693)) (lf 3244301) (lf 11274879016)))) (node (node (node (node (lf 1138821) (lf 116559910174766) (lf 1138821) (lf 1138821)) (node (lf 26941189333009) (lf 1004423676470984774) (lf 26941189333009) (lf 26941189333009)) (node (lf 1585337444088922204) (lf 945857082320945200) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3359007)) (node (node (lf 1946296333) (lf 9150539936938691559502) (lf 1946296333) (lf 1946296333)) (node (lf 516151) (lf 882780298319052808) (lf 516151) (lf 516151)) (lf 66528037642281) (lf 3342675)) (node (node (lf 5838921751) (lf 115461539381260) (lf 5838921751) (lf 5838921751)) (node (lf 1695823) (lf 108856349163532) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 1597498)) (node (node (lf 1315073083908046852) (lf 12818186282) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12618104422856248573974) (lf 91262686642212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 14020102025499227619420) (lf 117653516124184))) (node (node (node (lf 4630618117) (lf 963870381587365942) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 1098993765584724050) (lf 12282388627) (lf 12282388627)) (node (lf 1892581) (lf 1098989367538040880) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 11745222791) (lf 105015709261880) (lf 11745222791) (lf 11745222791)) (node (lf 125358554259650) (lf 7231952413996934955016) (lf 125358554259650) (lf 125358554259650)) (lf 1117020816129425576) (lf 3162467)) (node (node (lf 6107144219) (lf 860288693830090772) (lf 6107144219) (lf 6107144219)) (node (lf 15034073232) (lf 990899676335603724) (lf 15034073232) (lf 15034073232)) (lf 16712114419) (lf 9663873040)) (node (node (lf 127005875298439) (lf 108864469516336) (lf 127005875298439) (lf 127005875298439)) (node (lf 16644833492) (lf 945857082320945188) (lf 16644833492) (lf 16644833492)) (lf 2023663) (lf 14227767324))) (node (node (node (lf 10134560903) (lf 16643981384) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 945830694041518088) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258181) (lf 9002893914660080746552) (lf 7047258181) (lf 7047258181)) (lf 3473723)) (node (node (lf 1812111379) (lf 909832137216704520) (lf 1812111379) (lf 1812111379)) (node (lf 963883583311200390) (lf 8117477194329896861704) (lf 963883583311200390) (lf 963883583311200390)) (lf 7584211051) (lf 3252619)) (node (node (lf 188431) (lf 12818186276) (lf 188431) (lf 188431)) (node (lf 8043744303020015894674) (lf 1044916484390027284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577880247) (lf 7822239221555506102288)) (node (node (lf 57727112241161) (lf 1044940128856637490) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956933029675162) (lf 1044950569250865188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371) (lf 1117024657037197340))) (node (node (node (lf 79791760605869319544422404) (lf 14362312790) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339772715033) (lf 74770012209160) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577798375) (lf 8560235113882099269700) (lf 16577798375) (lf 16577798375)) (lf 3162443)) (node (node (lf 15944596496389) (lf 91265840758796) (lf 15944596496389) (lf 15944596496389)) (node (lf 129207314800843) (lf 3221520396) (lf 129207314800843) (lf 129207314800843)) (lf 1657395039200722992) (lf 3359103)) (node (node (lf 8191210140627507527822) (lf 127550328922148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832804051) (lf 8560117993903508357140) (lf 14832804051) (lf 14832804051)) (lf 136905641238713) (lf 229400)) (node (node (lf 127555698237606) (lf 909834883244310596) (lf 127555698237606) (lf 127555698237606)) (node (lf 8389369885) (lf 8560280133385698639910) (lf 8389369885) (lf 8389369885)) (lf 3178773) (lf 119858042454056)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (node (lf 1369121227842846736) (lf 945866978798223434) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1585337444088922144) (lf 891820483057057840) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522847)) (node (node (lf 1140973575) (lf 8855446078252865290324) (lf 1140973575) (lf 1140973575)) (node (lf 565315) (lf 1098953083654062088) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 3473751)) (node (node (lf 14429642887) (lf 120952655151116) (lf 14429642887) (lf 14429642887)) (node (lf 13893198023) (lf 127550328537100) (lf 13893198023) (lf 13893198023)) (lf 16846315731) (lf 14631329882)) (node (node (lf 1315106069256880132) (lf 111063492804650) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16577650887) (lf 990883183660941348) (lf 16577650887) (lf 16577650887)) (lf 1056863) (lf 11274616860))) (node (node (node (lf 10000343173) (lf 589882) (lf 10000343173) (lf 10000343173)) (node (lf 1515699) (lf 1099000919389798492) (lf 1515699) (lf 1515699)) (node (lf 1876131) (lf 1098999263142838320) (lf 1876131) (lf 1876131)) (lf 3244337)) (node (node (lf 1187857) (lf 74773166129160) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 8117396129536604045320) (lf 1630279) (lf 1630279)) (lf 7449960491) (lf 3260777)) (node (node (lf 14698111123) (lf 891817739512496148) (lf 14698111123) (lf 14698111123)) (node (lf 16107962512) (lf 990902974870536204) (lf 16107962512) (lf 16107962512)) (lf 16443547861) (lf 9663905808)) (node (node (lf 8486322021408760414342) (lf 115461539381296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510733439179) (lf 891820483057057828) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286) (lf 16107044892))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 666607514862911496) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 9002902921859335503928) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 10134659219) (lf 990896930509520904) (lf 10134659219) (lf 10134659219)) (node (lf 40136939708425) (lf 8560235080896750436360) (lf 40136939708425) (lf 40136939708425)) (lf 16175194347) (lf 3473785)) (node (node (lf 1319063) (lf 101161445556260) (lf 1319063) (lf 1319063)) (node (lf 1744981) (lf 1098959680723828756) (lf 1744981) (lf 1744981)) (lf 9150697582724241866934) (lf 117657408552976)) (node (node (lf 31338833158153) (lf 891813887665029176) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510321755) (lf 1099005860212703268) (lf 6510321755) (lf 6510321755)) (lf 3260675) (lf 783718702461075496))) (node (node (node (lf 92368171745412) (lf 136354475212896) (lf 92368171745412) (lf 92368171745412)) (node (lf 1405189058262908968) (lf 909801896485879816) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16040911015) (lf 9003056050843736145988) (lf 16040911015) (lf 16040911015)) (lf 3440973)) (node (node (lf 10182981046450943836164) (lf 6375735308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 981897982089117834) (lf 115454224138252) (lf 981897982089117834) (lf 981897982089117834)) (lf 17248952553) (lf 10939924496)) (node (node (lf 6509830173) (lf 860285396503117862) (lf 6509830173) (lf 6509830173)) (node (lf 121510330785989) (lf 8560172037099036901396) (lf 121510330785989) (lf 121510330785989)) (lf 17249018041) (lf 12214255640)) (node (node (lf 32438747488267) (lf 990899682979577924) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832845012) (lf 882806686598234154) (lf 14832845012) (lf 14832845012)) (lf 3326229) (lf 11275305000)))) (node (node (node (node (lf 7158066364012550996100) (lf 12214403126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369155862660448272) (lf 1044946171204460618) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1843361) (lf 1044942872669356080) (lf 1843361) (lf 1843361)) (lf 3260709)) (node (node (lf 3154239495) (lf 9150593984532266614870) (lf 3154239495) (lf 3154239495)) (node (lf 1614019) (lf 909801896485978120) (lf 1614019) (lf 1614019)) (lf 136905372803303) (lf 3318163)) (node (node (lf 31337759301641) (lf 127558314950668) (lf 31337759301641) (lf 31337759301641)) (node (lf 13893165199) (lf 882806686598234124) (lf 13893165199) (lf 13893165199)) (lf 2007157) (lf 16107724912)) (node (node (lf 88859811120682653817520134) (lf 122610311200810) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101255893) (lf 107756703318052) (lf 15101255893) (lf 15101255893)) (lf 115457138689183988937637950) (lf 92367298560028))) (node (node (node (lf 1105927) (lf 16643981370) (lf 1105927) (lf 1105927)) (node (lf 2007219) (lf 74769206706184) (lf 2007219) (lf 2007219)) (node (lf 1990891) (lf 8117459203021131530290) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 26940249612297) (lf 105012487602184) (lf 26940249612297) (lf 26940249612297)) (node (lf 98530627489893313900199942) (lf 7748515291257270468616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056427) (lf 3375473)) (node (node (lf 18143888187405) (lf 945860935041040404) (lf 18143888187405) (lf 18143888187405)) (node (lf 102158438002440724053245970) (lf 1044956066809085964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8121147479) (lf 92368640737296)) (node (node (lf 31338833174565) (lf 127556167467056) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510733373595) (lf 1044942872669356068) (lf 121510733373595) (lf 121510733373595)) (lf 8658067553) (lf 116553870278684))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 7305577260705321746440) (lf 135801968418983) (lf 135801968418983)) (node (lf 2007269) (lf 8560280143281303289912) (lf 2007269) (lf 2007269)) (lf 3293509)) (node (node (lf 12013723795) (lf 1098953083654234120) (lf 12013723795) (lf 12013723795)) (node (lf 1477237857281687560) (lf 9003056017858387312648) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16040943823) (lf 3219847)) (node (node (lf 1269911) (lf 108858027065380) (lf 1269911) (lf 1269911)) (node (lf 64327135158341) (lf 945837291111579668) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710259417144) (lf 9664692240)) (node (node (lf 57728186064937) (lf 990896933730746424) (lf 57728186064937) (lf 57728186064937)) (node (lf 68725718605853) (lf 1044926379994775590) (lf 68725718605853) (lf 68725718605853)) (lf 3211529) (lf 9150404808059149271080))) (node (node (node (lf 2885787659) (lf 16644014200) (lf 2885787659) (lf 2885787659)) (node (lf 16711622825) (lf 1098953083654012936) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266164902) (lf 9003002008747719229510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440975)) (node (node (lf 116558232961156) (lf 107764957872140) (lf 116558232961156) (lf 116558232961156)) (node (lf 6241738821) (lf 91262686642188) (lf 6241738821) (lf 6241738821)) (lf 8255348851) (lf 1597468)) (node (node (lf 15100813457) (lf 909832139229970470) (lf 15100813457) (lf 15100813457)) (node (lf 16443416773) (lf 9002902902068126203924) (lf 16443416773) (lf 16443416773)) (lf 8389615707) (lf 589848)) (node (node (lf 1433647) (lf 1044942872669577284) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 1044943972181000234) (lf 778331) (lf 778331)) (lf 3473689) (lf 8855446054063609479208))))))
set_option maxRecDepth 524288 in
private def p22363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33262df83e7082532fe1af8b5a997b02ac1034caf89ba0822329c6530d5908ce14982328deb117c26546f387fa32f2378c29519d11bbe16c8cf48dcb009c66846e384e632ba36ec4071a191b560148ce68d9f0a44676427184e23402364c21519b11b160c18ce28d6b12ec66d46ab85321ad234fc031197d06560c18194803b0a8c00e469d8066334a32bc451199108a60c48228831f060c0c741fb830e07ea176c29b05d90af614c82bc85870a641614255851e09520cfc185033d066e0c2819a833b06140ce4205852208120c8c183032108b60c4822c867f0a7419f42bf85320afa160c29905810b1614c82c486770a7419d433d853a0cf21dac3ff07690c4620183108c27195c30946538cae194a322c6570c89054e35581528c171aac30546838d561a0a336c6ab0d3917b635585ec8cab1aac33646018d561802311c6550c45179632a85e480171a7c00545e98d3e17a2346c69f0d191b0e36286c28d031b14340466b8d8a19aa348c6d50d211a5636a86948cd31b5433446bd8dca1b8a34dc6e50d3519d637286748c971b9432546178de2185a2edc6f10bb51a4e37886928cf71bc433d46498de2192231fc6f10c7d1ac635e86c88c8f1af432346718d9e19c231bc6cf0c6d179e36785e6885b1b7421645cf8dba173a343c6dd0d0d167e379859e8d5f1bd42cf46178dde167a216c6af08591856358842c82a718540a946138c2e054a307c61302a5176e30781528017176c00545d78bae002a2e9c5d30015173e2e7800a850b0a341424287851a0a1a144c28d05110e36200838c871f10041c7431588060c52189c40306250d0614e834088270ff4209440f87fa103a208c3fd08210ad614f82b499fb062c67e4cff854a33fa672c4bb19c9335e28d8cd69a43014c66342b3853e0aca1a4c407069132c614a8cb0994711746514ca78076329a104c29504110c8e20583228797101c1e542b1853e0ac2157c29f055d0bf615182fc85ef0a8c17b42f585460bd2132c29304c909a6149826884d70a4c135434d854a0d320dbc18b036d06ce0c581b28373062c0dc4355854a0d521a7c2a5069d06c60c581b085a70a84169439d88120e72131c29304c5099e1498266846b063411a42d185420b42166c2a105990b3e15082ce85f30a8c17c42fb85460bea1a9c2a506a50f4e20383d2879f101c1e743cd880e0f321e8c40707a133161498cc49953062c654438780760e1a68fc1271a3b1a942fec6d50bf9184630881529a3700cc15646998d561a62320c6d50c811b2e29482ad0cbe1b2a68cc5f50d95345e23d84730af5345605780ab003d0ab614b82ac9a271dfc40f826f0fcd344614a80a71961343e096814498db0d8c6364d0d8272028c0b74d0b88b212ba684c1770d5a0514306c6570c19105e1fe8416856b00e415a4d0788e612ba682c4d909ae1122681c6a50da71b54369427184e21dcc13987d884e309d4138877699132e2c63a836119113406680878a986730845b28361186518c632a86309a031fd4137882a99ff03741a94cfd80a206da67dc47b08ee16da115c189045533e6109881686a30a9406e835099ef0a941a84cf588ce010c24c806f0d72178e34f85e299e712f42244cf1806e01da677c2a108e20b42337c18b08e606ca319c66f0c6533b604c8204841b0a541064ceb889e1262674c20909c31394270844883fb061c03f81fc99cf0b6c22782ac99cb061c04281fc8cbf1a7c32f4ce381a600c41b18cbf196e03d22fac69f0be9338633085f78caa17da66fcad515ba0d7c5604cdd887210ec2c54c9588fa325220ac3fd0b8a10522bac62d0c31159e2b385750b6d336e04281fa8c731b7431c4cd984221d2266bc0e706a9094e147825299ab177c32d4233803e325c11982668c0b1b9430241b5831606d264ac18b1929007626282f905ea00742c3844889e3134c10884f08693161c1a483ce8d531aac35442b380760aca669c36b01a203da0cac451032933460e08ccf8326333603686df8c36177e36f85de8bf31a4c37885f89997174432c4cc983aa064a663c435085e0b420cbc183032d33162aa811904cd330e275833089ef13dc27985b699830d8c06980f6997f11540cb4cbd82ee054c209860f0de21a8265dc29d0a02034c1a04cb981ee32de30f85f38d7a17ca65ac1090a7e04a42af8cb38c021aac36c4cb189ba0832657c28f020e150412a855f00f718fc37886d080f301ec0068078995b12ac655c5650ae616da654c47303ce096402c81b681b3036406b816e84170a5410546bf8816139c191462b8c56199634f86648cdf1bc435f46638dba19ba2e8c5d10cc51a2e33186dd0d6519e63628678870f0a7c1c3462d8dba18b22ecc5d90d15001600280010d6b119c16045d58baa1ad231dc5d90c75329e14f83810561189e36f8626870f118c1c34ca5853e11741594387870e0ad2103c295040d18be31386df0c5d328e1c08ca1853e0ad2312c6dd0c49327e14f82b2993b11a424c4c9b8d4e17ae36285ea9933044c08b801e992f0454088801e992b01740db4c938c921bc437045dd8d4e177436184ee98b301c4039801e988f311c625830118b1311e1818305188d31761b2835918b9064e0c181928e3f1c7c37c82130e15324602a805902dd323e6478c910046009c5704c91991e29540168a3c991f00940158031147d) (q (ReplayFast.packedGroup 6 0x17443554db98d1a18824e4c5090859265e30c8da6927324e45038997119e25844e48299030e01fc02180d11312369a4c5c91b11ca241447c8909116a23a44788299031203440218085032a26260058620930716b40b1837106f20f3a4c0c293052a25fe23e805d037125ee01881211b9525e600a81b892ef18ec0cb497588ce0af24a4c3911253014c16948ed88c60aba45ec419075122ae287872588be14e21c2c419074d0896392897b044a0de43928d3912f508964768949044a262422883850062065c31085f5117a260c0a080f707d21eea392c8ed0e4a08944c4894912ea075422883850062065c30e86370c3e1ac4310865f060225fc260808f043e13ac265845f1316373c1b58529091a0ab2392c225131225244ba81d508a20e1401881970c4217d445e80f70f2e0dac0f7824513150e1649482430709149630f86b10a49146e1498295100e09cc3ba438584922524112898912f207642d385b1131615ec2ad81ef0fe908964a4822508ae11544bd898b0a360e141bf87ae870b252411284551316115c4bd844b1b761c944c18385055d1c960a088ec8a370d5c4a4822508ae25ec22582ae844b25246dd8031032e188428d898b044a36e443385f5129200c445e80f701ea05cc0c188ab05160a4c14a853510fe1c94420882d1032363409681070c86054c04f809d0015089628d898b1b72376c112823f12ee14241b98980844b0a4c41c8821044a08fc4bb4db99b76146c6dc898a9bbf15b46eec50f0a7136e61ab845b0ada14e4287898106c236e26edc51b131625246dd8031032e18842fa86190c7222f407a80f71bb6091411f897912ee08ac139856d06f621926edc3ef1305373e2818dcf12ed22f606980d11302039c4bb451b929236ec01881970c3e1ac431085f50c3218e428d823712ee0344281822b1bb622f42954ddb86ae0dac691897a917b252401884810a5203d42dd86e28a37147c4a48dbb01d625e412580e713021b1409088bd1bb623b2073c29301ce146c11a4ddb88b236c44bd830112fe376627c8dd78982132a6eac45d1b61373e14984fd0a0208d407389809b7724a46eb823d12ee09244c585031292115412181970c3e1ac46ea852906ae373c01b80ff01ba26041af8dba9b9f25d44bc81ed1b9d3756124898b1baa148c12189790526374e6e9882c9bab090c4bc8dd506fa0e044c1897b060a23b26eac2931ba9375e4a48021006a32944bd4dd5904209cc3c14ca38076328a6e9c2730f19374643d82731051346607a8d190a51373e476816b02b622f406480bd03ba1cfa6e6c41907f1179e2f3861c9b6b36d40c94dcb81ea32dc0ca4dc985b2119c02182c2856b118c15a4dc7806203d465b81929b8b0b542338cea9b870e446e0c47105a536fe28480d5067d36f6231837f056936ee651897a9b730abc4bd4db7832e36d62948db38d62187a6d8c039193d36be14982951b5b01440d844ef89a613ba30bc28d0b02185a28cc18b0411145628c85149b5716042c84da988320cba68acd150415369e018818e9b4b023c0ba81469abb02846ae4da38a7e04241c746df80de1b7c0c94da18146029400f4d9f825a16041434d9d8aa609aa6cdc1090a7e0e32326c6410c9936661f786ec9b2f188c30a4c27984e0b5c60f4d9583ae2e9a6c9c457055936466c88d931766074c6094d9383c2076c5ce4d9195322ae40ea8a708d5b0f8c2c08cf48c8b105c6c686450d59363e64b801f045e099a6c0c2731b0136361398d8b820e150412a4805891a20126c4c1190739361e2bf8cf49b0b05ec0944d838a7e15726c0c1070d3535fe07280e102dd1f261a183ac87af0f8c1f283d70f9135f601c80769af70c8c19647c587c60f941f087c49a9f003c00a80768d37170c259c17b1a9d12c6032869a835712c421784b2828702bc0d5820c824704b414681751af6050c05c80bd0c1e17f40914d7b8c0e180c2fe85db0176048a6b7c4e71add35e66928330999305dc66444ef842613ba6b5cd6b02891f2e1f183ef0f9535de01b80749aeb1a043534d7386aa0e2267ac5bf19e935c615282a3079935be059820c9aa3354433f46858c261a126b6c60d028d35ae30586508ddb04b42c086ed028d35a60d08209040e16bc0b38268826304c41434d25816634926b3c05f033212040f94d6599d2104a6a4c039056118ee6a482ac820b0414081822b0c76175a144c12d0511358e02f81288d37041c094467d8d3619f2588cb15161a0bfc5884d618a9a16da6afc2e51abb135418845158a2a16da6adc4991857175430d4c1998560c141818c18985730741808c2a9ab3173c6abc619032d355633482de851316041444d538cd61a9a357c6830d5d354634a838e9a9f105c68e81289a9b03c45744d4b8326352631186608b0b161417283b49a8f02841894d45899211226a1c3d307a20d0c1fc4d418a8634fe087838e8ddb1644306c60d0dd903060e080c09a7b01440da4d3b88e606d269cc461055d34de08481289a6b11f41694d339a5213ba698c0a7041534be0a08b629a5b029c6934d299a52105a695c2b905bd34a635486c69a4f13741054d2589ce082a691c45d055d34362f586089a031af42cf4cf5882633b62c88ce98d7a1a8a673c1cf174d338e0088cf68c6318c430a4cdb809a013c0b74cd982a61aba669c4530d9533465cf84531751) (ReplayFast.packedGroup 6 0x22f2199c247006a1aac0c9861b0baa260414982951bc20ccc0288deb037210bc21c894b092a125c2ad82d513a90cce6f080350326186c2ea86210cbe18642e8898102d6056c46682d5055a125c1ab836509d6235c1d5838b057a0c3c064841906651aae01a8297030606ec0ed8daf198637844628503117e065c30c85d1085a12ec35544ef927208942778191044a260449c89e908ce186c2ea88ab092a125c2ad82d913a237ac46448ab8c3617541128981127227a42338293052a13ac4b0849905b222ac46449618c42178c112898113d2156c24689d11bd62324013804300da26ac412c0bd11fd146e28d86cc8d3326044f484670322132c30d84eb0baa1252085c2251272091c4c085ad02c60a4c14a810b0d3227a4501846705b2117c4648daf00a237ac0dd81b913a210e421d85390322132c1ab838306e60dec310861b09d624c44f983cf13ee17d42ea84950062034c07a80f704e60f74412469993020a4c14a82d505b6284c466845f00a206e421d853906f6196e50583051209042e1128939048e042c1ab865b006a25da32dc939044a280c22f838d09df06ec0ed8daf11910e361128981127227a4233818305260a540c886190c42186c31685e30baa126424b84eb0b82132c21c84c1037227b44c8803f00a21ad446484d3004e13bc036410b844a24e4123838d02161aec28dc62303210e3614981bb03b2076c6d78281118d042e11289391302042c4f48467092e24e450184eb029d0ba606a85ce829f117c29c843f0995042e1128939048e260401a81930c42197c156810b1426053c1248936829f117c1b08ddd1411042e1128939048e00d40c986210cbe0ab430c85d1052e060c149829508ce37cc24b84eb0a360d8432d826d021600fc377410b8b820b0416184d10a7e360c36c86990d060e340a7810b06220ba4005465b89d6089414982950d9e265a28dc4eb044a24e41238df308ce00d40c986210bc618642e88293052a146c32d88b9128e014422f8dfc8cb713ac14982950cb622ae02886ef83721b3e2178dfa8cbb0a4c06d82348cb72724470451b8b82010c6f8806d05820b0c0bc84d109de146c0848d830c6732cc09344ef842613bc31986ce848f2604149895912da257416a865d0cb625846fb86670ba2179432c88ab124a1bbc4b8824712aa37d445d802903c6371467f8df08ddf1bbc492898112ba06ec6e2855b1bf137fe109880e9bfb06e46fdc439099537de4ac865d12da196c4b0898112ba0b542338293052a37dc4b8845f0a7210ec21f81b3099606ec27584969bef37f449289590cba25b432d898112ba0b54233836b1bee37ec4aa4dfd92b219744b6865b12c226044ae8dfd12aa27244b8855b1b8a06ec0f18daf117537f64c0895d12b225b416a84671bf737ac45d804305860e2c1d54df9848625526fbc55b10c937d64c0895d05aa0a4c6d781bb1b8a1dfc67fc273103d25864b08967060a23a24b0c98112ba25b416a86b90cbe22ac49286b312c225c44e4c45f1be925864c0895d05aa119c4e485d1052e0d7c4b280e712a60624281842d1302257414982951bee06e421d835119fe0e2c1db82bd05ce25826fbc4b5007e0054160830f05ce0be44b04df585260a5412385390876265e0d981b900a207d2455c033055a0d841b58965115625c232dc98112ba0b54149829506ae1bbc0dd865b117601440dc842f0872265c35c865f139337dc156499785aa119c24b894b89d6132a32dc46700860b541ab82970daa19642e882c1061e196c2ea86610bca00a40368997092d1bbe14982710502255232ec98112ba25b416a8293052a15643778deb04fe22ec0d881b3198600a40068015002e10e421d895312960d5c29a82ad12e2197428186b10a51252e4a5818900860b5423382971bea19642e882c105860c3c1c582f919ee25844b284bb139137d614b86d51bea15c44b84df586d603fc49246ef8ab226044ae896d05aa169c14985b1052a25542bd845f0a6a1bbc45d8daf00a206ec0dc8dc508721ae4265865f1bea37de01788e89beb0ab46fa88e9060a0fe44b34df588320cac4b3807506ce00dc49246ef8052078c3778121049224926f9c0351bce064a6f8c04300dd37be018812103ae1b7a6f6c0bd00d937ae0f28dae9bd330ac24a4de78c3617546e24de58c76064a661c293052a06c40d980171985378e021812100dd233e20c83368d5726041498295036206cc6d7803f002a10e446688cf05f20b5418786aa9bc32604149829508ca119c0dc80511199376e01381949273118449c4dcf9856125a6e5c43905f1330e21d8234927308941578939193d27662288d5b0329272e4ef830313b1271e20180a102a5262e0688dca92730d5c4c08293052a00340078011004200ec01c81b1037206ec21c843b08ca11cc11a898b1272284449b895d138e114406881930c4217d407b814106f2282a49cc939128a22e4492845105b2010c0c986190c42186c2e885e30baa0b040368497061e265e05b8cc292730a4c11a8357127222ec46280d1031e18842fa80f702820de446b4939852608d44c182fb12720c0c0408dcf132e0b641bc8a30932f060c0218299052608d44cb85d10b9e0b0c06980d107160d544e54dcf86f2259a6ddc6190c42173c2fa808d01ed262e48d8905116a23a44c582d900860be40ca830f0c32))) (q (ReplayFast.packedGroup 6 0x64c30c868701a6020c2808401067d22ae11d80b701ce01ac51c8a2d11c20d8402088bd05ae1a5c50942eb806a01ac0cc89e3115e277446383610106010445e89e705ae116c4ea856d08e20baa412c699006a039c41288af13ba020c11f89e6904b00d4073823b0daa22cc5148a390107020c0c94699928a24bc34c88b90dab07ac149857905011a66073893f0476251c1af80b700d6010445e82d7126e1a5e2bc84710cc31164277412f80d606f4495806b037a04bc4e1823b134d04be03581bd006a039c0cb89b7115a020e280836301a60a74035818505161864310861f0d0e17d4358833f0682330407a85290a5614fc084857f07be04bc0b985bb0abe32d436c80410cda054c2e780830769197627c84ca85d707b4257423981ce01ac0e188ff006a0bac120865d09fa08e40ca861f0d62243c49088fb06be17862ad852885d7239447f8035052e01ac23481c301ce065430c86210cbe17841b586d5055a0b54343806b030a243c45a890501a61404029842d067e0d041c582eb059e0c5c48445e1806a01ac0e181950c42197c14b848101ce0664149890f12420d8428886d5046a22d40088017047607bc03b433385aa26ba014c3330052008c47f4333919200bc45a42c388ce125a112c0511aed042e109877480d7089414982951272042c33781e9058601ac19985e10cc200d401488ba8cc30a4c14a866f03d22604330895d11760b5c45d816b02b6032446b87528cc3115c149829508e606e400b800d0cde06ec0f489810326188432f8697135e230416b866105591a5e22b8293052a19bc0dd81930c3a18dc31085e305260a5423981b9007e19bc0dd89810d321a5c03782d70a42284a34bc293052a19bc0f486968d330a4c14a866f03d21a6434bc69711c11a66149829508e606e401f866f0376260434c8a1305ae01b405e89208d330a4c14a84730cde06ec22d869900ca15b425584eb043d1a66149856d0cb7207c139884e8bc30ccc0358293052a11cc0dc8017001a280c1c180fe866701ac161847306661484501433385260a5433781e903ce11cc0dc8017007e06ec4c085e108ae00d432d88b9126e24ac16b81930c42178c03680bd0665196e01a8457032618842fa85e30cb6209407a80d101a622ac34c88c4904b048429088e08cb70d5c1b088ab104a048432d48ab8526039c11a85111459209601a8457032618842f1836106ae1a6432dc8d10496116c6ef45e185260a5433781e9037626044ae88bb124a25c416b80290242116c6f885e10be6196c07a835706c2377c4b2465b81a2034c4a980e712c901ae1618293052a11cc0dc803f0cde06ec0f381e91302196c412845300d6257445d892505ae00a4090836b1be23354156406b88a6147c01a81930c42187c32f86b100d62334090893705ae0ab41af88ab127d233622981690b6222e41b588cd083224c41ce88d1075a14042ac85289263147c455c0e7049501ae2298035032618842f185f5115602dc03588b906d603d406880d3118a039c46848ab88a600d40c986210bc61a6435588cc904b256446489ab126211540138121032618842f1882500d5196e149829508e606e400b800d0cde06ec0f4865b12b222ac1be80fe915727dc22a88c9004e064c30f86b10c4217a44d58017001a23fc05e88ab11ba02441f780ff0a560dd428089f291bb01fc4c848ab802e0034330465b85260a5423981b9002e00fc006866f037607a44c088ab0cb619861ab80fe8cb7114c46680290cb60ab445e86610c46064c46bc94f017a23a232dc2d70cb5233646b8305116922ae14982950cde07a445548bf88b2156425548bd80520ab466a806c915705ac0ad80c90d57106427c83368d3301bc03582d7135e02f448242c385260a5433781bb03ce07a44c0895513a2231c4ea8457006a0b5c0c986210bc60b0a34bc4730a43116c2b684ef89f212aa267c4bb0c623392199c8e51bc62412161c9d5134e23ec0218dec821724e40858247848e11442278958848f27f422b896c821724e41128981048e042c4fe8a11006a0b0c6f588dd00860b5c19981930c42178c03689bf044a37ac46e80bd12350cce46e81d3137d0b0e4c0833312360b0c0b485b1060a28c41b78419071b0e741d643338b4e16c42bd85350587246c1828dcd1461042e1128939048e26042d382930b620a540858559066615ec22f84cf058627a41c6869905b210e4464805103710b0e267898105260a5401a81931be6186c2ea84ef00be0b0c23281f5036513be4c08293052a3784466849500a213ac6fe44cf837607640ed8daf118d0cce1128939066615644c08293052a37ac13f81b308ca133c16181db0ae22382161c0350585133e14a8225052609fc0d9842f1bd624e44c089e91192076c16c838c866715644c085a7052616c414a851f0af637ac13f81b308ca0ccc4f488c903b60b646ad8dda8667260401a86ab0587064c6f9861b119a175416d8cea8217089449c82470306042c2778297006a1aac0c986190c42186c2e885e30cbe175419982db0daa0d5c1b5836506be22ac45e8ceb092e148421684cf117e010c6f882c1058601b4173809b1b360c44340c6810d2d22fe1128981048624da45ec98105260a5445e48ab93020a4c14a88ab117b119423381b9126e003400b80fe91570b6c675855b13aa277c02182c30716) (q (ReplayFast.packedGroup 6 0x11642244a0988ea0b42501c05702dd28060d2826893ef36444f9c1dd03c6365218ac0a109aa0c524f3c36506d62e224efc27b04fe06ca4eec06b038206f446049d5881602a40b749d186e636224e4c4df08910efe04483bf05f5265e0b0820a92f7140c115497185aa346a175c0d305d5254e0a086d1806232e40c946938d261b424a1c1830d3e15d435a46658cca188249fccb7127d24c60ed845112f6001c6f746cb86c614a2244c931071d121e210842909121b2c15684871a9512262108429090a12246da45f19b66064a2efc5df0be124fe01880f4927b14d41d34935806a37922f2c5e50ccd1b7e02086de8bef14a42fb84948dcb1404294468580821b921c0c5930701195e016865687030e04342837d127d1a161c0893d12a60c0449a438192861a141c0893e8d0b25c4182899686231a141884499889e0b6c0ed8498932f0c0c4f8498b806e07944bbc05100ed25c650e893f07020c044fd494392860c0c49e496583b2065248fc9611402164c5108301123d2586202840b0dcf1b9c197495d85ea10c46d845d78bb2175a4a9c40508120de41d3494b86ae24fe2028409074d24e60bd85c30826340c2af49318d2a183a497c4090816141a492c461120b0de415748df887e0d52152c409080e0a9246ac26704d208c4463c1a708911b9e0b6815d08c236c406446c5859e0b3435bc00d085e327a336c201033917de35886b68bdf03741a742a5854a335a2c9c407081615fe26082f48a0f014c16743b58b7e164a15dcc1916210a7e0c581ee821b017469a409f9a72027c14f82bb007200ec52a80d30a020d5c010800f076a29dc17d83b106821a3c2fb810c876b00e4283410d9982050408642bb804217bc04f84551a720d5c15d81830a0200e414e869f0d8a1864310861f0d0e17d43588341067e3304295852907fe042409f813d028216ec2bf853f0b221b9c37586950cda0e3c1da80810016011c0a9837911a91a36025819c857717bc04f8455053e140469c8357007200ec010800f032e1864343834107620bec53083b3057517be14f809f1a720d5c2808455004200ec01c80d3032e187c358852908c217bc52d855b0cba299a2f7c03b0072034c06a823714b10a7e69c80390076130414f80d314c20c0c15dc37914c90a7e69c809f098214041ab803900760084006829f14aa29840c184550102355c21c84b5053a1a1c21685cf067e0e2c15d868c853f027c69c803911be17bc46385ef08aa00e446f84b50a020d5c010829d0d1e185419f829f057636ec34f429f801a10e41c582d3098200e45638303053d17be01c84c10bdd237e0c1818714d917be53b85078606043214fc379159104361bc8a7a813f00e44978ad314fe060c01d8a6901a6237c4718d3906ae11840108013001e0a7c14e84c105f60ec42f7862d0d0e0d0419e842b09fa112454b807f03fa07ec2e7809f124a043456f89050c4217d407b813f027a054c32885068bdf34e401c803b14d2034c01085ef06ae24c407b492f807234e4181892e8a0f141c2848286926f13e42658439097e12f42b3866092630504497c37915b9249623984711516012c565468d85a6297a31ec68d0c79243e0ea8dce920b11440cb48e589820be2470c27f075d235e20c832c91a30ebc2a483a6919b076c6ed42c188ce0b6402182c08c4f0c9c16845d38c4e174a463c6230d3d231634785f701e922e62ac83aa916b15546c448af886210bc18b82d11153005417c4251805a009c524422d837a064a0fcc24f11f507de47f81f711d2020c0fc824b08ae00d403588f911ca23ec068824f037e064c30c8639045614241b9890e83f323a447f81f706ae020c47c88e503f2140c0688457006a01ac0cb88f111ea1864310861f04a206f431c85f50d62262c116869d0a5614a40b988ae83ef07dc47f422988aa140c0c9822b0c7218620fbc8e903ee23920fcc245124107de04188f911e2034422b8035052e01ac0c2829503ee08a447d82451242140c45481c308d2064c30c8639085a08b40fc880e845301ac149824f104107de0688457006a0d841b3836b121e2454490850f03ee091447d41f780d6093c0df81930c32189431c8663045608a421584290336067c0fb803f009624141c882cf069a0c3c1d883b705da2422457c3ef115716ec37648a988ae00d403581850d3e094628180d10c32188430f86390bea1ac4115822d0d3a03d42958529049e0944141817307de16ec0a3855f0da6181a3b8c0d50ee1209622b8035032d1dc628483408d330c5c17c469781ba03fa175c3b3068108e609087708107020c474412f8c4a0672041c08308ae115411f8a028107039c0358293047a23fc01a812f121e2394069836101062484288823b046a23ec0088017037e064c31085f501ea048403a88b4810723fc11e823911ca039c487836101a622a401a850105d6064c04186210c3e17d435880f501ee14a40b9869685d701ac0de88f4825f08f4472812f05d623fa34bc51f01ce08841498273103a2084096838907aa051c3018649050e367c27f852a85d701ac01a81bf0326188430f86b10bea186434380e7121e034c1b080f7047e2484280833f068214a4295838b07be15641d68419122904be47f823d047204bc05b803501ce1a6441282eb11560dac0c986210cbe0ab44578a2911a20b5c34b8a08915f) (ReplayFast.packedGroup 6 0x49625e8125064e2804265412582e2049473687b710fa21d47318149107905c6092887a82930f9c6b2412582e2049471f84bd00e601c40a485b3045e07bc72980a9053e170425e84cd0b5e0c6426584351b1e022c0af864504420f6442588790f6a20ec2468d9f09da1b0c32743d99cca382c65b87ab10a2156c710422f82e2031c0b880711c7e05240f78e53097a16cc271829f024a01cc2da84cd0b5e356c18c84cb086a11846c783ad023237c436e822f109612346238b28845f3994705885107b221220a4c171024a09e402f84cd04da1a6c0a48107103e12347058e04824b05c403888771cca38fc25e805f024a12cc2d981ef0c8a394c11780c702e21c8425e85b513aa132c21a8c59027239ba259c26d04f237f4083882a824b171471f84bd0202384425986a504da17f40f781251cce097407584cb08be092a34dc69b145916ce2d984e908ee07ba16fcd1b05bd19162d782671ca607ba0b8c4bd09ea05c41938e5e8ac312342e0856082e313d471f8cff02aa12f42da85ab099a16bc72f81f503e20c7418c89d5033237c40b883d104da09e47388e151ce617143224e739c2a382c7374e71945a21da322c77f109e191440f4e159c2a20a2737c8770f1605ec43f83d910e139ae73583d29cdb170c43a4e6b87a20d2c1fc4e698086333e0138cce9ba337443c44e6780b2394a732c17702f61dba30bc4010c2d398e43a817b0f11397623a82cc99ff055c67f4a01885e3972417c109020e20ba119ca01046539863c381730f69397e27485b308ee07c271fc4591c7d28b643a884b091a38122d9c5b50b5616cc2d28a2d1c7e397621884e89ca716d42d585b30b4a394a72dc4c305f1396663a8c8d05aa31fa72bcc7d05ae31ca05ac00d001e02d202bc05705a1395624987f29ca733ec0dc4e5185521e0a727c01b01fd194e13986529927324c6d54e4d84e61b02329c5bb02e603c4291855c850b05dc0968e110ca60a12681c2731a05392e23a8d5a9c930064168407b80f63352713c18b03d9366e21d843f09d1359e08c83aa8abb041c2a0855c8bf317e46cd411584ce099408a81b49a0705ec7138d030b86359a30bc53f0c2d391e20c8e0c9c8b062c0c682649c870b4445a4d6b9b3e04b46b54e4188322db271fc46d0955272627189c88c6705e43194d1d9a3a049271ec5ab0b5e0d14298851c9acf19146c08d6719a92f1e118826694b32f1c16b8bbe8cfb062c65c455f8a7e157a2c2ca5903ba3642207c5bf07c6103a09ac1350cfa161271dc15f073928860838a208627028408783128c1b18340a24d659aca36aa71cc3a10fd50c4e15c8543062538de1b783d29c570eb471583ae9c6b07540de8a889c6716fc2594e3181a61b42717c371073938b624982e09c570d0c45a4e1d83c2071c0e98b989a6b09fc69a463380ca38722aec6330ab938a626d832e9c4f170c20b4e258036005c05a4d1f9a3e1042711c11904d538860b985bb07ce0ed66b283b49a13342420947db820e04243ed4e1f834207ba6a8c5e500d9330e11a824a8d831234661456189da1b042b043139aa20c4a70ec109071e34ae2fc81288cab170424684ed0caa34aa65bc17b196d386e0d08e1984f207ba1c7c109071d094e08382529c2f0f441e5813719ed385643d878910ea384e2e18644871f0ae429f838e8c8b05ec3224e118b8a105a707c5c5081d32f62e08cbc9c1b0aa41f580f116e937ee2468dfa976f0b6c16c8bb6822f045c0dc4e0b891a32da704c46713b1381e06c811a9c0b21dc66188269c071504139855e996f171465b84169c03038c0b74dfd8b8a12ca3e4c7c9075d33361bc8ca706e22e240698c869967009c46682d900863332584c12919661572582c11904d1290e5218b0505b22c226fdc5c10dc537e601a8192825f04bc30c4df7802e01d232ac6550d8d326e64d80c28d1b11ac3464daf9b5e03226fac2d1015e081a6f9cddf00ba139c5044df1875e0eb41b7839c9bdb077c0e28b989bd709d43c44de59bca2ae40e48a829bcb07840e38be49bc707740e28a6a9bc300e403a4ddf80ba06d26edca6b039229f26afc0591abd2b2e5658adf05aa2b126ddc05b07320b4a6dacb7713ce2e326d7c17f065936562a0810719b1013e028804f04d536262e18d8782f6105a6a9cbab1aa629c26c2c107096518be317819c9b07139c1984d5f84b206da6adc31d00ba0b426aac39f05992c460078b108cff355433f4d57808622f26a9c2d71759352e1b888b49a6b16942d78533094e15ea68dcd53082d345668f841695a70c645694cff82ce0322675cd7f06a9335e1bd83ae99ab15042af4cd380a633ba661c5c10a8232f6276855f0d831b4c3604cb9814e081a65bc6a70d8613b260cc57903552c4600a807482ab05540b080c895a713a465e82f8958f00cc1b5850319a52a5e02982d0951703444bd44cf8536133a28cc5191a291116270820a8467111411945e1889a1782243c035090d0f661ec8d8694ff113c6f944b182f212c2508c46d142129b6016819294c300c40c942eb86ba0baa4b8c44f12e1271e14889c68b0b02846af4135826a1612500c115140127462aa89d084a300d412846b5830e1ad234fc1830d3d29666c881d103be29f252ac3b705f528b6236846f0b6d094e2a082529453104c6ba8312944301a41378d849427016c1674a11897a)))) (q (q (ReplayFast.packedGroup 6 0x195c4ad4975880610044ba4eaf83b22982756c3ff0802034c19e422b8a1208aa116c45704593516011806c81e702840794631830e18c2648c4c71a892ff602e8eac97f315242bd4bb7992206e2547cbf917fa0b645474a75967e2ccc16c82d514a237845974a5994ea2edc52c4ead88fa0b422baca7d15a2294c54a8455005a1ad42ba819694eb29f453982d514e93aae51f809f14f136de22a8db68a2f02bc0db45138a2e144c2db4ea98a9a16dc28b839c97770d6c5dd4ea786be2f32752c461193d3a8e47280ab04153a861bb8d389d3f11cc0db4e9d8a1a142c2db4e9b83ca01e20f3c1e71a0d3a6622c84aa9d2f151c2a284489a5309fc0fa44f19a5213c273bc2f1064535766ae87f29c17382c3aa4bdf9cee2f7c0ec81cd171d39761668e5d1d2b11e42db4e8d9d1a06aa749c47303d91a6e34d87529abb1f4c109873e9917043410684e71cb92f961ac8365191508160de81d117c903ce26a8d5d01e60812748cbc505aa2f4a747cc7306ba31ba746c1ed08e612aa724c43b095510f621e8e488cab134432a4e8b8876015a707ce0f183a30dc1b58b609d130d9c60d4e77982639dc5ce4e87983a0b6c550468393560cce19989be8c6b3074618836116c103e626282f481e71a0c31a400381f2000c0794e8588e212b2741c183038201044c4c989031d34be6978b169d0311842654e7f8b8a16fc43e4c27984e1fc273ecc35184a0b5460e4e7b983e2c5c1808c2c8967170c2594e0582f238125e3c54f178d094e13982529a8f13546a34b058aaa2c126efc47d1bbd0c462018310926f116449b4105820e041273ccc1318120b546054bdf97be06fc5d34df388ee37ca6fec31d141113ce2798dfc9cef070c5ed4d1d82f6347203bc011002e01da73ac013003201da731c053141138be3f3884d0422202a64dc4611b6104ee04483c5027530ce7178c9b1865383e7078b6506ca2d6a707c36906ce30822eec5c50bba383a5f7c0a701912e5e7318b9703b607045f74ddb88ee06ca411c109104518c625d86310d6927562e289d499cf376c6734e739532304c0e78bda9ce301a43c4423b847609aa737c475063a13a268fc17b1a3d39ae52382db163d39866098c0905b62a62525ca4b05aa294a53dce6114f5320616d82d71901399e1b2835915b1398e5438a7b03862b6a730ca73060a28fa71acafb03822c02520ca410386294a70ecafb039e2bb25cbcbd3039e2e5a6edce1d1c6a376a31dc82508ae00d431d4e5f88a62f5a5cccbcb039e2e52540c1d715012a2654f894314ad29ae5cc8a8914fa29ac0e68a709513397c0ec81bf1511397e72f8ab8973339840f181cb03ae2e62730ce611722073c5d94e6183b607045f24e5f83862a0a729c1c313b11a5e1ba869699a3334422a84571841388628085031551339e6738aa31c4229ba673ce5319ce2e3a729c1db03822f7a71fcaa303b229ba6abcba11aae2e7a717cc3306c60dac60d4e2183b6070c5404dff8a0214aa6cbc4bb1b2d37f62368da588b212b26b5c78904221dd2613c8750422204a54ecc2715462a7416a8a9a984f309c16c82db182d358e14082371c4534ce2f3818e9a37302460582d7153133ce1d78e2f07591576139855c99b339947304b839afe0d3a5bacb8306be2dd266acd8d104d32fe0688228993732fc5af4c0d981230341808b0a966b0b5c59a4b398b8a34ca4eac5dd0821235613c8e4511a9231e13c8e4502322c145e388c6868f0ebc1a383ac8c1b1604096860d0b211c7e33a86a28db304dc7354651957602f4595463f89860c6417a461780ea07c2305c04b033d14de0478c9a824b13d4092428986fa0eba092c12502161b6431f82790a6e356c6fe883d024a1b040bc85bb102a182c144453784f205e409286c1099a17041098d5b1bfa202429b8dff07da03c430b4537824a1b042e0817904f2084c40484cd0a6e0fbc30bc12d1ad605141108603198a185c39045379012049438f80eb0a6e182e32883ef0c1604b46d246d9824a042c31f875f024a1cdc09282790ea2381436089d5025a1d2436c82890ca2182c3718144851304b42c0828d099a16bc6cf82890442080c66282670e420404200853f19b11b6609286c113aa1d4438f80eb01e21d5429b86490dc21b8c6d545378b5e09e47228d9f0442099412581a70a6e14c4679463f8db20494360810b140233546ad8dfd107a2054096863f0c062ce266ac1790b8237f46ad808f1ac518fe31f86491b1a08041444c9399260a2236cc12502163814500875b024a1b044ea82731c7e1d4c24686d8940328043a646e387de1cda36cc1070dc633540cc86d91a3607c270ac41918e9382e6ff88629c0b05cc39b458d8d7a163264dcc9b0825280650088288913150c15c810f091137f63db8d6584261e826b1c2131b3220226adc87d0426206268dc6011ac533e60968b3987de3692516c75d0e5e09cc3a64a018426201a4eac5c10eb51a6e34d884c8e431d5c408821310d51b063ae8cf910f5042e3c4810b0e5d1a6e109880a8c9f0644322c61d0c6e087a2d9c2d50585049627a8124896716ec43c43d985fe0c1459c41259c7e12f42598125064e13a423b8e18824b04943c484b3097a0c9c2d98125099a0f622d9c26d0b6512ce0928789024a13343c3877f0f16399470543d98efe1e2c3608776845f28040b8c4bd0995) (q (ReplayFast.packedGroup 6 0x237446d4bff85b62ffa5efc35f1b6d275626983e313a92d062a58268959331d41808b40932f311c59348bd98e62cc41818c6a8abb05e42ae472795822b2416a8ada8e3705ec68a471585aa2d6a389c17106451636209858d0d451c3e19683370e1702a419146ff8572351a0b2c1650b6d1be622b8df88c5f152c132460b830600b40408d588c1300b431745eb88a622f22eec46b0c1510d60d081ec854308145ef40a181421c9a0a3c4d30bb9028637f84350e36028419586f881431c6c21a83250e2a1c3c150870b01420fbc0ba808f028e180c304867b0bd619e46a380c30e260c3238dc71b02ee16fc1f784130d461af46d5870e854310d469682a08e2f0e9c468839c85cb38740ed8e3485472d0456e80bd186d0a8615084dd1a310a863938d2b0df20a8438a82a30dfe023c1f78b3705ca265c6b887169a5734ac20c871a828f023c0a34d2b881a0a841974d1985420cc2389c2d70e250a8627382a1054602cc1914d0b990e0d845c44ce598be0b6c55b4b9585b2319235fc0b30d7d04562a582651a2e0452580cd6d041507260e4805300f2029c5048d2517f928266b78a09041928a62db83c305bd283e22f8444937b09ec1c041c9839201e23fec31711c90b7e2898352839328a40e48ddf00be1ff416f8507141e2c143b987f51b021f6216fc329145207243fe87f50ee638bc02f82b70b8605ec4de82de95db11e42aa89289453072402f82b714521ff458087f106561fd471787e915da1fca580c3270fe12bb6246867e94531f4c3fec7fd0392377c1028a0f0a0e0c9c1d64a0f850227ee2aa8d628cff19fc6a347fd839211c468541c98ffa0a940e487fd056e27ec283877307462e5461349fb83921ff43b98e2f00be0adc1938c2702f627a43f98e110d4a19a46598e3893d3014c36782d28393377c0e489fb141d08161028ded13d127ee029831705a210e46a782f88393377c51489fb039128a60298d7c9433072450789fb860228640de89fa94332c040ea8aec8ffb0ca46908db106561ff2429c305060228623fec5070742334c6ef82b710a628a21f0c3e307c21ff2514c7d30fd21fdc3b98a290fe1214e15b81c919ca346472882a910a6219c51488609a332144425877f108a28a61f18a2899cb202c154880e99670aa416e4be987860e225edc7d31a8e1fa25cac17b0fe61f4c3f48e111aea351a5c9c4db1cc528a62df817b14512e0e25e84bf0b6d28a605084d514512a0625e8d308a87150c0848d2b1a7d28de10a87ea81570a54055808902dd289e407821110c52876407820f0ea91b6636c83f4839328745c981c9177d28760ea81bd17d1283e50781d5037a2fb2507cbcb03922e524fec43f0de127ee0e48afa8d931b2440a820f0eb527b605480a305f127a61028b9103922eca102c1d5040924d622b8934939b029c10644f18922171427849bd891a39524d5c5551c4525766bf83b706de2e0c4ae8395087e0efc0b7499f898a0ef417d4991862e2ff207cc3bd01f1261e4578317193e00340078dcb05a10676100819c92d70c3c160495d876e0d4a0a3c12d028d25660ed8cb28cbb116432e4409881235824a5c3e319e924be28a8234923f10cc26549198a02034c68c4613851e041c30948bb80d622ec0e3894e91ff16f46d548dd837e070454c48db95022f6a115c0d504552326228819091630354114469989820bea325ce0702dd179e2d4839c8ba7115c2288c4c8b27113c72f4441805a065c2f38090886f110c21b84ca886b110421a84ca8a4b10e421884aa896b377c58243fb8526044470083818a96099a0cec5d30339086e234849682bb1874097c637042d00a64d5806b1322057409788c90082071c47f80290c5e2562097c9ab025e05744c8806b11fe25641c0802d037a27b435a862d0c32063a097c9fd11fe23744d5815d1322256432b86190c5a07ec25a86b513da01ac016812f009627a430e863703920fec457821a87f72c4434c421b816e086c2758dd68703256401688dd00d626ac097804b062627a2097c99100d605740de812e86270c5c66942a588b23a120b6c4550a4a064a0aec06b04022642024c4d50625002e005896a808f061c03f85ce8017002c48f81bb09f23694005891f08e626f40de89868017057446d8407081605b44fd800b12ba2872005c15d11b605b44fd800b08aa36f451b400b9232057446d816d13f624bc5078381129636f451b89cd005a064c30f86b10c4217d430c862d01020a640c188b107f60a940058dc701ee14ac6db804b0092011c0b9813d0c22054c32586431b1a08a46cf8ce5133d05b648c83010b2628720aec05f02da10140ae840b01920cba2f8c4550be237fa152c0d301a20a9248fc91f03aa26f24e6c5030a020a964e682a5144d0ed62df83b49d97034c1b1850106813b262308dd68c5f01fc097c12f0846108431781fa825f064c0978619084e18b40fd412f825e064a6b6cddf01662ff209bc139026d163e6b6858e9d8f0dec44a4ec58b0e112417783d09d8711c44944eb9960a20ca2c4c2a308be3ae209bc137003d161e2c38589089122e61ab88b89d83130475fc08905f5393e0078e4e9d7b0e441b783b714aa10fc1a64ebb897e13041e54eb98982112275bc3711a713ad620183ff010a12ec1764883880610044414eb381a2093c4bd433b87fe1004280833a9d63) (ReplayFast.packedGroup 6 0x1c545ae495388a203444a94b718a9e099a383c4bf0b151c1666e87c907391c064f88b708df71c04383870502921bea72fc4bf15792ede5db85b6940f08dc12180e881f703ec00f478594160bfc5034781959e14ca3bbc7770f0a1dd402487809a2f345c2bd854b0371397648683549cab04dc1fa4113851237c4089824a990b00546424e53998a04320b5c51319ed056e0ad816b019139465ba81b09c93237c49b4e4386f20fda59ac54f0b6d292e13d85330af529265248a4b05b62cd2596c269046e09aa36cc6d9003d282664a8a0894932cb459882d9149138fe692832e9c730d9c5b94e3796e60dac6444dd3881215442244c6b98d60eba6d0cdd310fd2346468838907260eb26c5c2db05b2318c633835b18c92df620f83ac8ebb209c6d088768eb3207c4278d8b0efd1d363ac874d0eba384c397464b883e10641cf864a96e3144c1c44a5f921a33da52ec47505a1154e2a98b7714ce0b5c5be45538aa60b6c16a8a5e8aa7297416c8b708a9f154c2a784489c6b13142db4d1d9a3a361a5d9cbab17660b545d64c858036046a325c16f0756192c08d890d07110e6e1cd85b695932b246424e238ad215dc2db4da184e61e1a5ffca47163e0b5c5904a91960a0eb2547cc591b42022a1c6ca8f071a2ffc548438d85aa0b5c54a4347868e0e32710c5c70a6638766d1857a9c2339ac5944e078a9615ea700c19900d6145412f8acf089137ce1fa83f90b0e38da6bfc19900d605bc64b89368b4316a42d0857a9ae3046c0b74d6d83ca34f2686c399059d340e13c897e99f712fc3ce4cf98a662622675c8df03712bf657d855b15f9036e06d801e99c32f2c57d830317a524fe49f8da699b72e8c5d2830315dd15be64c839c895f02240b743cf826e0f3a1e5c5870795044e089823488df09b4681423b8ade12bc140846f0475331e22a8a60995b084440c4cab805a35d217ec3c9098a0bf264ec3c702c92fa62c383d09023083c4084bb78b0e10125c3c4591bad044608880e8866b02b40518334891313dc0e981d515bd0a3e201828f09112dd602c805502dd1a762268c9c88a70dac34e8ce108a52c066f98b011bbd2dce5ba8bb7170e0d945b94bb786b20d6c5bc4b7596ea2e2a285cddf12fe09f466244f7975230e40ed8aa485ef0be417b84c5079d016e29c805b0a16143427b405b9c9214e2005c00b00b511d600584749707002c6b64aff801635c2055c00b01552b3e0058b829453002c51442df80160b7a325c00b0c952af60058caa925f002c497495d801625721fdc00b07f527ce0058ea88a27002c28949f180163a724b0c00b1cb924de0058bb69233002c49b451580161452486c00b1afd240e0058cda91bf002c67d45678016159a27bc00b09ed1e760058cac81b3002c06c45b7801616da0b7c00b02dd1d5e13689f30b0a38fa2c7c12d0b02163a36fc20f0ead101e5678abd060a2932202c00b0a2633aa07bc00b00b60b42067c0cf027a03da17ac61b0baa0b0a0cec02703821b7a0c2c29b030a02140ce400b85ea002c202840707e91c8e46f82fc8e1b00b46db46e780360d522a3c48d09221e72221c2d51269102e0188e5285eb0bd4202840b06590bd62a3840b080e110c17a84050e1a1b9c4f8470d8a8e102c203844305ea0c14486454785fe0c0c4b08902888710e4221843f192115162a3854519210ac615882af001a331a37ec3bd17d114ce299852f08911bde0f780788c2f048448c40c18e1a1bf439186f71c02185c384820f0132062c0478cf91a1a2bbc0608afe9c0305d437e46178e0610dc00c818b002613e430b4a038af2339a02dc05b140537e6058801e8a3711540ec851b0bc10006000800701e90d06069834099ab37e43c38cd510ed37e61f284109a071e943b787b51a061ee2434c8571026209c0248868941f1e843d287ad00921ec24c4c5af0b4a15ea24ec1831311126e23981e90959108624e8421093511d623a8e948c5711ac0258201058a18ac34640a18142283a4fec0a113f937b60508ec48b0f02842c34137814204da6d1c0a11d2d32460508c9091ab028446a48c78142231a4e4c0a1139128460508a108a33028428c4da181423682222c0a10889363e0508d8e89c302842704d0581423412378c0a10de1325e0508c969933028464c4c598142316200fc0a1003d112605084489b2b00c46bac5031b6d1416282810493ef06340c5827b0c5d05de0178af882cb058c0b2414982ee052238ec71d0e0523760de88dc89e305ec278422d806a08b2223c05f13ed08ce223823293bb0d146ba48bb93ba22ea2c9c4570b2536362288eae91db0dfc4764d7d851e3652684c1771a1105262df8148820b062408242338a9e08ca6bac43b1c85133e0c384ce971f236c5c78b9d039629ba38ec70904221c72520c0271d0515d62ba8ade85cb0b945208a3e8e131c2433ec67d031635bc65783308c9b094c3268d9e8d270e44086455f8abe1a4c6d14d718ac615ac2db4d6d89ea13ec74e4d6186ce0d8462d4d5d88ae113c5d34aad8a8e11fa284ce21155a142456c453782ee0f9429b46c98d9235726acc1190aaa37c251bc863146e1d526a3c4590995114e22982ac8e37171438d4d3f85b23112695cb2905aa2c8268ccab105aa2ae262ac2d705b6315268ac41905752f7e280803517bd31d62e384a90af531ae5fc83a691b7))) (q (ReplayFast.packedGroup 6 0x98a21ec3070e3e104a119c5cf0cb20ab2027c2310032131c00e8e750992153c02784fb052613d41948d2d075a08cc08c89ab1922377c21e444386ba38e46384231899200640c684c70a9e08dc27c8231047e1222208c1ad196109d63c3827510ed08c66968237099200640c684c70a9e00741188d050822162c1d684b51c55104600c829309f616da1f0c7eb0fe20f84636401d803209e400e4233875a27741d7401d8992131c00c8293082201cc27c829f0a9e110c0d38c910466028c5e3832909f613d42db801d1d99110e27c8e18882313242638e2719fe13d42a784fb16e209a40d38e0085170f4c1bb8be88227312c62982d7156d006627c8d2d00320a2c0fa80c5018e13ec3578357099200646d88071098e0a2c14f841109d602dc0f7819912fe06e4035843b08f633ac2be83ad1d0a04e40b78101072a044c66b846f0376110c0dd85c31dae212c73c8bb30c8a369a221cbb11896314c2218c5e82270064145841109d602dc089838901d6170c237c46f0eba0f946768da08b8706ec3278ed70b86212a327cc4b18a6317c16a864e8227044c1d646af88220eba2a2c20117ed104600c828b095207d400c828b09520a7c2a28c7511da131c19485c709ae14d429781ef018e03141d3819917fa01ac2db8e850272147c124808b19b20fe417186af10d21f141da84110d4619d443382a9060d1abe66c884b0f8a0ed4428464f9096347c3bf45c39cf22ecc2e9864e81c7038c0b741bf80d606fc0e2894e8a9b2554035401989f20062244c5c70af510f61d6870511b910366f28e7280330064145840d09ea056c6c884fb0992131c1d68cd90fee1bec3cc88dd0afa3b3a206c05f00320a2c1388cd9081a0a843fb87990b861fc2206cd2d1b590f0674e878c803300641458d9102b613d426484c70b8e33641e0818b1b4638742db851f0a6a15f43f883e10b1a1fda1e0c28b09ea00646c8815b0652132426385c7081a10f43c0896108ea14d42be87f107c233d200cc28b09ea0ca426484c70b8e006429a83f90781103655682a10df638821e0c28b098e132464d8e751a9e388417c8d2d1b5a3a5c55640199c3a00640c68cf104950c561f583ef11310a2e195828b065233fc0ad83c109f213d427d81f103162ff413f8e94851713241e0840d04fe090c11b8245075e0eb438c828b1c7a3412145c40d07821c641d683af193607940f5828b07120e441a28a0285170f040f583ad081a1c6419483af193613240f28d1100e601c41b783f5026e031c062828b0aa232442c3854d0a390a2e15b8bf9051607dc014830110ee204c43c882710ae20ec2a084b3062a160420184d50d5d101e181840687830a0469683c1065210342b88579048612241d0877689130fe469c87f119ce32544258a9d14b2074c24481d510c2279c56143c19b5a39d46a782810ad215e42e3840d0486132464d8c8907420ca427a88e50a0e2ab464883c11da61c021e0cdf307820592644c24319360fe442588698f0e1ed470688608eef21a442543c187820fd2206c4f91cca0ca467f815b19121ddc20684f509f607c40c58bfd1d2b132426383ad13e6237464887058b521c12742c07318b23264486839c9ccb326c2068c89075e017c1368243048a39942e183d507ae20ae3e483888b87104435286a30bfa1af471b8129020e20ac416881d0b8636aa71bc78d0efa16fc6d54c8984fe1dda636cc891c6e31b45b94a038aa232423bbc2810eee39d40c58a030e0538ce48682de8eef34b43bb4cf59cca3a1473284110d4a17f4676878d105a28844284777898e13246d184f509f238cc19485c702b616dc2be84c7081a399467a87771daa0e8417c83f90f8a00540d88e9499eb399467a8ed787c60f943dd4cf5881a3b3c67a878d00d2214276ace65081a1ddc1d08d3907f229ec3e282bb15b607547674e338af238ca676c5bf19da103a719cd4f065213d44728c9b1c660e8469684d904da36b420683f9098e13246d18e6500be171c3e282bb082207243528aad0bfa324476985b713e615f40808cf502521e32769c02910a607da2c6c5bf0b193a5e0e482ba9c6734b4194805f0eed208e42989148eef09b474b87770b7e38cc6c288229ba708846cf4b9185aa317a541c0c7018a05ba46ecdd30b6d03a664c80e8838f236c5ce8a71038e2e4246dc8db11ba074c0e88a8292ab269c0de89549da32dd40da4cf9875a0ebc1ba88b499e70eb42aa8cf289b300dc03b80fe89af135c26c8cf8836706640d988df80d6237a6ceca131bbe367416644c58b6e28a428986fd09892fb60ed81c117d924f649e877e9d9f3a143f84ecd82be022c64b479987c61e62762c24903ed04e609c858a92f703544bd4ebf826e3afa757c01b11c93aa62a58acf14953a763fb826f10593a5e428885d105a21bc02488189d2b2e5c742ccf50fed1dde3bb877e9d0737a40ca4d599ab230d23c0c2cd12c215243c04e7b81b203fa6c8c7571b2139ae4f885388f330fbc3cc4d5995420b646124ae180662b822a8c55108fd2c3e73d82d5161e0c046114d0d9ab20eb25cccb9914ed185e0128616927b09d442744c5898a162a08ac27b127a0452231c463193d2fe60058d0d02dd25862d08bf912c11ade0d986b70361398e01488c105b626fa58bcb17161a0b545874ba1974e2e8416a8b9e8cb7196c3bf471596c6) (q (ReplayFast.packedGroup 6 0x1dc17f8b2282bb057419943bb8cae07546f3434f83aa24d2173cb5b06b22d7a150cc9d1c650a1610282fa843b36d41508856840b130c71a4147876e0d3a00ecc9b003901de6238b1e803b200400e821d028e0b9c7178e7507760a141f9820500ee1dcc1d287cf10d21364723407780f213cc0e48205018a0cb419184c10dea01e40628c2709e6072403b805f1cfe1e6c2198cc301d6237a142c293168218bc08082210d9e0fcc4348ea9040a16e42e487e5184e0f943f1828d029204b414287d704061bca173c079043a007440084f31a61087600e88010356051c0e4805f043a0eec102841308be10fc29c840b13a209c41cf82e6882708741dd8801003a051c0d5820500ee017c21f840b160a09c466182e7073e1362205c8690fa61fd43fb87ed0fc61fcc14884d30b820fbc200853f0b0234046d543bb90021b3c69e421d80f232e403c81ff100206ac0a381c9016e353c02f8977004200dc4638d311a4a0eec225845f099a396c20c8617032e1864310861f0c3a197c3588637042e074410e43bb900234941964231806a102a00ec801003a09140a3807700f208c41dd8243087e21a41d183a519ee1f3c1f5841918d90fce2568d46877709ec54084cb085e33f465c42319002007413d826d028e017c11882e7984e39fc4348cd907ca104c35186bd1c6e36144b0880704221f62118c801003a09ec03c8a81099610bc67e8d6f06590576249887910f5007603c8d4f003a23941938699028e07241dd401d80f220040d5814700be05741188a1905ce0c9c7178281046e26ac00e833390f21fca173c28113f60eb20aec80100f2051c06281ab039202dc0ff86bf11ae185c1738a19041a05c4225815d03210b9e4008079028e09140e486bf11ae185c1968a8103fe06ac13680b700be262c4bb8021099634c422584cd032e1864310861f0c3a197c3588637042e08760c186bf03fe075445e829705421c0c199839f043a0fcc173887f10da216c1f782b918f90b9e65e85610a7614fc29e852b085a21541f782e719050fce3d687b90caa1ec2199c8650f5e219c4318cbd07de14ec29e8c830c623002150cdb513ce0d9c646423190021b3c6b64147900201e4118833309e60fcc0628b2d0982351c03c8d4f100203141f98231066613cc59688e5064e375c2178d311a7a0a843f281471dae170a0a3c7d3028e1fc2279c4bd158d0fce1998d4f10021ff449482ba866701e411888010356353c19983f311ca1a641938e2b075e09c41ab8c091cf218ec5ce43f3981a0aec20c8b3504e10cce1188d4f0ffa303415d8419158609c2118c4f304f615641188d4f11ca0c6403c869915c2031c03b8801048a090c3c083330aee388c1e483c30dfa24bc6eb890318661fac21789dd13fa06d41f9886309222e9a3c0c4c10cb913ce6a782310d3201e4472832715c20eee715828084632d4c2ac8ae100f2091457a85b509e61fa411b824307761e04587823095eb200415d8ae100f2031457a4b5395c20aec1408419166b343415d4b2d85762bd619188d695cf0c5c6e58a9695c3353c40087fd05762b84494c4190d9e24a41d083f895c30aec400807905020a4c5768ac3064e106c6908acf09952b0e576829300a637f403c88010b9a2b3c265842f125204645614ac789e61bd44c44ac3965a289e6988dde94070a4c59a46d9904a102c0c743d1826e0f4404586d88f031e045868b9f1956300a4fec237046218ec5a28b9b158e2ea24eec6cf19fa0822434c8690f6d27662a5867e92c339fc3c48d85105125563f98deb10f512b621c8431095914be0178ae0881700b40188ae687e714bc0e18b631872365460343bb86ae383c6198419074e0eec1f9433380d626fc01483330816253a1ddc39507762a0a49ec0531bf9247e2d785ab0a3a272246fc7d90ee6041c68e44e593121394299426f8fd6208413787828fff158c2b58acf0de91f3e51387ea881711a40e1840b13b200b4571452f96a62f846ca8bd8814314bc050468b8d1637123cdcdd71af5151e2a387cf09261e6a3f2c79b10061ffc0a487e4918f2a042654899927a1f9a43cc491091a1fd2434c79704221e8242bcc7706d231ca078c17301e20fb4306483b99ba1bea409c1490fc510fe21f891e9003006403c47ef8a2a18f23c0c63b0f022e8a3f4cc21185e0c0458c47818c760c0457747778c2e18ec45e46178c2e1ddc5de830315e51dde17f830115f1185e57a8bb9060a2f22229c3630c2d028633e80a0862b0f9418a40338066114a38fc4bf1a8d033e01580ce8e3310c44fe46f18aaa231a222c67d0889153633e86f0837f06fc2a647058b8239b2381c0351b251bee0cc88de8c170a6c30546af803236ba318c29b0c6119fe7228d8e8c9f0dcc6ee440b88d2102a31ec4c9003203046488d0508fd170e3cc8800896b0c541f487cc88231f1418a87c2865728743f542319842300c5cf8d9516b504563a9820f1015013e3f787d30fc604d43f440198656006200ec7ed0fd21f4c15c867e8033013c00c801d046233fc4de401d89f200640278231003a39d406285c705263aa413d8411198a0452115c7710c7a08aa194c2671c8a325a13ac2750fe1013e02784f9003a0ca40c58ce70e050ca62638019009e33fc11884c909f613d419482930a9e09ac2db8bfd052611be1d68e2b13e6162a131cb710316) (ReplayFast.packedGroup 6 0x29641c680ed19ce094403f81930c4217a404883e30ab2038c52c82511492090c11b85531c8e05043e78d75158a0fc4027413d80aa096c13f89610d9e03344ef8ce681db29642b8885a819b309c73f886901c60f946c38ce9132d015612d80b713ce204c5248a59071a094402a8281048608dc122824d0aa611041f1885b027e1a7c0a086190c722a2c4b080e301da03344d583ad02fe0c9c06480a311ca106456240cd8d9e29ec0da8c27007e16fc023860b052e10f202ac1f10376279c4098a49071a01fc52c825104b602dc121824504f2063c2a984410c32187434386370d9e258409281b9143200fc00a8055065a0c8c171869907621f241d783ad06ae0e2c066878701da127419e82970532318a066c141027a04fc2df843d042e0a5c1488203008e0334379481384b602cc55982811bbe08dc6738ac710d20c9c3fb8813184d25fe059897e959b31a464182d518f12b1661f87ef05b22aaa560c4710af23a6212dc25b0af22b0241dc3ad0f9220ea560c53b04b52ace0598ac084b7279c5628d7904b62acc54e4acb8b7635f2562c9e704b62a746bc86c913ce096c5248a9d1af207c40cc82790d8228040858dfb0eb6023c3db425b9af2096c4578ac51af22b02563c9ab1b39096e6bc8dd704b62b1646786c90575096e26583371af207c44bf898104b52b0e29284ca958327740f8454d9ab61d7a059cd250a9902be64580af01660b3a559c27f0d912ac67438c348a9b15345fe842f1be929060688a4093cf279c2bc853a95272e041808aea90931eac1ee884895230e7c6b948a387ba228a29dc5251a8d01be29d806e94cb29945b04a85952602f458349fb8832102a4f3c24513cd133e23384ce93cf27244fd8a13150a29ec4f34a8583e209e450c49fb93f62a443678d5f033201ac4e482431af22a12548cd79033201ac36789c904f2090c0dc8059150b2a44542453d8a7a2a6a548c69b0662106420f8544950b1a6c4238a818832383a532ca65017a2ba2055c8e5190a02aa12dc25b083a2b3a53dc17f019202944944a1982fe066403581551205284e0bf8bee93fb35bc4e68330842b1f9c10a875293e718d41ae8e889317262c639427d83e209f44bf4117833201ac21d811713e51c4e21f86cf08be162438949fb83e2279e67387e693bb340c6ef49c990a2212c438c8710f55265e3fb8dab0fc5262e6328959158125de2f7821c92c3349405386ae8bdf07540f08a7a86a30d442f7843b17d1085610a884c8a9b34945fe854d1d16081a2a2c389057604ec2a2493995de24d4586493783e209f449b49298d9e06d2481c6cf126d229e04388e48363377c0d88ddb00aa0c8a382c137080916fe38285bf0b8a229a46fc0ad1bf1236e5678e6f0b6d14764e488a8868b0d1428e48c781be24ba454c2c70aa10d361a68cf71d5e385a3eac4d309a21f52438c149106d21b60458c9883832b340e08bea90b7164c22a845118ed215e43f848d10f9194e3bf87ab109e194c40f483b9c760f3240ec83b03691fa640e87e910ad065e30b8251104a065c22888bc8883292452c83e3071a01fc22a8440900b36dc6ba85011881200e402880290ab2f9442a479f87d60fa43cf485797762f0242acc6f06b631da40ecbd51d4e2ef2403cc8d18e60d7c64348019cce2afc1ad8ac48fdf31cc59f8301190504ee072813a8fd30d941ac8bd08fcb16a42d785b111b91cb651f81e315f50f8e5658c8118ce0b6463b432b85520caa1e0c797011e1cfa132cd410fd9071600c80c107c6172c27c872d098e07cc26482651c3a368c1d2832509ea10640e282930a7e27c431e41c580320f04689826f07d20aa456081c50bbe1cfa132c4c909f207cc263872d07c6172c00c80c1064a13d413882930a9e099429f87ee88a7156c22684528faf09cc40e47b1859a0b3c21c88a88e8b0e8c167472d89f20f8c19287451c22106420f807711ca0224043872d0f5b0c14672474587c613d419284f903e6006420c80771d4604543a1cc090e772c2c1828c108e731eb462a8d188e5b00a46268aaf17f234fa2e3c3931451135e05e8ac087c7006406083e30b8e13e426484c71c3a006406084d70a6614d4556840d065d151618d816e881b0b1c1d343e383da0f8c548827087c7006427c87d71cc20cbc70883e3017a2abc55c82d50f620c5c55843e389f21f5c1d68b0503e6103400c832f1ade398439d87470e8a1cb43a187390a82360470983e312720b6c2a247d789f207cc20687e68f6302f4557830115651cf63a187350e8e052439e47a58f4a1dbc13987b88b1b0f8c2c647ad989a34fc557479b82ce3b3232ac08702dd17ae1be83f8822b04543f345df80ca1dca2e1c5130699072e26e8518838b072c0e281dd1509072e54d81cb17b914fe5fe853e8b73006419745a7948e2ca40ed8af08ac33a7c0e342a1854205ba0e3cb8f038e236c6f142698a9e09a229fcb05059a284c23c82688a7b24d4537452d8a9e0992293c0df0469109629684250a4d14ee2ef800281fb010c2f540fb81fa03ea279cb751a7513662698b3889870dec1fc449387ea39741c4444b909e123c4264443959e351a09ac85b102e21c409a883e885b03540168228882708c40cb43d3826e0f4a019c92b138600cc4d240e39ad61dca06fc0df01c5102e6368b7306d2110a199c5b10b4e15ea03bcc47132e))))) (q (q (q (ReplayFast.packedGroup 6 0x3012135c2810d6e0e9471f4209810a13244828d3906e23a9400782a7098e13d427d84eb018207c4673823704120b8413d854f135609ac1d6815f064a0bdc0f5804e83971f9c6ac806503950b861ab826d01820a042ac8569074a0e8466c873d0fce1dcc3ed8065025214242ff866b05ba0b8415b846708fe145c11a8adc8bef1b8c3af41cb8e8e0fbc39a4111839606b46938c9102c20442150c2a11b1617da0cbcdcf032d1cae5668301077f0efc395426584ca1f62088c51302211ece5288b3f05b22cca314cc39185a2d8c5d3894317e904be3368201025e18a22d1c5a304fe1e3e00c853a809320b442e804910dd1b1623080548a7b383c070853c8b47006402a896108c205540f886c50b462774764815906461aba362c27912050ac6158839f0d8914f654e82510a7a355c49a8959182d0e6e20e839a8ef32a5453e8ad114ce250c56f477197a60b645e247598a26281a225c39514bd043e417878f021e1de20aec44b02ba1f9a3a5cc7b15aa321c4ac8bcc88eb11d4169472b93162ef21ecc7ef07b222f20b2c31902c90f26191816581120f240b24723918a32ea390cc4b1ac22db21e4c3c905f500ce0148e6300650f166dc877081cb039404483c50e451c6622a8cce87cb21a41f28c26889706ec0ae844a880b2a345378a89154906ce2028e2506a906360d9818d1ca11c1666c86770cf21904353841719aa1ed2379cd5d173e114460f46e7984224d45d446df90ca219c41087830f5e193441c469d8dfa1b9c17d43cd879a307217ccea3098225e417c43cd926a2e9217bc2f707991a0e22f8e6a8cff0d7462443db87fa1004201889087af0fbc30642678a96099a0d7c1af0cfd08d611a83d70f9a0f6c3e34655833201ac27d84f50c1624ba329c6df0e95192e1518a6506d60efa25acc35174a30dc6188b61089a38c2208c4110f8a12d231dc7cb0fa20f94452447f8b6e11fc2c3460b834e11022fccda3091117de42a88068bd328fc53b830114e516fe3ff814e89af27dc26b433d839a0cf211ac3e50469168e00c81708b2709ec4ec456789c622a22abc67d0e310bf613c801c831b022417e40db831a036a2a3c0c100321caa1f0c38907c1151632d87588477116c11d452380e62a3a28bc44d0bed0a2e2c3828a89af152c5254445831635fa220c18d1c01016e22d805a887b057c0b3886c877f135c597439998ba313a133c79b04cd0e4e76086550d310cf62ad869c8673084c3a843218b461f92166c79f08210a864008cde84fb28b404787a484b7170427641c180722e640e08bed013d08d61f788a283d70a8413e87ba8147249402a408583d6015c13d80a300aa118412d85770ad2327c0088ec9099610fc567823500d6263c46089b31256253c4d2829b010a290212dc1eb04f609fc060805508c21b2426586cf087e1c6428b84448363325435f81b083d714ec0f580a300aa118412d801d05023b2436782370662327c0068c8f049a349436481b519ce26ac3f382d306f20b2466d818f0c3218e46ac82cd18722a2c60342cd8a8e0fbc40142c994ae2d8c16c8b5c85430f741f7887284b70a8412d8054854335e413c805508c2327c00686ee84fb0f6c3d9425b993607c2117cbf116060c0c5f941eb9a720152051cca700ab0154051813f83d60072051c055003a0914051413d9d222ef2074c0111bed038642d8593178211345df40a38146015402b81e5086e1b3c25e85ab15a60384092822f064203a40398071064e0f441fa82ba81d3345419b40e19972360a051c05501c201c40f289cd00e610dc121827900ae04f406380c5046e04fc074827d01460e24486825b11a20cb42e684c50645028e01480a303ed09f61c483571392096c01481f70c760c144b3425b873e1074382864a81d30314039843711ae10641b78323075a0fd426082f1077e03a462c413f875e0eac6e6841d027e096c20582a90052085a12dc25b10c9087e246821e842f0e541c982a0827f085c42340e1848609e402a805703ca06ec09e826d087e1b3c02f833713fa0cc420e841f083209f409f8389073e0ce42ab82c90d060e2415d854501c21312164c10b0d821c8470285f91a6d04fe09f8e7d1c1e1ebc1f788571a5d09f634d87531c1e24e404787aa84b7203c43188210f06134c726413f8d82153470585230b7604fa128cc1f126a2e9a09ec055127a091409e42178ca6214209ec055027a014c36782d1064e015402986cf05a210dc00e827f13d20e641c88073075e090c1c48053062e0fd409b8d430b5a2a0a09fc6c1021628047028541020e2c2209ec05500a601d401b8b11003a0794367833713fa1ff44a482d308320e7c1d1814f0816382c15d40a3860a28c416a8a0a80af09fc00e405593ce015402b845901461b3c2658171027a3a6425f8566827b00a446082d7135d028e560805780aa096c4f38a9d00ae028c19380f7874603b636782cc8147279c02a8a9d0166015c13e8ddf0ad215dc12d815b11b6339c3fb857d01461e6455840a387aa33b43f8405793ce015454e825b00ae0c9c0bf815b02aa1b3c07b405780aa279c12d8a9d00ae0cb418b82ba80af05541d6839107320a2446b8437007a02a418b82c90116281c00f405584b601540ad891880ab015412d80b713ce056c0aa813d02fe0c9c50980c90d9e0294051824500ae24dc0da88e51492) (q (ReplayFast.packedGroup 6 0x9fc47083ad0ace08dc1228345192100ce00180290526026c20c8017048608dc12281f7003a02ec49589b9028200ca05dc2950656045204dc055064a000c035819903e22c44472824308323b4a001c9190005012673e83cc800701240018c9b0182015419784fb09ea131c26480571d360eb41d782430ace2374648858707ea1c02024c2450006326c02a83251622239420c8e9b00ae13d427d82fd0182090c11b809b0a26324402483910aa101260608c9108ca32bc58888e500f213ac28380e103760aec1ec861703061b6430c861d0c36188c31686370baa125c05d8a0f04320fbc02440bb9cb22b3414d80bb09761ad430a82010a062f8a05dcbfb06022c1a04dc079037610644fd838907560e2c30b86d90c321a1c04d87af07de219a04dc7550f5e1b7c0478dbf167501be0f58e58800709140014025804a01ba032c6bf064605840ac81670bce392200bc3a50501000e0018243010a132426384f509f6030400b806504f209fc01e809b065e0ebc1d6832111ba25fc6928117017620ac2c540bb875a0fd46f883bd0879026e121800300ca00f413f8279010a13ec27a80170182026c0d18d270a3232440b081670eb1026e1928bfd0832107c01e81bb0332132426384f509f613ac06081090756237408b858b19220ec423281a9026e02ec17188a7078605bc4fd8101021e04443df884311021d8440d8175051a04b404d84d50621044607083e30aa6292452c84130c321a1c65d8111017a2b541828abe822317dc3a5410f953a14f449c826b079902ee07082bb017608740cb83e30aa60dac1b483be8177211c52480bb0bee02f4203410997fa03840dd84eb01820d5c1cf8701071206cc648834b08ca11ec26282bb0212065c3bb41098aa6292452c84130c4217d406780bb0bee0a3c20340bb8e562922032c08509f6131c00b806504f615a405d832f03620c6c0b2827b0302349c72840bb8486021427a806504f6005c27d8003083e106419283a501760aec08487eb0e7e1e7c32541098bde0f6205dcea3031901960608085002e2c0427d84f5098e13241408a0304b211bc00b8243010a13ec27a80030502096412b841f08320c945fe84c701821324501854f007a044403283ab073a085c45382bb022a02ec05fc3c1149102ee4bb8a1c80cb1c041cf83890d3a0aec08a83d9149217bc1e040178486000c04281f10992131c27a84fb0182019405d827b0ad2132427a84fb018200f46738017065e06041f08513192218f428e840d063e0b2c249890d026e35c200bc4f509f60c941d283a30fd627ec289816b0c7a005c3a240bb8992131c0f882810a9e13ec27a8a030176358c1d540bb898e13d427d83890e0218f42c583910f922df419284c707121c041cf863d0b160b3c1e3800a80cb09b406083d5083236a41fc83f506de06041ab80bb0ab209ec2b48e23074211fc1de82b7063e231c66c8c8f19ce1cfc3f387ed0ee601942f485090a8636dc3ee83b50fc102ee14083ad140602d62b3858680231cfc3fb8799041d000e12180850992241469c837106ae3a940108011001e003426384fb04da03041048199021206ec13c827f046e25fc00181290ea6061c19788e5083e0e7c08d810f110608bc16488490796068c05a8509149e28fc51e8a4d05d636e40c740b58ea602d40b7812b101602fc05d82910c1e19042a2422f854e0a8c5428255017a08bc57c8b1b16662cfc59b828308a2140c267425595aa027c528422f817602f405f8913061a19d43084187833225fc0068905054e0c9469283ad19d606e4190839d19ba040441d82e3030e0c1c1648308830f19dc38286410b2a12cc12a8830825325fc0dd8d3906e20d5c752800f0992241426384eb018204a419788e5083e0e7c161822f0592290c0c381a3079607aa0c3c1870022003408d8021037202d4232816f02560a3c2848a53149a28fc22881950536365a147c0bb00ca02fc50783ef0ef61e4c1478790859302f404f8aa915ae298c4a98a78858700842fb874b0f66027c3b88645031d04a64bf8199120a030419283ad06420e74080874d045e3b5c31d8129104d08be3d981cb817a027c56a400392fe066427d84eb03960c94472822f19b6063c30c86210c3618b434385f50baa000c3a9820f059207fc31486b508a20b0c61142c9833233ac0dc8cdd076209ac58c8ae319762c4a135c08f06061ef407987a2841f12d40478b148007356416485f70006019454f83031489000e49f800301a6050458941cb81820eb4190839d0202072c3a988510f56023c1f78b148397356476b863b0bee04a43d383ef106904a62a082550c86180425887868213082412180850992241469c837106ae3a94007800d054e13ec13680c1046e2c04135824d04f6096445a8cf3064a239408481ff035a324427e812903961fd43b9873f0fce0084032877909161214107809f15522b645318cbf14f1083e52186311499072e0e581e103aa3aaa0e5c57503a63382094c4050c52336c0ed81cb0ee5042640e83b1021204a43b981150e7e019410782b98f2e0fbc3fb420f955608ac56a41298fce0b241708c29154a0b6461c410985ee0454084820f10221dd44068633102d0426329872f1c0a01a408481290bfe19ac71682dd05721d9217bc4f705c22d145b181db14ad0b8666d869f0c3218e43438a8b1976) (ReplayFast.packedGroup 6 0xa4c0f98239118100a6014802f000201ac022819b134e07342408199129e065430d85d502c601140cd89a700520004227848100d6398c460833d008237bc0ce4045808a066e02a80cf8032000a022c001090201ac0cc8163000212040358199052a07cc0e2815b0d9100060678001008a1e043558ed2819f000406788f509f200a41808b871365033e022823d005201ac0cc8293052a090c27c86c9140207b40cd84591bae033c429419b80d607e447c40cf806e0df407f404580b6056a000c001049200040358199048607bc4f1800786660422000c06b005226fc4b6822d0c3e1ac431085f50c32189431681bd048e251448d88b3033e28e41b580cf134201fc100860903f6001c0228001084e10ac25b84b90da205cc0cd870d159614aa0cfc06b137e25b40de8199052608fc12289cf03de278c12787d8810701ac234802901063b144748035032a186449088f90c4a093c0cf40ff81d203fa164c41909850b0e05e8736835317940d44233852e010c16b8232828f0e441b7814700363af215ec0d30e450abe30986db1c050446088838e84f709ec5a0419f8452001c0cf4189853a0622153c44f0b65038615380e0854b02b473b428f89921b120b5c5c702d5045621b871280bf21443d583ef0f56017c00c884d0b7a1dfc0b9880b09a60a44388883711fe1604096860d0dda1bac37086bd01de02343548649082a367c4258327108a100c4e385050b3d026600c86ce80bf045434d875310160a3c04c884f0992131c27c88510f560a942dd884b081e14dc352805f0c8207c41d681990de21512147c851055e212c1d2884707d20a3a157c87110a10a963a987ab106e0fbc0478175051e22ac427428f822a1a6c3a987ab011e12a413f83a503ea07bc3bf88471b9a08946a6428382e605d4397425780b6058a129c69504c901ee03d825284370c8412b41cf91da01520c3c4bd09d1060637b81f281770c5c00b406d851e2de40368b8d030e0b545bf818100aa2d9416d80bb14d1061e0368b8d051e2de45a8803508ae086c0c9861b0baa188432f86190ba21c0c0c38b7f08ce073c1c582bd061e005c5c5830515d5073e45c8dc4830f0a3c5bc8b5100da2e340c38a690506073a0c3c28f16f22d94036818100aa02ee0e4828303dd01b60c38a6908b20604147805516f2251c03682d716fe0a9423881ed0956392c05d406d830e29a45b2806d017a2baa036c28f16f2086c5a8818714d2116401a8457032618842f18181128e1a140368b55007e010c239871f16fe37f43ce421b96a22d940e981d504350a6e18b8a96851f0b0c14d828f030e11741578379171606044a38b65066e045c6b783e50b4607b2161c29b051e117464f8013055e061c0c0847306f22e2c19b811702aa08d41a48dec85370a3c22e82af03020e94561428f851e326c534428f96ca2bac230828f05362e02147cb8d017a261c5bf895916a106065a8818109f22e320c0c181051e29a20c0cc9b16f20a9c1618b7f00a62e4c5758019018213ec0c042c396a22de40c38b8d09d62d94151c03508a207540ca8c2b0b6506064a3830506022e2c5c088af09820c5c07c8180851f13ac0cb81cf16fe0a3c230898717022bac14dc303120a2e2a147cb7905072644549421b94d22e340c3c1871baa2de20c3c187037607a45a88b6516aa08b430c862504362dfc025846b0cda2d5a10dc3131525073e5758b55033a2de42308ea5120a003c5c58b65017a25645bf87fd06062e020cec1cf08d2010401381950c3218940cf861b0baa18842f1845105b61264036821b033a17042ae426b89820edc52a863f00360d4c16f843309f6375a12cc255190e0b6463d40b5816a237212bcda3075908ee6628441160908be22f805d08fa0b4c1cb82d11302062c2b58acf08921434288840909ce142a113c91f064506260c482e8843b08741cc8c60843b087462d835f1895087662e835b189108663db8d650e6d04c62c18227026103f649a8a71175a03f45da42178b4607d2107c18b01be0974257801e8413140436541f7894207d207ac50101a617cc3588dff01ea14a42dd81210abd07960d58d070389072e22a802703ae064a0d9c0370d2d06a602182d71a89065e22881db119a0b6417a418d821a33144bf418780b601e20c2c1e50039060646e847482e30ac45fe81c482df11746834169950e0b6c5f34165889605ba0b1c1ef003904ae0dd801d1b2104a62d78aed0645045e2dc832c82231a0437f410f99360152084c29304e10386118852e80b70074039878f094e327c00e878f094e00646eb801d00321e3c25384a300b605c467d8d4680b7006402d832d0b6a1c2c7618029018a00743c7807100e610dc1d085ad07a20fe411a88228197115422b8c4e8177397c6a3409b8a9215ba02dc01900b614ea048c02d1a66024202dc01d094e00646eb801d064e37542e485650032235c66981bb0c2e0aec221843702c601ac014878510a6148c01a846b009623c448480cb030900ce00c8e28802f10642dc88d6802315b402d4003800605a40358199002213e400b823b0109005e27c827f0a750046001806b03320a4c0198c9b08c20acc75282af06ae07c46738245120a0dc44c180170e7e08d400881cb122900ce001806b033200cc00e8ce704860f040fb403380660cbc02a800300d606642d685b10182))) (q (ReplayFast.packedGroup 6 0x283419588d880cb0a4c05a83bd0b0e0ee423e80648137066c07c8015013605ac480835713a60f542cd859712b6264c01681d1033a18643318eb513de0c1c260826b0cf219744fa86e913fe14042c8816c82d7005407c809b12020d5c4fc836906b624cc4fa80dd07d60c0c4f7823302d627ac02a89d312b607444c9807f037a02444be80b7017a0894465419d88aa0744536409b86ca067448b836506be289404d80dd06ae0c0450d81a902d713d427d816a83530c0450d8233141a01544f081a9036623620d4c1dd017a06a415f4233872202720cec3571b99064e665897481f303e400a840311ee25440c989bb06060c144da89ad0982326c4c384610566230c4d8892d0d3e18642e882c10cba27020c9c925135a064c46784f9138213ac30d85d508aa000c4d4855b03b2108424a82a9090d064e4928825135903e600a801911ee254407c89b50982064c02a89ad1352375c6a3812b1382156c53f88af1361064e00c8ec881f30c0418189ad124a26ea04dc36506d6250200ac923002a25ca020c11701f2106c1204015934601fc0c183331446026c4718299140a0c1422b8a35065a28bc02081930136238c4c887fd062e263400a8cef033a28ea020c2970666288c04d88e300460d84069833f046601041978a14865b0dbc13542998666288c04d88e30046329c69c898700da0d5c50a829900860cb419fcead01a6175a199c301140a329c69c806d06ae0c0c51a8ea1145e3ab434486710665026e491809b1446326c1808a048137026c19ec7fd062e021c0448283022d026e4b98a15193628142018401013628ec22c84f909362634025846b058a199c311822d1389026e50a8c9b140a0b544ba85d10cb21c0c04d8a230602248a04dcc9b140a026c51a83051245026e64d8a0506ae0ffc20083fd002e106413583191112222c3948a2f054a0d841d7806d006e026a0c9ca1503262712199ceb513450cbe4c8898c857f100c200804305ae0afa196c371145d0cae5888ae6832700d4201840103a6010c16b81930cca0afa0dec403080206f43154065916a0192190c1bf04950c7e2ad8de912c90c4e3e78a3703fe081a188c5bd1b31081e1038865101e0c4418985c90032001c69c82af00aa15ea189c0a70b5e082a188c7af10ce21840a48838840f15643c18019101e218c2e08847091a0c4410388211c0637ec36b81990d862734266825a840f029c0d0820686230ebc00e8a12861b0b040218d508507107c141416d8ab605b20e6cbcd02822d2a014c419002e073401440018002149a135c00104d502d600080b48613000473d420f8002083a10bc001042d0bf6000839a85ef00042d1401180020042032c00100c90bd6000844a85d7000476842e980021a0a170c00108fd0b7e000839282d700040b542dd8002236a168c0010b850b2e00084f2855f0004221428580020a1206fc00101bd08160008204852b0004541429380022372141c00117f109b600084c4849f0004380424780022eda120c00114b908e60008e4880170004005422180022e0a104c00115fd07e60008ace83e7000451441f1800224ba0e6c00112b9070e00089f0837f000428a41af80021b7206cc00101b1067e00085b683131164238818882cb00040b24189800212ac2c38abc80c7018c3bf415b8002366c289413389c234c2084c47b035d03d665687f681cf000455e40d1893a2bc204ec3170f6100a60148322810706ec00e8ce680f70b5c734406b87423732023c4c1064e27b435740339b56183437080eb0c92374c125402980660cda003c5bf000300a4003800100d6066464d800303d901161418e050edd00a60008c9b02b5001e14a8007008a1b2406080290002118427c84c71d4a003c1bc837f13060bec00185f90212272c47d4045803a056a014cd390001001e00389a7005209144e14029929e00a44958031000201ac22a8045137e070c0ca861f0d62011c4db80e7134a140c03d852906d23a844dc407b8ab2000402389b706e201ac0228007134e066414982811a9207c2023c06b129e01144df81c3005224ac01881950c4217d430c8687000214041b185f1068233041d883df1c8626e2022c94f005224ac22a8031000e269c0358481008a1b5466388c10c32187c31286870d62011c4d280e7136e140406983630be2082419f8dc70b7603d403d85dc808f253c014892b008a331c30f86b10c4217d430c86870c7218940358007134e1b5446080410902115401888ad01a2140c5458047136e0d8c2f88189068236fc66082091b8e16ec09980f502e60abc04e868c808f01ac00389a70daa2304020894f005224ac0228cc70c32000422e803106e2328447a800d1b8626bc14c8047131d01160008dd5117500a66538000800f00041368007137e00a400389bf008a270c000826d194624ac2ac806b129e06fc22a8cc70c32187c31c86b1041226dc0738eb31349011600389bf0ada001c4df800104da00a60358199021237540f640078052269411f848100522694003892b01ce26dc4e1844d0ab6082436686231b1a253a003c26d00d6066412081ef000d00a60008029070e01ac12781cd090209b40cc829313860ccc2ad81ef0fbd00a6035824f044209b4022802904950116495806b039a1204136819e805336f4000c06b000201140cd89a7039a00a4041419f8332) (q (ReplayFast.packedGroup 6 0x6409f84df1a8d04fe08b817f064e11b402d801917de061a091c20505e6172408b40e5833e161c14240bb849e0eba05acb25017a303a018c031198e18842fa86190d0e17c476583df1981002e0058d7c8113002c09140878016054a040c00b0bb5012e06d8328805f27cc1738634802b327c0e240118ada13e429d400b816a10640408087060a002c0178089010e25040088015141a012c3c08a32802b02d420e802f002a0c5c0298dfd0a0e34843a281c3073e14e2008c8d912d202244a0808708ae02ec00889e103ae298205dc0891282002c01780870c32174434382bf1d5a28341198a24802300542b88087119a28cc22d81e7137608b44c2400b810e02ec1b38361144a002c506801114660b544ba86670c4602044b486571375004600a8357002102ee044808701020c144a0400b801600be01780ba816b021c1ff83fd016a222c15483ff07fa02d444a83ff07fa02d4445808701020c1407283ff07fa100c05a8893062e021c00a837b07fe0ff4200889b002a27444198a0d05aa0b5c51988d9074204fc450879504e62782072c0b5028e02ea05ac0e5010e02041fe814b003205440a680b50f8105460408019010e0ff43b180b5860a02ec05a84f91465053604780808297045c00a80bb05de1bd20a3c087002a0ffc1fe888b05523b1a05dc08701020c041828a1a8113092400a4087802a23b400a808713fe116c6ec8081005e02ec4fc4087805e020404481470c3e021a0a3c9f90bb200541c183731266051c4fa4089805e27e404480810296232c16c89eb067a02ea0a5c0150902052c0038019018213d400a8221005e27e404083fd060627bc260858916220bec47283250e4a0c541048aad078608944fa893306ba1f0a0a5c015000e088439289ad045e03e40e4414786ba3ab207cc4f90032000c0f7409b86f608243924041862e014c0204089813602244998081002a100c1fe802f13f205043de87c1064a0c0c4f7845f1bad0396261801481770c0c4f7409b805e020400a838712b6005422f8387013613ac27c8221098e151c4ff8449135a1144232890f0cad026e00a845f070e0542043ceb11359020600a80810492239a040c08706ae005404085d91d5a0dcc48840818c3e23ac47b809b1202115c05d890b098229840ea80808177021c00a80bb06f6245a05dc09b05fe240204dc08706fe0052043c015010e004448e4087805e245c0438907011224041b3804a811323b400a4087805e245c00a808706ba0d9c48889010a1e0e446718462810f021c45b802f122e005404488ed1201022616d809a810f00bc48b8015056a24041b38015056a240420183fd05fe242c5738317010e0224141888c8137100c44082ff062e242a025c2d5032625c2017c2c90029002e1c88317059e0f6c072841f0015005601784610096005400c8dd6802b005407c802f0096026c2308db109823a9469c8371028e02f4007869911ca0c64009840107fa02ec19b84fb0eda1d8c14987330b0e01a439e800303ed051e04f88d281770c946eb409b88c236c445b8987120e13042008ca711ce23ac34f86190ba23724040c65d1239012e0178015194e34e41ab804b11ce23ac34f86190d0e0cec1b88910809700bc00a8d3906ae329c025893b12c61a7c30c868706760dc450b404b805e005407c8d391d4a11846d883030096027c469837711b1012e1818461194e34e41ab804b06e22414512404b8102100c1ff833b0d1e1a2431186711d6a0bb4211804b124e074c536404b8d3e2532017c14b0186012c0cd809b01f20c14180802f13c2255c4ed89e5069e0b5405d89d6805f052c02580f906020c14061809b002a00bc5198a1f12de067430c868706760cb4515402f8296012c07c8301060a026c00a81df0ab605ac017896312d202ec4af402f83be156c0b58301060a00bc2cd814d0b2e067428d8d750c32187c21585010c5a1ac421285910dc2192414381fd133a266c4cc81471329052e061804b0336026c07c80150296165c4ff89d3089a077c2ad895b132600b40ce851b00fe186430f842b085218b435881fb03fa0c7c212821301220fbc019415193f20c0c6eb89ee818713e422c853b013b132c2b2857303f1019625f80e70a49012e07c809b00ca13e404e804b08e23a640a884f908e23a641ff840107fa05b41d0889b01860f6a0b6c4f908060ffc1fe8895111a030e18e81888097026c03284f91202066c48380c30096054620083a50746217a025c459080610040d584ab0376119423988ef00960b140b686668187241c27c848111fa16740a581510b2e10041fe81b30352227444484ed05ae1b1c45b85ed00b6030c3b641a989f211641ff83fd074206a43ca84ab114211cc1398eb8836712042ce814b02a2165c1fe8887112e0b5c27688b70d8e016c2f680c30ecd06a61a183a1116a1d72032c19b11fa240407c891d03be0194260890b11e63ad4339816d8c461be44754065802a026c480819b11fa247407c81df02da0194265416d8ab605ac483842f11d624d428d82db0a0222dc4a48910813b062c38488f3040223ba032c901123a066c47e80f903be00542ad816b120e026c00c84c9098e13d427d80c11c3a019448b82ff013a242a032c3ff08020ff420c80171142019444f416b85aa1a2c4ba409d88060c5c04e8117073e223a05ac2d505b6) (ReplayFast.packedGroup 6 0xae475d804e81530064740406180321fcc00e80b31bbe0adc00c87730fa6134c07b87f10b8a361c65b86a102ba19ec5ed80a900c22d040ab80c880c302cc15b80f70fe217143b98d870d4219ec5ed801d0fa605ec26c8ddf00320c740d486a50d2a19a42698cb7090602dc13282c7028a1fac69c83f919660aa40b48061025e2fea07bc773064e03dc29f87d881ef006419387d51c9a03dc3fa414589a60adc0a287f70ee61f643f88e4d081e1fd435283a104a505161938d54826700640a7411f9936085a082c72d03b2075c529410382ea023c18840258086009207fc05b066d03ee33e813281c303840a3403980720952071c0651999035e0018d7700a2030c0b1404d89f2013205fc4c7099213e42fc409d813a2e245bb83591709027674783671a150056260801505f602740e28193064a13e426d80190182086c27d82e0813b13e400c86f6802b00640078b110029024e00c80c1041217e2040c4fb0df501ee16c893080af05e43c4403b8486008201bce530c5d00860108459006e00ec0728e8d009b116404e403b804200a627c83f280430034009800f01f600ec01b8021005200dc6c881f50fcd00a654e87fd057610641c2806b05110086121800d0026003c07d8037007600840758029003233fc11e8249009a06ec2c28057070206aa026ccff0032013402f807b10d21f8c18980e302e604b414680bf064e1abc3cf82a90126051470a86070c061a44040836d053a140406b8c3b023e2a9a06bc107020608a4082808d15e502fe1668c271cfe062203dc1ed03ea11cc0dc83811d31013667f8a1301ae01340fa813f1a6101360538a09009a3a7c09f820c809b03fc4c48d30805300dc006800f002603ec12180bf009a00a4126803b004208f41248cc500f606ec0f681f5034e10d470583a7075617242ac854b0702129c0af815702ce09dc323861f031e0e143f482f5048e0d4418c815a80f73314364807b1b4a0e9c1d5816b8b92381a03dc42f087206b4296402982d6013405f8243006e00ec11e8029042a1ce40d5838100f618ba014c243047a3314006800f002603ec01b81ed03ea00a41c083aa82d702cc02680bf048600dc11e8cc502d61b22026c00d006e090c05f8d790099015e0dd8056817f00dc12180e5007607140068013001e03ec264818b02ee07942c2819100be377c05f4191835a32446b38bc682ef13e41218013098e13240c5854f02ed062e01b824301ca00ec0e2800d00ae3a7c0db8c9508f603fc0bbc249091103fe13887390fcd039627c81f480eb11640f240578ac21612026c6c903ea07b423981b8806b0c64072401f80ae06440108c9b009a095c05480c7003a0c9c038818b01b2007c692818b0032064401086cf037217ac11e826705e208d401a404d8182015c0c8802100ea0074029804d02ee0c8c26f84e31a6a14cc07f8375047a089a0bbc07500a200743c081ee806b00d4597802d177900d601a8176833734c40dc4191991e038464d814784622bcc0158b48824f05cc08dc5bd07ad044e03c8de100a207ba080c1f509f215b422d8e8c81fb156c70440d7998a0e041d440cb83363a6205ac7211ac219fa03dc4f9005201662398da4805307a427c8ca902ce055c65180c900522abc5238305119e2ada014c15702ce32a40f481b3019206ec23985211b76328c03d80591756354c57880bd01fa0d941af8bb100522eba02cc15702ce32a40f481b3019206ec23985211b76328c03d80b500b21c640218c45126a0d941af8c530052314202cc0b5036632a402c80d709f207a42398dbb194603ac0808bff01961984089811b0342042c2a680450586049c1f685fb0ea21814687411387460cda065c1e9195211cc6dd8ca317fe06cc0dd805901ae13e4290807b08aa064430f86b101d604040cc80cb0e621da438d87671c16068408d874f074637ec3b540cb88aa328c1ba837d02260c1462488bf028d02d60ab8167195206ec0f481b308e614846dd8ca300f602f45ff80bd163e02f405b893506ca0d7c5938029016901ee5da8abb189e315c065865100f506ce0f481bb195211cc5ce8a9902ce055c2908dbb194630546688c0b1812346c0218935199e0d941af80b7182200a460741a993fa0f920cdce930355019622e8c9f0026066c50884f900ca3a020cdc4f9087d00c65938b25165600c4578419388c234e464f800d032613ec36782d3073e0e842e6419388c2327c00688ed194e004c0d4819303360c9400c81b305a60eb423c8003091106ce0d48019058e136c64881bf0006092a0d4c6cf09960b4c1cb81f8833b10740cf40098da2002404841938326348a0cdc2b1022d064e22e8471194a13bc00683a11b8106264348d09184d061e22c81f482db052c41f416b821a07b20a9c1d5029b1144741404182a601044928b6680832d645a3845715ca010452d80bd029a0c0403d8b6b067a2da20a9cae516da054c5a38ae516b205b45b786570c3217445b68ea5001e0c0c0b58b6a82db2b945b684f902da0c0c7648b6a82db2b940a98b6c82d7010452d898711ca25ac5b44153860a2d9a020cc9b16ce054c5b7801d16b206ec572830506022db45b5804116d20b545a383bb126a15641ab8e41075d054e64d8b6700b613e419b8e410f020bfc5b5415182c20f220a6c1d303ba2d1a0a5c7d70ef9051e1ad86e4827f)))) (q (q (ReplayFast.packedGroup 6 0x47c03680190b9a00740068185018e03140398071005a000402d811f00321b3c0218d69087e10dc0dd83ad198a04642aa80df052a07e462c8137027208d41fa82dd009101b6016801d00e60314063805b00320d5c1848a810b9a31aa021c1b903fe349408b8043040e0c24540404380da3452006c00304ad0006016801d018a031c02d80190d9e000c08f843f086e01bc021800d1c3e34940008076801b00b4042805b003a000c0f78071018a031c00c8125037201ec075824b01be097c12e800d18b206bc2e68707033d021600c887a80f71e2c41f887f024e1ee2006c01d018a031c06f825f04ba31640d787070339000600c8dd100021e2c00680eb0f4a05b40b9811b10fd01be02d801d023e000c02f8e1f1a4a196c03b404380b6007400181ef003210dc21f811f0d9e01c403980c50086123403d8125037202143cd8295026e1c1c03783270e1604a42e682dc80df00b402d8117152e1064013855b00dd021600e807100321b3c02d800303de010c246807b037210dc0168073018a031c260829b1d7e0a541078119001a33e4193808510b101ee02d801d023e000c00c8e1f1a4a374403bc017004d010e00e8019087e00b402d811f000601cc06280c70086387c6928001022e0034184806500db0e7c0554065802e0f62021c05b003a000c0f78019086e047c367807100e606e4021879b07b20a5420c8e548087007403880190d9e016c00181ef03720934016811f00e606ec06280c70536083c006830906ae33e4193857f07620fc4013837500ca010c643822b188501965988c77177e30f42168c6e80870aac1828b4315fa2c744588b3c8083092c12e8cc2805b091422f802d003a016c038801903de0104099853101f61bba020c02d0032053c00e802d00b607bc0d38e1f047e0634124845f00e60a7c03885310892162425e84bf0e161e6c14a81370136016c00e80731d4a06ec05b82bb0c2e0f6402f80f70c3a18dc0f5821f026900b629a8019000d00ae40483391079008e03b84c10cba00ac00d80230f5a3842015c02b003601dc26081870996006c072802b804e006c03b84c10e861974011821509d607144c88040804f1d0c03b84c113da006c3578961062e017c32e8738803701dc26080270032031c062805b003a0a7c03880731d7e00ac18b8d250e86017c0328b1f099606ec217843308be313c0f78bb3088a06e4107802d00360bc41268cc518760d5411480d5189100ae013807709820074038805b053e01cc75f8295018e0cf40218b1f00b6313460481170afe2394260801d00e20a7c0398ebf052a06ec06280c7003200ac036807b07861bd43678c49189e2eac0f7802d032a0be41078619049a30ec31c897a80f7107417e819f190a098412b406d803216ac0928d9b079e0e940b2402b805615fa021c57f053e1cec032805f005734c46b485ab01560e541e7402780ee009403b8317005603fc013804300cb34ac1828b9118a5010e0158077004e0c6c18c873b0416017a015c4f909d601dc18b802b008300e41828af116162c841518b28807330445d88c530546317a015c0d7008201dc2608b1105f600740dd832509f613e427583170632030458f8c4b188a3024626802b0282119c26480151756174c0a985590176324404083c31892028c7184027804a0c6c18c8c4b163e302406b80410282082c10c402596222392011c077163e2abc0118039004a071427a8c09132202f439c80271d46017a01ccb1f155e008c03b84c1016e27b43578027955e31341878317188a1ce418681e1181100965578c4d066200943338623119a2eaa012c30f062e0b04622400f924a003c64d800300ca34e475283710072009405a809f15ae29e40ec8ab4804b0194069400f9a7201940138c9b194e064c001835706e20de4752800f004a2ec4223807a804b323c001806d004a2f540218bd680db000c5a78b4d0087078c03d40258242010c57b8bcf178607340f182d90049010e0908453057a2f4c1d883b30d322f2a013c0650006111c75b80271a7100c600181f4804f326c0018027057201940fa402786f2009c001804300da00c40328c8c80db0194643404380ca317a018c50108aa0de41ab8027194e072c30f86b10a5215640188b8901c604846e3403188c213e45614027804e326c6538193000612040ed845101fa3adc69c835706f201b475280cf0086140401881cb1b661782018c0410062023471840fd83b6120464d80d3800601ee0fa82b880db318463f807b00d9010e067804300822dec16c80fc8087060c66380430c31033e12c8c5b01fa31ea021c29d01a6114c2e7804318a502d608285a6814702d4020408590d6213440a81110f11015607f81ec809f15341f78218801b092c001c0cf039e0214001810f05ed000e0018019051e00342b48577002707e4265400d8032015469c800d05020eb40c98d4a801b003400c80551a720074193828f193e003c47280130572284c0aa86cf0516013a006c0a3003a00641938a1300aa0a3c69c8c9f001a003c4728c1911da0dc44948b9705ca0c0c0e040a38032028a08ec4f901ff14ec07f85c90aca0aba07bc8c9104a369c5bb40878c1a1bac101811d010d03261d285c9000e15ea059cc1b0456300a054cd39003a284c054801914f502a600c83a503560dc41bc80a9086236c41938a1314d6) (q (ReplayFast.packedGroup 6 0x3946c882b9002e2e945508c35032e3092012c00f0006006c072802109d613e408b8a590e721d5c20c82b90e4e395c16d819718c9006e64d80190006006c0168017004a0aea00dc017003500b627a84f91936006406084eb000600b406b801701c2009430b83d902a6119400f402d803a156427c800303de014427a8019018235dc00f843b034e03a40a5827d0f4a0114661851f1b4216ec1f7858e8043000c0108bfd0326071466981628043008401684db08fa00640298d770182000c00f402d804203e400e4021804213e40184021800600846ef800f0389008626d8003015e35bc1638c9509f6132411d400b8002000c0058037004200740e387e68043017c016800b006e01e402f84dd0182172c01c83a3074a211c69c8033093e129400880e70aca161c168802108320872010c4dd1a260fdc0a1840b0042393c02540338b9600cc2638d13035a135a01cc00b006e01e444c803302de01d2019c4eb064a05c420c800f02560ae401c8c4a8017085401f80330006196c3bf884f103e1d4c42687ab10a2041c0bc81bb0e22017c41b864d0016022411180950172025c07780d08017160409685c10016134469288448067085413f88510f561dfc3a98179106e21342de80330f560fb41f38041108d00ce07880330a6a211a020c3a5109500fe02f82150342386c13c8054806f000c27c805f09ba03040fa81ef00a235dc0d1801f89f632441108320801b000c26384c904c6182c13440078006032a000c007001a336401b803f003e01043d488410fc620fc66486a70d8600044a58599042e120412d4041808600dc01f85c50f1a003443f8d890d4a1b4c00f87f7000221442468e03105a09e4020400d803e00dc00687f70fc605243cb4043800e33643568036807f00dc00c887d0f6e052441e401f800e007c016cd25022d007e016803f003e00dc021878d09e22142021c00719b22752016c0370f4200b440c403f803e06ec01b8019042203d4434802d8292202200fc03f02ae00dc00c801f1cfe001c66c81bb008e00b420b86a50bfa016413d8043144220a2023c019109900fe00f802d003e06ec0038019095a04fc01f866f1bbe0b2c2a581170ae6054201fc03f0002071a01fc01f0af200b200fc019037600044aa815d003e00fa021c0190f1100de00c8043006e0fcc016403f80060fcc55c4037800e1e1c01f8043000e1fc443b848f04ea000400c81ab109601a401b4043801a000c000804183da07d42398660801b000413f81ed001a0174694813f094e001c00c8dd70e1d003600680011a5204fc13f81ed0946066a006c00104fe07b469484a7001e001c00c854b034a003201fc007003221d2006ccff137a23540aa800d024600fa01bc003157100b60018037005a020c0008d29001e0064020871d008627342ab84e4808700640008d29000e003c0168083006e0334020ca9d0fcd00de0008d29005a020c00180610fcd00b60008d29005a392c513402d8002003c0168a9d000e2722016c0070002336400c800303ea00b46138e7f082e1a8435186490cea02640da80a5006d00fe19a808a801b164c006803c806f000400181f5005a00dc007805f071a15640038019036a00fc08b83e50e1e045417183e3060e0c2c14b82ab055201fc0958a591b6e127409887e2806f169425e8ddb08ee135a016c003014e34c40508988803f0064738884c800f030c000803100320fcc00180a9005a007c19380010032001c4aa8879008e0192003c02d003e000c19380010032106402080070a9600da003c3a5003209bc1d283a3087e032400385a9069a0a82020c32707460064076402d80060c9c0548076803f007c02f800f005900de1f980c8805b00040238d14801f23b400740278832008a00fc17f00022fba006c03b01b5002639f85df0fcd0006062802d00b6000400e827f1312082c0388073018e00640f78d170b921b3c21f811703720fec2c9800d003a01c40398001018a00b402d827f1312082c0f7829f00321b3c0dc85931a2e172408b801f023e002402f8559018e0104013824b04ce00dc184837d05e20d5c11a88050279009e020801d00e20314016805b000209fc4c4820b03de006436781b91a2e172466c811f00e6031c11e820f0e1e043403583a1004e0f64205861710ce218428d84ff1295010600e807100e60004062802d00b609fc4c4820b03de0a7c00c86cf0372164c0048d170b92045c08f805f0b42031c020820f0e1e0f4c086806b046a2b22020c24b04ce00dc184837d05e208d472c4009818a00b402d8001003a09fc4c4820b0b420a7c0388073018e07bc08f8d170b92156400c86cf087e045c0dc83fb0b260024006c6930d2e1c3c152804105bd002600482f107a500261fa8235186e2e9460e8bdf18610006016800d0002016c00e811f19a20064367818500e206ec05b806d00920c9c313801700de010c5d08b171cfa1c540a08008808700340c2802d00020124193805b003a06ec08f806d00321b3c0388017018e031403980431ad2066403d406f80920c9c02d801d03760004006802d023e061403680190d9e01c43138017018e031403980431ad209340cc8437016e0364184823d18b201f41ba806f00f70f343738251127201dc181880b0ab603cc442406f97422c5c73e809107ba0c140594049800200340c2805b003a) (ReplayFast.packedGroup 5 0x1360028954804b00140124023800a008a025c005035501260028814802f001400b4047800a1eda022c00510f5010e002878880830014435401f800a21f2003c005009a001a00ac01f00d20052000cdd5000100fe002843e807b0014367403b84be08e2006c005001900b6002802d1a4a0046002801080030004089400980020022015c001005500e6000804e806f000406b403580020112019c001043100c600080e8805f00042a6402d80021b22012c0010215008e00086c080430004588401f80021cfa00dc0010e9100660008752802f00043ad401580021cba008c0010661002e009845f0c9e001420c800b1d761bd2005c0110006058c0288001000a36f40098b110d32053c0028331083200441cf810d1a4a0aec1ec800b0d82013c10c848d14ea023c3ad40138b92158c002845f0025003e002884c801b000419b4005802e136c01080050646059c19284fb09f2006406080030992131c10d800d0076237c06e83470e2e0e0c70e400d802e006400184db0042001419180b109f2006c0c086bf018213ec0b3800d037210ec19284c70992086c0cf800f1be220ec383400f802e003c070801b000613e401080050d7e136c1918167003202c40c080c109f600340dc846503760c942758559017e130c00a401b802e136c0078003004200141918159015a058435f801d038a0bac0d8803d0211005630b814d07b1001600d800301ca000c00b84c9002a003c00d81bb09820c9427d84f909b6008400c80c109d6035c588805105f6086c07483b101c2067c01a899f07861954232801f000a0ba42088559004a00bc73e8022804b03840058a75004a054c07b8c43190e02741e2402580622ef2002c00309f213ec00b8325001e006406b80c10982006c58882fb09b6132410d819f003e005401a81a708ca267c0028051004213ac016802480630c14748402d801600640168a750a6a3b5c3ae402d803214d413e402586ae03840dd80230e2a2c5c73e81410a6a1e92011c6f304a2125c35c86bb0cbe188c1568195173d007e37e8c6a800b005c007801b09820c9427d84f909b60c3c0108019018213ac00184c9000a1ce4588821b0046267c0cf40058376002c6048c1318160a9c35986bb0ba2188c00281951739006e00e8017064a13e40108003001e00946c882b9003617ac01084f9004a003c00b80031b220ae400d81c5064a136c00c80c107ea0ef4040801e804b130400b832509f2136c00c80030992009404985a10afa147c6c887410ff61fe40be858c804b226400584f9004213ac0018a991826302c0cb8b9c80371c9c72b82db1729005e00d802500160084275800309f2))) (q (ReplayFast.packedGroup 3 0xec1364017807a06e2009c0310026092c4c485c902d607c200ac8091032012400d81030f41003e0048003006e001e00381f4801300340078009002a018c00c40158012019c00a400f8012003c00b849110a200643d58103106d005e014801d005a2a8a007c009002e007c0078067005601541f4801d0832005c528808f008d00ae1d28043002e014c004800f00ce007c022804d009e16ec65a839f00810026006802b0ab2013c0258009003a106415c8ada805700343fa83a50fd600b43f38009003a0aa469c8a9a800b00140154039800a00e202ac00510c5014e002805680670014019404f800a0572017c005005d) (q (ReplayFast.packedGroup 2 0x22000c00f0006000408e816300a200440028d25002d00160068009023a004c0138e1f002a0a4401a800b005e00cc0028025004600e42dd812d1926021c6d5400b9c3e00440108031007e002c2aa8d1515ce0c641cf88b5083a07ca005c1630062106420e841f07563454005838915220c64125813b0786) (ReplayFast.packedGroup 0 0x4800f0006000400281010495001611b8001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22363 : (runProg 6 (evenMask 217) (s22363,get4 s22363 0) p22363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u94 (R u86 Z1111 86) 94) 118)
  have u70 := (R u118 (R u94 (R u86 Z1122 86) 94) 118)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5309 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1130,Z6560,Z1130,Z1130⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7483 u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3437⟩,⟨⟨(R u1 Z201 1),(R Z5761 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6765 u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2647,Z7795,Z2647,Z2647⟩,Z3684⟩,⟨⟨Z512,(R Z6063 u70 70),Z512,Z512⟩,⟨(R u38 Z1931 38),(R Z6929 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u49 Z2920 49),(R Z4206 u93 93)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),Z6270,(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u108 Z2177 108),Z7151,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 Z3128 63),(R (R (R Z5004 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5601 u32 32) u96 96),Z35,Z35⟩,⟨Z1235,Z6620,Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R Z7530 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3495⟩,⟨⟨(R u15 Z320 15),Z5864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6802 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2680,Z3758⟩,⟨⟨Z579,(R Z6098 u70 70),Z579,Z579⟩,⟨(R u104 Z2013 104),(R Z6973 u70 70),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2968,(R (R Z4546 u32 32) u96 96)⟩,⟨⟨Z948,(R Z6338 u85 85),Z948,Z948⟩,⟨(R u108 Z2271 108),(R (R Z7206 u82 82) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3248 127),(R (R (R Z5091 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5662 u32 32) u93 93) u96 96) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1324 90),(R Z6715 u70 70),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2535 113),Z7619,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨Z374,(R Z5974 u88 88),Z374,Z374⟩,⟨Z1788,Z6844,Z1788,Z1788⟩,(R u118 (R u113 Z2732 113) 118),Z3828⟩,⟨⟨Z689,Z6155,Z689,Z689⟩,⟨Z2108,(R Z7033 u70 70),Z2108,Z2108⟩,(R u63 Z3025 63),(R Z4774 u100 100)⟩,⟨⟨Z973,(R Z6391 u88 88),Z973,Z973⟩,⟨Z2331,(R Z7256 u82 82),Z2331,Z2331⟩,(R u63 Z3269 63),(R (R Z5153 u78 78) u100 100)⟩⟩,⟨⟨⟨Z150,(R (R Z5734 u32 32) u96 96),Z150,Z150⟩,⟨Z1387,Z6740,Z1387,Z1387⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7684,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3641⟩,⟨⟨(R u65 Z447 65),Z6026,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6884 u70 70) u82 82),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u127 Z2847 127),Z3873⟩,⟨⟨(R u79 Z748 79),(R Z6202 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2145,(R Z7091 u88 88),Z2145,Z2145⟩,(R Z3097 u44 44),(R Z4861 u100 100)⟩,⟨⟨Z989,Z6479,Z989,Z989⟩,⟨(R u38 Z2359 38),(R Z7319 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3355,(R Z5246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5443 u32 32) u93 93) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1177 u85 85) u88 88),Z6578,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7502 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3455⟩,⟨⟨(R u65 Z238 65),(R Z5775 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1471 u30 30),Z6776,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2657,Z7839,Z2657,Z2657⟩,Z3701⟩,⟨⟨(R u15 Z519 15),(R Z6070 u70 70),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R Z6943 u70 70) u85 85),(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R (R u38 Z1947 38) u40 40) u54 54)⟩,(R u49 Z2932 49),(R (R Z4326 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6282,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2187,Z7167,Z2187,Z2187⟩,(R u127 Z3164 127),(R (R (R Z5009 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5605 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1256 u26 26),Z6662,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2515 49),(R Z7538 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3501⟩,⟨⟨(R u79 Z335 79),(R Z5879 u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u38 Z1723 38),Z6812,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2691,Z3762⟩,⟨⟨(R Z590 u44 44),Z6106,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u104 Z2066 104),(R Z6979 u70 70),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R Z2989 u26 26),(R Z4574 u100 100)⟩,⟨⟨Z953,(R Z6355 u88 88),Z953,Z953⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z7214 u82 82) u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u127 Z3253 127),(R (R (R (R Z5127 u32 32) u78 78) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6721 u70 70),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2540 113),Z7646,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5990,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1809,Z6852,Z1809,Z1809⟩,(R u118 (R u86 Z2792 86) 118),Z3847⟩,⟨⟨(R u15 Z727 15),(R Z6170 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2115,(R Z7043 u82 82),Z2115,Z2115⟩,(R u127 Z3050 127),(R (R Z4802 u32 32) u96 96)⟩,⟨⟨Z977,Z6418,Z977,Z977⟩,⟨Z2341,(R Z7268 u82 82),Z2341,Z2341⟩,(R u127 Z3296 127),(R (R Z5186 u78 78) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5739 u32 32) u96 96),Z161,Z161⟩,⟨Z1392,Z6747,Z1392,Z1392⟩,⟨(R u49 Z2598 49),Z7744,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3654⟩,⟨⟨Z455,(R (R Z6034 u70 70) u82 82),Z455,Z455⟩,⟨(R u38 Z1875 38),(R Z6897 u70 70),(R u38 Z1875 38),(R u38 Z1875 38)⟩,Z2855,Z3877⟩,⟨⟨(R u79 Z752 79),(R Z6219 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2155,Z7109,Z2155,Z2155⟩,(R u108 Z3107 108),Z4886⟩,⟨⟨Z1006,Z6534,Z1006,Z1006⟩,⟨(R u38 Z2365 38),Z7359,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3378,(R (R Z5260 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5458 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1189,Z6590,Z1189,Z1189⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7508 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3462⟩,⟨⟨(R Z268 u22 22),Z5824,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6784 u85 85),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2666,Z3710⟩,⟨⟨(R u79 Z550 79),(R Z6079 u70 70),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z2001 u40 40),(R (R Z6951 u70 70) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2947 113),(R (R (R Z4515 u32 32) u96 96) u100 100)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6310 u85 85),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u108 Z2217 108),(R Z7176 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R Z3201 u30 30) u54 54),(R (R Z5035 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5615 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1265 90),Z6690,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2526 113),(R Z7553 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3525⟩,⟨⟨(R u79 Z344 79),Z5938,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6820,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2698 u100 100),Z3774⟩,⟨⟨(R u15 Z630 15),Z6130,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6998 u70 70),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R u90 Z3001 90),(R Z4744 u76 76)⟩,⟨⟨Z964,(R Z6367 u88 88),Z964,Z964⟩,⟨Z2295,(R Z7234 u82 82),Z2295,Z2295⟩,(R u127 Z3259 127),(R (R (R Z5142 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5716 u32 32) u96 96) u100 100) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R Z6727 u70 70),Z1356,Z1356⟩,⟨(R u49 Z2545 49),Z7654,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3595⟩,⟨⟨(R u1 Z414 1),Z6006,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1814 u100 100),Z6860,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z2814 63),Z3858⟩,⟨⟨(R u15 Z739 15),(R (R Z6179 u82 82) u88 88),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2133,(R Z7052 u82 82),Z2133,Z2133⟩,(R u127 Z3061 127),(R (R (R Z4838 u32 32) u93 93) u96 96)⟩,⟨⟨Z981,Z6454,Z981,Z981⟩,⟨Z2345,(R Z7282 u82 82),Z2345,Z2345⟩,Z3318,(R (R Z5192 u78 78) u126 126)⟩⟩,⟨⟨⟨Z173,(R (R Z5745 u32 32) u96 96),Z173,Z173⟩,⟨Z1403,(R Z6752 u82 82),Z1403,Z1403⟩,⟨(R u113 Z2623 113),Z7758,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3665⟩,⟨⟨Z472,(R (R Z6042 u70 70) u85 85),Z472,Z472⟩,⟨Z1912,(R (R Z6905 u70 70) u82 82),Z1912,Z1912⟩,(R Z2884 u40 40),Z3881⟩,⟨⟨Z758,(R Z6230 u82 82),Z758,Z758⟩,⟨(R u108 Z2164 108),Z7128,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u108 Z3113 108),(R Z4924 u76 76)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6540,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2375,(R (R Z7403 u85 85) u88 88),Z2375,Z2375⟩,Z3413,(R (R Z5264 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5463 u32 32) u96 96) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6614,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7523 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3488⟩,⟨⟨(R u15 Z308 15),(R Z5849 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6794 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2671,Z3722⟩,⟨⟨(R u79 Z557 79),(R Z6088 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z2006 104),(R (R Z6958 u70 70) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2956 113),(R (R Z4538 u32 32) u96 96)⟩,⟨⟨Z917,(R Z6319 u85 85),Z917,Z917⟩,⟨(R u108 Z2224 108),(R Z7185 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3238 63),(R Z5069 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5656 u32 32) u93 93) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1317 90),Z6706,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2530 113),(R Z7565 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3553⟩,⟨⟨Z356,Z5958,Z356,Z356⟩,⟨Z1770,Z6826,Z1770,Z1770⟩,(R u49 Z2718 49),Z3799⟩,⟨⟨(R u79 Z659 79),Z6138,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2083,(R Z7013 u70 70),Z2083,Z2083⟩,(R Z3012 u126 126),Z4769⟩,⟨⟨Z969,(R Z6386 u88 88),Z969,Z969⟩,⟨Z2327,(R Z7249 u82 82),Z2327,Z2327⟩,Z3264,(R (R (R Z5146 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5729 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,Z6735,Z1375,Z1375⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7663,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3632⟩,⟨⟨(R u65 Z437 65),Z6015,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1828,Z6873,Z1828,Z1828⟩,(R u127 Z2837 127),Z3863⟩,⟨⟨(R u79 Z744 79),(R Z6194 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2141,(R Z7083 u88 88),Z2141,Z2141⟩,Z3071,(R (R Z4855 u32 32) u96 96)⟩,⟨⟨Z985,Z6462,Z985,Z985⟩,⟨Z2351,(R Z7307 u88 88),Z2351,Z2351⟩,Z3324,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z5749 u32 32) u96 96) u126 126),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1422 90),(R Z6758 u82 82),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2634 113),Z7772,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3675⟩,⟨⟨(R Z485 u26 26),(R Z6050 u70 70),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1920 u102 102),(R (R Z6913 u70 70) u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u118 (R u104 Z2897 104) 118),(R (R Z4008 u32 32) u96 96)⟩,⟨⟨(R u15 Z763 15),Z6246,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2173 108),Z7136,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u108 Z3117 108),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨Z1038,Z6555,Z1038,Z1038⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z7444 u85 85),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3432,(R Z5273 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5311 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1132,Z6566,Z1132,Z1132⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7491 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩,⟨⟨(R u1 Z207 1),(R Z5762 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1464,Z6767,Z1464,Z1464⟩,⟨Z2653,Z7812,Z2653,Z2653⟩,Z3686⟩,⟨⟨(R u15 Z513 15),(R Z6064 u70 70),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u38 Z1933 38),(R (R (R Z6932 u70 70) u85 85) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u49 Z2921 49),(R (R Z4210 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6278,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2178 108),Z7159,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3137 63),(R (R (R Z5005 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5602 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1247,Z6627,Z1247,Z1247⟩,⟨(R u49 Z2510 49),(R Z7531 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3496⟩,⟨⟨(R u79 Z328 79),(R Z5865 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6803 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2682,Z3759⟩,⟨⟨Z586,(R Z6099 u70 70),Z586,Z586⟩,⟨Z2029,(R Z6974 u70 70),Z2029,Z2029⟩,Z2977,(R (R (R Z4550 u32 32) u96 96) u126 126)⟩,⟨⟨Z950,(R Z6347 u85 85),Z950,Z950⟩,⟨(R u108 Z2274 108),(R (R Z7207 u82 82) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3249 127),(R (R Z5092 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5665 u93 93) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z6716 u70 70) u85 85),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2536 113),Z7627,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R Z375 u40 40),(R Z5975 u88 88),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1789,Z6845,Z1789,Z1789⟩,(R u113 Z2738 113),Z3829⟩,⟨⟨(R Z692 u30 30),Z6156,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2110,(R Z7035 u70 70),Z2110,Z2110⟩,(R u63 Z3037 63),Z4780⟩,⟨⟨Z974,(R Z6398 u88 88),Z974,Z974⟩,⟨Z2338,(R Z7259 u82 82),Z2338,Z2338⟩,(R u63 Z3270 63),(R Z5174 u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5735 u32 32) u96 96),Z158,Z158⟩,⟨Z1388,Z6742,Z1388,Z1388⟩,⟨(R u113 Z2575 113),Z7735,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3642⟩,⟨⟨(R u65 Z449 65),Z6027,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1871,(R (R Z6887 u70 70) u88 88),Z1871,Z1871⟩,(R u127 Z2849 127),Z3874⟩,⟨⟨(R u79 Z749 79),(R Z6203 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2146,(R Z7092 u88 88),Z2146,Z2146⟩,(R u108 Z3100 108),(R Z4864 u100 100)⟩,⟨⟨Z990,Z6482,Z990,Z990⟩,⟨(R u38 Z2362 38),Z7328,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3357,(R (R (R Z5247 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1179 u85 85) u88 88),Z6586,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7503 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3456⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z5779 u100 100),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1553,Z6778,Z1553,Z1553⟩,⟨Z2661,Z7841,Z2661,Z2661⟩,Z3703⟩,⟨⟨(R u15 Z525 15),(R Z6071 u70 70),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R Z6947 u70 70) u88 88),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,(R u113 Z2940 113),(R (R Z4328 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6290,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,Z7169,Z2189,Z2189⟩,(R (R Z3175 u93 93) u126 126),(R (R (R Z5010 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5606 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1259 u26 26),Z6663,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2518 49),(R Z7542 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨(R u79 Z340 79),Z5891,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u38 Z1725 38),Z6814,(R u38 Z1725 38),(R u38 Z1725 38)⟩,(R Z2694 u100 100),Z3763⟩,⟨⟨Z618,(R Z6114 u88 88),Z618,Z618⟩,⟨(R u104 Z2076 104),(R Z6981 u70 70),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R Z2990 u26 26),(R Z4578 u100 100)⟩,⟨⟨Z960,(R Z6362 u88 88),Z960,Z960⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7228 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3254 127),(R (R (R (R Z5138 u32 32) u78 78) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z6722 u70 70),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2541,Z7648,Z2541,Z2541⟩,Z3591⟩,⟨⟨Z406,Z5991,Z406,Z406⟩,⟨Z1810,Z6855,Z1810,Z1810⟩,(R (R u118 (R Z2800 u102 102) 118) u126 126),Z3848⟩,⟨⟨(R u15 Z730 15),(R (R Z6174 u82 82) u85 85),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2116,(R Z7047 u82 82),Z2116,Z2116⟩,(R u127 Z3051 127),Z4807⟩,⟨⟨Z978,Z6426,Z978,Z978⟩,⟨Z2342,(R Z7269 u82 82),Z2342,Z2342⟩,(R u127 Z3298 127),(R Z5188 u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z5740 u32 32) u96 96),Z162,Z162⟩,⟨Z1393,(R Z6748 u82 82),Z1393,Z1393⟩,⟨(R u49 Z2610 49),Z7745,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3656⟩,⟨⟨Z459,(R (R Z6035 u70 70) u82 82),Z459,Z459⟩,⟨(R u38 Z1879 38),(R Z6900 u70 70),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2859,Z3878⟩,⟨⟨(R u79 Z754 79),(R Z6220 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2156,Z7110,Z2156,Z2156⟩,(R u108 Z3109 108),Z4887⟩,⟨⟨Z1016,Z6535,Z1016,Z1016⟩,⟨(R u38 Z2366 38),Z7371,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3395,(R (R Z5261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5460 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1192,Z6598,Z1192,Z1192⟩,⟨(R Z2477 u44 44),(R Z7509 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3463⟩,⟨⟨Z300,Z5828,Z300,Z300⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6789 u85 85),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2667,Z3716⟩,⟨⟨(R u79 Z551 79),(R Z6085 u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2002 u40 40),(R (R Z6953 u70 70) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2952 113),(R (R (R Z4516 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z887 u22 22),(R Z6311 u85 85),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u108 Z2218 108),(R Z7178 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R (R Z3203 u30 30) u54 54),(R (R Z5046 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5643,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1277,Z6691,Z1277,Z1277⟩,⟨(R u113 Z2527 113),(R Z7556 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R u79 Z346 79),Z5943,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6821,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2699 u100 100),Z3793⟩,⟨⟨(R u15 Z633 15),Z6131,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7005 u70 70),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u90 Z3006 90),(R Z4747 u76 76)⟩,⟨⟨Z965,(R Z6370 u88 88),Z965,Z965⟩,⟨Z2300,(R Z7235 u82 82),Z2300,Z2300⟩,(R u127 Z3260 127),(R (R (R Z5143 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5725 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,(R Z6728 u70 70),Z1364,Z1364⟩,⟨(R u49 Z2549 49),Z7656,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3596⟩,⟨⟨(R u1 Z415 1),Z6007,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1815 u100 100),Z6862,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z2815 63),Z3860⟩,⟨⟨(R u15 Z741 15),(R Z6182 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2134,(R Z7054 u88 88),Z2134,Z2134⟩,(R u127 Z3062 127),(R (R (R Z4849 u32 32) u96 96) u100 100)⟩,⟨⟨Z982,Z6455,Z982,Z982⟩,⟨Z2347,(R Z7287 u82 82),Z2347,Z2347⟩,Z3319,(R (R Z5211 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5746 u32 32) u96 96) u126 126),Z179,Z179⟩,⟨Z1404,(R Z6754 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2624 113),Z7763,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3670⟩,⟨⟨(R Z482 u26 26),(R (R Z6043 u70 70) u85 85),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1913,(R (R Z6907 u70 70) u82 82),Z1913,Z1913⟩,(R u118 Z2886 118),Z3882⟩,⟨⟨(R u15 Z759 15),(R Z6231 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2165 108),Z7131,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u108 Z3114 108),(R (R (R Z4926 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z1021 u88 88),Z6546,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2397 u78 78) u126 126),(R (R Z7407 u85 85) u88 88),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,Z3417,(R (R Z5265 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5466 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1205 u22 22),Z6615,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u104 Z2494 104),(R Z7525 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3489⟩,⟨⟨(R u15 Z309 15),Z5853,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6796 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2672,Z3735⟩,⟨⟨(R Z562 u76 76),(R Z6090 u70 70),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 Z2007 104),(R Z6967 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2958 113),(R (R Z4540 u32 32) u96 96)⟩,⟨⟨Z939,(R Z6327 u85 85),Z939,Z939⟩,⟨(R u108 Z2225 108),(R (R Z7202 u82 82) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3239 63),(R Z5070 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5659 u32 32) u93 93) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1318 90),Z6707,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2531 113),Z7568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3559⟩,⟨⟨Z359,(R Z5962 u82 82),Z359,Z359⟩,⟨Z1785,Z6828,Z1785,Z1785⟩,(R u49 Z2719 49),Z3800⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z6139,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2104,(R Z7023 u70 70),Z2104,Z2104⟩,(R u63 Z3019 63),Z4771⟩,⟨⟨Z970,(R Z6387 u88 88),Z970,Z970⟩,⟨Z2328,(R Z7251 u82 82),Z2328,Z2328⟩,(R u63 Z3265 63),(R (R (R (R Z5147 u32 32) u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5730 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,Z6736,Z1376,Z1376⟩,⟨(R u113 Z2569 113),Z7674,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3633⟩,⟨⟨(R u65 Z440 65),Z6016,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1834,Z6878,Z1834,Z1834⟩,(R u127 Z2840 127),Z3864⟩,⟨⟨(R u79 Z745 79),(R Z6195 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2142,(R Z7085 u88 88),Z2142,Z2142⟩,Z3086,(R (R Z4856 u32 32) u96 96)⟩,⟨⟨Z986,Z6463,Z986,Z986⟩,⟨(R u38 Z2356 38),(R Z7308 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3325,Z5241⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5750 u32 32) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1424 90),(R Z6760 u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2635 113),Z7783,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3680⟩,⟨⟨(R u90 Z495 90),(R Z6054 u70 70),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1922 u102 102),(R (R Z6914 u70 70) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u118 (R u104 Z2899 104) 118),(R Z4122 u78 78)⟩,⟨⟨(R u15 Z765 15),Z6254,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2174 108),Z7141,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3119,(R (R Z4990 u76 76) u126 126)⟩,⟨⟨(R Z1046 u22 22),Z6556,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2401,(R Z7449 u85 85),Z2401,Z2401⟩,Z3433,(R (R Z5276 u100 100) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5312 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1154,Z6567,Z1154,Z1154⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7495 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3452⟩,⟨⟨(R u1 Z213 1),(R Z5766 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1468 u30 30),Z6769,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2655,Z7814,Z2655,Z2655⟩,Z3688⟩,⟨⟨(R u15 Z517 15),(R Z6066 u70 70),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u38 Z1942 38),(R (R Z6937 u70 70) u85 85),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u49 Z2927 49),Z4238⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6279,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2179,Z7160,Z2179,Z2179⟩,(R u63 Z3140 63),(R (R (R Z5006 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5603 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1248,Z6659,Z1248,Z1248⟩,⟨(R u49 Z2511 49),(R Z7535 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3498⟩,⟨⟨(R u79 Z331 79),(R Z5871 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6805 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2684,Z3760⟩,⟨⟨(R Z587 u44 44),(R Z6102 u82 82),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u104 Z2064 104),(R Z6976 u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2987 u26 26),(R (R (R Z4551 u32 32) u96 96) u126 126)⟩,⟨⟨Z951,(R Z6350 u88 88),Z951,Z951⟩,⟨(R u108 Z2280 108),(R (R Z7211 u82 82) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3250 127),(R (R (R Z5116 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z6717 u70 70) u88 88),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2537 113),Z7643,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩,⟨⟨(R u104 Z386 104),Z5978,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1791,Z6847,Z1791,Z1791⟩,(R u113 Z2743 113),Z3830⟩,⟨⟨(R Z694 u30 30),Z6158,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2112,(R (R Z7039 u82 82) u88 88),Z2112,Z2112⟩,(R u127 Z3045 127),Z4782⟩,⟨⟨Z975,(R Z6399 u88 88),Z975,Z975⟩,⟨Z2339,(R Z7261 u82 82),Z2339,Z2339⟩,(R u63 Z3272 63),(R (R Z5177 u78 78) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z5736 u32 32) u96 96),Z159,Z159⟩,⟨Z1389,Z6744,Z1389,Z1389⟩,⟨Z2594,Z7737,Z2594,Z2594⟩,Z3649⟩,⟨⟨(R u65 Z450 65),(R Z6030 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u38 Z1873 38),(R Z6889 u70 70),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z2850 127),Z3875⟩,⟨⟨(R u79 Z750 79),(R Z6210 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2153,(R Z7094 u88 88),Z2153,Z2153⟩,(R u108 Z3105 108),Z4881⟩,⟨⟨Z1004,Z6483,Z1004,Z1004⟩,⟨(R u38 Z2363 38),Z7340,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3359,(R Z5255 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5456 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1180 u88 88),Z6587,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2454,(R Z7504 u88 88),Z2454,Z2454⟩,Z3458⟩,⟨⟨(R u38 Z256 38),Z5819,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6779 u85 85) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2664,Z7850,Z2664,Z2664⟩,Z3704⟩,⟨⟨(R u15 Z530 15),(R Z6072 u70 70),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R Z6949 u70 70) u88 88),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,(R u113 Z2943 113),(R (R (R Z4470 u32 32) u93 93) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6291,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2212 u44 44),Z7171,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3198 u54 54),(R (R (R (R Z5011 u32 32) u76 76) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5607 u32 32) u96 96) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1260 u26 26),Z6670,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2524 49),(R Z7543 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R u79 Z341 79),(R Z5899 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1736,Z6817,Z1736,Z1736⟩,(R Z2696 u100 100),Z3764⟩,⟨⟨(R u15 Z621 15),(R Z6115 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6992 u70 70),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,(R Z2991 u26 26),(R Z4734 u76 76)⟩,⟨⟨Z961,(R Z6363 u88 88),Z961,Z961⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7229 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3256 127),(R (R (R Z5140 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,(R Z6723 u70 70),Z1341,Z1341⟩,⟨(R u49 Z2543 49),Z7649,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3593⟩,⟨⟨(R u1 Z408 1),Z5994,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1812 u100 100),Z6857,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2806,Z3849⟩,⟨⟨(R u15 Z734 15),(R (R Z6175 u82 82) u85 85),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2130,(R Z7049 u82 82),Z2130,Z2130⟩,(R u127 Z3056 127),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z979,Z6436,Z979,Z979⟩,⟨Z2343,(R Z7279 u82 82),Z2343,Z2343⟩,(R (R Z3316 u96 96) u126 126),(R (R Z5189 u78 78) u126 126)⟩⟩,⟨⟨⟨Z164,(R (R Z5741 u32 32) u96 96),Z164,Z164⟩,⟨Z1394,(R (R Z6749 u82 82) u85 85),Z1394,Z1394⟩,⟨(R u113 Z2621 113),Z7755,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3658⟩,⟨⟨Z460,(R Z6038 u70 70),Z460,Z460⟩,⟨Z1897,(R (R Z6901 u70 70) u82 82),Z1897,Z1897⟩,(R (R Z2880 u40 40) u54 54),Z3879⟩,⟨⟨(R u79 Z755 79),(R Z6222 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2158 u44 44),Z7114,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u108 Z3111 108),Z4890⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6538,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2367,Z7374,Z2367,Z2367⟩,Z3397,(R (R Z5262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5461 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z6599,Z1201,Z1201⟩,⟨(R Z2478 u40 40),(R Z7511 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3465⟩,⟨⟨(R u15 Z302 15),Z5843,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6790 u85 85),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2669,Z3719⟩,⟨⟨(R u79 Z555 79),(R Z6086 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2003,(R (R Z6955 u70 70) u88 88),Z2003,Z2003⟩,(R u113 Z2953 113),(R (R Z4524 u32 32) u96 96)⟩,⟨⟨(R Z888 u26 26),(R Z6315 u85 85),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u108 Z2219 108),(R Z7180 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3233 63),(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5649 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1287 u93 93),Z6699,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2528 113),(R Z7561 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3542⟩,⟨⟨Z349,(R Z5954 u70 70),Z349,Z349⟩,⟨(R Z1762 u100 100),Z6823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2700,Z3794⟩,⟨⟨(R u15 Z634 15),Z6132,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7006 u70 70),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u90 Z3007 90),(R Z4751 u78 78)⟩,⟨⟨Z966,(R Z6371 u88 88),Z966,Z966⟩,⟨Z2319,(R Z7237 u82 82),Z2319,Z2319⟩,(R u127 Z3261 127),(R (R (R Z5144 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5726 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,(R Z6731 u82 82),Z1366,Z1366⟩,⟨(R u49 Z2550 49),Z7657,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3613⟩,⟨⟨(R u1 Z426 1),Z6013,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1821,Z6870,Z1821,Z1821⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨(R u79 Z742 79),(R Z6186 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2135,Z7067,Z2135,Z2135⟩,(R u127 Z3063 127),(R (R Z4852 u32 32) u96 96)⟩,⟨⟨Z983,Z6458,Z983,Z983⟩,⟨Z2348,(R Z7289 u82 82),Z2348,Z2348⟩,Z3320,Z5214⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5747 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1414,(R Z6755 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2632 113),Z7765,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3672⟩,⟨⟨(R Z483 u26 26),(R (R Z6046 u70 70) u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1918 u102 102),(R (R Z6909 u70 70) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u118 (R u104 Z2888 104) 118),Z3885⟩,⟨⟨(R u15 Z760 15),(R Z6238 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2166 108),Z7133,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3115,(R (R (R Z4955 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z6547,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R Z7408 u85 85) u88 88),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3418,(R (R Z5266 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5587 u32 32) u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1206 u22 22) u32 32),Z6616,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7527 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3491⟩,⟨⟨(R u15 Z314 15),Z5857,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6797 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2673,Z3739⟩,⟨⟨Z568,(R Z6091 u70 70),Z568,Z568⟩,⟨(R u104 Z2009 104),(R Z6968 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2961,(R (R Z4542 u32 32) u96 96)⟩,⟨⟨Z940,(R Z6335 u85 85),Z940,Z940⟩,⟨Z2241,(R (R Z7203 u82 82) u88 88),Z2241,Z2241⟩,(R u63 Z3244 63),(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R (R Z5660 u32 32) u93 93) u96 96),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6713 u70 70),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2533 113),Z7594,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3560⟩,⟨⟨Z365,Z5966,Z365,Z365⟩,⟨Z1786,Z6840,Z1786,Z1786⟩,(R u118 (R u113 Z2727 113) 118),Z3823⟩,⟨⟨Z676,Z6140,Z676,Z676⟩,⟨Z2105,(R Z7024 u70 70),Z2105,Z2105⟩,(R u63 Z3023 63),(R Z4772 u93 93)⟩,⟨⟨Z971,(R Z6388 u88 88),Z971,Z971⟩,⟨Z2329,(R Z7253 u82 82),Z2329,Z2329⟩,(R u63 Z3266 63),(R (R Z5149 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5731 u32 32) u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,Z6738,Z1381,Z1381⟩,⟨(R u113 Z2570 113),Z7677,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3637⟩,⟨⟨(R u65 Z441 65),Z6018,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6880,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u127 Z2841 127),Z3866⟩,⟨⟨(R u79 Z746 79),(R Z6198 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2143,(R Z7086 u88 88),Z2143,Z2143⟩,(R Z3094 u44 44),(R (R Z4857 u32 32) u96 96)⟩,⟨⟨Z987,Z6470,Z987,Z987⟩,⟨(R u38 Z2357 38),(R Z7310 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3335,Z5243⟩⟩,⟨⟨⟨Z194,(R (R (R Z5751 u32 32) u96 96) u126 126),Z194,Z194⟩,⟨Z1429,(R Z6761 u82 82),Z1429,Z1429⟩,⟨(R u113 Z2636 113),Z7791,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3682⟩,⟨⟨(R u90 Z505 90),(R Z6055 u70 70),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1923,(R (R Z6916 u70 70) u82 82),Z1923,Z1923⟩,Z2912,(R (R (R Z4146 u32 32) u78 78) u96 96)⟩,⟨⟨(R u15 Z767 15),Z6255,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2175 108),Z7142,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3124,(R (R (R (R Z4991 u32 32) u76 76) u93 93) u96 96)⟩,⟨⟨(R Z1048 u22 22),Z6558,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7450 u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3434,(R Z5297 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5432 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1176 u85 85) u88 88),Z6570,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7498 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩,⟨⟨(R u65 Z233 65),(R Z5770 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1470 u30 30),Z6775,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2656,Z7837,Z2656,Z2656⟩,Z3697⟩,⟨⟨(R u15 Z518 15),(R Z6067 u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R Z6942 u70 70) u85 85),(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,(R u49 Z2929 49),(R Z4250 u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6280,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2182,Z7162,Z2182,Z2182⟩,(R u127 Z3162 127),(R (R (R Z5008 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5604 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z6660,Z1254,Z1254⟩,⟨(R u49 Z2514 49),(R Z7536 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u79 Z334 79),(R Z5872 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1712,Z6808,Z1712,Z1712⟩,Z2688,Z3761⟩,⟨⟨(R Z588 u44 44),(R Z6103 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 Z2065 104),(R Z6978 u70 70),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R Z2988 u26 26),(R (R (R Z4552 u32 32) u96 96) u126 126)⟩,⟨⟨Z952,(R Z6354 u88 88),Z952,Z952⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z7212 u82 82) u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u127 Z3252 127),(R Z5123 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1330 90),(R Z6719 u70 70),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2538 113),Z7644,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3585⟩,⟨⟨(R u104 Z397 104),Z5982,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1808,Z6848,Z1808,Z1808⟩,(R u118 (R u86 Z2783 86) 118),Z3831⟩,⟨⟨(R Z695 u30 30),Z6166,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2113,(R Z7041 u82 82),Z2113,Z2113⟩,(R u127 Z3049 127),(R Z4783 u126 126)⟩,⟨⟨Z976,Z6414,Z976,Z976⟩,⟨Z2340,(R Z7262 u82 82),Z2340,Z2340⟩,(R u127 Z3295 127),(R Z5183 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5737 u32 32) u96 96) u126 126),Z160,Z160⟩,⟨Z1390,Z6745,Z1390,Z1390⟩,⟨(R u49 Z2597 49),Z7740,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3651⟩,⟨⟨(R u65 Z452 65),(R Z6031 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u38 Z1874 38),(R Z6891 u70 70),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z2852 127),Z3876⟩,⟨⟨(R u79 Z751 79),(R Z6218 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2154,Z7108,Z2154,Z2154⟩,Z3106,Z4885⟩,⟨⟨Z1005,Z6490,Z1005,Z1005⟩,⟨Z2364,Z7358,Z2364,Z2364⟩,Z3375,(R (R (R Z5258 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5457 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1188,Z6588,Z1188,Z1188⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7506 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3460⟩,⟨⟨(R u38 Z262 38),Z5821,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6783 u85 85),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2665,Z3706⟩,⟨⟨(R u15 Z531 15),(R Z6078 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1977,(R (R Z6950 u70 70) u88 88),Z1977,Z1977⟩,(R u113 Z2946 113),(R (R (R Z4472 u32 32) u93 93) u96 96)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z6294 u85 85) u88 88),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2214 u44 44),(R (R Z7174 u82 82) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3200 u30 30),(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5611 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1264 90),Z6671,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2525 113),(R Z7545 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3519⟩,⟨⟨(R u79 Z343 79),Z5907,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6819,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z2697 u100 100),Z3765⟩,⟨⟨(R u15 Z622 15),Z6122,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6997 u70 70),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,(R u90 Z2995 90),(R (R (R Z4740 u32 32) u76 76) u96 96)⟩,⟨⟨Z963,(R Z6366 u88 88),Z963,Z963⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7232 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u127 Z3257 127),(R (R (R Z5141 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,(R Z6725 u70 70),Z1343,Z1343⟩,⟨(R u49 Z2544 49),Z7651,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3594⟩,⟨⟨(R u1 Z411 1),Z5998,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1813 u100 100),Z6859,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z2808 63),Z3854⟩,⟨⟨(R u15 Z735 15),(R (R Z6178 u82 82) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2131,(R Z7050 u82 82),Z2131,Z2131⟩,(R u127 Z3057 127),Z4831⟩,⟨⟨Z980,Z6438,Z980,Z980⟩,⟨Z2344,(R Z7280 u82 82),Z2344,Z2344⟩,Z3317,(R Z5190 u78 78)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5742 u32 32) u96 96) u126 126),Z165,Z165⟩,⟨Z1402,(R (R Z6750 u82 82) u88 88),Z1402,Z1402⟩,⟨(R u113 Z2622 113),Z7756,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3661⟩,⟨⟨Z470,(R Z6039 u70 70),Z470,Z470⟩,⟨Z1911,(R (R (R Z6903 u70 70) u82 82) u88 88),Z1911,Z1911⟩,(R (R Z2883 u40 40) u54 54),Z3880⟩,⟨⟨(R u79 Z757 79),(R Z6223 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z2163 108),Z7115,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3112,(R (R (R (R Z4910 u32 32) u76 76) u78 78) u96 96)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z6539,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2368 38),Z7392,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3412,(R (R Z5263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5462 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6607,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7522 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3467⟩,⟨⟨(R u15 Z305 15),Z5847,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6792 u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2670,Z3721⟩,⟨⟨(R u79 Z556 79),(R Z6087 u70 70),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z2004 104),(R (R Z6956 u70 70) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u113 Z2955 113),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6318 u85 85),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u108 Z2223 108),(R Z7184 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3235 63),(R (R (R Z5062 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5653 u32 32) u93 93) u96 96) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6700,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2529 113),(R Z7563 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3547⟩,⟨⟨Z353,(R Z5955 u70 70),Z353,Z353⟩,⟨Z1765,Z6825,Z1765,Z1765⟩,(R u49 Z2713 49),Z3797⟩,⟨⟨(R u79 Z657 79),Z6134,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z7012 u70 70),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,(R u90 Z3011 90),(R (R (R Z4757 u32 32) u78 78) u96 96)⟩,⟨⟨Z967,(R Z6378 u88 88),Z967,Z967⟩,⟨Z2326,(R Z7248 u82 82),Z2326,Z2326⟩,(R u127 Z3263 127),(R (R (R Z5145 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5728 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R Z6734 u88 88),Z1369,Z1369⟩,⟨(R u49 Z2551 49),Z7659,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),Z6014,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1822,Z6871,Z1822,Z1822⟩,(R u127 Z2834 127),Z3862⟩,⟨⟨(R u79 Z743 79),(R Z6187 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2136,(R Z7081 u85 85),Z2136,Z2136⟩,Z3068,(R (R Z4853 u32 32) u96 96)⟩,⟨⟨Z984,Z6459,Z984,Z984⟩,⟨(R u38 Z2350 38),(R Z7291 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3323,(R Z5221 u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5748 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6756 u82 82),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u113 Z2633 113),Z7767,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3674⟩,⟨⟨(R Z484 u26 26),(R (R Z6047 u70 70) u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1919 u102 102),(R (R Z6911 u70 70) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u118 Z2896 118),(R (R Z4006 u32 32) u96 96)⟩,⟨⟨(R u15 Z762 15),Z6242,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2167,Z7134,Z2167,Z2167⟩,(R u108 Z3116 108),(R (R (R Z4980 u32 32) u76 76) u96 96)⟩,⟨⟨Z1037,Z6554,Z1037,Z1037⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z7424 u85 85),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3420,(R (R (R Z5267 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6619,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7528 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3493⟩,⟨⟨(R u15 Z317 15),Z5858,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6798 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2678,Z3756⟩,⟨⟨Z573,(R Z6092 u70 70),Z573,Z573⟩,⟨(R u104 Z2010 104),(R Z6972 u70 70),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2965,(R (R Z4544 u32 32) u96 96)⟩,⟨⟨Z941,(R Z6336 u85 85),Z941,Z941⟩,⟨(R u108 Z2269 108),(R (R Z7205 u82 82) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3247 63),(R (R Z5072 u78 78) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5661 u32 32) u93 93) u96 96),Z88,Z88⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z6714 u70 70) u82 82),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2534 113),Z7601,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨Z370,(R Z5970 u85 85),Z370,Z370⟩,⟨Z1787,Z6842,Z1787,Z1787⟩,(R u118 (R u113 Z2731 113) 118),Z3826⟩,⟨⟨Z682,Z6146,Z682,Z682⟩,⟨Z2107,(R Z7031 u70 70),Z2107,Z2107⟩,(R u63 Z3024 63),(R (R Z4773 u32 32) u96 96)⟩,⟨⟨Z972,(R Z6390 u88 88),Z972,Z972⟩,⟨Z2330,(R Z7254 u82 82),Z2330,Z2330⟩,(R u63 Z3267 63),(R (R Z5150 u78 78) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5732 u32 32) u96 96),Z141,Z141⟩,⟨Z1382,Z6739,Z1382,Z1382⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7682,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3639⟩,⟨⟨(R u65 Z446 65),Z6025,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6882,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u127 Z2846 127),Z3868⟩,⟨⟨(R u79 Z747 79),(R Z6199 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2144,(R Z7089 u88 88),Z2144,Z2144⟩,(R Z3096 u44 44),(R (R (R Z4858 u32 32) u96 96) u126 126)⟩,⟨⟨Z988,Z6478,Z988,Z988⟩,⟨Z2358,(R Z7317 u88 88),Z2358,Z2358⟩,Z3352,Z5245⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5752 u32 32) u96 96) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1435 90),(R Z6763 u82 82),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2645,Z7793,Z2645,Z2645⟩,Z3683⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z6062 u70 70),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u38 Z1929 38),(R (R Z6918 u70 70) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u49 Z2917 49),(R (R (R Z4148 u32 32) u78 78) u96 96)⟩,⟨⟨(R u79 Z793 79),Z6262,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2176 108),Z7144,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 Z3127 63),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100)⟩,⟨⟨Z1129,Z6559,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7458 u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3436,Z5307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22363 ok22363)
