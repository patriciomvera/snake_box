import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s24311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532842246168) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 1008923970718318656) (lf 12282290311) (lf 12282290311)) (node (lf 2007261) (lf 1004418178912763974) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515448) (lf 9002857882564526833714) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9597722763) (lf 1135026963804553306) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 122605478772744) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 1044916484389896200) (lf 139103322218715) (lf 139103322218715)) (lf 2105595)) (node (node (lf 10537312389) (lf 8264961083723387158552) (lf 10537312389) (lf 10537312389)) (node (lf 68723570745373) (lf 1004396185324437524) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008067021611204) (lf 6789167508031340363788) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3490079)) (node (node (lf 103914386186381) (lf 109955995140140) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 891817741525762098) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 8560117993903508357140) (lf 7449731119) (lf 7449731119)) (lf 3178845))) (node (node (node (lf 1204363) (lf 109964249595948) (lf 1204363) (lf 1204363)) (node (lf 4094009387) (lf 9298140907827865796680) (lf 4094009387) (lf 4094009387)) (node (lf 16577650887) (lf 1062960569982378058) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 7453367412465659838520) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771370446980) (lf 10469212176) (lf 85771370446980) (lf 85771370446980)) (node (lf 8120639543) (lf 111063492804616) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 1044932977064558600) (lf 1827035) (lf 1827035)) (lf 2105473)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 990873288258060308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 8560117989505461846028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479)) (node (node (lf 8117414157133615939724) (lf 1008926169741606956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314800843) (lf 1004411580903374904) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 8560280123490093989908) (lf 7852679219) (lf 7852679219)) (lf 3178857))) (node (node (node (lf 565253) (lf 1135009371618508858) (lf 565253) (lf 565253)) (node (lf 3959840787) (lf 138553498501216) (lf 3959840787) (lf 3959840787)) (node (lf 2040009) (lf 1044957723861254236) (lf 2040009) (lf 2040009)) (node (lf 68727329366077) (lf 8560280145480326545468) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9346855575561) (lf 123151745286160) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665754) (lf 1004384090159480844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13060808272824844976194) (lf 990899676335603720) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3227907)) (node (node (lf 1269787) (lf 981870486713892892) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1004406082137194534) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2040041) (lf 8707754992490189996044) (lf 2040041) (lf 2040041)) (lf 3178821)) (node (node (lf 1269911) (lf 12214337590) (lf 1269911) (lf 1269911)) (node (lf 999912930287337614) (lf 1004418178241675324) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131123) (lf 8707745999584586399782) (lf 8121131123) (lf 8121131123)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (node (lf 7852154901) (lf 105013293342740) (lf 7852154901) (lf 7852154901)) (node (lf 138003407790235) (lf 846753699786227720) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664395965) (lf 9003074085033454960744) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 981897974504865808) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 1004413776973873164) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 1099008059235991560) (lf 1876069) (lf 1876069)) (lf 3440913)) (node (node (lf 51129237069845) (lf 119857237147676) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393167559) (lf 1004411579963850794) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 6789167512429386874900) (lf 15772246187) (lf 15772246187)) (lf 3293515)) (node (node (lf 6509830169) (lf 113262180548666) (lf 6509830169) (lf 6509830169)) (node (lf 12470404365078690807826) (lf 1004413780731969604) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798679) (lf 9002857878166480322602) (lf 7986798679) (lf 7986798679)) (lf 109964249595920)))) (node (node (node (node (lf 155655) (lf 89620667170844) (lf 155655) (lf 155655)) (node (lf 1908903) (lf 113263120072776) (lf 1908903) (lf 1908903)) (node (lf 2007189) (lf 1044957722384859206) (lf 2007189) (lf 2007189)) (node (lf 16712130805) (lf 9002902918560800620594) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476787339) (lf 1135030262339436640) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669463) (lf 105015306240008) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 846767993437601800) (lf 139103053766813) (lf 139103053766813)) (lf 2105535)) (node (node (lf 1677910023) (lf 10201071640) (lf 1677910023) (lf 1677910023)) (node (lf 138551150198940) (lf 860288693830090772) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 8117333081340843999244) (lf 7047274567) (lf 7047274567)) (lf 3227941)) (node (node (lf 103914654638229) (lf 138546787123244) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047028745) (lf 1004418177570586674) (lf 7047028745) (lf 7047028745)) (node (lf 16040943823) (lf 7305757411287486660628) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 1597587) (lf 136350381572140) (lf 1597587) (lf 1597587)) (node (lf 4094009357) (lf 119860592590926) (lf 4094009357) (lf 4094009357)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707854095871248138296) (lf 16980599003) (lf 16980599003))) (node (node (lf 10470137988) (lf 4295327760) (lf 10470137988) (lf 10470137988)) (node (lf 4362543129) (lf 120952655151112) (lf 4362543129) (lf 4362543129)) (node (lf 8657838173) (lf 909828284765110280) (lf 8657838173) (lf 8657838173)) (lf 8658034753)) (node (node (lf 10330428900450345598996) (lf 8265069170114444247064) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1597507) (lf 1044957719029415956) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760200) (lf 7305757406889440149516) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424567)) (node (node (lf 270359) (lf 524334) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 1044940129259290680) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 9003074038853966594068) (lf 16577896691) (lf 16577896691)) (lf 3178861))) (node (node (node (lf 107762072780933) (lf 1597504) (lf 107762072780933) (lf 107762072780933)) (node (lf 133603213631667) (lf 9298122896727891165262) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711753881) (lf 1062977068226936936) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658288700) (lf 9003056046445689634876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140957193) (lf 927851479636181008) (lf 1140957193) (lf 1140957193)) (node (lf 138001394393267) (lf 860285394758287372) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 1044943972181000200) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 6107127819) (lf 837755296893321244) (lf 6107127819) (lf 6107127819)) (node (lf 13490495621) (lf 1004418176765280294) (lf 13490495621) (lf 13490495621)) (node (lf 7315742763) (lf 8560235083095773691916) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 1237135) (lf 7896107283534492270646) (lf 1237135) (lf 1237135)) (node (lf 6510207049) (lf 1044938474623066172) (lf 6510207049) (lf 6510207049)) (node (lf 139104933028083) (lf 8117369126630537445418) (lf 139104933028083) (lf 139104933028083)) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852204053) (lf 122608834625599) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 990868890009567240) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124)) (node (node (lf 7748434236364146507923) (lf 1135024762163740688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064438813) (lf 1004423672578670604) (lf 33539064438813) (lf 33539064438813)) (node (lf 860261) (lf 7231790286609372577804) (lf 860261) (lf 860261)) (lf 3326229)) (node (node (lf 33537050976269) (lf 8043708243428550230044) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 1044940128319766570) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441399517284) (lf 6789203541226405904404) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260753)) (node (node (lf 10805813401) (lf 13422362688) (lf 10805813401) (lf 10805813401)) (node (lf 14698602707) (lf 1004423676336767044) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 8560181056392919564330) (lf 16712130743) (lf 16712130743)) (lf 123156241842192)))) (node (node (node (node (lf 1138821) (lf 1116999920441557020) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 136352864600136) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443285653) (lf 1098987168514957382) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283577) (lf 9003056040948131495986) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624500363) (lf 83567178874896) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 105015977410568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 828755793682972680) (lf 16980353181) (lf 16980353181)) (lf 2056383)) (node (node (lf 5838659603) (lf 7896107267041817853976) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 882810540257738772) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 6789203536828359393292) (lf 16577798375) (lf 16577798375)) (lf 3211559)) (node (node (lf 121508719763613) (lf 1135017065582231596) (lf 121508719763613) (lf 121508719763613)) (node (lf 15638012101) (lf 1062954527366152242) (lf 15638012101) (lf 15638012101)) (node (lf 1958121) (lf 8707709960891962720276) (lf 1958121) (lf 1958121)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 100066497396790) (lf 1409359877) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 119861129461846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761433) (lf 1044950569250971730) (lf 1761433) (lf 1761433)) (node (lf 16846250203) (lf 7305793462074738245692) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 123151745122320) (lf 5301739535) (lf 5301739535)) (node (lf 12416639129) (lf 127558314950664) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564941984) (lf 882808885621522440) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050849)) (node (node (lf 101715094462613) (lf 8265123213309972791320) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 1098983322371915796) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 8707709956493916209164) (lf 15638257865) (lf 15638257865)) (lf 3350935)) (node (node (lf 188431) (lf 1135017065582231598) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 1098979471933562936) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 8707628905994274553894) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 138549404860480) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376418857106) (lf 9298167932724164952142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278171) (lf 1099005860212703327) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067180253) (lf 8560280149878373056580) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570207763) (lf 1117002666804314128) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 846753702135431180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1098989367538040840) (lf 1892547) (lf 1892547)) (lf 3227913)) (node (node (lf 12550643867) (lf 900805692213428252) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 1098983323579875366) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 9003001976861882023948) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 8191210140627507527822) (lf 119858981978166) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 184724396556360) (lf 1098983325056270396) (lf 184724396556360) (lf 184724396556360)) (node (lf 16712114405) (lf 7453313361573549899818) (lf 16712114405) (lf 16712114405)) (lf 3539325))) (node (node (node (lf 9740205143287027277828) (lf 963883583041880142) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 958485) (lf 127556167467103) (lf 958485) (lf 958485)) (node (lf 53332555816989) (lf 765693303332175880) (lf 53332555816989) (lf 53332555816989)) (lf 1056887)) (node (node (lf 1946361877) (lf 7600761203478323494936) (lf 1946361877) (lf 1946361877)) (node (lf 4362575901) (lf 1062954524816015372) (lf 4362575901) (lf 4362575901)) (node (lf 958565) (lf 8117234002149041668108) (lf 958565) (lf 958565)) (lf 3490073)) (node (node (lf 85835946946058649289785356) (lf 109955994992684) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466154191170060422) (lf 1098983323848310826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441399468076) (lf 8560090972305744085012) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3195219)) (node (node (lf 1368227) (lf 1135017065582231616) (lf 1368227) (lf 1368227)) (node (lf 1810643) (lf 1062957277017636932) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 8707908131370195288106) (lf 16577781943) (lf 16577781943)) (lf 107212584615960)))) (node (node (node (node (lf 1138823) (lf 107214597963820) (lf 1138823) (lf 1138823)) (node (lf 128655344099490) (lf 8043744296414825070664) (lf 128655344099490) (lf 128655344099490)) (node (lf 12618104422856248672278) (lf 1004423676739420234) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 8117414170323392626744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887580933094851559428) (lf 1008889885857349648) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 122608700391432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1044928579017981960) (lf 778331) (lf 778331)) (lf 1958111)) (node (node (lf 12282159251) (lf 9298059816646293913624) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 1004411578487455764) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 9002812825677532119052) (lf 16040911015) (lf 16040911015)) (lf 3375405)) (node (node (lf 121508719730829) (lf 15033172012) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175256455500754599946) (lf 1099000916571226162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105577) (lf 9002893894868871446548) (lf 2105577) (lf 2105577)) (lf 3195235))) (node (node (node (lf 106501) (lf 1135007172595253302) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 14430052505) (lf 1098993765584724050) (lf 14430052505) (lf 14430052505)) (node (lf 2072701) (lf 9002893916859104002108) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 1116992771199516688) (lf 5301985295) (lf 5301985295)) (node (lf 136351858475160) (lf 134148203995144) (lf 136351858475160) (lf 136351858475160)) (node (lf 876647) (lf 1062952873400696840) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 10805780629) (lf 837755296490553372) (lf 10805780629) (lf 10805780629)) (node (lf 1728707) (lf 860285396503117862) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 8560172032700990390284) (lf 15638241481) (lf 15638241481)) (lf 3473729)) (node (node (lf 1319063) (lf 16643981358) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 1004410481660166204) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 7231970444888118886438) (lf 16309182643) (lf 16309182643)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 963880284506996808) (lf 11208351879) (lf 11208351879)) (node (lf 7852204083) (lf 9150593986731289870426) (lf 7852204083) (lf 7852204083)) (node (lf 138003542139091) (lf 666609712007053320) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 9003074065242245660740) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 15033171984) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1004410478438940684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1062970465587003400) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 12550627467) (lf 109961632350236) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 860290894329774122) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 6789149498030877360148) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 4362346525) (lf 900822184887844922) (lf 4362346525) (lf 4362346525)) (node (lf 184724396507152) (lf 891820484734795844) (lf 184724396507152) (lf 184724396507152)) (node (lf 8121147507) (lf 7231970447087142141994) (lf 8121147507) (lf 8121147507)) (lf 3506559))) (node (node (node (lf 2885804043) (lf 1117010368419266646) (lf 2885804043) (lf 2885804043)) (node (lf 30239992635415) (lf 76972189384712) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567305453124927516) (lf 882786895388639240) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 1007727)) (node (node (lf 10537312403) (lf 1008889885857513496) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 1099000914021089292) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 6272640659568023879692) (lf 15638241477) (lf 15638241477)) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 102258876825644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259987013) (lf 1004406082942500914) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 7305739396888977145876) (lf 1957999) (lf 1957999)) (lf 3359063)) (node (node (lf 1368103) (lf 15033172032) (lf 1368103) (lf 1368103)) (node (lf 16443400389) (lf 1099000917779185732) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393833) (lf 9002839868166017318962) (lf 66528440393833) (lf 66528440393833)) (lf 107212584779800))))) (node (node (node (node (node (lf 90117) (lf 1116982327987077144) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1008926169741606976) (lf 15503646887) (lf 15503646887)) (node (lf 1810581) (lf 990900782491205702) (lf 1810581) (lf 1810581)) (node (lf 13872496543863466164280) (lf 8117450195821876772914) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403029131) (lf 1135026965952036954) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957911) (lf 122606686879752) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 1062930883167813640) (lf 123709890977949) (lf 123709890977949)) (lf 2105591)) (node (node (lf 702645114753925252) (lf 9150404799263056248856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 139100906021021) (lf 860285395295158292) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 6936741460621285212172) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 121506572230797) (lf 524332) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028805) (lf 1004411580500721714) (lf 7047028805) (lf 7047028805)) (node (lf 1958123) (lf 8707691946493453205524) (lf 1958123) (lf 1958123)) (lf 3244381))) (node (node (node (lf 1335435) (lf 1335340) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 9298167929425630068808) (lf 3020251149) (lf 3020251149)) (node (lf 14430036119) (lf 1062972121162809418) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 8560172056890246201400) (lf 8255135803) (lf 8255135803))) (node (node (lf 9463480452) (lf 1008892084880637968) (lf 9463480452) (lf 9463480452)) (node (lf 35737953558553) (lf 122609103093768) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1098976173398310920) (lf 1827031) (lf 1827031)) (lf 8658067577)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788228421268288241696) (lf 1004423673115541524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 8707691942095406694412) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 8117414155484147122316) (lf 1135026961187029036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410416439435) (lf 909832140437930040) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896979) (lf 8707854076080038838292) (lf 7986896979) (lf 7986896979)) (lf 3211625))) (node (node (node (lf 10000375941) (lf 109962102112320) (lf 10000375941) (lf 10000375941)) (node (lf 7718002739) (lf 138555109113976) (lf 7718002739) (lf 7718002739)) (node (lf 1646745) (lf 1062972122370768988) (lf 1646745) (lf 1646745)) (node (lf 68727329235005) (lf 8707854098070271393852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140973581) (lf 136347495432208) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550600218) (lf 1004393985764278284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1044942872669356040) (lf 1892581) (lf 1892581)) (lf 3260675)) (node (node (lf 1946378259) (lf 1134992876326191132) (lf 1946378259) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 1004410480183771174) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908937) (lf 8117477196528920117260) (lf 1908937) (lf 1908937)) (lf 3195205)) (node (node (lf 1269903) (lf 1008906378532094006) (lf 1269903) (lf 1269903)) (node (lf 1071978770998050958) (lf 990895278490615868) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 8707908129171172032550) (lf 68727597867109) (lf 68727597867109)) (lf 3449251))) (node (node (node (lf 891803995751956615) (lf 13826023502) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 499769) (lf 122606687084582) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 882782497342062600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139104127525053)) (node (node (lf 12013756563) (lf 981902372551442448) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 945832893937762316) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 6272559594774731063308) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 51129237069837) (lf 123155772080156) (lf 51129237069837) (lf 51129237069837)) (node (lf 127007486189767) (lf 1004413778987139114) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023324234301610) (lf 6936741465019331723284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178833)) (node (node (lf 4362346513) (lf 123157785346106) (lf 4362346513) (lf 4362346513)) (node (lf 12470512451469747699730) (lf 945863680263340100) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 7305793452179133595690) (lf 7986667575) (lf 7986667575)) (lf 1335312)))) (node (node (node (node (lf 155659) (lf 10469531676) (lf 155659) (lf 155659)) (node (lf 1908921) (lf 117661166649416) (lf 1908921) (lf 1908921)) (node (lf 16443482309) (lf 1062958376529264710) (lf 16443482309) (lf 16443482309)) (node (lf 136905775554745) (lf 9002920932959310135346) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624270987) (lf 1135030264486920288) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 122607492284424) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 882796790993436680) (lf 16980386013) (lf 16980386013)) (lf 2056439)) (node (node (lf 3691192343) (lf 1008889885857677336) (lf 3691192343) (lf 3691192343)) (node (lf 138551150198940) (lf 1004403881905946644) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 8560054939110678544396) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 121506840682645) (lf 13422362668) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490512069) (lf 1004423675128807474) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 7453331363877431509012) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 136352529055788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365933) (lf 123159127523406) (lf 7315365933) (lf 7315365933)) (node (lf 1843415) (lf 990907373118521426) (lf 1843415) (lf 1843415)) (node (lf 16980598971) (lf 9003002001051137835064) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 109955994976272) (lf 1171471) (lf 1171471)) (node (lf 8120705081) (lf 122610311200776) (lf 8120705081) (lf 8120705081)) (node (lf 6510321697) (lf 1044936275599491080) (lf 6510321697) (lf 6510321697)) (lf 8657838145)) (node (node (lf 10330428896601853558792) (lf 9150512885654113337368) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 1062954525352886292) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 7453331359479384997900) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506487)) (node (node (lf 778273) (lf 13422362670) (lf 778273) (lf 778273)) (node (lf 1053955576127045770) (lf 1044957721445335096) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 6936741474914936373286) (lf 16846332147) (lf 16846332147)) (lf 3195245))) (node (node (node (lf 1105927) (lf 123156241842240) (lf 1105927) (lf 1105927)) (node (lf 837769598262853778) (lf 8265123242996786741326) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117015867253129368) (lf 1062977062656868447) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672121417788) (lf 9003074060844199149628) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035172900632860393480) (lf 963880277192015888) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399583387) (lf 1004400582834143244) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 1062958370958917640) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 6107389979) (lf 7379535384781250838556) (lf 6107389979) (lf 6107389979)) (node (lf 15369543813) (lf 1004423674323501094) (lf 15369543813) (lf 15369543813)) (node (lf 7449960523) (lf 9002956940865608237068) (lf 7449960523) (lf 7449960523)) (lf 3342661)) (node (node (lf 1564823) (lf 9150485880549023481910) (lf 1564823) (lf 1564823)) (node (lf 5302198289) (lf 1044957721713770556) (lf 5302198289) (lf 5302198289)) (node (lf 16712114419) (lf 9002812842170206535722) (lf 16712114419) (lf 16712114419)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 15033983072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 499733) (lf 122609640030271) (lf 499733) (lf 499733)) (node (lf 9224371956382669815962) (lf 1044912086343319560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445872513899808129212)) (node (node (lf 1220629) (lf 1008926169741606928) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 1044940126306500620) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 7305577262904345001996) (lf 7315693637) (lf 7315693637)) (lf 3375385)) (node (node (lf 51129237020685) (lf 9150566931048665137180) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489772093634) (lf 1044928579018416170) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639370194860933164) (lf 6936777493816350752788) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3293521)) (node (node (lf 15100813469) (lf 981894675969933376) (lf 15100813469) (lf 15100813469)) (node (lf 16309248211) (lf 1044942878508122180) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 8707755008982864412714) (lf 16577880279) (lf 16577880279)) (lf 136350381572112)))) (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 10994736881380184383498) (lf 138551887888456) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1098999269451923604) (lf 1099000917913403462) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905641238713) (lf 9003074055346641010738) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1155085) (lf 10200743952) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 122608163454984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 846770192460890120) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023663)) (node (node (lf 5838921751) (lf 8043681219631762702360) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 882786897200971796) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 6936777489418304241676) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 103914386137229) (lf 13825065004) (lf 103914386137229) (lf 103914386137229)) (node (lf 127556839325892) (lf 1062947375842844722) (lf 127556839325892) (lf 127556839325892)) (node (lf 17248919785) (lf 9002857866071852417044) (lf 17248919785) (lf 17248919785)) (lf 3514795))) (node (node (node (lf 73733) (lf 900819991971561526) (lf 73733) (lf 73733)) (node (lf 11142328850567594852390) (lf 123159664394326) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101255881) (lf 1044957723190165586) (lf 15101255881) (lf 15101255881)) (node (lf 16846250171) (lf 8117450201319434911804) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723147) (lf 109955994992656) (lf 5301723147) (lf 5301723147)) (node (lf 16711622839) (lf 129755190755336) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 891816085010481160) (lf 843877) (lf 843877)) (lf 2105593)) (node (node (lf 10268893333) (lf 9150566928849641881624) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 1098959680724262932) (lf 1614019) (lf 1614019)) (node (lf 1908967) (lf 9002857861673805905932) (lf 1908967) (lf 1908967)) (lf 3375425)) (node (node (lf 778263) (lf 13825065006) (lf 778263) (lf 778263)) (node (lf 5302214727) (lf 1099000916973879352) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 6936777503711955402790) (lf 16577880243) (lf 16577880243)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 8265123247394833252438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 1099005867393450088) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180221) (lf 9003002007648207601732) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5570256915) (lf 13825064976) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 1004406080392364044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 990907372917112840) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 14698127515) (lf 10469507100) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 1098969576328912934) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603)) (lf 3260743)) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (node (lf 1513262256589701136) (lf 1098981670956818492) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16980549861) (lf 8117396148228301717546) (lf 16980549861) (lf 16980549861)) (lf 3359103))) (node (node (node (lf 1138699) (lf 1008919577168183374) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966112276) (lf 129755190755423) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718605853) (lf 801722100888010760) (lf 68725718605853) (lf 68725718605853)) (lf 1056879)) (node (node (lf 10182728842672787832836) (lf 900803493190008856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389140541) (lf 1062972117002059788) (lf 8389140541) (lf 8389140541)) (node (lf 827461) (lf 8559955859918876213260) (lf 827461) (lf 827461)) (lf 3522841)) (node (node (lf 85837127663781805736280084) (lf 837769590141796396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 1098971775352168490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 9002812830075578630164) (lf 16980484331) (lf 16980484331)) (lf 3227987)) (node (node (lf 1400995) (lf 13825065024) (lf 1400995) (lf 1400995)) (node (lf 1728709) (lf 1062957271447494724) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 9003074050948594499626) (lf 16577650871) (lf 16577650871)) (lf 819744752580083736)))) (node (node (node (node (lf 1204359) (lf 102259078152236) (lf 1204359) (lf 1204359)) (node (lf 128654337392778) (lf 8265105225299742343240) (lf 128654337392778) (lf 128654337392778)) (node (lf 12618104422856248573974) (lf 1044946177043005514) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 8560136028093227171896) (lf 2056315) (lf 2056315))) (node (node (lf 9887652990688889487364) (lf 1116976278524854288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515577) (lf 108864469516296) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1062942977795899400) (lf 778327) (lf 778327)) (lf 1958079)) (node (node (lf 12282159239) (lf 113259898847256) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 909832138022010900) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 6936804511016068513804) (lf 16577781959) (lf 16577781959)) (lf 3391789)) (node (node (lf 6936696433977169445004) (lf 16643981356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 882810542673657912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753462198504) (lf 9002902902068126203924) (lf 140753462198504) (lf 140753462198504)) (lf 3260771))) (node (node (node (lf 4630618117) (lf 1135014320695902262) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 136354072559706) (lf 3959873587) (lf 3959873587)) (node (lf 1843401) (lf 1099000918718709842) (lf 1843401) (lf 1843401)) (node (lf 68727732084829) (lf 8560181066288524214332) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13892706443) (lf 963872580610506768) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 134155384815624) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 1098981670956531720) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 12416393365) (lf 85766202294300) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 1004400584578973734) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 8707745985290935238668) (lf 1908965) (lf 1908965)) (lf 3506497)) (node (node (lf 1319055) (lf 16912449582) (lf 1319055) (lf 1319055)) (node (lf 113813078204559) (lf 891817742196850748) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 8707709970787567370278) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1008916278633300040) (lf 13355835527) (lf 13355835527)) (node (lf 499763) (lf 9298167939321234718810) (lf 499763) (lf 499763)) (node (lf 138003542139083) (lf 747674506507681800) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653501) (lf 8707908146763358076998) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013707411) (lf 16643981328) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 891817738975625228) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1098999263142838280) (lf 1990851) (lf 1990851)) (lf 3244301)) (node (node (lf 14698111115) (lf 8043681221830785957916) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 882810541734133802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 6936723450620822208532) (lf 16040943787) (lf 16040943787)) (lf 3195211)) (node (node (lf 6509830173) (lf 12482773050) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8117414162626811232298) (lf 8121147495) (lf 8121147495)) (lf 3539327))) (node (node (node (lf 2885902347) (lf 1135024766928781398) (lf 2885902347) (lf 2885902347)) (node (lf 65424633159703) (lf 122604941836296) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839492374438441861148) (lf 891794094777597960) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 974959)) (node (node (lf 86321931657349) (lf 10200924184) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094009373) (lf 860278798225293332) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 6936723446222775697420) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 86322065875085) (lf 900822184887795756) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 882810542271004722) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960527) (lf 7453313349478921994260) (lf 7449960527) (lf 7449960527)) (lf 3424599)) (node (node (lf 30239724199943) (lf 16643981376) (lf 30239724199943) (lf 30239724199943)) (node (lf 14161584277) (lf 1004413780866187334) (lf 14161584277) (lf 14161584277)) (node (lf 70926621122665) (lf 7231970451485188653106) (lf 70926621122665) (lf 70926621122665)) (lf 10939990040))))) (node (node (node (node (node (lf 155653) (lf 1116999920173121560) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 1117015860944044096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007237) (lf 990900776048754758) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259417144) (lf 8560172053591711318066) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476770955) (lf 1117015863829921888) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 105014769303560) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 1098959680723648520) (lf 16980353243) (lf 16980353243)) (lf 2105583)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (node (lf 12685099164) (lf 1004400583371014164) (lf 12685099164) (lf 12685099164)) (node (lf 7449944167) (lf 7231889365801174908940) (lf 7449944167) (lf 7449944167)) (lf 3178789)) (node (node (lf 121508719730843) (lf 123151745286188) (lf 121508719730843) (lf 121508719730843)) (node (lf 4899512329) (lf 909832140035276850) (lf 4899512329) (lf 4899512329)) (node (lf 1958119) (lf 9002839851673342902292) (lf 1958119) (lf 1958119)) (lf 3277149))) (node (node (node (lf 1597579) (lf 117660831105068) (lf 1597579) (lf 1597579)) (node (lf 7315234859) (lf 9298276015816687157320) (lf 7315234859) (lf 7315234859)) (node (lf 16577650839) (lf 1098989372571549770) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 8707746009480191049784) (lf 16980599027) (lf 16980599027))) (node (node (lf 10470137994) (lf 1134992876326060048) (lf 10470137994) (lf 10470137994)) (node (lf 66524816023607) (lf 115455096930312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 846777889042399240) (lf 1827023) (lf 1827023)) (lf 8658067521)) (node (node (lf 18143619751945) (lf 138548666662936) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705601568) (lf 1044940126843371540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500738633) (lf 9002839847275296391180) (lf 66527500738633) (lf 66527500738633)) (lf 3424565)) (node (node (lf 8117414157133615890572) (lf 1117015860944044076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129206509461643) (lf 945860937456959544) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332435) (lf 8707908119275567382548) (lf 8255332435) (lf 8255332435)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 1335360) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357227327506) (lf 8043744299713359953998) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 2039961) (lf 1098999263142862940) (lf 2039961) (lf 2039961)) (node (lf 68726792364093) (lf 9003002003250161090620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973577) (lf 138546787123216) (lf 1140973577) (lf 1140973577)) (node (lf 103916399648939) (lf 860280996711710732) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 1062957271447273480) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 1946378251) (lf 10469359644) (lf 1946378251) (lf 1946378251)) (node (lf 1459221259480481796) (lf 1004411579695415334) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 8560199054298754662412) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 1564827) (lf 1116992771199598646) (lf 1564827) (lf 1564827)) (node (lf 1071978770998018190) (lf 1004423675799896124) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389599349) (lf 6789203553321033809962) (lf 8389599349) (lf 8389599349)) (lf 3506553))) (node (node (node (lf 13745036271623) (lf 14362894422) (lf 13745036271623) (lf 13745036271623)) (node (lf 466965) (lf 122608700391487) (lf 466965) (lf 466965)) (node (lf 8191345281055680184474) (lf 891789696731021320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513900345131228)) (node (node (lf 14161240211) (lf 1008923970718318608) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 1004418175020449804) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 6789068428839538032652) (lf 7852597349) (lf 7852597349)) (lf 3178773)) (node (node (lf 51129505521685) (lf 136349911810076) (lf 51129505521685) (lf 51129505521685)) (node (lf 113812943986823) (lf 1004418177033715754) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941613) (lf 8707628896098669903892) (lf 1941613) (lf 1941613)) (lf 3211601)) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668770955282) (lf 1004418178778546244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 8560172049193664806954) (lf 16712130803) (lf 16712130803)) (lf 1597456)))) (node (node (node (node (lf 9518817189505810874372) (lf 981891931620196380) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 15570763942) (lf 119860189937736) (lf 15570763942) (lf 15570763942)) (node (lf 14832672917) (lf 1062958370959122502) (lf 14832672917) (lf 14832672917)) (node (lf 16712130745) (lf 9003001997752602951730) (lf 16712130745) (lf 16712130745))) (node (node (lf 11476885643) (lf 1135043458626453624) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 105015708942344) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 1062940778772611080) (lf 15101304989) (lf 15101304989)) (lf 2056431)) (node (node (lf 5838675991) (lf 1116976278525181976) (lf 5838675991) (lf 5838675991)) (node (lf 138551150198940) (lf 860290892853379092) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798631) (lf 8707628891700623392780) (lf 7986798631) (lf 7986798631)) (lf 3326245)) (node (node (lf 103914654638221) (lf 1008916274136809516) (lf 103914654638221) (lf 103914654638221)) (node (lf 128106595147973) (lf 1044940128856637490) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960233) (lf 8117414150532183326740) (lf 16040960233) (lf 16040960233)) (lf 3408225))) (node (node (node (lf 1089541) (lf 138551552344108) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 136353267253326) (lf 7315234829) (lf 7315234829)) (node (lf 1761481) (lf 1004423677276291154) (lf 1761481) (lf 1761481)) (node (lf 16846315739) (lf 8707908139066776682552) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973579) (lf 360464) (lf 1140973579) (lf 1140973579)) (node (lf 8120639513) (lf 127556167467016) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 1062950674377408520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 17249050873)) (node (node (lf 10330428900450345598984) (lf 9298086838244058185752) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581699) (lf 1062930883168428052) (lf 581699) (lf 581699)) (node (lf 1621361843598311496) (lf 8117414146134136815628) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3359035)) (node (node (lf 221207) (lf 927851479636181038) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 1062950674377728056) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 7231889380094826070054) (lf 16443662547) (lf 16443662547)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 136350381572160) (lf 1006706695) (lf 1006706695)) (node (lf 1089973376620322978) (lf 9150566958536455831630) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 1062977070374420584) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 8560181070686570725444) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1204243) (lf 981894675969933328) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 1004403881369075724) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 1098987168514752520) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 10537361555) (lf 102265050841116) (lf 10537361555) (lf 10537361555)) (node (lf 1026930679425286276) (lf 1044957720237375526) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266891) (lf 8560280119092047478796) (lf 8255266891) (lf 8255266891)) (lf 3162439)) (node (node (lf 1826967) (lf 113261912113206) (lf 1826967) (lf 1826967)) (node (lf 6510206993) (lf 1062954528037240892) (lf 6510206993) (lf 6510206993)) (node (lf 16980549875) (lf 6936804527508742930474) (lf 16980549875) (lf 16980549875)) (lf 3391869))) (node (node (node (lf 9740205143286557491204) (lf 16643981379) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 958525) (lf 115461539487826) (lf 958525) (lf 958525)) (node (lf 1810525) (lf 1062926485121237000) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 1677893651) (lf 702645107706527768) (lf 1677893651) (lf 1677893651)) (node (lf 68723570860061) (lf 1044912086343999500) (lf 68723570860061) (lf 68723570860061)) (node (lf 893029) (lf 7453151215494289850380) (lf 893029) (lf 893029)) (lf 3408153)) (node (node (lf 51131384569877) (lf 9298167905236374257692) (lf 51131384569877) (lf 51131384569877)) (node (lf 7896134315035445444742) (lf 1044957720505810986) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441399517228) (lf 7231925398996240449556) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342673)) (node (node (lf 15100813465) (lf 1008916274136809536) (lf 15100813465) (lf 15100813465)) (node (lf 14698569875) (lf 1044942872669577284) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 8117513241818613563434) (lf 16577880247) (lf 16577880247)) (lf 138549404860432)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 129205167022219) (lf 7896134315027861192776) (lf 129205167022219) (lf 129205167022219)) (node (lf 1761367) (lf 1004418179181199434) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 7231970454783723536440) (lf 16712114361) (lf 16712114361))) (node (node (lf 24740152582155) (lf 963853888912556048) (lf 24740152582155) (lf 24740152582155)) (node (lf 9076653869361651925142) (lf 107764957872136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 882798990016725000) (lf 1826911) (lf 1826911)) (lf 2023647)) (node (node (lf 12282175639) (lf 8265042148516679974936) (lf 12282175639) (lf 12282175639)) (node (lf 516155) (lf 1004410478975811604) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 8117369110137863028748) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 121506572181645) (lf 14362001452) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 1098983324385181746) (lf 1663051) (lf 1663051)) (node (lf 1941737) (lf 8117450179329202356244) (lf 1941737) (lf 1941737)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 1008913531129298998) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 136353804124246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101255833) (lf 1062972121699680338) (lf 15101255833) (lf 15101255833)) (node (lf 16846119099) (lf 8560172059089269456956) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154239495) (lf 376848) (lf 3154239495) (lf 3154239495)) (node (lf 136901614297241) (lf 129749620613128) (lf 136901614297241) (lf 136901614297241)) (node (lf 876645) (lf 990895278289027080) (lf 876645) (lf 876645)) (lf 17249018081)) (node (node (lf 12416393367) (lf 9150593950447406153752) (lf 12416393367) (lf 12416393367)) (node (lf 1630403) (lf 1099000914557960212) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 7305793435686459179020) (lf 16712016103) (lf 16712016103)) (lf 3408193)) (node (node (lf 86441664369572614215221262) (lf 14630469678) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7449731147) (lf 882810542942093372) (lf 7449731147) (lf 7449731147)) (node (lf 16846315731) (lf 9002812839971183280166) (lf 16846315731) (lf 16846315731)) (lf 3195253))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 466995) (lf 9150566962934502342742) (lf 466995) (lf 466995)) (node (lf 67626072694811) (lf 1099008064269221996) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 8707908145663846449220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570453523) (lf 14362001424) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 882810539720867852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1098993765584617480) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 12550627475) (lf 1008892084880932892) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 1099000915765919782) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 9003056020057410568204) (lf 15906726091) (lf 15906726091)) (lf 3293511)) (node (node (lf 2214830105) (lf 8265069186607118663734) (lf 2214830105) (lf 2214830105)) (node (lf 184723188547600) (lf 1099000917242314812) (lf 184723188547600) (lf 184723188547600)) (node (lf 1135043461982863588) (lf 8707691958588081111082) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 1008919579315667022) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 134153237332063) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 828743699054886920) (lf 68725987057693) (lf 68725987057693)) (lf 1056863)) (node (node (lf 86321931657363) (lf 10200907800) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738221912093) (lf 1098983321835044876) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 8707529812508821061644) (lf 15906709733) (lf 15906709733)) (lf 3391773)) (node (node (lf 85837127663781805736280076) (lf 100059853537324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 860288695843356722) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 6936804515414115024916) (lf 16980484325) (lf 16980484325)) (lf 3277139)) (node (node (lf 1466531) (lf 14362001472) (lf 1466531) (lf 1466531)) (node (lf 2007251) (lf 1098986074036666436) (lf 2007251) (lf 2007251)) (node (lf 9150697582724241866934) (lf 6936804531906789441586) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878301993096364056)))) (node (node (node (node (lf 1335431) (lf 10939269164) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 8265123239698251857992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134471) (lf 1044946171204460618) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 8707709980683172020280) (lf 8389615731) (lf 8389615731))) (node (node (lf 9887652997285959254020) (lf 1134990677302771728) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543159) (lf 108858027065352) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 1098971775351734280) (lf 778319) (lf 778319)) (lf 1827007)) (node (node (lf 14429905047) (lf 117657945423896) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 1004413777510744084) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 7231952416195958210572) (lf 16577781927) (lf 16577781927)) (lf 3457325)) (node (node (lf 8117288054694580748428) (lf 16912449580) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 1004410481391730744) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771)) (lf 3309923))) (node (node (node (lf 172037) (lf 102265520652346) (lf 172037) (lf 172037)) (node (lf 3691405331) (lf 138553095848026) (lf 3691405331) (lf 3691405331)) (node (lf 2040033) (lf 1044956072647655516) (lf 2040033) (lf 2040033)) (node (lf 70926889558109) (lf 8560199080687033729084) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 13892706439) (lf 524304) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 860268902083624972) (lf 33539064487979) (lf 33539064487979)) (node (lf 843843) (lf 891820483057057800) (lf 843843) (lf 843843)) (lf 3195139)) (node (node (lf 12416458905) (lf 900805692213264412) (lf 12416458905) (lf 12416458905)) (node (lf 1459221259681833026) (lf 860288695038050342) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16712016101) (lf 8117459182130410602508) (lf 16712016101) (lf 16712016101)) (lf 3522881)) (node (node (lf 1564833) (lf 102266795671606) (lf 1564833) (lf 1564833)) (node (lf 131405532717199) (lf 1004411581171810364) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 9002857875967457067046) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 1117002669690388552) (lf 11208417415) (lf 11208417415)) (node (lf 417813) (lf 9298276029010826690656) (lf 417813) (lf 417813)) (node (lf 121510733373595) (lf 765688905285599240) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 8707908148962381332554) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 16912449552) (lf 14161191059) (lf 14161191059)) (node (lf 4362575931) (lf 1004411577950584844) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 1062977062656868360) (lf 1990819) (lf 1990819)) (lf 3293453)) (node (node (lf 14698373275) (lf 113260167282716) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 882798991828877354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187)) (lf 3244363)) (node (node (lf 2214797329) (lf 1135009369000771642) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 909834889686761540) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 8560136020396645777450) (lf 8121147479) (lf 8121147479)) (lf 10939269136))) (node (node (node (lf 5033385995) (lf 1008926176385433690) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407855638) (lf 105013292728328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 909808493555515400) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 974943)) (node (node (lf 10537345173) (lf 819738699360550936) (lf 10537345173) (lf 10537345173)) (node (lf 8389107757) (lf 1004393986301149204) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933)) (lf 3408159)) (node (node (lf 103914386186389) (lf 12482723884) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047028807) (lf 882803389875388466) (lf 7047028807) (lf 7047028807)) (node (lf 7449960495) (lf 7748461254658811691028) (lf 7449960495) (lf 7449960495)) (lf 3490135)) (node (node (lf 1324114368627269638) (lf 16912449600) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16443400341) (lf 945864786217418822) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 8117414167024857743410) (lf 66528306077753) (lf 66528306077753)) (lf 13087473688))))) (node (node (node (node (node (lf 90119) (lf 1135014318682636312) (lf 90119) (lf 90119)) (node (lf 1515687) (lf 1135030259721961536) (lf 1515687) (lf 1515687)) (node (lf 1613973) (lf 1004423676470984774) (lf 1613973) (lf 1613973)) (node (lf 13872528070710125199416) (lf 9002893911361545863218) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624254603) (lf 1117015865977405536) (lf 13624254603) (lf 13624254603)) (node (lf 101717107859607) (lf 122606955347976) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 765703198936973320) (lf 14832853149) (lf 14832853149)) (lf 2105567)) (node (node (lf 1677910035) (lf 900803493190172696) (lf 1677910035) (lf 1677910035)) (node (lf 16912982202) (lf 828743699524943892) (lf 16912982202) (lf 16912982202)) (node (lf 7986815079) (lf 7305676342096147333132) (lf 7986815079) (lf 7986815079)) (lf 3195173)) (node (node (lf 88521223348365) (lf 136347495432236) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 1004413779524010034) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958095) (lf 7231970434992514236436) (lf 1958095) (lf 1958095)) (lf 3342685))) (node (node (node (lf 1335443) (lf 123156241842220) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 117661569302606) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116066455) (lf 1098989367538212938) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 8707755016679445807160) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771370446980) (lf 102258474057744) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136281) (lf 122609640030216) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 882806686598234120) (lf 1843297) (lf 1843297)) (lf 8658034785)) (node (node (lf 31337759285257) (lf 8043708241229526974488) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 1044916484390510612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196222757368004680) (lf 7231970430594467725324) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359031)) (node (node (lf 270363) (lf 1135030259721961516) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 1004423675531460664) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 9003056024455457079316) (lf 7718199347) (lf 7718199347)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 548928) (lf 13221666949) (lf 13221666949)) (node (lf 102816619585683) (lf 8265105228598277226574) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101141145) (lf 1099000919389798492) (lf 15101141145) (lf 15101141145)) (node (lf 114852675792889672658419772) (lf 8707908141265799938108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143082815497) (lf 13422362640) (lf 18143082815497) (lf 18143082815497)) (node (lf 103916399648923) (lf 1004396184787566604) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 1098986069003108360) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 6107144219) (lf 100066027552796) (lf 6107144219) (lf 6107144219)) (node (lf 15369576645) (lf 1004413778718703654) (lf 15369576645) (lf 15369576645)) (node (lf 7315742795) (lf 8117513225325939146764) (lf 7315742795) (lf 7315742795)) (lf 3260741)) (node (node (lf 1826971) (lf 109963377180726) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 1044940129527726140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 6936777505910978658346) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539321))) (node (node (node (lf 13745036271621) (lf 15033720928) (lf 13745036271621) (lf 13745036271621)) (node (lf 958521) (lf 107764958093380) (lf 958521) (lf 958521)) (node (lf 9224371956933029675162) (lf 945832893064773640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196)) (node (node (lf 14161436819) (lf 1117010363385823248) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 990868890211549196) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 6936642381429482881036) (lf 7047258181) (lf 7047258181)) (lf 3277077)) (node (node (lf 51129505521677) (lf 138548935098396) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 1004423674591936554) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792478765) (lf 9002776801278559600660) (lf 68726792478765) (lf 68726792478765)) (lf 3244369)) (node (node (lf 6510092321) (lf 138550948364346) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222074355730) (lf 990899676537126980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 8707746001783609655338) (lf 16712130791) (lf 16712130791)) (lf 117660831105040)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 16443482261) (lf 1098987173548294214) (lf 16443482261) (lf 16443482261)) (node (lf 17249018101) (lf 8707908135768241799218) (lf 17249018101) (lf 17249018101))) (node (node (lf 13624369291) (lf 819738698689216528) (lf 13624369291) (lf 13624369291)) (node (lf 135801968320663) (lf 122607894986760) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218653) (lf 1098969576328445960) (lf 139103322218653) (lf 139103322218653)) (lf 2056415)) (node (node (lf 3691175955) (lf 109961363914776) (lf 3691175955) (lf 3691175955)) (node (lf 16912982172) (lf 1004406080929234964) (lf 16912982172) (lf 16912982172)) (node (lf 6912794663) (lf 9002776796880513089548) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 121506840682637) (lf 1117002666804314156) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012103) (lf 1044957721042681906) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 8560136008302017871892) (lf 1958125) (lf 1958125)) (lf 3440993))) (node (node (node (lf 872488965) (lf 1335342) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059404) (lf 138552290541646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2040023) (lf 1044950575089516626) (lf 2040023) (lf 2040023)) (node (lf 16846315707) (lf 9003074058645175894072) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 119852807585808) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 127550328922120) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304993) (lf 1098979471933243400) (lf 15101304993) (lf 15101304993)) (lf 2105597)) (node (node (lf 10330428900450345582600) (lf 8043744270026546003992) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 614467) (lf 1062972117538930708) (lf 614467) (lf 614467)) (node (lf 1621361843598295112) (lf 8560136003903971360780) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3391803)) (node (node (lf 221199) (lf 1117002666804314158) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1098983324787834936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 7453250308979743342630) (lf 16443662515) (lf 16443662515)) (lf 3342701))) (node (node (node (lf 1543577607) (lf 136352529055808) (lf 1543577607) (lf 1543577607)) (node (lf 1089971177395601554) (lf 9150593980134220103758) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 1099005865245966440) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 8707755023276515573828) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 1008916274136809488) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 860290892316508172) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 1044946171204288520) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 10537361547) (lf 9297996768450533867548) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 1062972118746890278) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 8707854071681992327180) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 1564815) (lf 117659958689846) (lf 1564815) (lf 1564815)) (node (lf 6510157841) (lf 1062952873400983612) (lf 6510157841) (lf 6510157841)) (node (lf 16980582645) (lf 7231952432688632627242) (lf 16980582645) (lf 16980582645)) (lf 3416479))) (node (node (node (lf 9740205143287027277830) (lf 16644595832) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7852236821) (lf 127558314950719) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057755) (lf 1098955282677071880) (lf 68725987057755) (lf 68725987057755)) (lf 9445872510601273245884)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362575917) (lf 1044957718492545036) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 7748299120674179547148) (lf 7852564549) (lf 7852564549)) (lf 3424537)) (node (node (lf 51131384569869) (lf 102258474074156) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 1062972119015325738) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 7305712375291212873748) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162451)) (node (node (lf 123156108116120) (lf 1117002666804314176) (lf 123156108116120) (lf 123156108116120)) (node (lf 8929206034056095482002) (lf 1044957722250641476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 9003001993354556440618) (lf 16577781975) (lf 16577781975)) (lf 138551552344080)))) (node (node (node (node (lf 1597573) (lf 100060054863916) (lf 1597573) (lf 1597573)) (node (lf 102266058326154) (lf 8265069196502723313736) (lf 102266058326154) (lf 102266058326154)) (node (lf 47834326425623) (lf 990902975072010314) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018041) (lf 7453331383668640809016) (lf 17249018041) (lf 17249018041))) (node (node (lf 24740957921293) (lf 981868287690473488) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651826838) (lf 107758515421192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 891806189405683720) (lf 794719) (lf 794719)) (lf 2023615)) (node (node (lf 14429659287) (lf 9150485864056349065240) (lf 14429659287) (lf 14429659287)) (node (lf 516151) (lf 891817739512496148) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 8560090967907697573900) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 121508719730837) (lf 14630469676) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694914) (lf 1098976173398679602) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2105581) (lf 8560172037099036901396) (lf 2105581) (lf 2105581)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 1116992774085738550) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 138552827412566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711868617) (lf 1098993770618060882) (lf 16711868617) (lf 16711868617)) (node (lf 9298289549712696230074) (lf 8707746011679214305340) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301723143) (lf 100059853537296) (lf 5301723143) (lf 5301723143)) (node (lf 16711622809) (lf 134153237331976) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 1044938474622779400) (lf 942181) (lf 942181)) (lf 2105569)) (node (node (lf 101715631349909) (lf 9298167903037351002136) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663171) (lf 1004396186532397094) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 8117450174931155845132) (lf 15638257865) (lf 15638257865)) (lf 3440961)) (node (node (lf 1319067) (lf 15033172014) (lf 1319067) (lf 1319067)) (node (lf 61028197556295) (lf 882808887433527356) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 8707691956389057855526) (lf 16846315699) (lf 16846315699)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 927851487487967304) (lf 4765048839) (lf 4765048839)) (node (lf 3825623061) (lf 9298167937122211463254) (lf 3825623061) (lf 3825623061)) (node (lf 121510733439179) (lf 1099008059235991647) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 9003056050843736145988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659219) (lf 14630469648) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 882782499154460684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1044956066809085960) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 14698111123) (lf 1134992876326354972) (lf 14698111123) (lf 14698111123)) (node (lf 56630687883271) (lf 860285396771553322) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726059) (lf 9003074034455920082956) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 2214830097) (lf 9150593966940080570422) (lf 2214830097) (lf 2214830097)) (node (lf 184724396556304) (lf 891820491177246788) (lf 184724396556304) (lf 184724396556304)) (node (lf 2023543) (lf 9002839863767970807850) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 5033271307) (lf 1008923977362178134) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 105012755791880) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846489067610) (lf 846758097832804360) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 1007735)) (node (node (lf 10268876947) (lf 981868287690637336) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311917) (lf 1098955282677751820) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 9002677717688710758412) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 85837127663780156267462668) (lf 1116992771199516716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4899528773) (lf 860290894866645042) (lf 4899528773) (lf 4899528773)) (node (lf 138554371817700) (lf 7231952420594004721684) (lf 138554371817700) (lf 138554371817700)) (lf 3342675)) (node (node (lf 160535408902148) (lf 14630469696) (lf 160535408902148) (lf 160535408902148)) (node (lf 1728661) (lf 1098986069003329604) (lf 1728661) (lf 1728661)) (node (lf 2039929) (lf 7453313365971596410930) (lf 2039929) (lf 2039929)) (lf 89620398735384)))) (node (node (node (node (lf 1597575) (lf 109962102112300) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 9150566955237920948296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16577650899) (lf 1044957722653294666) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 9002857885863061717048) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771370446980) (lf 85766202163216) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825655833) (lf 122608834625544) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 882803388063301640) (lf 1843423) (lf 1843423)) (lf 9445859000902036996286)) (node (node (lf 7896026202252887867526) (lf 119856968712216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 1004418175557320724) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 7305739392490930634764) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 8117414157133615939732) (lf 1008923970718318636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 891817741928415288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 8560235087493820203028) (lf 7852679251) (lf 7852679251)) (lf 3342691))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 136354475212896) (lf 7717969971) (lf 7717969971)) (node (lf 1843353) (lf 1044956066809110620) (lf 1843353) (lf 1843353)) (node (lf 68727329366109) (lf 8560235109484052758588) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 113259295359110) (lf 117653516058640) (lf 113259295359110) (lf 113259295359110)) (node (lf 94905178124558541550665770) (lf 666609717040283660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 909834881834975240) (lf 942187) (lf 942187)) (lf 3219847)) (node (node (lf 828750302635278484) (lf 10469343260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1459205866317692932) (lf 1004403883113906214) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712016073) (lf 8560181039900245147660) (lf 16712016073) (lf 16712016073)) (lf 3547567)) (node (node (lf 1826977) (lf 900819985864589366) (lf 1826977) (lf 1826977)) (node (lf 1071978770998051014) (lf 1004413780195098684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867123) (lf 7453367402570055188518) (lf 68727597867123) (lf 68727597867123)) (lf 3408249))) (node (node (node (lf 13355901063) (lf 1135017070347386952) (lf 13355901063) (lf 13355901063)) (node (lf 958515) (lf 122605479125012) (lf 958515) (lf 958515)) (node (lf 138003407855819) (lf 828739301008310280) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 9003056058540317540434) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013723795) (lf 963883575726948368) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026797) (lf 909832137485139980) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 1099005860212703240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 1004410480452206634) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 6567806583544469602324) (lf 16846250155) (lf 16846250155)) (lf 3260747)) (node (node (lf 4362346521) (lf 109963645616186) (lf 4362346521) (lf 4362346521)) (node (lf 12470512453668972421186) (lf 909834883244310596) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 8707709972986590625834) (lf 8121147447) (lf 8121147447)) (lf 109955995164688))) (node (node (node (lf 5033517067) (lf 1117012567442522202) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 81370235961352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 990873288056143880) (lf 15101305051) (lf 15101305051)) (lf 115457138689183988937637950)) (node (node (lf 10268876933) (lf 7379517368183718068248) (lf 10268876933) (lf 10268876933)) (node (lf 8389107741) (lf 860280997248581652) (lf 8389107741) (lf 8389107741)) (node (lf 16443547845) (lf 6567806579146423091212) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 121506572230805) (lf 1135009369000722476) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528713) (lf 1004410480989077554) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 8117396136133673811988) (lf 7449927727) (lf 7449927727)) (lf 3539287)) (node (node (lf 1324114369164140550) (lf 981902372551442496) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1810629) (lf 945864779774967878) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950943288) (lf 8560136024794692288562) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 963859940656201752))))))
set_option maxRecDepth 524288 in
private def p24311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5415f4233863208ca39ec3131cc50c8e189832286430c4c190431f86260c7a1f1c33107c50d6e196835a86bb0cb41ae43df86620f7a1f3c33107cd0f8619883e08dff1cfc37f47318e7e1cf2379c73f0de506d63c981b48def1e4c37b46e38f261b8a378c7930de10036398800c8e1b1cc438646df8e621b7a36ac7310da91dae3c4876a8dbb1e2436e471d8f661c72392c7c30e491dee3e1877a8f6f1f3c3e6472f8f9e1cba38dc7cf0e351e6e3ea879a8d931f5436447798faa1de2396c7d50e591c9e3ea87268f631ec43db47858f621e123c1c7bb0f051d9e3dd87668ebb1eec3ae46db8f761b6a3b2c7cb0ec91e5e3e487968d731f2435c476f8f921dba33fc7db0cfd1e7e3ec867e8f3b1f5c33f479b8fa619fa260c79b09811e663cc84c08f2f1e5c26047038f3e1302380c79d098106d638081b48dff1c0c0da46fb8dfe06d2364c6fb03690036364800c8d871b0c00646c18d82003235ec6bd00191ae635c800c85830c5416042c3862a0b0a20cc49b0831106e24d841a87330cbc1cc439d865e0e721cbc32f072d0f9619883e4895b125c2564f1583e63c52787c4a11e1d3c2e0f38f0a9e0f0c6c7834e8989423a2277dc1f31df53bd618d8ef49d7f1aac75f4ecb866e3b2a767c5b91d9d3b1619b8ec48b270cac2c94e9583ea3a5275ec3151d793b1e19b8ec69d670cb47594eb586663ad2748c3331d213b0e2508ec2938b12244e243c7894a0f1a10bc1f3042d086e0f9821a9e3b07cc10c434d86660d32231c4a108c50ebe19b83ae87530cdc1d443a7866e0e9a486c1f512190f0625283c0877f12941df43c5894a0f12149c31d05250a5e18e829685330c7414c42d986360b62169c31b05a50b4618d82d0840b07c4102424b83ea092a127c1f5049d0fbe19c83ee86e30cd41b84429894610a2148c31d05210a5618e829484a707d4129424d83ea0932128c1f504a1087e0f9821e86e70cd41b9436f866a0dba1b5c33506d50db619a836c87570cdc1d543ad866e0eb2235c4a108d5119e250846688cb12842324469894211a2739c3371ce512c624f84b09e1b0cd4786421d83e608720d2c1f503493a5e18e8e969e371e3c377c7c30ddd1bf637e81b49e3300fc1a14f17899e1752395c72b0efb1e4c3be47298f861ca278ac08904353c4e28e85150c313c462b9857509bd3c3e0ad8e889e1b018428f837286870cac1a14f0b892e1aac2564f098c52122433446f98e7e1be277ec1e71df93c1e31582d29e0b16142c184de9e070c7408a82909e031e3c3e0c7c30f813bfe77f8f0102da05bc62c4f0198fe05a46344eff98ee31840b58cb49dfb125c35584ad1d820c9277dc3370ac2137a741c0431d050b5618d82d49df306dc0e0813e8a33147428c869e9def07a409f4ef58c560b5275cc6af1d713bce0368ef18f4a1b4e3c486d29ddf02bc11b42d786360b5a776c31b0c560b5a775c151034108762b0809104393ba635185c50c913b9e273852a842701d41094ee5918e256404b898a9dc70e1c27383429dc30c6c2d585af05b13b7e01d834589d60d123a4c7890e913b762cc85910d3d3b6e27d865f0ba93b663a586e98e621ba276bc4c5098e18da76ac6a506450d0619584eb06813b4e03a8ea29da30cd425284a306e5396627884ed1cb13b3e07383ee84fb0c5c13e46cf8d9e1d0a75fc3131d7d3b3601a83409d97021c1d44ec98e661c7e3ea871e8deb1f3c37a49978c4e189426f40a9927e11c44cb40a5814a00440544ec7810e0eaa762c08707593b0e31683eb08cd3b0639d87918f261e4275fc1e7064d3af6311814b05813aee18d86331d73160c34f4eb789420c6c31a869e9d6b011c1a641a58b72039c12741a3834606dc0d24eb38a1e015c1af4eb183ee3abe03587070d9f1f2c3674ead8c561a7a755c6af0cc93aa60fb856d0f5a1c22753c7790faa1baa752c63f0add3a8e0178ea18192026a19ec32b06791ea626087a90f921e5a74fc32b06893a762b78e9b8e8a1eb63dd87ac8d8f1d243638e998e1607da74bc5f3023a0a523acc7590f921d022c9c4ef007e0d122c6c5930b1a1a7a74ac5b70c6a0942749c3310b3e03441f246e78f621b9a748c04506993a3e08685dd1d1b04b43028e8b8de21e4c3e24e898c52119a741c085013d15c619b8e828adb15c425a856c9d0f3a1c09b81029d0f035c0e8813102053a162a3856e9d07158404883aa8eeb12e429440d9810a086a06bc0d901ae0742387c52b0cdf1dd4387466d8cda1a04337471580be00aa1e1c4a507851b2e36587148e271c4c3aac7890ea91d363e487588d771aec3a64e818e9a1dd63e487a08e2f1f2438b474f8e9e1d6a362c6c50ee939fe284835c8f4714ac35fc6bf0f451c8e36287228e9f1afc3a74e7d8ade1d643e487a88e231f2c38847618d8e1d8273dc13b020539e63e4870e9cef046c08c802a938b18a40a98466864b0c4c192490d81b6093a481c097019523f6481890d055a0a8447e490d9206271414f890c92070aac14e82a9120539d60dc81c1034139ce0a78153075939c60dd81c3034139b61368e2a9cd707c42678249040937d67358e6d1be939be689825f1a6539b613382551c0139ae1318e6a9beb37d4735c26d04b637e26facdf504be387a734c2a905562012733c05900ba074219fc32b067d3996019803d00723162731c1e70645) (q (ReplayFast.packedGroup 6 0x3f4418884e109f213fc27e831d0986081418d84c50032131c00d825313a22c6c51d8b8104be303a58dcc4f04be2e3251dc31b043e28ec5b8825f16ad28ee284832d006628ec5ca8c5507e615241128c3703ee169c7d14a3b84be101c1388b0293a32adc12f8a88939f15243cb4721801e0d32188c311139e110c18889cf06222bec7e88a9b039e1a6c1e28fd3088210ec7e687211541273e75a840514fa27361388ab68e57153c1cd431195f63f4434d81cf078a3f5418889cf15f63f4418e83f3080e0ffc2218fd3088210ec4e6872118062ff4227891f147627440868f9f0bba1caa390cafb1fa2073c34d83c507661c824e6cba316351c8618e89f314562734516891b03c21a9c1528f9f0e4e3e32188c9cf15f63f4418d869b039e0c440de81c5063a3ad4748834d001e004400983f307fe3f4c102819d099a133c28a83ad04a60f1c5c28ba5173e27a44ef89ab138e28344ac8a090226052c0ec858101723f7c3908236974b06f40e2819d18062ff45d2844f12c12e7e1a88381145230bc2278c3c939f2bec7e881bd038a273c2218eb51d220ffc7e98431087e06745188a0b146608244af8ba508e20e0461e49cf95f63f440e5831d0d2e0fcc2038405085227d44e7891d054608241038b9e974b2b6c58b816b18052e7e5d48ba516122e7c5d783810a120344029859f062e0f8c36287529fbf127405c81b4911f223c15288909fbb085c5ab4fdb9e3a2d5a7ecc4f1189d3f5e35d839e970b2c6c12e8b849fab3f347e9c691038a0fcc1ff84669747081c1328ba29fa30c747e7c51f00c208127e6c31d074e0ea4266801904093f2e2aa8ec49f931c243d6856a86b314241ac497980fe153c1ce45b980ee0272176c2ed12f1039e18d831d01ce16e41294fc789f20e447484fc586363efa7dac31b1e812d460c98304967b16bc1264b3980ea027257dcfb51672097457d8255167a097c5a8831d0276185415c4fc3833a0c127e0c31b060d3efe04282169f7b17dc15c4fbb86f214247734fb980820cfa7dbc51306e13ed618d831d049a3de42d78afb04e22d427d9c65f060d1cae395841a9f630bcc3c94faf80822396363833c91bf23941e783c911bd239647283cb148d3d262db8f489f5b1774086841a9f57014401a871580da1b3c19f40e183a2038438a4fa98bba043435381e102521bac37887790f8a106c302834f0a460e4a7d3c15d0c6a119a73fce7f064d178e2f8829884ff178c089827e9f4b04342ee84189f471c343814fa188de28ea7cfc2a70216177c13f4f9d88de11d44a04f9b823a10a27ccc1e1025903962ee860081c3039407081d09f2f077c17986a505520c8a7cac31b02a207427adc0bd0b0e3d6a7c9c15105ad3d5e0348f569eab39ac7aa4f5f843616247af4f2d85be084479640d78312035a7a9cf791be93bb611d8dc69d9b079c10882df0c46052c76682c313cb1cbc39a49b9810a1f662ab821a8e730c0c7a9471d83ce3b3238cc8db1f261abc0f283cd0e3a15942b9858f137228b44fd899b015e1c644f28f1d042219cc16f809301923b34399871f0e5a08d433c82bf0586052c51d87390cbe097c64e4739891212944e28f0907fa068a38cc62b06061c6238ecf93079a0f3c3578a111e7228b238cc1511dda3e2c3ec821a8ce7084416f822f0e321c7438f87390ce53e4e2478a3e8ce708d433983249f23054477a4f8f853a22e27c6c733064d3e2e0e18f1505ad3e2607b80ff00553e1e36283e49ef73dec0ab824a9f0b13ec2ea4f8380a207fa7c0c06902593dee0d28f7b04993dfe2af821e9efb28fc23a89649ef716dc233450d8a1a07fa7bcc0db04953dde1f784129eeb0fa434584669ee70ce419b84648ddb1bb40b84f7188d23dbe0e183c29edb1bbc37d42c1862a1cb436482c1020a08e414a4f6b8dbe1d2a7b4c6bf0e853d9e2378f0a9ecb07ac7a14f4b86363d2a7b1c6ef1ec31cdc1934f5f8ac20f0a7aec1d91e421cec3c884751e151bd635886f49eb70d941e24f1f83d61adc78f4f598dee1cea79bcf370685053e0a6814f00553d5e085812c9eab0a2c1274f5382a23bb27a8c6830d1619aa7a7c6df0f5d3d362f5869e9e9718bc16a8f498b661a7a7a3c58104693d1635f87068c6718cc16b4f2185f23c827a1c6b709613d062ab8f1c9e7f0c94325c64b01f71edc39a40f581f603d40154f3d84220b0a79dc79d0ef6106a247c6b1091d3ce62a187d29e6f1c343a54f35839204fa799c3231cc604b2798c63508d53cbe2f1811308351f4602180a08df31be43e84f2d8296188c1614f2b8b9a1992794c115052d3c9e1b184de9e4b39fc1924f23821a04b2790c6a506493c7e24684b09ddf054c2344ee38a3e0dc276ac1e901fa0672769c15d0c6a11a273fc6e30e75123e2478e7e9d9b1aac1924eb9810e029a758c6b90e811bd624584b08ddb1bd43764e7f83d612c2731c6f10e75240e36287468fb702243ecc09107851f5e0da879e8fab161c1e247d38b0e166a3e7c47509591f3607385b904a11f2e0198eb08f93075c48147c3806a3b8a3ddc6271d7108660f882188f670c64777479386263b521a2c32b06891e261958ecc8e7f089c769439f865a39fa06cc1f301b10c9e1898326846b0c6411a435f865e0e7a1acc32d06b10c5e196835e84ff0c5c13f4237863208da118c31904610e6e197839a857f) (ReplayFast.packedGroup 6 0x97c1388c72896b135412882bb0ac2155413884f1190631c411690070e2e12da109c02d0426338411684ed096a12de38281f6896b011c64280d1042633841358cbb096a334400980110e2e1dbc12e8ca3096e0eb422683e50b3a40b225bc4d50ac2094464e82bb200d084e25a8cd1008e3214068834b002600441ed8555075a113425b87170ede0f942d384bf0b3a328c1358cbb204240bc64e82130576094225bc011096a33442aa83ad089a011c64280d1156e2aec1a5802d002a004c199833107b61c1412e826b194632ec8178e95204240540fb8c9d19be12dc03a83e50eee003464784df0b661632666c4bf07c912d60088047190a0974651826b197640bc6668ce100ee0d2c016903103ee12d481986d70e9a0e742278cdaa06700b40238c8500220974651826b197640bc03b809d02d6336e1ff8cdaa06301dc382870b0e2e1b7404e815f02d6336c331901d193a153c10982bb06113336016822d09da40c411684ed03ed323e28a8513191e015c6664e998dba3a62818c5471f9140b612882bb058a40b2817c22d0446338464e8557203d40b68038c9ca057135410f5029858a0872813c3cd08f13aa62788ea898f70dc463d50258a8a153c638821f058a097c63950238d26166a3d4c7a90ad540862ab901d1f4e087a80fc2c5043d40763319018a03718a423150198aae15da80bc5ef09bd405627481f6a02715541d550118ac20eb2807c0770135403609e813503a107f6285805103f9402e1628250a01314241c0805306b9306e28483811835401e2a48227042540162858f82a0070e2429450018e221af273ec08f01220b5a5bbc5f31f352d5e03b85471cfa0e6a586c0390066318a581c9031d3d2bfe0738aff1606096c12e8b0c96072c0c1358b7695ff039c57f8ac904ba2af257fd00101ce2bfc51d8b569ffb1aa41918b919fe218025abcffd160609c45ca4aff9f8a2bfc595cb2b04ba2e4257fc4f300823a7c3a5870d16ae2bfc1128ff896af09745ab82251fed40060738b7b04ba2c42790cf211fff1b243994ffd84be09745984ffb8cbe3fd22d3c0d50b4d3fe6279804103ed3fde27980410d8f1b1c74f45a78b4e0f927fac4fb1fe715542bb4ff18e621f1a7f7c6a90c021f1c39883269fc31aa41934baf85f225fa02ac07900aa003257dc05117ad2a6e3a3859281cf08e407384f309e22a6a073cc3701ce2bec5d782711fc2313a7f6c0130042028a7f5c5490ad52ebe1058271175d3fa600c80a29fcf057c0524baf86360c74132824d0b5e2eba584ce9f1d3615aa57dcb2515f6082c5844afb86360c7459e829b15f62cc27f2c0131fc700840534fe186360c7459e4fdd84e22a6a61bc31b063a3de2612c4c709aa15da5e8c05100d9039e18d831d1ef23f740738041065608fc285831d14fa01441c387c30e821d2c3a18e790daa1afc0ff806d1dce0a8409085f705722c22073cfdd008208fc28580e706360c74138826b0496093406680210b3a13542d7821f15ea2dc461b8bd1184a07dc112830718aa198c2094c2586561c143b7879707ca15242a7844d18aa3f2c6124fdd84720c6c18e8f79153609c45884fdb845a07da7eac44f07393f4e1c48c0a9fa308945624c1b80a6306a7e6c38115412c5e2b58b170f5d3e362848f8c9f4702742398e849f3f03240354f8d86fa14a279bc06b1d473bc42944c2f95aa088c5ad4c1b87660d72607c6dd1d452e162a4854716d22e1460d4adf95be00d40178ad495bf2a5401d8a76958b2b145c28ade98171424294474f8e9e0e6a57dc26704e22c2211fcafb041208fa601c193014d2ff64df82a713dd2f7603a807716b62e145ee4bd7806a0d0c367806a97770fc423447558eaa1c025d4c0350e961d0c36a86bf00da0a9c7734311899a15da11fc311047e239627484f317d508fe1888afb11ca08fa5c0ce8b02512dd62aa8ec69543014c03649bd89aa1752472c31b154226f45bd88e504b62fd47d98bb495b704847de4a3b8cbe3f024decadb137a096c51d8b811f8201047e88b74970301047e8865f16eb2f1c5dd837906862e945484a3b80823f446078c4f0a120de455b8053147526f65508fd1172a26f45c68b8100822dd40fb4b8186363ed45ab82211f662dda5bac3791e6d08fe11f8adb9542097c133820716e9239612f8b7a847f08fc4728fd1063626f454d8aa11722010456d84cd170207dc1128fda9703300c5444adb80820c6c18e820500322a2460181f7044a3f72550c31b063a093412584cf0036081254dc31b063a2fd459e8b7a937b0c6c18e8b81167a303a472c31b063a313c59e8b8c847f08fc10382551751090e03a809a847f2b6c54a8ab3047e2a845c280411fa22a6c542837911c908fe020832b137a0e542a38243047e1c0c58bc70d03ed26f67e885091535090e348831b0d360c7458b84cd0ac6081400c8216847f0c6c18e8243047e26f258bc31b044a3c745424adb9fa20c6c5fe8bd7181601041c383430e961c340fb825d04b608b458b8bbb16a22b6a472c22511c9300e01a83810e161d241a04bfd8a120e040198bfd17e2300c5cf870698070c6c0fb825d04b62c445da8305045a064c56a4bfd974a0e043c44ba58a120e045d1c743173f1afc2944b858636087251dc789063a1d2c3a186d50d7e01b42958121055a17dc15c8bae93a31df43cf431195f6))) (q (ReplayFast.packedGroup 6 0x1b9620084050812310415d8c1f089e059404981c71daa2fbc01d8077065e237c25184a1094a2ca40b580d1088625a4079895b0dca0d4435c8c0900960db2470c0c90766238238bcc4d0e2e31042018b2911da127c250815f02d2124c3318bca8e2f24ac38b493382762eaa495c03700764094594471798a61c5c203892b07ee30ca495cc5317de13bc74f874b0daa1d043b7874d0576307c03b816511be167c227839907ca169c0668b8f0276110c55887af18120d4455047af839a128c34a84a51e1a0dac14b84cf049d1c5e1388b2885770aec61984178946128425283a9074e008426a83ee8577128425282bb1d962bba207c40316510aee0b2841716523b8c15d8bcb189a08b4347868701fa1c5c2078c410cd619140b789428e2f2f2c1368c528577059420b8b2901fa3b8c626822d09da28545b6854912661b5c36f87170f5e401c2b782bb1255285625084a5012215841d7493380723b8c626822d04860324558492b8c720c22493c0db11e316bc1284417882e1ee67718c4c882f03ac20b87b917de10141ff8c530aca024c3478687037e071c620819d0cca18fc4b347b9806e03441988a151dbd105e0b58c4102be1ee40b58c411d3a105a3dcc49f094218e424941658f7218e40b2849f0942124c0af88ed88060ffc1f8840116522fbc6198c53007e164c0688a148f731ee444bc6990d0e166a05bc0b3016e1ae23dcc7b9080605923dcc9251652059432e866318a61b9e1378bca882f0ffc5f7416582ca3b821a9c2c5060d05963dc8b29204200f40b2815f0606105c32f8c4d04ba13b45c785af04a2033407986e70e8e225c62087b91652105c12e8b8f11ee30cc2d7902102ca0c0c12880cd0cbe3134276803d11be128425285cf11e224ac4998c09089e0f741a98c1e912f127c25185f708960dd4202834317dd105e3dc8355165105963dc8b2902ca0d561388c5282cb1ee4594803d20423b6414d8c4111be29bc24f8495094212942de865f189a09742768b8f11ee30cc19880d10b9e23c46048417080a2fbc74f87410e961ba4079816502c2225c498892712660d5435386070d721f1405981b4912f1ee4594825d171e23dc6198c4111da225a47bc4a309422b32476cc4111da1ee4594825d171e408432f8c4d09da00f446f84a309420cdc7678c3301a20f741a98c0911e3173c20284a509463c345a6849f17de112c1ba8fab15610d4e19884a1094a0d541a9840517de3a7c3a087970d72151403983ae91db127c25288f108e224a23dcc4090f71225e2278c1e8f731ee4629889715de010c08180db04be2e3a44bd0210f72310424f88ed112e11c447c80971131225e25088f7012e225a476c8ed04be088c5c78b6d14370b1418247b98f722e3c12f8a1a8f7340840c98aef060618e476c8f7901b609d41408251169a16742d78c5309e200e463985f70b8e1ee43a48e9f204b101c5f74c738072127c251844b080e0dd45f78c7315614086810868f0d0e10243345021979631040df81c71652067c0b688eea03f247c23888ee9db33b64629826717553b86620849f1dc224847ddc46f124922761e6889c9dc3128448f4ed997560994754c40916513a7625084a51d960e9c2b883a91dc62bbc2a284cd16da00646268ed1044e302419684eb1d3a3b7a56ec0b91e8d28de25184a1146211bc51b4a1b8812314a50aced901e5237e46f844315b9237e24f84a50946237c4658a1b079a285274ac19501492e9625188d5094612945d283cd144d2e9624f84a314651b4636d86d095bb128c48e4ad383ce1aac310846f05e63ec407dc0fb0c912b2e12e8aca94f72bbc53d8ad315ba09ac5604add95de29ec569840904da2be2566c3391d9d29ee0208e9509ce0d0c3a087430ede1afc75485f714f62b04566827115f12b360df81c70942129432f8edb080213542d685af15d206745728acb0b4e113c57083af01223b841864a7b9d2a010427383430e861afc75484a30bee1d2c36a8fbb08122be43a08e79094a099c5668a7b174a2b747868ac3200a3f5613a82b89e7f3cfc56e4fbb894612940908a7b154201b456e80511e7f3c345614ee389421294756c555074d3aa627384a3094a3eec56e8f0d1586142c2958e95870e29ea66dc5dd021a1aa415783270e6e1bbc3bd87c1025a106c1c0860498fb18d40ae82d698e7014403686cd0daa39e43a581ff09660d0a584c6a50c423cfa25bc54709d62c2225ac0611dc50d5e3578eac86970ac414b4213842609c410980470b6600440238357096a0d2c10984f10b3e00b40fb87050ede0f9422683ad18fa113c66d434b842613c41ab8047005a004406a80d118e612d425b8011008e0d5c06880d518e612d4109834b1906011c01683ff18fe31ee31f8ea886970344023821306ae09b463b874d002203546398a8114fa004c1ed834b0cc6196c63f8c7b18fa0eac1d68fa704a2161c7a44c7ba04a323a1a5c34b0aed12d6114822318ee407c63843578426011c01680130a8a12d41ab80d501a231cc63e8c7b0e0a1d346478cdb87fe31fa63dc4f109aa31ea1abc213096a13542cf8349008e00b4009800f19b631f4278807706ae1c142d98c7b84da094463b82c518e2088c0fb4357899a1514198876f0f2e1ae41f1841506ae31ea66dc2710425323e03b8fd48eef088c64d44b5802600b402384b50b67) (q (ReplayFast.packedGroup 6 0x128409d84430c322a3c1c38a1e8c77139c74f874b0daa17f431d812102762a3c1c3806c8c7717f42fb849f0946112c24f84a114723ea448f41118206057c813809881ab0fdc001849f09462f845fc8be509ca167c06a85f70bfa2e7409d844b081e04441978c8f0ec21c02207c4a3094a142c2848b431e1a2f6a088ca65000617e42fd84b906ea167c2728111173e1dc2088c54b092a15343cf877d089e0f7c1f28111083609661a7839281ef103c04c40d597f20fdc5f2859f00061394532849501aa097c5bf80f70972153c5af82590f461ed212cc5c70c72190c1a98bb881ef113c2cf84e5065e323c3af87610f621b1438085c707be0f9428285070a1218ec31e81111e7503565fc83f717ca113c00186870d2a0dd407b861901aa2f6c1c08a9881ab0fdc5f28077094612941b5836d099e012c54c802f01aa2dfc159890c81ab0cbc2d180d5057503de1ba849f094612842528a4d14aa112c1a880f702762f6c5ce87af04b22dfa361c0c917ad178625184a516aa3c3460945a7800a000c62385a7080e2fa42728e9f0e861afc2f085a50a5117861c38aaa8b4f00ec2038be88b4b128c252850b0a120ed65a58f0d180d027632f8bc4800b024c00181bf038e10245918b1d033a01dc0028b2f0b4a169c1fc8b1509ce00ec74f87410e961b7c04e816f076a2c3a2d3cb23012606fc0e3819d163e113c24f84a1128226840b78f9d161e197c4d145a588122c8c58e8005165e16941148b0e8b4b13ec32f822320322c022d1c44f0b4d0ed632f876f0e9a0c341fa8b1f089e323c2d3854f160a0b14580400580ee000c2718547076a2c7c1fc8b1500763a7c3a0874b0e8a1d3436f87ad073a08b400243b58a8e0cbc647874d0e823b7c2028b14816f036c128400580ee3e8a001c00500062bbc05b8229044608b45e58b6d189a197c27d9018816f001420083b50b4602dc00181bf038e12840ce89408b47102400243b5800a3aa40018aef000a05ac1da43dd8b5e402a1dac401188102de3618bef00062bbc01d800507ea10042048c3318822ca4227816b183e28547718b6d189a01561138b391ed60d12001c0050006048424f84a308122ca402a8375089618545d58127156101563618bef000a1024594803f0802310419f87410ede1d341fa8c3301a2015405b8c1f089e0ecc1f284bf072d02de2508fcb112d01563a5874100061b440868005080231041fa8c33181202dc22783dd183e178402a877f083502de60487470f0a1d043b7874d0e96000c368810d0d862fbc0028409165200fc2008c4107ea30cc068832b14de12541f284bf0b4a168c20d877f0efa015460f8397073a02dc1da807d0f3e1bfc25481d508f1015625284a31e1a2d3400186d1021a1b0c5f7800508122ca401f83f5186603441958a6f092a28545b680551562049402886ff00f600321eec6d1000a100462083f518661b0c5f7832b0942113c1ee8c1f142a3f2c5b68c4d0a9213ac3cb46d18d321a1c25086d1183e3f2c2cd46d18d862fbc0028409165200fc2008c4107ea30cc068849f09461284252844f07c2294c52286c50e8e0f2419f46c3880a0012207c6d100d50d5602b850f06b900160028bef06aa0ffc62083f3186612842528ecb183e113c25084a51452127c51c83b3079230241c58a0c86ab00145f78ab107fe310457781bf038e101c594819d02d6032445042bb8d8a1b0a002c04118a609c400240d383c21a9c2568f010c0900160698b2918a60aec00285c5080631042278e9d183d034e5948c530576167c00284ef1d3e1d1c3d885c701a6113c31f87b9183d0aee62984a309420aea002cc530946128400282bb98660ce47678b8f07ee098459441658ef61bea002cc5309de3a7c3a0876f0b3e0f940688b29000a034e2018c40800b314c55884ef1d3e1d043b7859f07ca034459480d3019a002c00183df021a1d1c3c2874b0dbe29bc24f84950942129413380050c8617145e581650882296452681e108ea04a44b586eb03261b2457780b10131059659480030242127c25184a1094a059423c8a1d02be0dec0818c09001e0db20b2c1e102521bbc39b8f97070a27aa002c7850f6213bc19d8121093e128c23b85c71f5217dc22540038576307c372854702ca2fbc1aa8c41081e30cc22780030dce314c2cf83e5001600141ce87590689000e2a387730d8a1d743a3839d00060d12373cea902ca2fbc1aa8c41081e30cc15d8c1f089e1b942a3803f01a20d143a0874b0e9a1dbc374839d0b4e03cc03f8b8f02be05b45b68a1b1795103e25184a106723b3c5c783f704ba2ca21aac40f08020d520b2c40518a60fcc619859f0576307c1ff840702ca3104594875f089e03447c3416587e630cc2028c530576307c372856502ca1a3c343849f09420ffc2218c410cca113c31f86e714420f2452d46e78a8e113c1cb46e58dca1b9c2028bee8dcf1b942048b29007e1b9c2798e9e8dcf1b941fa8c330576307c2008c41089e1024594803f01a205942228c4d0e821d2c3b786e907ca03cc2ce816d1db62f2a372c6e51882100c3738b288623130c18846e78dca31046268c53093e1284476815f0926198c37346e58dca2bbc62681650e2e2fbc46fc4fd08863a4238bc46d02ca0cec38b8c5304ce24ca38bcc5309461284594841306723b3c1308b8e8dcb1c5c37283f51865) (ReplayFast.packedGroup 6 0x1e425084a5024a2d1c50a87af166e2b0c1d38ee30a8a2d3c11387a8824b128425283b3089e28a206ac4a309420ce47678b3b07ea09845aa40ad8a46049406080ad07ee24ca056c523024a03040b385e102ca2d1412f826d015a035426788e082cb059c2f081250946129478681650a46099c3eb889682cb059c2f0859f0662148c09280050c7613a403c8b4f05021e5c3d08164850315142a387b5168d059e092892a82cb23b4274807920050496476827104d6099412e85e1112e03542d7861511ee24cc19881251db6081c5a781650e161d243e18405168505965a288ed006613a480a8fdb044a18ec59b8085058a087c12884cd00363b42092c4a3094a25a2079c1930fa102b612f826701aa225c140890c80f3142c28488ed0a12142c2818523134601e42f080ad000a030431d813b0086097c13680d501b6040c0c988cd177902b6284850b00f217844d0840f070e00d44b58507096612ec24a826106861d043a5876f0dd21b5406a88f7126602b406883e301e60f940a38164815b142c28480790bc2098406a88f7126626842078387006a12cc1a187410ede12ec07683e5024a142428589a1081e01e42f080ed015a25ac09184950a0e12ec1c3803509660d0c3a0876f04c2035447b893307c6106c3bf86ff0ef61d0c35f850508aa1e742fd852e81ab128c2528940815b0e1c01a84b306861d0425e804d0d7202b45eb40798a12142c4d0840f070e00d44b58507096612ec25e84a3092a129420480d508020fd41a185a512661d04068876f07c60f94227845102ce28544e781250246106c3bf86ff009a1ae403c86c2939f142c28483f5126610042d284bb0812035406889a1081e0e1c01a84b306861d043b783e508a20f8c3a586d50dd225ac283849501e60596038806d03ae013c02681650835268e284850b0a46225c13385e10ebe14242858265112d268629189a10a12142c13884050bc1268620380c092d7128c2528a691e1a298a4b4cbbd1e1a2d024adc7450f5a15a24a0cb831e1a2cea499c4a3094a2d247868c009257148c3af48ed8946129454f8f0d1505238606080db000a18ec1338897119a081c5a248cd8086128c2528f0d06d62d040c984430205225e25184a517423c3459f47d7881a1d7c2f087d7112e17823ebc4a3094a3c343eb489784be2cea3ebc25f170518ee25184a51e7d1036060813b01821f5c3af840d0c751f5e06080050fad18ee06d868f0d0e071c0218103032a064c16b8669184a0942206c0c101b600140df81c70aae26e478e821b081a0b14008863a8faf29ec2038ad88f63064c73d47a38daa1d5a3afc409018300140018ac10f622cbc060875f09d2030420287a3162903061ba80c1162a1ee627e8e908ebf2cd43af84a1000a2b043d88b2f1f962c74197800309d203543dc87990d7e13a406a85288f7312840028ac10f622cbc7e58b1d0a8a153c06c8b008f6b12842528087075d1ec62b288968f5f12842528eca8f4703543cfc0410ec32e8c1a1475f894612842cf85a1163e2b345824717958e2854570440d94f6103456c470189c6273a37dc24f05b11bce15486e78252398c19146e59846113c61a46c396c23c3459b463d8042040a31dc1a10205001600288968bf308b41118b6e800b3b8c00245c787660d522d3cf69068515361c387888a970e1c5d44111832e0026331830e800b00142018008821f079c35583271d823c2a004c00500062c7400483ff162a139c01d837906861d0435d83b320122a02063c0510d850026004800481830e1c5404009800612942518b191e1a2bf454083ff162a00242008b3480131394028802f070e0d0c3a586d51f3d001600184a3092a1294002800916462c7452f8b35065e01dc27280c1162a00ec74f87410e961d0c73c874d0daa1b7c35f80d50b4e0e742a5854d0b8e2c647868afd150201441c380c70d723b9c03681ff021e17e42fe85fb022204a22e3cb3516462c54272803b1d3e1d043a680770b4e0ecc1cc45a7894612842278b1f06723b3c229c25f1609035625184a50a16142457e8f0d1631030600183f3163e113c25080d515020e2406040d5894212941c58b1911c22a02004c4070011030606488cc8013169c002800307ee035419584e7007600240608c151852167c74f87410f2e059e25184a50a1614245a38f0d17f5030601d800309ce0cac1fb84a3092a129403b85c714d630ec06083870f861d043a587430d761d3436a86bf073a0e6c229816718023c345a483b78a1614a20b3c50900a60edc0b383168b8f00ec64787591d3d03061fb8aa68013169c00280d500060fdc25c8009182a30ec03b854b0a9a2a9c1fb80c90181059e295806d0bf217ec4e88fa48183030401d84e71d3e1d2c36f80c7070e1d0c35f8a6b092a02640b186d117ae17e42fd804f0fad03061c384e7009a0302004c5a7000a035400180090b8e2a8a060c0c117ad031e01d8167018e02622e3c3870076139c74f8743097f1afc3ba41118de619fa004c5a7000a035401d800309ce3a7c25c800915761d0c35f84e7070e14a2004c4bf000a169c06a803b0006139c74f87410ede113c1f283df019a00243a680770732168c2a787430d7e1d1c3c287b10e961b7c2a284b90c76171c32182670c7a1b445458a93150e04441628011043d1b4627383870a5518f600186870d2a)))) (q (q (ReplayFast.packedGroup 6 0x365e6cb8385190133366668c9507063262666c3891999396672c8cb7070632c272cc389070a38d2727c22518b937c61118df08eef1ddc6364e379bce088471b46cf8f1200d43674e4d807a31e2648c4eb1cb125461128c90929708946e742e792960b9c4a84e2d855e24824a5c94b05ea0b844bd494b927a0b7c4a54ba39746112a715c22d1c59377e1168d2e9a6334c41118dde8c071aa4301832693af0ba44ed49018bba2b0a228c45113ae0abc4804d7189e63eba6b7c37b1a7d33361c28de4834f088c0d34bb99e0e2ee477a49d788a2275a664c5c51f2e180e7f88602997b3fc44bb47cf80ae07fa095c06902551a8e35187ce989b1aa4626417385fe05ca545c48b1516307c78240e58b8a1a8c0f182ab1f623fc40724bab81b62eaa580c18d03dd226e44d88c3055a224244dc2a90556226a45cc8b91602230a45cc2ab1f1d22de3da88c6911f22e444782af054e22da45cc8c311360a8c45c4c8f836e12c2639c1d905e22b0a629c36500c5307e34686851e55218e4358c1f10c531363518a0685cf0b9c4ec421f811a087a620c23b13a52cfe0f08b3e986b11c44fb4c338a2e0dca5ddcbbb08d52b1e73c900495871aa456149c98d522b1a10fc55b043d213e086810b13911fe6734884f055a1fe2338c10d0ce1308e15589ca983f0f2442a4a7b88e628e225ec5d3097920ae1798a7a82e30764178882b1eb205c260ac08301020742604c00f002202fa600c05b06dd2fee2ad821a97df0e4c21c837297cb02340e84be1801e006405341738c4211cc0a381728f1b1714353878c97b7156c78e477d8efa1cea5e5c5dd021a2e065c086049033121c40c4261854e0784353826105de1cdc39e42618216177c1304bbd88da104a415c1d905e20c8a37cc0f105e2075419187370e761bbc37b882a82e705cc37c8ee892730bc416e89389773056410d4b91855e3e5c2e28b90971f03c45c74bab8086040a594c1f103ea0a4a49dc55b01b120ae59481288f1b1e3425645e18b161782414c2a90ce1209617f893a90330fac44b467183be19c2373c339066a20945bb88188ce303c417886e68c0f20a441584de8c07181c3388602975302fc0e847b783b6227a3c6c78f0f1a1f043db86010cee3ba2570ca13079228ba397c10d15c11bf639786fc8c8f1f043db85c50c8d2e7e5cf844a97470fcc2144b9f87d22dda545c5d315152e762448eee971f2e043004b83858a3c725bfc9b7079a26ca5b7c3cb13252db608e82988f471e8c0354b619b4e0e0c6cc46478c8e19dc300412d9d4e04b25afc47505f22a4a5aac1c105311bb607886ec969f177420d47bf8f6e1efa376c1d50dda04a25a6c48108d12d267868392951f014c5478c0a968f3db40944b458c8a19047154b4387d2112a5a0c033139e0e040298eae967f1a9c59dc12d1d16180259bc11d052d1ca666e8e5506f6396a2d9c3030cd50c360718728834f00e474c824282f316cc642825d194505de1868468825f05dc0d38178825704bc0d4812a965306b40b94b0d921e27a41578a10960b112c1f8842896030a8445b4afd83320c3a577c6a915c3077c7994ad982ba0b62367c6cf00e107f628581fd0cdf19bc2944ac783be2b0e1918ab19fe21812545c68d0d0a2a2a186c15d02a60c32476c05f08460dc2394c2c704a1098637787290f8223b409482610c011b36366806a92ef1a8c2e2860092eb25d44bb829d130d2a9e1628506950f010c5434aa383de07424bac2a1055625d2550c19901492a7e24880a495330e041c38e4e95273c2c760873c951f3bc40354a8b89161992543c1931fc6040a541c6cf0f1129ee2e282ab1c3d25fe17982dd12fd29be04280a294d726744be82e3130529a616b8f9302b2029a532c383068112de01d84b694c715641d6478383c61e0a52fc4e32005293602e8f54948b07747ab44bb88e212ea510c0391fb50d5e18d8356943f00ec74f49e189d63a124e8c3191fbd1ec608d87b08d8717cc36149cf806640521a5c115069527160208b0c8e7b1aac39e49a38942271206ac0d5169926860fa81f312d70c1c4b4c30f02a20b622a6c4e70a9925064f183cd13c124ce0228eb8925713e474848cd890e2332476c5df04f923862418f64919b0fa444bc15308cd2006349868d0b763c123ffc05f06d91f5e0e081b903390ebe2ac83ae8f87016c0e847b58f6a23641e58a2a8f6b0f3c1e488d28f63080414b4783863e3b243d947738f061ec43b9837d19851ec63d88783870a1e0a3d8c77319791ea63d4825f04ba366a3d4cd6f04e238223cec79d1c2209c46b8479d84be09746d3478387120dfc726477387060ddc664475f9e92094237fc1df02511ba60f883350a3e265a361c3f51f3518ee3ff880109bd17ee3c187728bc3162426f45a5811e11741d64507810a087a25ec6850d1a199225dc14703b605d2228c2a5054624d2207c6a701c90f9625184a108e228c21f1c4a312bd0e9e25184a10b5a0fba0b2c5230ebe059420280d504ca081c5ce428181ca089e3bc87bc82cb02b41bc84e70a461024060803f02ca0d0a0b3c2c51f7d05963a186bf1f19035629180d501820014561804308122d5412f826d04ce2cec5a08b3f01b61ec206ac0ad01aa2d0c1bc804109ce0d0c3a186bf00f214a2092c44f199a323a06ac0d5169210145aa859f09ca0ffc5a580ad065a) (q (ReplayFast.packedGroup 6 0x1d341ac8399181a3084138825f165a2e4c02380db061a3a1c1a3839d877630020cac49d092e08b41e887650ed61eac3d2856b0ada12e42e2852680e7002c27e84f909c20334625807315da06541ce8c3f07ce30c41fd8347164e05ac4ac439d8932125c1a38a0f08fe28320cacc4b032a30fc138826d164e065c5e4419582be00e4116849d0932125c31f8b5708f630743c386df167209b45b58bc9043a0c0c4ce40738016011427c84fd1896033424c8497014a057c0ca8c3f0c7e028c23d8073010e1e0460e874d0739065624c8497033212245e48641147a120c520409b81361c12005c3df15720334005819504da2eda121c49b092e26544c584331331065633182711626065c187400b87be2ae4066800b032a0292005cab915ae2ae45f980cd0016131c24e849709ea0f4c3b686df045a00e4138824304da097c5898b5d176e2df406d900a920717ec5f144f59572032454b43df819a2ae45f383df17da13d45f983e712062f8a1efcab907be033253ac19302762eaa1efc00b093a126424d849718222f8c2cf83df14ea1dc2608c00b093a125c57b841d17ef2f641ac87678ea21d9c1e84bd3810e2ec602180a2972f021c0514b53893a125c1a2c3d10ed21e141a24aa7954e0372599c76501b9286624c849b092e286421d8a5295ef126c24b8a0b087628ca244c499092e12242478a388733127424c8398957303340058bd29553021c0794aa79e7e0cf2005c00b154e0e141c18aae954f002c5f68a7f87122a5a0cac19503322c4c1378bb68bf7167c24c849b07bd0f9e24c849b0b3e0d142fd83de868b126424b8af680170d1453f8be309ea2fcc26284e1152e00cc0058ad701361c1413681f7176e089412f8b5d154e2df204dc59f0932126c554400b8066167c24c849b019208b451087050e161dbc36e83e70016026a554c76f07bd29fe1a2890387ee09c45894345870a2ae424c849700820d1455283f714fe164c3a3878507e22bdc55443458932126c2cf890306892bde31f8476957313d455a490392060f7a066c0cd188a2ec222cc081010e0f0a066c0cd08b10e5e24e84990a8e0e5a22ccc2701bb127424b83d0819b03341038b52819b309c1058c510ec61aec1ac8c110ed61e943b686d5019a2ccc55c803101ba2fdc028850b00d6297c0648c5715ee0f861c587b886b3127424d835881bb309c7dc8c45176211640668b33184e0f8461c849d09361d0435d8e79172e31441c780dc972f2ae40668b3304ba2e5c0d2820704ea40145a94c45819a09945994459819a2ccc613803f0932125c22c8c45067e1d1c3c2847902be05ac0528af688b3309c24e84971eaa116253ac76507a10e6603b839888b303345998c2707c230e401f8a7506820d0c62b84e718a2126424a849b141a282c22c841f0b190f8601f833f12060f82613cc2717ee0e1455c4c2786ea03345998ab907120dfc6288c1109f2144c1a6800f008a0dc457b841d019230e41f0849d092e1dc43b283d687c3126424d80d107c12dce5048a0f06b71adc3e940dd95723044029835a819b3e4424e849b09e62ae47cd80cd1822014c1ad86bb0e821e22066cab916e62d4c030833503e23e6c24e8499092e3ee43a087430e9a1dbc3b283d301922bdc02180cd005601cc0438399184d033624c849b019a03741f08c3897a7127424b8f5696e701447cd84f31f3a032457b8faf1f3613cc01a8499092e0d0c3a587470daa1e140368121150e2f4c17d822105fa2dcc23d8e83032a31127cec4f315f63e6e1c28f91880e2fda1cec54707393e3e017806a8a97142c02887410a9639e47c147db8b0e1f6c3ec48b7916e283c1e68a089f1b2f6c7c3c21d07853e0604890109edb01847b64f7f8d6e161c25881bb0789399e00a80230145379673382049adb09c412f8d6c9bc7378c6f283811929345612f8d149edb147c1b742cd859a3dfa2dacf49049916c62da85b10d3d3d6627e834c9eaf3ee47aacf3f07a10f661ec8f3f8ece1d122d4c5ab0b521a7a79dc62b05b13cce17b8324917723a417188ba8bcf1cdc3bd8fad079a302c740839e8bcb179c2f284de948b078c1518f631489141e2ab85069e571acc78885e50b921862792c5dd0c093c3e0e483c48b0307747c0445587460f1a20cc2af1d7d01c62c0831909321cdc39d87330ef627443cd8455083101be0ce809315fd0006038800100dd3c0628d869e9deb081c09f4ee983c60c92773c115027d3b860f18f2501953b7e02d83be9db33fc41904ed19da2260417989909da30bbc17e89f0904303f40cf481f903e20840154ecf8bea1a7a764c36b00b70dc402d83c295632ac419340fb85e61a9407d8f968cdb124433645398d1a1a042cd45318a6214e44cb4ec1840e0a6275cc5330a76265a0b2c1650005293606f8a4c992315946484c4d8d4e31325a6c629169928862768a20903318b440c4b9d8c522e7259bc5f3166d3ace1818f9081c30cd40704e279d66389a757c6a709593aa674d833c9a633a9c6984d05845a08946824ea784563a9a49cc939130537c66f88d529d4f08b41128d029d3f34bc1118ddc9d3b08841148d048bff177c2ff4e9987e616ea745cd2304463752727c22d1c9d3a16632837918d5336e0ef8cda8e5701fc3954e7b8452088467c4c5d84423172734cf0f2025398e27484ed09e639523acc7590735) (ReplayFast.packedGroup 6 0x26a109c39703da084c0e183bd1eea10a2109c3a1072e07b4005849707f6084c34685ab078a0d8443383370016125c26f84ff09ee0c345074213872e12541f4846703820714109869f08420f1222bc3e709be0e842344397872e07b60f683f58802002a0f6c42b096207b400585bd0cfa12640d581b30cea126c1fa88e313fe24bc50c843d00d2115c52a43f5896207b40db800b0b7a19f40d581b30cea126c1fa8af713ea2474034843d146a115e1578b3a87eb002c2de867d035606cc33a849b117e225421d843d07ea232c4738e891f4e0abc45d84568913126424d89ff055e24ba242c5ab0b5a225a240c38506fe2f62186c481061a2fb2214c1cf0392125434f8429066a0d9c005849710ce0f9c241c4fb09ee166a214c42908be0efa240c38314fd11ee1538b3a88af2cec1c489c887f7162c1b383c486bf0cdc27d835e82af055c01543458c960c8a0cac3bf07821a4c066c1c90851026e23184650d1a3dba039c15d1e61002e1fd8073093a126c24b80cd0136002c5238a5107d2121480d400b890610c4217800b00e60fec216809b019a125c5a1819507860efc0e1833508ca115c2428888832b026c1fd8b43019a01cc24b868d08c61214520409b87f6026c24c849b092e294c2168431085e2874498834514b103361fd80cd0932125c2418195085e171452c4345892e12644758069068906562418195001601cc1fd8483092e161c1df833510ce115a235c6b108d50fee21583fa88d712046478b4c88af0efc1e1841d06ce070c23583e78c5a18c426f40dd8b0e0f0a039c4830856120c06e809b0932125c0398a39086210bc1f4845680e7026c03983e707e630c21f3c49d092e037404d8073187e28ac24c8a390742219c5388483066e002c066849507ce11ec62540738906002c24b8489072201cc5078431124201a446c44898906125c06e809b091210c421784578826248451f80eb055a115a244c497093228e41f48483892e126c51983fb813619f40d58675093627d421e843f146a0fec48e445d893a126c51344578cfa06ac0d9867517010fee1578ab087af13bc50f43978936125c51940dd81ba126424d8497146611fc5184359811e0eb21a2c345055e280a1a2c67d035606cc33a8e8c84271a4c1dc842881bb03742158212861b0e145574213832a002c109845d066e125424b8403086210bc243842d07ae0d14530886706b20c321a2c345019a0e5c2fd86c515350f5e06683970bf61b143a3840301360d142c98b26872f10b4243842f086206541a2845d08ae084c04d800b18620cdc1cb8a6d092a0c321cbc49708420d645ff837710b50c362c3839706190d16215842d092e0d14507439788460eec5514345819a115c21583ff17c617ec3b8876508620d121acc5110bd6137a1a2c497124212741eb8069152d0c367878b04842703741d08195893a125c2158a2a81bb126424b842b1471026e186819506b2033404d8213068a2f7c1cb87630ede240c20e80dc872f084c24e849714fe0f421a2c21314fe0e5a186c3ff032b0fec04d80cd061a0fcc0ca8c2a861b026c066849d092e0c341c48344861b033404d83e706190fee066821317ce29fc0668b5301350d660668213093a125c1ac8bf706b2033424e849707e6120c1cc435986b2033404d821306fa2f6460283e707f50d66066821306b20df42444359819a084c1ac848987fe2f621acc0cd04260d643a986c507e20ffc481421389ca0e0c55340dd8932126c22b8a308137084c06e809a89071aec3b783590bf62ffa23bc5530aaa118a1afc55509bd0376005849b092e03741a6843b085a28ca06ec49715ee0d242158a0e8137084c06e809a8487163c34f40dd819a1394553409b84262fcc04d835f15ae03743b487850016033424c8497048609b41118bb716ba406480e863908ee2f9a1afca670a46002c24a843b06be15dc35780a50912161c7338483066e3f2c4d185b11e4e0e4a241cb9d09060efa244c49d0932125c7638b9d14950d7e24e84990a8a15542ab8bdf16ba01fc1af8b330eb5120e24e84990936125c5298361149511ee2bb85870d5e18a434f85eb202d026e5338bf30426033424a8a970136273c12f826d04e22df45db8b1301b60f4c56b822316ba0b142c785970ebd0f4e0c980a48137033424d87050d760d645ec809b17c6107450542138706002c1ba8389152e01ce1a68e9114f2084c186400b819a002c27c84fd00e60f4c625838915690f4e1e984f907e630c41f383ff187d0fee1f98bfe87a70e2418683ff03290c361f98aa4832b0f9c1388407164101ce00580cd00e60f4c2708195061a0ffc1cb83fb182e09b41388bc31642064c4994397893a125c1cb83d10eca1d6a1fdc49d092e18fc1e887650ed61eac3d285690972297a1e9c07307a6002a1efc6b30b350f4e27e84f907be0d6454e838b07a50f7e24e84970ecd0c3627e840704e22cb20cac30d09fa138424e849707f60f443b186bb06b206541c58c0c832b127424b83d10ed21e140af83df032a09b41388ad1032e2afa1fdc4fd09f20f4a1efc499092e0654573863f08f50f4e24e849716e50c36186849909360d1c1e9876f0bf62b8c50583e914190f4e24e849707331d8c1e8430d89fa13840ca849d092e0c343b183d301922ad2186c4fd04ce2eb41368bcf14e6131c26184950d76))) (q (ReplayFast.packedGroup 6 0xccc19c802508da19f407e8412804b3bf4443887d004a0aac2e286210f7e25da24bc44310be21ac1e787ee804b0cd419c85dd0bbe1cfa00fc029003e009400b84968ea70cd419c810d02161d4a373c5dd0bbe1b9a3d5c48d102119266eb82231a49188631086a50c911e4e0e3869e8b4701042798b030b450a4e2f482928ee30544168476d8cba15da3b5c03309da2c5a2a5c54b0a991da6273854d1ed2302a3b3ca8300d91d6e22789788eb30a7c287c50f0f9d1d4e41d8b7710f51b6e00f80170052009424d46b5866a0cdc34c467d8d6a1b6c40a4527890e19f227fc52709fd1cfe41a8b7710ed1b6e445847111051b1662e8c608d8334546a846b58d6a11cc23a887c8d6b203c237880c8d6307040dc819e8d33161c1df467d82a63dca33ac9e51d79196647887cd01c63a22325cd9104e2392a323c6590ca21a7a318cf3f07a918b620e84128bf7194c188445f88be104a2a8c5510aa61a7a2f5cc151751179e17a88a48ba313144de43a581760e9225fc4bf0e0d172e01d83428b5b00ec2d5c4e70a161d821d2c3a5078504b6086812d1f59164e2c38c328ac317cc5b6453d8a3e081c74b82048a6b02442b0821a8a4f097c13682711ad513fe27f825d04d6380227fcd9304b635ca1b4c58706d20f1227ac21701763e32277c4a31e9913867a48252884f109c1b9449d842e02245f2449b9092211401544978ffa1fec01544899a8e088c6f6448185560aa4491447b83be3d8a22ec555075910a6484829f1381104629a853d09bd0fee26c84cb0aed0fe61108d0c87eb00ec1a18f6b01310ef64bf82f705be279a1dacd6d1c0e09746cc42bd9306266c15788f484830aac17985c504e508f66828de7044634ea0fdc23d057a00e45ee83b503f608fc18d831d1ef22dec11d8817048209545cd820b17d62a54028900120090af60fd831b15aa039c57f8fc516f62d6c15e8b5117690ed61fa83b515fd07ee0fd823d962209747ee41fb877a08fc18d831d076a25bc40d81fb07f22f7401c8f7916f608f412a86b917361c1410588e503ed0fe656a80e716f60fe412d8bb487f30c6c5a843b586360ed41fa8bb516a22b521dec31b063a25cc1fa80e715fe0ef45bd43f5812608b46178fb517e10ef618e831b12e60ed45da830504be064c5fa8ad5147608b45f843b5845608845f88fb516b50cbe2768fc914410c3618d831d0495084e0ef81e3113103ce1e787370f821dec37782af0d4e3eb40868f25081e3e6427280530bcd033e7a78b38813b027427684e90426310a04ec0cf0f5e306404e80f3061a000c555803303ee1c243d685951886151c2b5430d813a01e429487a70e1a273c55540f3819e03cc5f486990d0e0dd43dc859b019e03cc5f48375125503ce1868aaa819f2aac57480f3188e13c40678c19013a00e40fb870b0dba28545b38ee30e7e310a0d9c0c9034d033e0798c4709e22ba403b832f036600e404e81f7061a1c143858be90d721b4c0678b23000a13e4064806b06ea3ad2079c1b301e50c3604e84f307ea3eba0d9c4a3094a014402983b481e72ba41868c19142a2d9c03a80f317d20fe4616833103650c36574832f00ee03cc5f481b38366033c1de41b38072027436086db1d4103ce01c809d09e60fd43c4874b0dbe3a8204ec0f3061a2fa4195804109e606cc555809d1832104457483fb000a01dc067878908523ac2208c0f315561044214c05102ca08245a54411861a2fa42148c43036613cc55587890e961b541158bc508220104079806d02422a1c7f68b2304ba0f745c544299372104604e8c19155606cc1868be909e6010419584a3094a2d9c110822300fe153c5e28ae903da1e241d987410e96301c36a8f0d1696014403686b9024203b45438b22813b03cc50a8b67044a02747fa8c4287f708b42ca8c4283670c340d98be887eb0dd425184a5070e0dec001809b180d0ef62088b22861b1014079cc4701e62d9c1108223178a2ba4138825f04ce2c8c5c58a75174d07b63ac8fb883670e1455540f3988e09c40d980f303da084e2ca800281e706cc5918c43045a03ca0f6cb230a460014079cae9010a03ca0d9cc4704da2f1204ec2250442027462140cf81a2033c5c588f7185906ae35282ab0f261cdc323873482b717442e584de8137144c1b5400b801610ac04d845c8017026c24e84970936291c216800a82af056c0ab400b835607b424d8497093a026c523800b142e0ef420e842108020c3424e8499092e292c43a8873092a144c1f38467038a3b720d5c4970136127424d8a470862125c04d849d0426285c24d8a47001616f433e81ab036619d449483f5149e1014361848108f627521fac4970136127424d842f148d084e24b809b093a084a1dec40500150e5e32f857683db026c0f6849d092e084e24d842d148d07b600584f709fe026c24e8497061a285a04dc00b0136183c1cb82130d0219f40d581b30cea126c24b8a330b7a10c446681ec8427084c1de83f5085610fc24443f5892e126410983bd0936294c21882ad12610ef610983f5072e026c24c81ab092e1abc52d83bd14050fd600585bd0cfa19d430043bd8f8e1cc47d843978d6e026a109c09b0426126424d849714a61ad452a42138856026c0058499092e183c52c41ed92c6248451f82ad171d033606683c481370fd40f68497093228e41cb821307d2) (q (ReplayFast.packedGroup 6 0x3c7f443e387ca0f8a149c0b11e8d0a4622d845e84f30ab466442779cf636ac1118cfa8487165c121410384e233d2013cd57044637ca011c0bb017a1e7a00ac1f503e2005414d8023004e040c13b82ab10063c0c41b410384ea0a842ff402780460a4c22286f480470ab414f82a904f100564118589002a040c3f38587013e132c26c80230606399c2bb80270416166a013c29109a63492011c82f0046084441f40238b1200541488e6703ea07cc67f825f1a1d00563f1810305221f9c1fd87e50cf2024c2c38027003a008c00a859b0a8603241e785df103d1f9604f81f51eca065c3f246798b0e07cc413859b0416032424b43fb8fc6040c14883fb091e2114433809f060620bc05782db03e61c74399871f0e5a208c41f8211046a19e415f825f019232722c4c6810d5e16223f2c0c902f1040e04f830f060a136401187e7020607cc0fa8f3b0386161c3f647dd84e235a237ac7f7053a1fca2ffc837053a213226ec9cf00661c1438587071cf21b4c35f84dba00a09d43f244d38522134c04f81f500460054111825f04e2344460184da89a707d40f98dc504be375a148c2910fce027c35985410fa6197c1fd42918b7a1f9c04f84dd03ea007426581f109a607cc76d85d50c9e195c37a85870b36148c2a1820b052215843f485ff0fba0f3c42145ff813e0b6c355871d0e6e1f043f5885d10660aac2ff47eb83ce0f3c3f588b90c051fa63f488851096078c1558602852312941b883c50392073c1488ece8deb123c37a81b70c0d1fb61d683c28fcf1fb43f18f1f0fcd1fb63f181f303ea027c18783051e7606dc37a87e790c20f3443347e58a562b6c036406f838a06f403747c380be1f0a0a7c14f03391f860fc85190a2a05923e7c0bd00551f1e24381530c3d1d56043852f808a028a296c75506b90fb61f6802a896714bc259852c8a2f145c7804411855632f47d84017802e10420adc01702b5115e00b845687cf005c1f34157802e055a0a7c017029d1efe00b8eb88f6b005c79545e5802e1792298c0170a611ebe00b8a8a8bc3005c2f047ab802e200207ac01701e91e7e00b8f888f33005c7884793802e3c123bbc017132d1dc600b8e768057005c01544df802e137a2b6c63f0ad909de0fa81f104ee20c22b3c6b30acd1d9e1c185ca8ebb08941168cf88ea736c41118cfc8e7f00ec19f47238b1e165c37cc1c50f250b8e35282e28a7b018429e46e78f6a22da2c4c9a1013d109e28d842686d302f41b4421383ce084a1d2c58907491b6e15789c88d6b0aac63946a38d4a2e4233ec2a90df119c61578aee8c3b07543514613817a314a2edc6130ba905062758568813f1f8c4178141104608440f9809f1cce340c0648c92813f07d40f9809f1e0e208c42282df107d09e64268293106109de78187f6828307d40f9809f1e0e20fa04fc823013e07cc1fd8e671a61027e04f882303ea07cc17b83010bb61dc4404409f8fda20bc41181f310a2027c42082df0422050441c829303ea371c26e84cb0baa097c6f04141905e208c0f98851013e210416f821103ea3bb204fc85103c620bc0578823063207d401181f103e6005408182d10c3a054444081411072027c409849905ea025c67d8d1304ee09e47ff831e852707d40f882b3052518ee3ae872a8c43054c2438ed48c3f07a4410461d83ea07c40f982d305a21a2c5aa460f9b5608946dd46079e760c122efc1f3066d176e40e885105d620f2171c2e31dd1176603f854f03d9159e29f87d28a4f391412f8dfc89b707d412f8d688207057408144d7883a12d2268c2d505a213262af80d8844f3c941138fac89831824307869e866712e44ad41db83b607640eb88c0820707d40f9863505b1005e00b854102060ccc42a449792a232b219cc6b30a82186219bce4f0eed0cd61c38de88667110400b43298626051c7904323806a1d9a161c61f0c3a1e62137c5df054a18020cac68b0cd1005e4378017085a0cd400b8337067206541378862802f005c432426f802e10ac21d88590d6a1f9c1e5887082070ccc19a8772802f005c081843f10d5040e08183cf0fc9040e00b84430fc20f3435a885680531244209401f9e363aba00bc01f021a0ab42ee80170db61aa40ef867100523d8415686ef0f8204a413786008053077c35482ad06660ce419186f30e6e1cec07587c10f2218042de841308da12442458f0b101d0096273879e802f00944168025111a00a440382ad0ea6136c26485d506660ce436d86a9002e077c177881506461bcc39d80eb0f22104c236848d1e16222a07dcd5f04be359a039cdc904be37ba014c025087e125a012c0250db6181c35287f900e6132426d85d501f620147cb87370e761bbc3c8801710220b0c29388871ece21fa00bc0290666005c19c815f0df2040c5de42c386660ce43d58413085603ac43c8245821a1bfa07dc6a501f6091476c8976848b136c26484d709a20cd419c85dd0bbe18ec5bb87f481f71714352832906660ce47cb81df17221cdc39981ab0cee17642ed85df0dde1c943968567192203ec236841301d61bfc13981ad020e089426082c30e460912303c6a509b6132426b84d10fe2181c3738b90804b0094039c2f30db5009636d84db0992175421f8029066e0ce401280730a4e09441848df50c4211b477e886a8c430ccc19c813b0825009626d84c90baa) (ReplayFast.packedGroup 6 0xc2da4453800617aa227c0030aa1105e00186468823000c806440d800612721fdc00309c10f8e001875e8793000c60a43a7800616c21cdc0030b510d5e0018de486a3000c76e434b80060d5a11dc0031e91038600180e081af000c06b41d180063e520e6c0031e95071e00187ba837f000c28c414b8006163206ac0031d750306001869e8173000c0e8409d80061f0c1b7407989720e6a002ca2d11b60f3451f4003800a02742018003037e09c40604003800a02741ff81c7166a00f40a580d100060d3c19881cd000a02741a584f306a208ec02983430e821ae46b88bd7012a2a8457c4003837e128c25283a71e1a02e406a800306a201e41e4834b0a9a0e1c7d587410e86048473c86bf200a1b4413a8fbc879300141ff809c874f071c58c827118250d460e38abb04e22a021a5c1c717f209c458a42e5845a35c20e6c1c705ca2f5413581cd16690b9613682e4862b00cc5e842e584e2073458741bf837e071c5d98271039a2c2a160c7470e7d030610580c084772aec5fc837b182506fe002809d038e100c0df41cd800a100c04e41c7800a100404e41bf84ca099c59a41258e9a1dbc092417192262454237891882cb13a402884dc829712842518453159a134c58f40b9894612941c7809a815300841f7406b83ce177420840058942128c0548acd000a127c0358a39133212940a58ecb0dca089411580b9089e2efc0b38b62817312842518acd1782059c5b240a9800a127c250806b1472266425280a902ca02e4765814a82cb02a420b80b8815311b40df81c7015205941fe83a71fda06720b2c005093e12840358a39133205940a5c14b02e228542fc4171845a1b920b2c0a9000a127c250806b147226642528ecb0dca08ac0b2844f17822e240c9825d163d05965df8b870326097458e414b95e62b94112844f0e2d02a624f806b0b12173c51f868f000a1a1c236866b038e052c0548a1505b20c120a5c06b093e258c002899907fa0e9c7f2814b02d613620a5cacb158102a624f84a100d628e400286e5133208b44b181470d1e1a1c23685890cd627e415586a902e20974054844f170d0016035800509f6052c16081cd02ca13542e6857682cb127c43381650476274a0e6c68f038e3acc80c82d882cb13ec34e868f039a1a1c34a8295053207e43f081650f32176a11dc49f1332278c172823b1f662de2160c14b000a127c035886713321a7434781cd0d0e071c34a858912c6173432f879905f62de416a87e113c60a64620414b800a102425084a3159a052c00284a1094a3ab424f806b133216244b1865f05f62c3c1fd8bbe829700142d784a3094a127c0358a2b146611b40df81c7033e197c76d83110a82185422080c1141e0dac13283511741001625084a51d5a11b425181c7000a162405c8acd029603f476a88df082502e624f84a100d602e451c414b80d6127c49084a1000a162452084a3146611b40df81c7159a052c0ce84130f72110451f89f903531774351414b81d6127c49084a3029628fc22582ad0b8a150c2068bb2829703ac34a83390a82103205cc45307ee02e42278c2904be2e1a05ccc3b04be2e22002c49f00d600144fc829b093e1a541558339147d001624f806b094228e4347868708da19a40a5800512420b6c2518a33092a1a5405c81b10352044c4e98315060627e44f1831f0c461ccc15882c0862b127c03584a3146602e408989d30d1e1a1c2368669000a24842ba857310ce073434a82b106961ec41018305052a39ac26f40b9893e01ac2508a390d1e1a1c236866902960b6c4fc80b903c623620a5c1470296258c18189e28173127c2528a2b063e1cec4e889b6800b1a3c343846d0cd20b6c24f84a100d628e42528a2b1332128c5198495021a00144b1830313f2278c0ef8623029602e44db40058946127c0358a33021a128451c80f1028e00142ff86ec800b1654002406b894201ac22f83e30fce407c1e4807081730c5405c86fd1e790f2608686ab10520f344504071986a254a035c7e7094201ac03885df09420aa437a407180d61f9c0388261890227ec156890880e311b4035829b0d1e1a1c34a85cf04c21992035c4a500e20f242378ae100e2128403584410fc50f2603884a100d61f8c2528a2907921104506407180e211043f242618b2a1862038c71900d71f9c35384a1094a09840358a370bbe1bd42ee810d03c20bbc351873d147a28bc03887e884c31294056c993079a22b2035c63909461a9c0af84a1094a1fb45188a29123e11f44fb85dd021a07843c0878705de098433886f31cf21b541e48ac3079a00c480280ad00d51fb6236868f0d0e06fc3f687ef12123b34482873906063bac4dc866a8fdf12945d287ef13e60f3445e47ef821a17740f086a71d7e03cc03888d28fdb12944d983cd11691fae46e846f11ad1fa64dd846f13691f9e22187e5893e129437347e39f42290a37ac9f708de27f233cc44312b117fe0e68687093e1a5414d82ad053e28fc4e985cf052e082430c45df9f76247a2c4c49f094211ce2c48a41147211cc4b1458988e2259c237896089b308b4597447188e211d451e40a9893e1284182825d17120b145b2822501522662269c2711875114e26984531669134e138825d1731117e24f84a1094a28a4515847112b90fee24f84a11472258c227816d178102b602980ac87cb))))) (q (q (q (ReplayFast.packedGroup 6 0x174224472f855e1cba194c1d90651207e40f882487030e0441d48838aaa220a137c6a904dd015601d8054910f16dc443442780be109a465c5750ae6126600a84de837f07e40df432989320ca2379c1df0de50cbe116832e917f0f3448d48bb917a22de3f089f8900b09ac1368d8482e7284c5088959121e28340ea817285ff201417982fe90fb27f423a89528ee30a54594877085ff0bfc4aa480592da0bc4503467d989a19f2361c805140d0a86225887d0d86140214ec2a1053a308a228ca3f055627e2153c451054d038e07180b88df727ec2e289fc82b300840ac86fa914b1acc30c489f8b5e0b521a2c6a506891e6604f87bf0f3122662e98792912b108439e482789aa157c41380c0911b0784484488193020aac4c747998d5e19ac20082a489df15d435787990eee13ba410c6af03f208fc0f888208b4f169c060427991e6263c4c882791301209644088251311222e0ef81ab85e606aa444c93d132226345af8980910f0b24126480d82a62032170c2e1175d221631582a4901b071437c81511019220e27e8577069a18a4008845c91030bcc178894286431aa419046078c0e0c3a43fc4eb1d5215aa43ec44b0be62e8a43dc5ed0a4112f625e887a837f08fc0df487b983e1e4a43cc4950ff90ebe2cd87d3075d21de27285b490eb08a41108d0890e7349c1118dd890bf3ed442f42df85be0bd44a64871941e27a45098b5f12b121be22c837290d739641108ccc90cf346c1118dcc8d4715d42b985970b2a1794351864d04850b4e1488fca82ab0b5c0aa84c105a521966ed82231a59218e2048afe90c318d45dd485f959e088c5ac415782ae0d6242ec5df1241216e3ed87d900320dca2f7c5ef0a41200e77e880313f921666e782231a39215e11582251bb92156344869b0b3519be285866f20092146112822b1b55213627485b4908b21141c483851c4520de41b8c9a909737341128e1c90931a0c8114845994e0e0c65543d987b2172a421c0410b552106112822d1a1520ee274883a907f08941158c92907b10141c9483b80662a3a1fccd3104520fe21bfc37f1cb60e24665437f86fa0dfc66e4839870a20d241bc221197118c63188340906b13cc57d474f8a9e01fc1d9874f0b8d20ce6ea82211c39208e6d882211b750bae1128c9685d30ba4411894905d6255a418c2291a4520be115822d1a350dee116837a8e430dac1b684c30e4120b6745822d044a3402414ca110b8a284a413c5110be9208e16f82f7129d0c061de89db05d627f2174c2f506020ba44ee482184062072152c6af0ccd0a8e151891711fe0a94483481f85de0bec17e8956903b15cc2ba87770fe9206e32985530aed205e50689ab141e27a476689de85472ff415182af13950afe10882be8bf707e411f82050bf61632000cea3000120565058a1313d228440358a0e902707241e147bb886217d41cdc39b0f751f9e3f2873c839706f40e5813e89ef13dc1cd85d48e2f1c5c656473d8636030406ac0d50fcd029e22c80a68ac71a2c2b1440d8e7a1032408cf130c3217a410245638ac617b2407c63515b1203622786368fcb1f942254781831a1e02404c39b1f091cfe00c873e879306041e48453001e028a403c00306e505ce0788172900b17145024803921227ec3c6c1e10f1920061dd84528ffb000c1b847fb8d160b2414c47f98882110c15c47f78ae61abc2ba86530feb17b406047f38d160b2414a47f1860e092425047ed8fda3a141c38d6e8fdf0b1474b47ed9a6a34e41c08c628fd3154c3f3c62f09bd169e27785ef09bd0ed63ce83b50b4e12ca3f2c41f08251f861e689f28f8707943c642a793860a9c50247bb874e104a2f8ccf318b20e1c67444af832212bc0f745ed8be217b426f47b599ba089464c446987ce055c23447b188423c323c3c4d504a51e067f680a3023e0f223b6c55d01811d86305861101811d7e1da8179070e1e7239fc021023d1096212844a8c8f030416c823b0be9035e06b818902fa191a39ec2cb0171196e329865b01811ca620882b90c2f183430b80c086ef1ca4659837719611ca61bf83851c610a864df82a113dd1c663df866a854f0a9c4854717870a38921bdcc5f1a3a0dec68f46fd994a0e1470a46ed966e112a372c1e9033518b60c781eb0c5a112a1bcc729153233141bc8cca866b378c3728335192d1b961bc837b19311b462bb862509bd1aae36886ab196d1b46355837f1c751aae1be838919651a8e2f28618826704cc09c80b88d3f19a434585210eed1a7622784170aed1a1e21183928bcf179c343469583f208fc11d828d089e137a347c1c30376067a28ec68b0d021862224c4250a3a0a3c08f84490be9179e17b85e68d0f227c18088c48ce30e045474647823e02e2311c4fb0ed917fe70f82711ae917e632a839a8bd7139c3b045db84e234ca2dac0510a163cda2d8cd2b076634a22d4c3c9014516360df820482971acc31585750bca03040a585850f69162606d802a8aa3055c23345199f4e087228bc5571705138601c900e89b308b4269c547065d040e0818d56898308ec12744b9897235041118dea897308941168d06894b1f347698acc894706ec79a44a192d20b4a24fc0c9197512760298381024e00c403643ab8bc604641f743a987560ea42ae84668007000c3e144958006145a121c0030485120600184c088bf) (q (ReplayFast.packedGroup 6 0x99c6c9429784060a5a430c5370406083241fc3931f9e083241bca7b1481209669680c919691ffe0e7869b07851f9e6c682711c89127e24f8d328f9f0f0c1e0858b06e1028634780a08f7f1c542f083c288371e741c4817885031774086828108351e6601183c48f030a1416480c08e2f1c541e241878636092a0b7c71707060e1466f416982de05a20bdc18702f51df635386008757133c56683aa83e7155c0f9851f1f9e1fa43054719883a3c320cdc1c30376066a163c1c1058e0a62045c08b2025179e2f38e3e8e2727142f887128e2f331c1c48e568e2b02ec3e7405980b20f12389c1f71ae21c1471a8db9158e32c237ec3c501761172376c9e905e225620cac68303291ad67348eac8bdf0d9c2f7418b84da09ac5b0417f831605fc05c46339bf6097c71c45b79ef224342db8f928b5b093427f41699dfe16b446b83871b4205a46a645f189e613c42748e5682df05b40b785f08bcf38f46ff85a31c6916b665a8e33070e39022d2c77d1f59149e0a9846484b7096c293450f8e26143a12dc26d04b638322b5c68b0d261a5c2d343598aaa0d62288c49509bd13de07e8ef688a724242ef8efc81eb03d477b4377830e16a20c1c18f0306114a0a5c97f0ad5036e2b9814a8137036c222809a85ff3d9409c42df8b4a0372155c9e905562842152c2df13ae254a0aecc7d0ae20572151c535177505760ae886084f301442858956822f0bfc1e785e7022d072e65b8c890b5a32c209cc0dd0dcd045e4ce893f13323d744c140db81b6083201fc03f006a31da06dc09b087e150c19f81390a86026c06d80fd04f1036e0e581390a8616642ca85910136045c151831d1e062cdc79480db07c61a2c288840308123aac1878815103e0fe41bb82cf0ff90a8e04d85910b2a150c09c81cb022e00543738023078614d4151829d105909e62c881168397029404d80fd0136164409c8543022f04fc77c84a30396045c3ff83c50dcd04e62a185990b22148c04d801503d214ec2998279060a1cf42eb81390d8e1ad209cc5990a66164429d8015013607a413c83050e7a06ec2a18595024204e40528e650dfa0a8c19b823d0dce0f14210837100961c5213cc09b03d202942c881bb0a86165449780150b3206dc29d85330e2e13dc0de843104f20a943768a6b110225d41bb8f0306e2006c1f142a58f7e0a9227bc1cd0c6509e62cc85950b2213dc20082788e2f06ec2a186fd8b2224a2376c889104a1bf2363c8ad06f70f3c4cc434181b60f8a04dc20d0b2a150404d4279802a1c620b9c7bf1d55026e2a186c704f23c7c35b8591085609840b984b103a606ec04d417388fe122c0b9830f103e1bf204dc5230dda1c5c04d8535105a26544c188f519b6266a04dc3c30682026c1bd46ed92b2262c4f48a1114160bd448046b5930224f435a898e8d8f09e478f80a48d4706f47e1433586f2089419a46118d46173c308427984f20832321c0a5096f028c00c8780884b2d1471786431c51107e44e892c882b20fc41b42798a8209e21a8c42f07363dda1a0c34106a22524710435189d600d43634341994e317c25b8ca8854f022c1d642a3847a0e1419b427984f225b4376888f054e0f3c1514279841a25b42c885990b2a09e429d853308960d04416833e8683005429a86e7077e225427a433f933222b41e7898a84f325b42c885990b2a14ec29982791602109422584150126148c00a8a8715fe1e6431c87bf06a2169c210841f0a8a2a8420985bd067e260c4a5899a867f125c4258035070a0cfc3a086bb068225a23ccca87002a2bf427b87e7060d109622580151f8a3efc04285350e7a1094210840d077e302405142798a6614ec2ca85990b22148c4b6899110661e6413c86fd104a256c53549918a6614ec2cc859112da00547df85350e7a112c210898d877e1b9a4bfce9b068525e604580b88bf317e43268495119525de236880312e727e451f8a4111b20394519496f93f238b451f40ad815a26624b6c54304190c061808a6a82f703e40bd800300550cce1a183330bd5256e00a873d0d163e4a4a5c2130c05212e4a58e24906720cc115884a868313ac4ad834092d3389c6db496785fa0bbc4fe49618386018a4abcef30a5125462e685d309bd253e1c38d70929b32bc1388c749293151c3b5405b80b6026a499c25109fd20c67158d2086d73db41b546c19ae23852039c6c1044601ca3ffc5130ff90dae59b836b0ffe146c14b46338c66137a417c82f106224ca4a1c2ef1df912ee04b84ba81bf037c12849339a3608b470e4931894a14d463e492f87f224a637385350785245e1c18b24922b0e0c57540fb81f609741388dca86133e9c1844913944e28b448d8cdb13e5241e1148d52920b377c72349039a7208b472a42f9942627a417c895891ef283c08789e891e327c44f6846f13d520ee109883a91d72dfc45a4329821a0ca21fccea707f1239e729825f1c0523962c9859a91c70a0c16380b891bf09b412d8e0691af235c69b816d19d1235e0b781691b29195632a864d0c1506e60e081b890770c9c08787330e3e0a4e46c89b7052628aa3fac191030a02e23b6c18d030202e22b1c6930ac5038e2618f1681bf037c07146118d2e1a2430c4309912e0c222acc5590ed9056e308815a8e5f1ab4334460b863a1fd2224c6a90e5d056e305844f02b506e60dc819a80bb) (ReplayFast.packedGroup 6 0xbb44c44113909e244408988fe86e31a143468666843f070c10f8f86868b12541b8433d878e0b1e04782c70df10c2635a901a85fb01841c7820c85c7181c16842c788c20eb2151c337047a0e1c0e9425b811a0b3c81580de84b3205c4c54249849232841c18c9e84930e241c28e04848339541c48cc4827f03f409f83ff0fad04fe203813e842b12d41064201858a1e1c5c141d3908237c20e5ccdf04e232020d4c77b04b23eb20bec2130d86077446040e9839203a438a415d81fa0c3a05bc1a90232005420180b70d5e0a8c33240b783520fdc201843b0882110c21680eb02320a6c00a8543109214e442a82070ff20e4c28080b7061e0c1c184810102fa03e40c4800311ca1a840ae82390506074438a88bb000a084c19387370dde1c9412082011481057616d80150b7625ac14c820f1f0204143df88bb10761bcc42e40b78a8604643fc825b050609d4280820710aa14e40d483f7080610ec2208443085a0a6c1ba801506ee02dc7ad815d1f4e092433e8537112a08547c9415d860213d41fc8712816f140429c80eb002a057433e80b704923e4c7758793041e074c2cd86a11176001441d832709821fac39b873305de127c377871f0b8a080414940b7816e0b8c26a8f1d07f1057613a85f102ba118c17183010a6a072a12dc543023214e43fc8849040e0a640e082d503520fdc20184670726164c21d8441088610b41ba82c7068a010c0518503010e096c20b8301004a179a163ce750cf906a608c8015085a110c0d486af0546199c33284af09221fe4182831d0a8621242cd87d3040e0b1c2c2880707250a8e2988538835310ec2208443085a04641ba8543040e1fe41c985f10a02215429c884905360a8c16d830f060e0b1c0af86c508260eac2268eef0a6a1284141878d03520cdc11e833d0e8e1e1417e847d08f20fac06481030c7e184e1128d0e87d722f430988da83530b6c14d83eb03510eae1d58acd12d60a6429a81c9023624f21f5c307061e0a6c00a8eef07d614d43c9892f0d4213023c6c3e5031a20043b646c585b625da17ec6470d8a1e320d4c949035226144c387c313110a8e13a853910920bf420988190532070435880a50cfa1fec15183f890332b3449887cc8ff7029440f871285fb11b43fd878d0d8a191c4a182fc8f1b23644a182fd0f191fee0d489828cfb11cc40f864712c628fc4fc867d12411b1651f89f91466039452046c38426223448541b18362032a260c999130612ac26083268cab206422b4633917a043c46c45ad844a37620c7c0a5031e16a224dc5750ae621ec40e441f89ce0cf220bc8df0c65046608c85750ae6150c1c9834f0b2e163c103829b002a110c220842d08761fe418e8655103a17b430584cf06c60d2c20b86290756104c07580b70532041445d800504261aa419387370dde1dec0948b4f12390bce18385ac8403107c12288e9079a292208cc441184a3e14188854307260d3c2cb858f040e159414d8015088610b421d87f910b60c7408c80eb08060d14100821305e60b6c183830f031205f418f892f020203e4001873706e61bbc3bd871503a20414094845311f206ac49a42f384ea17c41ba82f305de072e13b8e9f0a1614a43d08e791f06072c36242f384ea0dd438982f31339080614d86c30ff621f408080f904020c1c49786f4840321f473888bb0402037437a83a309351fee4c1880505b6191a1a2c015014a0f94437889482330c4442d8c251f0a0d3c2cb858f0aca1fec109834505b60c1c497893708da104c4998118926f0a6c18f87370ef6043c47c81ab161229621a2cc251f0a0d1423684ff1267104c18e8285094a2b341488242868b0c746128f850aca0a6c08781a909fe0bbc142831f04861cdc30d877b068a23e652e8a571f5a24da0d4c10f134a23e44cf81a9134d1fee6128f85069e0a6c3618933060e24bc4a58413159a04661f784a102321fea4a5c2db08da191a499c29b069e1b0c6128f851296104c4c1896110fa24cc0d14961900a24ce7f683ef18fa24ca4a5c29b069e1b0c236898305fa191a361c6c3121628145008c4d05010bf617e89fc8983266c456899501e623d2054c0a907590b8e4cd899d11ea25f44c188ad132a266407982e2830f061c26049498f1a22c21bbc0a500860dda1d4c3a908c9144622785108b271a4c2b082990236164a49ec0dd06e502fe04080be829b0534209493980921f5c0ce8961029d24be40782851d6d24b67be8a42918b11d446e48c3837e0812448c1e31cfe032a3f5c7eb11b11e36549889111861e3446249298bca2292444cdfd04aa38622ffc88904c617fa480cd8f1ac631dc67384e90365235e27484dc906f178405b8df4903b0c7440e478d855a1e322f7cf530bc111c623888368b17162c2f748038d4a3cca2adc55b1e2916260fa85888f771a0c3dd464784c2200a316c31b0c8d14b60f4862c865b0cb429648278ab6209a40ec6af10391a560fa869481b70c6c06d436586ca1c5a31ec0110c7922765fd80c0912b040407c802a829b067c0a6815307dd223e2ab8f14854b0a9449c488183f2083243ac35912f21172432c2b11dcd201643a88648f6f08245a4461380d623522ffc2671c89178644088050bfd15ae341856a8403080408d86128a6f17b426f85e10a6e080c1b1852083cb07943db48899cda3862440c26504c6))) (q (ReplayFast.packedGroup 6 0xbee3b98ccd053a07ec48a82231fed0a7632986170cb6125415c80fd0f75084e00a85da837f15d42b986af06960c1429082ca81b703ec2b98575053a036c1608029042622e447e843f079e114202cc09b037e0162160c58f1042026a06dc02901f6084c2ca858f01b50a7600a85e50b9e0ce206dc5750ae61abc2b280151316231c4d589e9015e078c1608ee50ce6277c06d862b0c160a72160c9e90582068c07e82a9121d0b062ba85730d5e0054329865f0c1624a414e42138b2a21144c582131316231c2ca8565135627a405781e305f6123c5078ebf0e661c7c39683a705810bee463898b1dca256469082fb004a210c28287828583057c39c833d13be1e141608672874f26ac10787db15ba282219ec6390e72277c1088f2d08fa374a109cd1d10b23b943ed848f0dcd03ee07d81190136163c08c8595104220fa07dc40701f50536064887681f7165400a844308820e2c07d820d0b1e126c15c40fb880a0ffc21d83f307161104221814d06ea00a42ba85730d5e00542c78207104223f407d84df037e194c31585ee81f715d42b986af099e167411d8625040a0b2c02c85bb0096006416d86b50bae1f640568005117619241098ac309ca1ea407d87d70a12153c19641958d5e005478680610dd2161c305858c829b1654041c23f03f20c743fc820c80531654052849100521a5c34d823f0e1e07e403787b901060e2c290408380521c3c0528491038a06f40cf806f0d361abc18e8fed030e197c34886971d32232a014c58f014a12442ba86af0b2a00540c98029088610b40a6852f071610140228083067a1a7c0cf820703290cf605280150fee12da0cac18d0bc10536014842d032602942488fed0aea15cc35780150736046426f819507de104c326814c832b1abc314814d837e026a014c193014a123c2488fed0aea15cc3578595002a1ee437c84df0a0614b40a6865b0302194c32f8303095e179433280290fca17c41d381211dde2e5c01687730f3a1ea40bc85291de23f320a6c52d0d5e029424886f90f72064c2478573033e1a3c739814d0bf20f1a0a6c491033e1a3c2478029032a053420e833d0dcd14b63dc8193014a12447f686af031a14b42e78f0906a114b605281e9037600542b985750d5e1ee40c9848f0896169c32682d30a5a0f1e1e386e6902f070c0dd819c859700544a882ca8df31ee40c9839a8d2b0f9c37c8ec285ff3a5c34a8b3680f31d3435d8053076601e41ae4193814a010c0518193010e100c387837703920bfa0c9c0fd0882010c2018a6f032610242038819016e205a40cc3e50e1e0ddc0e4842d0086028c0438407023203742ca85370136147c1b948178cda098421288331339201e359881090030e1443f470f847e07e4387820b080e026a387c70f0ff7220411f470f90aa1a2474a81bd09621a6c0e78bd30786101c08c86e68dfb2e146244425884a387c70c863f1c391b7e3879004865b0ecc19642d182a216dc16843bf877e156c1e046d9880e1782360c8670d811b4620185e0850b1a0c14281868aa713ec04c848083070f940c180a489bb1bf475642cb813219a42bb40998aa61b4203ac0751b6a026470884e9194600cc1c482cb1a320f4e06485b4859713746b980991c2201d46da850b19460e2427483d31c0214a43d3870d139e08ac11082cb1c25137604c8e1100ea36d42858ca3071213a426e8ea30629137603a8db51946014404c8e11071213a41328df90a16137409085290f421e9473c87491f06153413a8e0705721acc36c87b91c26166c112893b1b951b6604c8e1100ea36d465184e90a160e2429487a50e921534703804504ca37e409080eb09fe1e8473c8f8304ea0ae45ca84370c850c8e0648838813301d46da8ca300a2026436c8e0709e60e145eb83230192048468c8a87041637d236cc407013335cc1058098859726e46e5407580ea201a04cc2651bf101d640b8d1900ea00e465187fb045a088c7098dcb0fb22004165863d02be026436c86df0d7e1d2c42042cb972a205c68c87fb103208a470082231b9608b470987d901120b2c09947fb9946205c68c884f041238444e7870b0e922d043fd484f902e200468c47fb8ff63822420c2091c2213a43fd8fd31c111fee1048e1109d214f425a837507161fea40cc22d0446384c7a08dca902f205c1038df4900f081c4038df8902f081c6fc83d3100f09946b9407580ee01d470585351b9520060648ca28ff7172c70347d79af609746fb47cd8d5e166a3e1c213064d1e1e0f180ca8e270054009801b1fda053a2d9c62b0b65199621088788c4f36b41128dc0802f199438986270c4a005a390cec105711c4e28e866486d70dac5bb41af835e030c0ba46c59b7a097c6d9435985c6203c1ac46c384161b0a0d2c1a51f4e3dea361c20901351a1610781f9046119f60ef85dd055e3fba079c0f30831007e0f0801f0251157e2af80c0859b0b3444e466799c6089467a417d82fa079c44642159f6e0852303c3bf078a072443a445f81820a1422f4461807207da1d3c3a70b4e0fba211c42308c101667e780590409179e0e180e88bb7162c277455f8abe086a29bc407072514c62ed8ce6898313e41a644af84a21f340098f59082512960428f5e89430ffc1c9447987123302230c05f023d0fae215872084b70a0c12d80b88757104c20e84a485db) (q (ReplayFast.packedGroup 6 0xae40908956810708fc028850b11ae00cc14d808306361b7c29587a50da616d40fe806d03ba042c09486eb0dde1c9c396873704fa0c7c33b82bf13b107161388a7c829b020c7ac80e6808f00b40738045008e07140c8823f157a2c9453e814d013907160738045005a071412e81ce83f706442748fd8839f064411f8ac915122e340a68074838b004c1864191832206f61ff80e683230d9400a81fb01ce13e4041831b0d36073c34481bd038a0c74258834d0dce00440098595078a0f0c289839502aa0eb42a284d504a60644595876b065e3f420c8c19106cb101c07341fb81ce24ac041c0e70722020a0c8ca7d04ca082c54640e7874e039c1bb836503f629f41e3819115650f1e51d89cc874f0ddc1b28c3715120e9c5598a3b04be2ada1d3c37701ce07ec510870b08121d241eb8ab686ef0ddc073c0e710c62bfc3878af504be2b221b2c36506ee218c57f870f15ea09b4567437783f60c8c11f43658d860d947da8aad03f601045488a8504424054385874906ee1c3c1cd8a7686ef2a441358a7c86cb0ddc1d38093045a0d921d3caff0e1e2b3c1158af086ef08fc1bb850b03f60cac1d380e710c62bfc02090150e1e1c143848af5159e2b2457887ad0c8216844f0870115890e9e0fd803b06ee405438587490737139c3b343778d8607ec18d8bc718921bf42758041045607dc38487ad0ade18e418043658452217c5e6435989f61e4c2404355845608846b24315862a38da15dc2bb1d250d2e0ec8fe0867b0e241c28d38829b0e240a6433999ce363c0a68d5a83e3365c1c481f086670e143c44315845616b2182c0310ce10bee23f8ed285c70acc443861680f3014c03c42cf89be1ddc227866a85970e2c1f542598e1e0dda00ec01d04b10a163498284858302ec22a41e583ce079214fc4450f750a76271833282f7010c0bd414b89d6052a12cc00f06c9016e289805a8497143c1aa42499ae23472101ce6b09be080c1274247942611bc506421384263a7411082290706342a109ce9f070621ca0a7c1e9029d07fe27e8ff283e332041c18c78837f1adc472413f83d204fa0aacec308ad01e603b802f019201e436640fb8712062a04ec09d1b5232140df8d990d86369c1c380fb05ca33da07dc1bf0d86369c6428155040e361407d8d671f7e178412a82c500e906fe0df8cf701f6359c04e8da90a6a13646ce41bf81f6359c0cac04514dd03ee04e8da90a92321406dc2250ed5027664285951b4e05542ca8da70b1e005410384e9013a366c28f8fcf103a361459885e104aa03ec18380750fe60a34121409d8b2a369c642838901b633dc60587a10d7640241d883b30139036e2ca8da7190a055406483811b36147c06d4191845a3fda06dc2091b4e036c1c48c8481b7064411182291ace364c1038d850a2e036a0c8c4e91662118438586dd0e92172c6cc81911b3a13840648c84832313f40f885550aee163c2778194831713a40acc775065d055601983891aba13a40aa83d319ed05561c48d5d0a16014459881551b52297c3d087a50f4e39e4369870d03fe0c544e7827502420a7c1128d851ace0ae449d84c90c2d05566ae813d1b320e243aa89b91b3a359c3a78d9b02b208840aa41598f7200cc80a87050e9a10ec39583b1015905563aa84fd1662364c40d852f014a02043b680dd084e090a09ec033071216aa07dc2870516361406dc25500e902765ba8d9c80b300a42ca8015062201641ff877308060fc420088ed031639645508191030a3f0418387f500921ff404e8715085e10c407482470571016601485950012207c1ff8e58805301641ff80fb0aea01641a6858f001e3ad43578595005208340fc8821047e16342fd864d0bc100a607d857500b20d3400887d90b1e004c00780290ae6165400a820701b604f440e849b053a04741b6413d8aea0d3400887d901b6163c0078eb50ae600540aa836d02b2179409e415982b206fc32d81a282b31a5c0e281bd033a06fa0aac431085e0ae209ec6e7087e0ae206dc58f0aea0d3400980110d5e05540c38159027a084c34880da82b31ce417183591edd04f62ba834d00263ad4125813d0b9e056432984fe82b300542ba85730bca1cbc12187230d4504f62ba834d0026092c0078eb50ae61abc15c8159080a04f43348305033a070c73987ce82b3194c32684fe82ab15d41a680130ae61abc00a881d0c160a74441881281b715d42b986af002a15ac2d3858b0ffe232c34a83ac80df236c44988bd19b6235202cc0250916194407d86af00de163c16080590dcd01be01284910ca2198c32e80fb0aea15cc3578595002a163c305806f01b6117c7bc81fb01ce3b9472c826b122d036e20184fe80df0c6c5dc8f8b02aa0b3c394402581f600a42ba85730d5e165400a80db0b1e081c03780250ca60c14305831b0696179415c843f0492056426f424982760e6a0acc31b099e12544c6853506b205640d2845c804b15d42b986af0596140c1248ee50dda349c0128d2e84931dcc72c851b06960a92037c5750ae61abc03782cb034639d426780fd01f20a7448682b904b2173c0b7825f04910a7626780150bda178c1a5825084b303f424786af121a0ae45dc85cf1e120962037c5750ae61abc00a86530cbe0c0c3058f4105f601bc32d85e5057203f40f4829d127101be11f81fb15be01bc2d58c371635) (ReplayFast.packedGroup 6 0xe34146829683eb095418185af04a207d412680210ba609ec10b8562852f101404d427b8b5e07d43c9810484ab174c12a427385de09ca12ac6af092216cc59e84910d5e16cc49386b10b5e07d47a882cf0f260a5c10587cc83e307c41358e588017002c13d424f80162d1a0dac00b036906ae00586c8829f002c33f41058cae193c06040d78b121dc200bc6ad002d02a645488b1114e22bc33a871c811725bc45d8005055e22fc449407383fe04642aa85770b2a0c44612824f0726026c030880700e6022c121845b1dae0b24221840304c20b8a045c09b08421ec42fa83bb07c60c6c18740738aaa07fc02e80730092005408c85950726026c0308c250116107438c80a907460fb2045c1ff0aaa01cc127841280e700540ff81190aaa16541c9809b00c20c4402e814f049e0dd42b283f704aa0c3c7b2818900e61a1c1b0808b017101ce0be818901d6018416d801506e60eec06b80b9060e2254082828b1f4e024403981ab14821bd425486f30bbd06ae1ac86a503561bcc2ef893486b31bd44fc407380e635c447342558aaa09520a7c1ff0aaa16541c9831117de0eec0a7813304ab39cc187414f8092053c187405d83fe15542ca83930232026c612824f014a3f2c5ba818d1fda2f4c0c083bb017201741488242849f13ec1cb42038d021abc4b54025802a009410185c90c9a0d62101c02509f61acc304818384a615da08fc615004b009422087b8804b163c2ca86b3023e00941018fed03060acc0c341838c3217a4127411f8d66081c1f28810804b0f9405280250b2a0fbc28e82b3056e04647f686e7085e3d9408f8182804b02941f7868b0b1e1acc1fd84c30622095401243fb8b1e116405180431fda165428e82b30d1626e435980150132131c2ba880d05e6203c2688aa106450fbe2ca82430c1a08321f5cfcb11c2029213dc6c90f3609ec28643e3851e0a2404d40df83a2037a1ebcd71194d0f4e29c8eaa878f0ecc1e343c9863a06721b6c00306d90f1e80480530f450efe116866685c70b8c04e825d00e90b8e12f87dc808f011c17142cf808e0b3a1acc04706b1060e02381828773011c1e443ad808e154a166c04705990e9e0238606871b011c22f4345808e0d1212dc04704b50e1e02388e286ef011c3c64365808e1e021abc0470fed0d4602386428683011c43a417b808e05ea0bfc04702fd0ce602383408647011c1a8431d808e16a206fc04701bd0c6e02387f4861b011c3b642ff808e1562176c0470cb50ba6023882682b7011c0ad42e1808e103215fc0470ff90a7e023829e855b011c40440d7808e035a099c04702650aa6023876084fb011c30b4255808e1a72001c0470005090e023824284a7011c227423f808e104211dc04707f5086602383e28423011c1ab4203808e08ea070c04701c1071e02381c68183011c06040b9808e02e20fdc267013907de0dd8ef483af0ba449f82e105d9073e05d889481ab1a2c06a41c5808e154c45241b183ae076445e4195855210a20c7c2090ee5053643e89f880f314d41df403f80f2363c10480351b0e05340228b971ab601e46c780351b0e31dc02880331b16063c1ba838d1b12171c3ab86cb0daa00fc036418f80f2363c01a8d8712560536673802f1b2228840178d91045a1c243d680351b0e0ffc2028d8d0ada027203ccc77005e364403c8ce701f703ec7a28a2080f301e46c580350eaa361a03cc02f1b2231dc01a8d870a8e1dac197822519ce06546b1403598ee01e46c7854d0e861afc1c3802f1b2205341128d6305ca339c01a80d9053a12cc31c85f70b8a174404e414d80f2253c6c7407986761b0a025c2251fd500fe10582091aea1d646ad402f98ee165404f802f19ce00fc27e8755008a1ee45378d63009636342cb858f014a0f94051843b08b202b4014831111d6256c234821112821faa025c0470942063c0528fed0922309418887bf0b2e02642138510807f16546c78d87007e081c0a68d5a807f361c01a85951b1e0e1c2738d7506861d0c35f803f0d9e0ab4259402f8b2a024c48081b1013a16546c78389009613f429a8d8b00f2362444785951b1e0e2401780930b2e163c06e83391e1a147c10381bd85fe3f3a0d8c0c90b2a363c1c4804b09fa13a40178093120206c43388d88836316546c781b10b6a356a0d8c557013e1f6428f8219011a137c3f4889e809716546c784e90126027c6c3838701920c8c5eb8d5b1202012c3ec85571e82008410381b0807f31dc01f8d5b0a9605346ba403f98ee00fc0648ce6836335d42f0825509f6080c6b5403f9f721d0c35f87410e9a13cc01f85eb1816140c6c480471372358c04f80a51fda06c41d8872b1b1615547e583b918fa165c1f184ff06be188c24241b180c20dbc0c8c42d1e19053663b854d0e9600fc3a186bf0daa1d0473c838709ce014428584da81cf01a437886e30362160202dc58700b61a62041c0470ab6157a023c04703221fea023c047080a039a023c31b008e020c0de814d18aa08b41128af51f7e2dc20decab7029a31540c88c4f139e1c1c35f823f0a16297a041c1fb008e06440418aad0066053462486fd038a06f40fb41c583220c6c116822515d63efc5b441bd8e121eb40fd8191037a3a9461e408381060d940e240838712020a085c47b0dfd020e0fd8033047e0144285831d04e2097c13680830bee)))) (q (q (ReplayFast.packedGroup 6 0x31d41c28d70800f001c00fc0131b01001e5838c750706139c06483d907361d0c35f874b0daa12cc7c786cf000e0134027801f03c20fd40b1824e8097360c6bb838309c6148c7dc874b0e8a1c343d6804b1ac231d406a80c282170e0c42141099b0631d46c080fb19ca01143aa8d7b01a629bc6b04107858a0b8a077c65f0b1e165c15640d5870a13ac19987430d7e01046c080d9053a12cc26284d50c7217dc2ea40c39aee3fe41128d610bc2059c171407f81861784171807f0192339406a8d8301a6041a06ac0c919ca03540778d6081ab032467280db01aa35e206dcc1b076618ec3a840d595420e541f083aa80ff030c1c48033013a13c42f082e301aa35e40848d8301b60ec428b8d6100fe153c0d981ed19ca0f846bb41098bc20b8c07d80d319ca041e0b38d6081b7030c01980d51af20e2404e84f10bc20b8c06d8ce5034e145c6b040db8bc20b8c06d80ef858a141a06dc5e1154235fc0618d6107c235dc20f88350e8235643a68f0d0eb610746be40d587120f1a069c54f01b5030e0fd894c8167032427684610f961c2c0038c0e80cf006410d4057890e104a00bc013053609842e780150c22124400a8016801b019c35385dd03c20dd408680b3108e22f400683cd025a3c8c7478b3f0a121bac27285290e3e1c9c3bc805713521e847d2824b0b3e1ecc2be8796801b019c05988bd00261a9c2ee81e1001a002c06182271796034c1a780eb08da1f841c987d5038606ec0e483490791030e03380b30d4e078400680c31f5a0a043bc85bd0f163abc23680710df5030e05988bd002607840058375021a00541a780c30f8a1e443788eaf025211b43f080eb07261f541a481bb0e261c52061c509016622f42ee877d09ca14a43d086bb079a4022059c6a70bba078408680f3021e3fbc7f0810b08da16f439b80710dde1dec3e088dd01aa3c8c7d685c30609019e0908375021a28fc43488d90bba07744fc896f06261aa47f78fe102161cdc39d86ef0ef61f047918fa51f5a1814033806501a2142427285290f421aec3b786b920123a4c0598149036900de20080b6801b057c0068037145623640ea8121018603bc37086ef12de3c8a077c8d901621f244cc403782be00dc006800501de075475787950e62106445e40ef82be003400283cd145603cc4f940c38016003401b800502420754061878b0e663abc4fc896f1fc1030e058810d000a07543bc8fa5018606ac0a28147028622dc198806500ce177408686a9055e3fbc15d810a81870c4c18c89a8806f003421d800b021a00140618a2b03aa04844b789f9136e1aa47f080370215030e23680150186039e01484bd0129030e005847504aa0f3451740378e7605844e8400d8b0e003401b8441012a10ec4964095802601e601487cc806f00dc00683b1001607541ba844110da236c4cd89fb012e0bd418f873b0f221bdc3718175025e06bc0a2814301de1f2403286b91e160e6201bc29b0b0e048400a8261032a14fc2b385e90c22229418883ac801b04842fb8261001a002c21d88d90bba0ec40ea810d06ea00dc45e863302523c8c1898ebf02c205b439b873b07aa06d436d877b0ec601347eb8fac801b10ec00581d5001a025c03c834f1f5a1dfc3bc87310f161ef41a589f91d5e103c236814d0b7a01c203cc013014a1f5434c80790726070c41e84a107e601c40ff853908ce11cc6a782251a1101c60098094806f002c0ea86eb0dde1de439b878f1f4a3eb41a583db069e27e43ea861d1d5e070c4fe846d1d1201c2006c99901e6260a005c953039a002c4af803712c62284079800d11dd025601483d280af09fc797850b076e015c740835c806f254c01b843f11dd00de0e6800b12be336c21d8958801b22841e78678801710b44ac800b12c60f3c450400b8d6e05cc4a385f3114210b44ac81cd12a610d447783cb12ba161c060861b055e1aa40ef83270e76039c39b86ef025600dc2c08109020e06b406187c10e660c4c405893f128a025400686bd0e22002c33d857d0afe181430085250b821c0a005c71f00161eca0b9c42d041223bc0b988a0841325640e682090d52254a104c8a1148a254a0e6c1cd114208241e78958841311044b241cd92ca10f44b1417392b210d41e7896281c7038c1b9413f98da08ac63040d5989a1812009c0130d85016e0198e4c80270ffc009820b080e14ec2a085430b2a00541f9805b06d60c6c78f813f0895016e2cc85910416101c29d85410a861654299801500b6073477c840502e6035409fce91027d073602d85990b22082c203853b0a82150c2ca8533002a112c2028f1f096205cc0db80d5839a035418585e081ab005406a862c839b0ba418784df039a3c7202dc543002610ac37340138a76150c74883ff0b321644104820b080e14ec2a185950a66005426084050022004c0b9835900b6037434c8b3708421cf4041823b059d0d662ca801507fe150c203820b041216442cc840502e61304009853b0a8214cc29a83591e3e068c09f844b166e061c16443598b2a00541ff840704160c6e2028173061e1782167c5e10593005418380d512d5049609286d70b71091e1e78246852f1fac44b827b9142095646288d884a3207c7c9830083f709940fd421997b608640108216849b214441141f584aa0c0c0fa85af04a2008412686610cb2195c3278a63020a) (q (ReplayFast.packedGroup 6 0x1f6c484843d12461aa44878103021202947b28aa110d5042610982db067a3b82081c01301d2246c1ad800d11ea1f6c2b288931212078c04980970426002c16d8f65091e238423689251612247a074c0e90876243a074c3cb1125039e3e986e681b712f43e64045866e20b4093804481a304fc11682291971033e00a80e6806b0994131803481731a2c3f983390529023e0988137017100ae38a802b011e0f0a043c47311110176052818d00520c441f5805d0b1e00943aa8aa91ff62a8404387e510ca0a7a047c08f017102a61b7843706e5028e34c86e681433a7c11082291a15021e169824280ff2414038c22b120d01b601f822b1b49008e00a802301b9018e0f281db12a9010e16d81a1033e010c0bd808514d20c02022c3bf0cce088c6b2400d880a0fcc1ff800d007a1b9c215843f087a3d947a186b7036e0114038804b80962824487800b141a27a44638a0b142602c4194404b80de0f2c48940458752119c008868d09820d3427e859a807b0ffc1f9800f0d32161c1e281c3007a3a242338681002607fc3e9403d80261014006800f0d32161c1e282a707fe00bc0e18407037606747bf84dd0aba3aac26a8f81017607241d788490d662e8c251830f05620b5c179400d802a0ffc20383f3080a00bc007839108760d2421683470882110c01e800d0faa1a642c381c3037603a40ce8239008a0a9c26e855d07a611cc18783f905ae075c41280a8808b3d6c00a85511d1205541888538801b003c017840507e6101c1ff8391087610b42208443007a0d1c00680ad008a11dc1848576808b3e9c1e98539112e0c2c1fc400d888210ec007802f080a0fcc20383ff072210b4221803d008a02b4220843b000a0e44203802f001e0dd473284b9066e074c029850909d214a433887a10f4a032435d86d30cce0c5c24e800d00d90116007802f080a0fcc20383ff072210ec2168441088600f41a3837500e215dc2a28015062202640568ead000a05f445d8c4d0486175c025804509120b6c1928efd0e7628cc37188d916fe02bc03187871aa234f46a68d4309e2167c02985090659018e06484491241012e0028c4d117605f40568ead0aca11cc3f581a316fe02bc16d804b0192022c7f7822304e231c2025c3250e6a1c6c39d86e3045e1e1c025827104ca3ff2025cceb19e6036c6764045834611cc402403d868e00f42b88045009601c480c404b87a6083c025800511763134045883a8097001410784730fd623ac0d182db1176313404587c30e661c7c1498add08a603cc5134045a036118c80c8538807b043434c402f814a00bc1ff803d080e1ac201ec03d040e0ffc0178045001e101c03f80631fda0114202802f00960ffc03880a5080e027c03f8347087600f4103837514de3f1c007802b010e0f043fc80a1050a09d405180ad0a7210547c983010c96183c42b84e90cdd028e2cb8182805f003c02280a5005e29bc00a803d009604d40cc84051f8e0fcc216834706a20a24141828700e21eac1018521059100f620286d907e6101402280a5005e07240cc8fc7001e3d94537875501460f043738443085a0d1c39f8015007a083414587ab0406166c40d80c08143003c7e3804b0a6e13fa03fc0810141012e1ff83f3014a012c3aa852680973a442628ec5001e101c1ff80a5008a012c34786b107820c740f586e680973a442628ec5001e0ffc0528045005e07241e08f650dcd00f61478289041900be0c6831c801f0e2c202803d080e003c02287b91d22130c47680cf009602741358e4a801f0ffc1c5807f09fa0d34007802f1036165c1a28421048500be203840501a21014203807f0206068c0178271021234ca081c7e701a309ac136809c80ff101c01e84050206101401e838b080e004c03f812501a23982092c27101a23692086c10d1f0104260b5800a819f0f941b780a3014a02ec186404b84da09c401f403d871610141f9840707fe004c01e80cf0212012a06ac8d514160f3c51940d187120324463404b8aca399406a83d30a7204a414b86450c7e027424f804b1aaa31bc1c48265141e21c444b82468097027406884ed045a05ac064804b024a05e464e902919a104a6094822d03f618cc1bd88f6825331a46a68cf11aa20e2413488f6821315940098108821b3e9c10e821f08c904261ad82ca819f0e2c06740d587a6237450983cb079e28bc1ad8a40807b0e2c01e80cf9d22132c261804507ca3fb43aa836f0e2a037201ec01307fe101c1f9838b080a03540848cef007a033a084c40507e6101c1ff801301aa03ec6698039045a10141f984070026035407d8c7b19a903566cf82711cbd033e06a80cf01f6351c6a5863f00e2284a077ca211e8a062a059c22d016503561c480cf98ce334c66a822d18f5030e73082711b4901fe641827119c1013e01c884c809b1d743a9404b819e3faa00fc3e31185001e0038d770096007c7e38ce48097007c67280071aee012c3aa8d7b008a29bc6b08c750f72360406d838b1af1012e00381091aed007e63a801f0192001c6bb852301f6360c27e820d09d20e046bc81b31ac2163c2cb81f31e81001e0038ce506760134025801e809b001c672804d13723582026c00719ca013411282211b0635d45508c751afe0e140098d811f721d1c3a187850d7e12cc2fb80ef013a01fc2e28d7b1f9611347f3847c809b) (ReplayFast.packedGroup 6 0x21e1c5809b00e706447b640578006015c037c00d0135015e03784b50842147c47684d70026161c01480150006165c07c82430fb63f3c12984c709fa13ec0e28073010e0c3c3f980570c6d021e2f080738a3e23b42c383b1017209640438073103e39647728d271a561764681407381fa01ca043c51f11da096425a84210b0e0e7406a813300e701cc768884504260af2039ce59161a1b02037c59700060e2c04d8fcf00de01cc00a8363013213ec3458029184a161c00181430bc220dc2018eb70bfe10ec2394073802a0d8c037809909f6000c2c3868b0716026c7e78029184a203403980dd0376072404387f3060d021e368810c80e7161c0148c2500de1a2c406801506c6026427d8003071e07141c5809b0fb60dd403983bb1bea178441b8a4d01be04cc12c817f1d6e07ac2ff82610fd61b044b383d701920922037c0030716026c7e785870fb600a461280c1051a01bc27d808701ba070c16c896b106d021e014800300e637d2037c0030716026c7e7858701820a343ed8029184a0d8c00a85770aaa03740e181bb05b210ec037845702220b6418781d7010d0446183810c80df000c200840300dd03e628f80030b1e165c0de40f183ae0c2c2d840eb82720f0a063c53d1e190286507806b1df9025640f8151060101661c78433037d014e152866d0601011e19087370f8209ba015c22b198900961aa803e801f1bbc3bd87c1001304dc79180530d4a0c4c7928fad0cfa17742728c0b0a1216fc3d086bf0d761e5c161839f0af6053a001c0950b1e002402380030bee10040068aa1138a044408c801300b200aa004c003012a003408c800f004a112c78f8008804b003400180950cc6046400782070b1e165c05040038052000c04a800d0232003c103858f0b2e009422580a185720c1c1b28560804b02547b2830e800710bc04a858f002a04fc187800d0026185401289c5008e17dc00180f90ebe00ae2f883b48007003408c800f012a163c00a813f061e3d940be8597060e09f4317860d101a18d430a82b305b6004c14d832301d6062408080030ee6028447b400388460db4001802a8143044c478831f0e6e1bbc37f8170812b00a4050800d0232003c103858f0b2e004c14d8311184a02542f881170572009409d8ed101e205143ec8021030e031c73741459da205140a3819b034606e417981d108da07ac47b414785a23de4063c417018e1b120a2c5310b6e39ba09dc00d005230941888095002604ea08bc029184a0c4404a800d0026045c09dce5904da05ba08bc565001a046400780290566284c07289e911162842078ccb1196e210c64440a180520034009811701e2003408c800f014218f43ec40a1801a0464078820700260be40c989c50142262a08bc81f1cb103c60068119001e081c009813b022e14d405289c501e239644358169127d03c617c803f014224fc07888f28143028413b85ab10e5045e00681190026051417c8773022e10ac00681190b1e0c447644145801a0464007803f001603c4072413b903e003405281190026396477284010a6104e605e81cf102d025600a815b1f0901761c280c6809f10fc249400f801e07a42c78139009e1a641d3862100ba1f1a027c00f009e163c0f48431057e02541884139887e1b9a027c00f087e07a40e081c302a60d0409c400f8052165c15b800f0b1e0ab2007c58f00260ac409d8207001e207c187803f009e3f940c384fe809f207c1878271009d003e40f830f0026396400786aa82870d5c187413f8aea15cc2f282ec826f077c2d28fe0826b288c157806b021d04c621f80e4825f161c1e281bb06b63dfc23f83a6825b08b4309412b842e1fbc7e741298092179a037c2e304ce01ba092c0850599047e2e8821a821300bc1c9410789d209e2081c5191f01013e699849f1b7a32ec0278e4881eb142c0b240559a36387470a80551b9903ce29a8d44813f08ac6ef4089813e040a041c089010503a60e481f681ab0bfc163405b860603a200ec04100b5006e00d801c819b06041bb409d831a0ee203ac1070bc101be04e807504ae0b8a035c46d019e129c3738015021212a4255846d00d60f3c5098475001601bc06a80cd01ea0d3c14d84a713d20c9c39b877b1e5e271c07982b5102903ce07280f30566284207ac0cd0dce005403781530b0e0f1416081bb017a22540ce80f5023e205207ac58700260f7c40a40cd8dce005403781530b0e003409281290caa3b7c06683a3078a06ec0e480bd0d1e067404d80f50422004c02e83df054104a6373801500de00342c38129078a0b040e480bd013603d4188851507be112a094c01500de003406641258b0e03e408080cd0e2d01ae08484a704f60054373846d00de01ac006801500de231c066818f0135033625a809a80df054c2c3836907d22334232868b0d020e8c066889506ce0f9c241800f052101ae25386e70212231c2c380d5002612ac25488bd05360c9c39b86ef11ba0054236806b01ca01bc1228f2307be0acc07583890622056c0d2879c80d722f415b806b11b504360d0819f08b22ec2084c4a70212091c3f5410988da033a081c3710b9a2262074ceb303ea2212072c0e91242004c44983cd1236161c03c81031212224c4928441085a248c072891c820703a44908893079e243a074c43b1126004c074891b11f602bc1ad800d11ea))) (q (q (ReplayFast.packedGroup 6 0x2c023881f00520dd46968e331c8600ec4128630808f11c4011c0a10746008a00ac0130052011c00a80d50d5e1a043418587003610242038501107e035c430840301760e9406e849907ee040c3f8404781aa1abc080830e802b035401485670b0e006c02382b90d5e0c3c0c4819703260c1c2c380e1002a03ac04883870405011e06a86af02b900b60f188a28007082c1f280a5033206340018f43005a1acc1ef80db0fa616140548108805b011c01687f8808f00b40528199031a3d0c01c820b1fda064c16d800305360024373833f0b0e1164297808101be09040358a4113f2274c51f863f008d020601c800307060e143da82010182106a016c003041621240528199031a3d0c10380850392020414c852f02ce00b40048ccd067e08941208383070a1ed2016c20b00060f9404280bf0fa61a84040852f1cc6212410381c90532059c11c8fed017a00b41d880ab014a06640c68f43056205f413a853900720b6c0498375021203341b08177010616f4082809f1ae236fc6e08c8b01a636b2082c29b12e605f432387eb0dea3b8433786030fc5027e001829b0c4e0cac7dc87410e8603943b283d107aa191c37a83130e3a3b8439b873b00ca1c9413980ed02461ae40da807b00fa36ba042c039060e0ac4001820b0a7202940cc818d1e860c341c3811d12d6021404f852f0105005600a813881d7005407540f5802a04a2021c0150085038600a889481a300542a840cb802a1c5a05ec0150e2902d600a81568147005407040a1802a1e7a04ccda318fe368407d8cf08083004c0068041005232e2020ccb10082396404c80350aca042c5328c890e861d1435f87ad0142034406c8545028218e41038ca50966099c2fb85d1197502866588e591ae10266649800d196239640208029197210542a4814a804f04b40134083816e112a01cca9f019d00c608a84f6801300c401c812113d2041400980090232045c35780da801327a4004898a807304c44f48029002614e408282ab01b61abc5078a131052205456988cd141900c60188013002a00a418786af0f9a1ebc06d403193d200c417780a2806300e408282ab002600a401a8083013220cc0c98207082a00fc126803109d2028204cc10513d20aac07a87350e361ccc38f8083002600d401c8093041e14d406c8545016a08bc271809911662b7446480bd13d200a40098105055603d4399871f11662b74464835b119e079c39a871b11a21f7c01a822f09c608c411a850b076e19ec3d087970b823fba04cc20f020a27a415580f50e661c7c39d86e3002600d404981e3013202bc065812f0461026606c893b0126047c05584a50131047e4f48105135e1aa40098029006a0aac44881fd0f9a081c2e889b10b8a36f205ac03901b224ec107810513d20aac07a87330e3e004c0148035041a3294274803303f202d44d787cd0ba220ac4d840b5846208cc05780b50a0a3cda07ac321063e078c4684083802600e4049810513d20aac455898f12e2078c3548fe1015e1ccc448871f01ea0834342808281eb004c01a84e9139e03d438382370d7e14142944083805238746e6854901a6200470b87551c2900e608289e9055600a404183f90072028c68d8e1d1b9a152419740a380523b4408f86ec807300a404183f913d200e40518ed1023f0b7402d897a814727a4014808307f222ac0f181050556263c7f087330e3e25c40578013006a13a409984610e0e1afc29483b70a0a08da01cc02901060fe400986ed006a13a4099846100721c1c08f86bf02b1020e009853501061bb401a80a309d204cc01c811f144212fc1974133802600d42748105040e318467d812f80660282051c6ed020a0aac0148d1b1c3a136470b40838106004c051411f802600a401a8105040e32e46dd80a184f219bc0908fd4810700a408282ab010620bc4c5408382a2004c014853905aa212408280a10d6e10fc0f5808304b60ae2050c9e90052016c76880a0814700a429a8bdb1e3a085c27a859b099a00641b786b7014504662478a12822f289409a8918820b1acc009843d01b5002600980090d66036c21e80098556077c40187370f821dec377873105ee214c5088009141610ac050400f83be3f8439b8731001d037e23c8e5080c3018428f80a8813f036449d82e10ba20a240824035813e391c0068e350006386c06f8034813f003471a8e591ae2027c42b40df9c36099c2048e48813f027c0c9809f007e099470d82711c9224ec04285650992086c15480de822700a442541119a2e08b470740e981d23c72086c2c5043103e601487d281e300a41ef40e9838e0c2a073c0291059037e3e685d081b700a407340d580523ce2060c085023d02f605580dc817300543d740b1802a036a02bc0130d5e1f4a014c5950052015c025c00d072500a62ca80b1087e015c058812f0162003402b877301720294772804b005211ac17d80f1141100a6058800d00ae1dcc05c80a51dca012c29a802918fa02f41738d28805300a418740bd98fa0b9c6978c610ed2349a025c0bd087a10ac014804a817b015c2c384dd0d3102e678f80b1802a015c3738587078a003405880b90f3203a205cc003013502c637380570b0e0f1405e8003001a028c26e8029062200542ca8c2506be026c1028807173d026605780b11359015e02b8003010e015c0018f6d00dd) (ReplayFast.packedGroup 6 0x6c004837d071200a4005837f045a3192000c01300020012005c58500520dbc0338336800b1abc03c803b01b5000600986af01f2013c2208375002601e42c285790d5e03e401081c70052006c0058121088e23ac45d80050d52033c007820f1e2a2f6c10d802d0032023400a8bef08160dc427482db021a0c94399871f046608d40fc850b015e01bc000808f02f1003e01c801b002600a41fc8661004e17f4416820708063994007400b819e0dd400980790072006c014800b002e00b45ed882d040e0ae427482750065002e01a800b05ea010a01ac01300f200f401a801300f215e435780f9007200a403781f9008a10ec13088eb0f0622ea022c89b105a128450d80c6806b006c2748375002601e401c8207057209d40198a1b0b261282019c029009a19bc19b401f800e021a00dc01b002600cc00f83e5000e00a405680590211007e01980290026007c0c9800300da09ac01a40338036001c02480450ae200cc0238375002600a473189c500fe240c1a187450f5a01446a98d450a8e15a431c83530222097c12e8d5519e6065c6a685a307fa3522028c01b06ea004c014801f040e0b946e1805d19b90126019801b06ea004c01480491ae239540598cc28067006c0198007009f10ec0564033802600a4019804500fe00840278111080a097c6aa404f9706071c1a94033845a007c0098029040e006c00380450ae2011c0af83751cba370c66e803300ee014406480f6808f004c014801b000e011c45680490192337419784d30a92333c2b88c988093004c0148d5318d61dac2a4854701e6342a023c013001606c4021801f004200a400d80070536074c03f8071041e14d4074831f0e761ccc37b871f0092025c6358d45018a011c14986b7005e0b342bc8019046a26cc1d980591a7d011e1e684bb14523b4c236810e8037006c00980430016011c17886e70b0e00d403c830e808f006c005804303b2029400f80090536004c0148025008e0bd40e9831f041e1ccc38f843f01ca012404b806918d5012645a8add11a5011e00980250062002200dc01f008e0024009801b008601247b280290dce1b1c2c381d30a6a03aa024c0390006064c01a86b10d1e0ef40e881eb04561b1a00dc4010806007c00d80e508da002414d8013039601a42468632808f004c0148047080a101c0614047802600a466e8009070a3952022c0130052074a00fc013008a0dd400f8031004a0cfa018cb6f1159007e022837500de0034009802900621adc0128f6d06f20cd4116822b0fda00d41f284c9003a007c0924031808a0dd4037800d002600a43738587108a1dcc07880791f9e011c0728031014a0c3c03f404780860484157896f079e236a022c0450012001c037800d002600a41c987b705fa01640308439015a022c41840458012001c00980870211010e0218013004a27cc45e83cb087627a2021c9f9117a010c45e89f9079e27a2021c0070fc100de1ff8036807b00a4044403b805202e2017c0290b3500b6014805a804b00a41ad4023805214e2010c0291091007604e80a48037006c21f8029003a1b9c02b801300120cfc0cc8185005203f411f800d07e20a8c1a980f4803b007407e802f002607c4004401d81fa066c372843f0dce006c00e84c505bd007607e819b0dca10fc373801b05be03f40cd843f0dce00a426684d501ba3bec1fc833e8037004c00d80290161006e00d82db012a187a00dc0fd03d2006c18381510006067200dc03500820e24004401583b60794016806280230c345f040078886001a007c029066e074c083804c800f004c007800d000e004401b840115421782007c00d000e00a42c387cd0022159c0078401006e0054130830700ea039a00ac261105d003e003846d0052161c2cd86a106b61f342b3842d02fa039415e800e800f00a400885670b0e006c0108393069e0d8400380eb01ca14d401d8029008a0cdc11e81d3040e04f402640078052159c1ad801b00420e4c1b0834f00220074731817d0b0e166c350853910921f341d88375004a0f0c77780ab038606ec0e4868f1fda010c001883f052a2b3420983dd04c2001c0728015001e008c24b811301da0194091832b1e321d043a1876507a21bd418983250e7606d435c807b00fa3742012c01b005200842b3839306c214d42c3834f0022166c3e680250006033404d883f0516080a01dc2bd0045009601485391f2600ec0128315082a03941808127006a20cc09e8207049900ee15e88f5004726544c1813713350086008838b0faa00bc40b401b801a161c01487cd06b600840f785390022006c1c980a508e601247b883a30742034405a83bb0145008601483750042335c66c80ef014a31a2010c0a50052159c2c387cd06b603940be859b0d42004404c8127001a10b4007401591b6235445e81a91ec1003e1ba8015147e21a44fc8a33001e290200ac10f095a27ec4fa81a90f1d0046014856701aa008c1308011008e0054357837500261024201803d016e207c68d8e1d1c2a109401a803b053900460238023002a035435b86810052159c2c3815f009e004401080bb019603741b08e7d0122098420484070106014c02a404f8b0e006c07040478b0e006c22c80e10fa1008e00680d50d5e03fc07e85870036008c0538046804703f4011804e808f035435b86af002a03f42c3801b0762)) (q (ReplayFast.packedGroup 4 0x2c0038014800700040058011001a0024103800506ea006c01484e9057209d43378dbb01f633ea000c00b002200340048207000a000415c819304ea000c1ba801b005213a401f866f04e236f420285d11b7203641268d70801b00142208005001e003405b400f8026000400282db004600dc204881f04a2174406c81a2800f0044009800106a6081c002800706ea006c01482b904ea003c0068e63006602b200ac00b0026081c0088005000e000401082b90e42158408d800d016e038c1c9401188860012004c00d0011003e21d80048013001421d8008801711040024009800a002c004802900260e4c00383750036210c0398c8c8013002c00280130726001c1ba8001003635c4004884305ca08ac0208307001e01cc643400f858a031c037800318b5002e0098005072600a40038375003633140778c630012325406c84cd07ca02b41b9802b0d0e00740204009844a02b2002c0290036004c0048383071200140068c63048213641978cbf0a9214d46664005800a004c004858700161164012801b07120e0c01483e5067e14bc0158e59048208940018ccd00de04ac10a400b88b214bc3b94005800a1adc37340058012004c01780310b0a006c004837d0712004c014800512761054005836f1802017c008400b85d60dfa002c0130b06) (ReplayFast.packedGroup 0 0x2600140258001003e0012000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24311 : (runProg 6 (evenMask 217) (s24311,get4 s24311 0) p24311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h68 h82 h84 h86 h88 h102 h104 h106 h108 h120
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),(R Z5739 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6580,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3094 u44 44),Z7587,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z4706,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R Z5960 u68 68),Z1369,Z1369⟩,⟨Z2377,(R Z6745 u68 68),Z2377,Z2377⟩,(R u127 Z3248 127)⟩,⟨⟨(R u106 Z503 106),Z4987,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1520,Z6112,Z1520,Z1520⟩,⟨(R Z2593 u82 82),Z6934,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3465⟩,⟨⟨Z705,(R (R Z5363 u86 86) u96 96),Z705,Z705⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,⟨(R u63 Z2826 63),Z7115,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1081 18),Z5782,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u108 Z2223 108),Z6623,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),Z7644,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4759 u38 38) u72 72) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1398 26),(R Z5998 u68 68),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6815 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3264⟩,⟨⟨Z565,(R (R Z5025 u38 38) u102 102),Z565,Z565⟩,⟨(R Z1628 u24 24),Z6155,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6979,Z2645,Z2645⟩,Z3542⟩,⟨⟨Z721,(R Z5408 u86 86),Z721,Z721⟩,⟨Z1911,Z6460,Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z7167,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4510,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u26 Z1241 26),(R (R Z5813 u38 38) u102 102),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6692,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3195,Z7727,Z3195,Z3195⟩⟩,⟨⟨Z354,(R (R Z4855 u72 72) u96 96),Z354,Z354⟩,⟨Z1470,Z6032,Z1470,Z1470⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6844 u68 68),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3321⟩,⟨⟨Z618,(R Z5083 u86 86),Z618,Z618⟩,⟨(R Z1735 u38 38),Z6252,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u84 Z2691 84) 120),Z7007,(R u120 (R u84 Z2691 84) 120),(R u120 (R u84 Z2691 84) 120)⟩,Z3632⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2025 u104 104),Z6512,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2969 26),Z7360,(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4590 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1298 26),Z5883,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2341,(R Z6720 u68 68),Z2341,Z2341⟩,⟨Z3222,Z7852,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z447 65),(R Z4878 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,Z6072,Z1503,Z1503⟩,⟨Z2541,(R Z6883 u68 68),Z2541,Z2541⟩,Z3394⟩,⟨⟨Z678,(R (R Z5160 u38 38) u102 102),Z678,Z678⟩,⟨Z1796,Z6316,Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z7070,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩,⟨⟨(R u15 Z765 15),(R (R Z5672 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2105 u42 42),Z6540,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3035 63),Z7443,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4146 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5753 u38 38) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6592,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3100 108),Z7604,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z232 65),Z4718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1377,(R Z5978 u68 68),Z1377,Z1377⟩,⟨Z2384,(R Z6768 u68 68),Z2384,Z2384⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6122,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z6942,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩,⟨⟨Z709,(R (R Z5372 u86 86) u96 96),Z709,Z709⟩,⟨(R u40 Z1837 40),Z6428,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2846 127),Z7119,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4306 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1093 18),(R (R Z5791 u38 38) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7683,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z4788 u72 72) u86 86) u96 96),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u26 Z1406 26),(R Z6015 u68 68),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u40 Z2468 40),(R Z6821 u68 68),(R u40 Z2468 40),(R u40 Z2468 40)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z588 u44 44),Z5032,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1659,Z6160,Z1659,Z1659⟩,⟨(R (R Z2670 u20 20) u56 56),Z6983,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,Z3575⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),Z6482,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z7172,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1274,Z5827,Z1274,Z1274⟩,⟨(R u108 Z2288 108),Z6702,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3200,Z7731,Z3200,Z3200⟩⟩,⟨⟨(R u40 Z366 40),(R Z4860 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1480,Z6050,Z1480,Z1480⟩,⟨(R u113 Z2528 113),(R Z6853 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3327⟩,⟨⟨(R u15 Z633 15),(R Z5127 u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u106 Z1753 106),Z6272,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2707 49),Z7024,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3639⟩,⟨⟨(R u79 Z751 79),Z5611,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2035 40),Z6523,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2992,Z7419,Z2992,Z2992⟩,Z3866⟩⟩,⟨⟨⟨Z159,(R (R Z4607 u38 38) u102 102),Z159,Z159⟩,⟨(R u26 Z1304 26),Z5918,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,(R Z6727 u68 68),Z2345,Z2345⟩,Z3226⟩,⟨⟨Z455,(R Z4893 u72 72),Z455,Z455⟩,⟨Z1508,Z6088,Z1508,Z1508⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6891,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3420⟩,⟨⟨Z688,Z5167,Z688,Z688⟩,⟨Z1809,Z6338,Z1809,Z1809⟩,⟨(R (R Z2774 u38 38) u56 56),Z7095,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3692⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2110 106),Z6556,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3051 127),Z7458,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4034 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4184,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5759 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u106 Z2182 106),Z6599,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3110,Z7631,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4740 u72 72) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R Z5986 u68 68),Z1388,Z1388⟩,⟨(R u106 Z2393 106),(R Z6781 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z525 15),Z5015,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1553,Z6130,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6959,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3500⟩,⟨⟨Z713,(R Z5381 u86 86),Z713,Z713⟩,⟨(R u108 Z1858 108),Z6442,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7126,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4426 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1150 u24 24),(R (R Z5802 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6663,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3164 127),Z7688,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4795 u72 72) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1428 84),(R Z6020 u68 68),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u104 104),(R Z6829 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3293 127)⟩,⟨⟨Z594,Z5047,Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2679 120),Z6990,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3613⟩,⟨⟨(R u15 Z735 15),(R Z5472 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z6491,Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7305,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4550 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1286 u90 90),Z5834,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2302,Z6707,Z2302,Z2302⟩,⟨Z3211,Z7763,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z415 1),(R Z4866 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,Z6059,Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R Z6862 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3353⟩,⟨⟨(R u79 Z647 79),(R Z5138 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z6290,Z1770,Z1770⟩,⟨(R u113 Z2727 113),Z7033,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩,⟨⟨(R u79 Z757 79),(R (R Z5620 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u56 56),Z6530,(R (R u40 (R Z2051 u38 38) 40) u56 56),(R (R u40 (R Z2051 u38 38) 40) u56 56)⟩,⟨(R u106 Z3005 106),Z7426,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3879⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4628,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5943,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2352,(R Z6733 u68 68),Z2352,Z2352⟩,(R u63 Z3233 63)⟩,⟨⟨(R u26 Z471 26),Z4913,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1512 26),Z6094,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6897,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3437⟩,⟨⟨Z692,(R (R Z5317 u86 86) u87 87),Z692,Z692⟩,⟨Z1815,Z6346,Z1815,Z1815⟩,⟨(R (R Z2779 u38 38) u56 56),Z7104,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6562,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3062 127),Z7486,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4264 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1071 u86 86) u87 87),Z5774,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R Z2212 u44 44),Z6616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,Z7639,Z3119,Z3119⟩⟩,⟨⟨(R Z269 u38 38),(R Z4747 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1393,(R Z5992 u68 68),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6790 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z550 79),Z5020,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6970,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3527⟩,⟨⟨Z717,(R (R (R Z5386 u38 38) u86 86) u102 102),Z717,Z717⟩,⟨(R Z1893 u38 38),Z6448,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7136,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4466,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1235,(R (R Z5807 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u108 Z2277 108),Z6671,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3177,Z7696,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),(R Z4836 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z6027 u68 68),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6837 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨(R u108 Z604 108),(R Z5076 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6242,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2685 120),Z6998,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3617⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,Z6496,Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z7343,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1292 26),Z5864,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2327,(R Z6713 u68 68),Z2327,Z2327⟩,⟨Z3217,Z7768,Z3217,Z3217⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,Z6064,Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6879 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3373⟩,⟨⟨(R u79 Z658 79),(R (R Z5148 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,Z6306,Z1786,Z1786⟩,⟨(R u113 Z2738 113),Z7056,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨(R u15 Z761 15),(R Z5653 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u56 56),Z6535,(R (R u40 (R Z2056 u38 38) 40) u56 56),(R (R u40 (R Z2056 u38 38) 40) u56 56)⟩,⟨(R u63 Z3019 63),Z7434,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1355,(R Z5955 u68 68),Z1355,Z1355⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6738 u68 68),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u106 Z492 106),(R Z4948 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1516,Z6100,Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z6917,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3458⟩,⟨⟨Z697,(R (R Z5352 u86 86) u96 96),Z697,Z697⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨Z2806,Z7109,Z2806,Z2806⟩,Z3716⟩,⟨⟨Z917,(R (R (R Z5721 u38 38) u96 96) u102 102),Z917,Z917⟩,⟨(R u106 Z2170 106),Z6568,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3073,Z7577,Z3073,Z3073⟩,(R Z4080 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5743 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6586,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3095 u44 44),Z7593,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z4708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1370,(R Z5968 u68 68),Z1370,Z1370⟩,⟨Z2378,(R Z6746 u68 68),Z2378,Z2378⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z506 u90 90),Z4989,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1536,Z6118,Z1536,Z1536⟩,⟨Z2594,Z6935,Z2594,Z2594⟩,Z3467⟩,⟨⟨Z706,(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),Z706,Z706⟩,⟨(R u40 Z1830 40),Z6416,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z7116,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z1082 18),Z5785,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 Z2224 108),Z6624,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),Z7649,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4764 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1400,(R Z6000 u68 68),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6817 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨Z567,(R (R Z5027 u38 38) u102 102),Z567,Z567⟩,⟨Z1629,Z6156,Z1629,Z1629⟩,⟨Z2647,Z6980,Z2647,Z2647⟩,Z3559⟩,⟨⟨Z722,(R Z5411 u86 86),Z722,Z722⟩,⟨Z1912,Z6462,Z1912,Z1912⟩,⟨(R u49 Z2926 49),Z7168,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4514 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1242 26),(R (R Z5816 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6696,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3196,Z7728,Z3196,Z3196⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4857 u72 72) u96 96),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1471,Z6040,Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z6845 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3323⟩,⟨⟨(R u15 Z619 15),(R Z5087 u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1736 u42 42),Z6256,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 (R u84 Z2692 84) 120),Z7012,(R u120 (R u84 Z2692 84) 120),(R u120 (R u84 Z2692 84) 120)⟩,Z3633⟩,⟨⟨(R u79 Z748 79),(R Z5604 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2027 u104 104),Z6519,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,Z7395,Z2976,Z2976⟩,Z3861⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4592 u38 38) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5890,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2342,(R Z6721 u68 68),Z2342,Z2342⟩,Z3223⟩,⟨⟨(R u65 Z449 65),(R Z4889 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,Z6079,Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z6886,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨Z680,(R (R Z5161 u38 38) u102 102),Z680,Z680⟩,⟨Z1797,Z6320,Z1797,Z1797⟩,⟨Z2750,Z7071,Z2750,Z2750⟩,Z3689⟩,⟨⟨(R u15 Z766 15),(R (R Z5676 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2107 u42 42),Z6547,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z7444,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4155 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5755 u38 38) u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u106 Z2179 106),Z6594,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3101,Z7611,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z233 65),Z4720,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,(R Z5980 u68 68),Z1381,Z1381⟩,⟨(R u106 Z2386 106),(R Z6769 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z518 15),(R Z5008 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6124,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),Z6943,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3495⟩,⟨⟨Z710,(R (R (R Z5373 u38 38) u86 86) u102 102),Z710,Z710⟩,⟨(R u108 Z1846 108),Z6436,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2849 127),Z7120,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4308 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1094 18),(R (R Z5792 u38 38) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6659,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3154 127),Z7684,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R (R Z4789 u72 72) u86 86),Z300,Z300⟩,⟨(R u26 Z1407 26),(R Z6016 u68 68),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u40 Z2469 40),(R Z6826 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z589 u44 44),Z5034,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u20 20),Z6984,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3578⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5464 u38 38) u87 87) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1920 u102 102),Z6484,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z7296,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R Z4538 u96 96),Z88,Z88⟩,⟨(R Z1282 u90 90),Z5828,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2293 108),Z6703,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3201,Z7732,Z3201,Z3201⟩⟩,⟨⟨(R Z374 u24 24),(R Z4862 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1481,Z6052,Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z6854 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3328⟩,⟨⟨(R u15 Z634 15),Z5128,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1758 106),Z6280,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2712 49),Z7026,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3641⟩,⟨⟨(R u79 Z752 79),Z5615,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2037 40),Z6524,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z2994 106),Z7422,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4608 u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5930,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2347,(R Z6728 u68 68),Z2347,Z2347⟩,Z3227⟩,⟨⟨Z459,(R Z4894 u72 72),Z459,Z459⟩,⟨Z1509,Z6090,Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6892,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3432⟩,⟨⟨Z689,Z5185,Z689,Z689⟩,⟨Z1812,Z6339,Z1812,Z1812⟩,⟨(R (R Z2776 u38 38) u56 56),Z7096,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3694⟩,⟨⟨(R u79 Z788 79),(R Z5712 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2115 106),Z6558,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),Z7459,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u17 17),(R (R Z5760 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2187 106),Z6600,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3112,Z7632,Z3112,Z3112⟩⟩,⟨⟨Z247,(R (R (R Z4742 u38 38) u72 72) u102 102),Z247,Z247⟩,⟨Z1389,(R Z5988 u68 68),Z1389,Z1389⟩,⟨(R Z2398 u102 102),(R Z6782 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z531 15),Z5016,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6960,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3505⟩,⟨⟨Z714,(R (R (R Z5382 u38 38) u86 86) u102 102),Z714,Z714⟩,⟨(R (R Z1867 u68 68) u104 104),Z6443,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u120 Z2896 120),Z7127,(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4430,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1151 u24 24),(R (R Z5803 u38 38) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2273 108),Z6664,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3165 127),Z7693,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4803 u72 72) u87 87),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u84 Z1429 84),(R Z6022 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),(R Z6830 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R u108 Z595 108),Z5049,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6167,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u84 Z2680 84) 120),Z6991,(R u120 (R u84 Z2680 84) 120),(R u120 (R u84 Z2680 84) 120)⟩,Z3614⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5473 u38 38) u87 87) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1978 40),Z6492,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),Z7321,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4555 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,Z5853,Z1287,Z1287⟩,⟨Z2303,Z6708,Z2303,Z2303⟩,⟨Z3212,Z7765,Z3212,Z3212⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1495,Z6060,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R Z6870 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,Z6291,Z1782,Z1782⟩,⟨(R u113 Z2731 113),Z7034,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3647⟩,⟨⟨Z758,(R (R Z5621 u38 38) u102 102),Z758,Z758⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6531,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u106 Z3008 106),Z7430,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4634,Z194,Z194⟩,⟨(R u26 Z1311 26),Z5947,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2358,(R Z6735 u68 68),Z2358,Z2358⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z481 u42 42),(R Z4942 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u26 Z1513 26),Z6096,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6898,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3439⟩,⟨⟨Z694,(R Z5340 u86 86),Z694,Z694⟩,⟨Z1817,Z6347,Z1817,Z1817⟩,⟨(R u120 Z2781 120),Z7106,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6563,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3063 127),Z7488,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4267 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1072 u86 86) u87 87),Z5775,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R Z2214 u44 44),Z6618,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z7640,Z3124,Z3124⟩⟩,⟨⟨(R Z270 u38 38),(R Z4749 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1394,(R Z5994 u68 68),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6791 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5021 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6138,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6971,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3528⟩,⟨⟨Z718,(R (R (R Z5388 u38 38) u86 86) u102 102),Z718,Z718⟩,⟨(R Z1894 u38 38),Z6454,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7144,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1236 26),(R (R Z5809 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6672,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3183,Z7702,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z341 79),(R Z4843 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z6028 u68 68),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6838 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u108 Z607 108),(R (R Z5077 u86 86) u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R u120 (R u84 Z2686 84) 120),Z6999,(R u120 (R u84 Z2686 84) 120),(R u120 (R u84 Z2686 84) 120)⟩,Z3618⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5480 u38 38) u87 87) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2016,Z6498,Z2016,Z2016⟩,⟨Z2961,Z7351,Z2961,Z2961⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5865,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2329,(R Z6715 u68 68),Z2329,Z2329⟩,⟨Z3218,Z7794,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,Z6066,Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z6880 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3375⟩,⟨⟨(R u79 Z659 79),Z5152,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,Z6310,Z1787,Z1787⟩,⟨(R u113 Z2739 113),Z7057,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z7440,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4692,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1361,(R Z5956 u68 68),Z1361,Z1361⟩,⟨(R Z2372 u38 38),(R Z6739 u68 68),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3241 63)⟩,⟨⟨Z496,(R (R (R Z4957 u38 38) u87 87) u102 102),Z496,Z496⟩,⟨(R u26 Z1517 26),Z6106,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2572 113),Z6921,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3460⟩,⟨⟨Z702,(R Z5353 u86 86),Z702,Z702⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨(R u63 Z2820 63),Z7110,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩,⟨⟨Z934,(R (R (R Z5723 u38 38) u96 96) u102 102),Z934,Z934⟩,⟨(R u106 Z2171 106),Z6572,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3082,Z7578,Z3082,Z3082⟩,(R (R Z4086 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u87 87),(R Z5748 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6587,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3096 u44 44),Z7594,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4714,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R Z5970 u68 68),Z1371,Z1371⟩,⟨(R u106 Z2380 106),(R Z6747 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3250 127)⟩,⟨⟨Z512,(R (R Z4993 u38 38) u102 102),Z512,Z512⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6120,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2595 49),Z6936,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3488⟩,⟨⟨Z707,(R (R Z5369 u86 86) u96 96),Z707,Z707⟩,⟨(R u40 Z1831 40),Z6418,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z7117,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4292 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z1083 18),Z5788,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u108 Z2225 108),Z6626,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),Z7650,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4767 u72 72),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1401,(R Z6007 u68 68),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6818 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨Z576,(R (R Z5028 u38 38) u102 102),Z576,Z576⟩,⟨(R Z1630 u24 24),Z6158,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2661,Z6981,Z2661,Z2661⟩,Z3566⟩,⟨⟨Z723,(R Z5413 u86 86),Z723,Z723⟩,⟨Z1913,Z6470,Z1913,Z1913⟩,⟨(R u49 Z2929 49),Z7170,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1261 u17 17),Z5823,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6699,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3197,Z7729,Z3197,Z3197⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4858 u72 72) u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1478,Z6042,Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R Z6846 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5093 u38 38) u87 87) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6260,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,Z7013,Z2700,Z2700⟩,Z3635⟩,⟨⟨(R u79 Z749 79),(R Z5606 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2028 u104 104),Z6520,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2978 26),Z7411,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3863⟩⟩,⟨⟨⟨Z146,(R (R Z4600 u38 38) u102 102),Z146,Z146⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5914,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2343,(R Z6722 u68 68),Z2343,Z2343⟩,Z3224⟩,⟨⟨(R u65 Z450 65),(R Z4890 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1505 26),Z6080,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2543 49),Z6889,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩,⟨⟨Z684,(R (R Z5163 u38 38) u102 102),Z684,Z684⟩,⟨Z1798,Z6328,Z1798,Z1798⟩,⟨Z2753,Z7080,Z2753,Z2753⟩,Z3690⟩,⟨⟨(R u15 Z767 15),(R (R Z5678 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2108 u42 42),Z6548,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z7450,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4172,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z5756 u38 38) u102 102),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u106 Z2180 106),Z6595,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3107 108),Z7629,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z237 65),Z4732,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,(R Z5982 u68 68),Z1382,Z1382⟩,⟨(R u106 Z2387 106),(R Z6777 u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z519 15),(R Z5010 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6126,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),Z6944,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3496⟩,⟨⟨Z711,(R Z5378 u86 86),Z711,Z711⟩,⟨Z1847,Z6438,Z1847,Z1847⟩,⟨(R u120 Z2886 120),Z7124,(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R Z4312 u86 86),Z35,Z35⟩,⟨(R u18 Z1095 18),(R (R Z5794 u38 38) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6660,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3162 127),Z7685,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R (R Z4790 u38 38) u72 72) u86 86) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1410 26),(R Z6018 u68 68),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2477 u44 44),(R Z6827 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z590 u44 44),Z5035,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2672 u20 20) u56 56),Z6988,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,Z3589⟩,⟨⟨(R u15 Z731 15),(R Z5465 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),Z6487,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),Z7297,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4546 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1283 u90 90),Z5830,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6704,Z2295,Z2295⟩,⟨Z3208,Z7738,Z3208,Z3208⟩⟩,⟨⟨Z406,(R Z4863 u72 72),Z406,Z406⟩,⟨Z1482,Z6056,Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z6855 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3351⟩,⟨⟨(R u79 Z645 79),(R (R Z5129 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1761 u102 102),Z6284,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2717 49),Z7031,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3642⟩,⟨⟨(R u79 Z753 79),(R (R Z5617 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2039 40),Z6526,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z2997 106),Z7423,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3874⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4615 u38 38) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5931,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2348,(R Z6729 u68 68),Z2348,Z2348⟩,Z3228⟩,⟨⟨(R u26 Z462 26),(R Z4905 u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1510,Z6091,Z1510,Z1510⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6893,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3433⟩,⟨⟨Z690,Z5189,Z690,Z690⟩,⟨Z1813,Z6340,Z1813,Z1813⟩,⟨(R (R Z2777 u38 38) u56 56),Z7097,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3696⟩,⟨⟨(R u79 Z791 79),(R Z5713 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2116 106),Z6559,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z7475,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1069,Z5762,Z1069,Z1069⟩,⟨Z2189,Z6608,Z2189,Z2189⟩,⟨(R u108 Z3113 108),Z7633,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z250,(R Z4745 u72 72),Z250,Z250⟩,⟨Z1390,(R Z5990 u68 68),Z1390,Z1390⟩,⟨Z2401,(R Z6783 u68 68),Z2401,Z2401⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z544 79),Z5017,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6132,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6967,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3506⟩,⟨⟨Z715,(R (R (R Z5384 u38 38) u86 86) u102 102),Z715,Z715⟩,⟨Z1871,Z6446,Z1871,Z1871⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7133,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R (R Z5805 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2275 108),Z6668,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3166 127),Z7694,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1430,(R Z6023 u68 68),Z1430,Z1430⟩,⟨(R u49 Z2510 49),(R Z6835 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u108 Z601 108),Z5052,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6992,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3615⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1980 40),Z6494,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2955 113),Z7331,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4556 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5855,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2314,Z6710,Z2314,Z2314⟩,⟨Z3214,Z7766,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R Z6873 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),(R Z5144 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,Z6292,Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z7035,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩,⟨⟨(R u15 Z759 15),Z5628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u40 (R Z2053 u38 38) 40) u56 56),Z6532,(R (R u40 (R Z2053 u38 38) 40) u56 56),(R (R u40 (R Z2053 u38 38) 40) u56 56)⟩,⟨(R Z3013 u90 90),Z7432,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4636,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z5951,Z1341,Z1341⟩,⟨Z2364,(R Z6736 u68 68),Z2364,Z2364⟩,(R u63 Z3235 63)⟩,⟨⟨Z486,(R (R (R Z4943 u38 38) u86 86) u102 102),Z486,Z486⟩,⟨Z1514,Z6098,Z1514,Z1514⟩,⟨(R u113 Z2568 113),Z6899,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3452⟩,⟨⟨Z695,(R (R Z5341 u86 86) u96 96),Z695,Z695⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,⟨(R u120 Z2790 120),Z7107,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6566,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3068,Z7567,Z3068,Z3068⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4270 u86 86) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),Z5779,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2217 108),Z6619,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),Z7641,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4750 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1395 26),(R Z5995 u68 68),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6792 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5023 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6140,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6972,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3531⟩,⟨⟨Z719,(R (R (R Z5389 u38 38) u86 86) u102 102),Z719,Z719⟩,⟨(R Z1896 u38 38),Z6456,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z7151,Z2912,Z2912⟩,Z3773⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4470 u96 96),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 Z1238 26),(R (R Z5810 u38 38) u102 102),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6690,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3189,Z7709,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,Z6030,Z1452,Z1452⟩,⟨(R u49 Z2516 49),(R Z6839 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3319⟩,⟨⟨(R u108 Z610 108),(R Z5078 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6246,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u84 Z2688 84),Z7005,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3619⟩,⟨⟨(R u79 Z745 79),(R (R Z5589 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2019,Z6500,Z2019,Z2019⟩,⟨Z2965,Z7352,Z2965,Z2965⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4582,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5871,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2330,(R Z6716 u68 68),Z2330,Z2330⟩,⟨Z3220,Z7815,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1501 26),Z6068,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2538 113),(R Z6881 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3378⟩,⟨⟨(R u79 Z660 79),(R (R Z5157 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,Z6311,Z1788,Z1788⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩,⟨⟨(R u15 Z763 15),(R Z5662 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,Z6538,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z7441,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4696,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1364,(R Z5958 u68 68),Z1364,Z1364⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6740 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u106 Z498 106),(R Z4980 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u26 Z1518 26),Z6108,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2573 113),Z6930,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3462⟩,⟨⟨Z703,(R (R (R Z5354 u38 38) u86 86) u102 102),Z703,Z703⟩,⟨(R u40 Z1824 40),Z6411,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2821 63),Z7112,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3722⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5724 u38 38) u96 96) u102 102),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u106 Z2172 106),Z6578,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z7584,Z3086,Z3086⟩,(R (R Z4088 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4120,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5749 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6588,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3097 u44 44),Z7596,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1375,(R Z5972 u68 68),Z1375,Z1375⟩,⟨(R u106 Z2381 106),(R Z6764 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z513 15),(R Z5002 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6121,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2596 49),Z6937,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3489⟩,⟨⟨Z708,(R (R Z5371 u86 86) u96 96),Z708,Z708⟩,⟨Z1834,Z6420,Z1834,Z1834⟩,⟨(R u127 (R u120 Z2840 120) 127),Z7118,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4298 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,(R (R Z5790 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2235,Z6627,Z2235,Z2235⟩,⟨(R u127 Z3152 127),Z7658,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4787 u72 72) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1404,(R Z6008 u68 68),Z1404,Z1404⟩,⟨Z2454,(R Z6819 u68 68),Z2454,Z2454⟩,(R u63 Z3270 63)⟩,⟨⟨Z579,Z5031,Z579,Z579⟩,⟨(R Z1631 u24 24),Z6159,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2668 u56 56),Z6982,(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3572⟩,⟨⟨(R u15 Z726 15),(R Z5414 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),Z6480,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z7171,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1273,Z5824,Z1273,Z1273⟩,⟨(R u108 Z2286 108),Z6700,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3199,Z7730,Z3199,Z3199⟩⟩,⟨⟨Z364,(R (R (R Z4859 u38 38) u72 72) u102 102),Z364,Z364⟩,⟨Z1479,Z6044,Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z6847 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨(R u15 Z622 15),(R (R Z5118 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1752 106),Z6264,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2706 49),Z7023,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3637⟩,⟨⟨(R u79 Z750 79),(R (R Z5608 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,Z6522,Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z7412,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3864⟩⟩,⟨⟨⟨Z152,(R (R Z4606 u38 38) u102 102),Z152,Z152⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5915,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2344,(R Z6725 u68 68),Z2344,Z2344⟩,Z3225⟩,⟨⟨(R u65 Z452 65),(R Z4892 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1506 26),Z6087,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),Z6890,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3417⟩,⟨⟨Z686,(R (R Z5164 u38 38) u102 102),Z686,Z686⟩,⟨Z1808,Z6336,Z1808,Z1808⟩,⟨Z2762,Z7081,Z2762,Z2762⟩,Z3691⟩,⟨⟨(R u15 Z768 15),(R (R Z5679 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2109,Z6555,Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z7451,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5757 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u106 Z2181 106),Z6598,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u108 Z3109 108),Z7630,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4738 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1387,(R Z5984 u68 68),Z1387,Z1387⟩,⟨Z2390,(R Z6778 u68 68),Z2390,Z2390⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5012 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6128,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z6945,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨Z712,(R Z5380 u86 86),Z712,Z712⟩,⟨(R u108 Z1852 108),Z6440,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z7125,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4334 u38 38) u87 87) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u24 24),(R (R Z5795 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6662,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3163 127),Z7687,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4794 u72 72) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,(R Z6019 u68 68),Z1413,Z1413⟩,⟨(R u108 Z2493 108),(R Z6828 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R Z591 u44 44),Z5042,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2673 u20 20) u56 56),Z6989,(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,Z3591⟩,⟨⟨(R u15 Z732 15),(R Z5471 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6490,Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z7299,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4548 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1285 u90 90),Z5833,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,Z6706,Z2300,Z2300⟩,⟨Z3210,Z7739,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R Z4864 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z6058,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6860 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),Z5137,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z6288,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z7032,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨(R u79 Z754 79),(R (R Z5619 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2048 40),Z6527,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3003 106),Z7424,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3875⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4616 u38 38) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u26 Z1307 26),Z5942,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2351,(R Z6730 u68 68),Z2351,Z2351⟩,Z3229⟩,⟨⟨Z470,(R (R Z4912 u38 38) u102 102),Z470,Z470⟩,⟨(R u26 Z1511 26),Z6092,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2549 49),Z6895,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩,⟨⟨Z691,(R (R Z5315 u86 86) u87 87),Z691,Z691⟩,⟨Z1814,Z6344,Z1814,Z1814⟩,⟨(R Z2778 u38 38),Z7098,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3697⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5715 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2135,Z6560,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7485,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4263 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5764,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2204,Z6615,Z2204,Z2204⟩,⟨(R u108 Z3116 108),Z7635,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z261,(R Z4746 u72 72),Z261,Z261⟩,⟨Z1392,(R Z5991 u68 68),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6784 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z545 79),Z5019,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6968,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨Z716,(R (R (R Z5385 u38 38) u86 86) u102 102),Z716,Z716⟩,⟨(R Z1892 u38 38),Z6447,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7134,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R (R Z5806 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2276 108),Z6670,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3175,Z7695,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4827 u72 72) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u84 Z1440 84),(R Z6026 u68 68),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2511 49),(R Z6836 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z603,Z5053,Z603,Z603⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6997,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3616⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1989,Z6495,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z7341,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4560,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1291 26),Z5859,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2326,Z6711,Z2326,Z2326⟩,⟨Z3216,Z7767,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z6063,Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z6878 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3372⟩,⟨⟨(R u79 Z657 79),(R Z5147 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1785,Z6298,Z1785,Z1785⟩,⟨(R u113 Z2733 113),Z7036,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩,⟨⟨(R u15 Z760 15),Z5648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u56 56),Z6534,(R (R u40 (R Z2054 u38 38) 40) u56 56),(R (R u40 (R Z2054 u38 38) 40) u56 56)⟩,⟨Z3018,Z7433,Z3018,Z3018⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R Z5954 u68 68),Z1343,Z1343⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6737 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u106 Z489 106),(R Z4947 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1515,Z6099,Z1515,Z1515⟩,⟨(R u113 Z2569 113),Z6900,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩,⟨⟨Z696,(R Z5350 u86 86),Z696,Z696⟩,⟨(R u40 Z1819 40),Z6406,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7108,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3706⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R (R Z5720 u38 38) u96 96) u102 102),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6567,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3071,Z7570,Z3071,Z3071⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4274 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u87 87),Z5781,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2218 108),Z6620,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),Z7642,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4757 u72 72) u96 96),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u26 Z1397 26),(R Z5996 u68 68),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6808 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨Z562,(R (R Z5024 u38 38) u102 102),Z562,Z562⟩,⟨(R Z1627 u24 24),Z6148,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z6973,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩,⟨⟨Z720,(R Z5404 u86 86),Z720,Z720⟩,⟨Z1897,Z6458,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z7160,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4478 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1239 26),(R (R Z5812 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6691,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3194,Z7720,Z3194,Z3194⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4853 u72 72) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1469,Z6031,Z1469,Z1469⟩,⟨(R u49 Z2518 49),(R Z6840 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3320⟩,⟨⟨(R Z612 u68 68),(R (R (R Z5079 u38 38) u86 86) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6248,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u120 Z2690 120),Z7006,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3620⟩,⟨⟨(R u79 Z746 79),(R Z5598 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2024 u104 104),Z6504,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2966,Z7354,Z2966,Z2966⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4588,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5882,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2338,(R Z6719 u68 68),Z2338,Z2338⟩,⟨Z3221,Z7841,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z446 65),(R Z4877 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1502,Z6070,Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R Z6882 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨Z671,(R (R Z5159 u38 38) u102 102),Z671,Z671⟩,⟨Z1789,Z6312,Z1789,Z1789⟩,⟨(R u113 Z2744 113),Z7069,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3666⟩,⟨⟨(R u15 Z764 15),(R (R Z5663 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2104 u42 42),Z6539,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),Z7442,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,(R Z5959 u68 68),Z1366,Z1366⟩,⟨(R u106 Z2375 106),(R Z6744 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u106 Z500 106),Z4981,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u26 Z1519 26),Z6110,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2575 113),Z6933,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3463⟩,⟨⟨Z704,(R Z5362 u86 86),Z704,Z704⟩,⟨(R u40 Z1825 40),Z6412,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2824 63),Z7114,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3724⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5738 u96 96),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6579,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3093,Z7585,Z3093,Z3093⟩,Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24311 ok24311)
