import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s26903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (node (lf 6509830173) (lf 1004406080929234964) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 6567707499954620760076) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1024121) (lf 972892980581646392) (lf 1024121) (lf 1024121))) (node (node (lf 10268778631) (lf 123155503644696) (lf 10268778631) (lf 10268778631)) (node (lf 92487031319405306755432466) (lf 945860936248999974) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 765693303332306964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 1062970472834891868) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1946329107) (lf 1008926169741606964) (lf 1946329107) (lf 1946329107)) (node (lf 103916399648923) (lf 1062954528037240892) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695200) (lf 8707908119275567382548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490065)) (node (node (lf 10537361547) (lf 860285394489851912) (lf 10537361547) (lf 10537361547)) (node (lf 1777861) (lf 129756868477023) (lf 1777861) (lf 1777861)) (node (lf 16712016101) (lf 972885282792177702) (lf 16712016101) (lf 16712016101)) (lf 3342667))) (node (node (node (lf 1597575) (lf 13690830915) (lf 1597575) (lf 1597575)) (node (lf 1315079680977813508) (lf 122610043224084) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6107619411) (lf 118756651335692) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 8117459208518689669180) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (node (lf 3557187621) (lf 118760074985514) (lf 3557187621) (lf 3557187621)) (node (lf 1810525) (lf 7748380189865518874644) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 1677910035) (lf 138550948364346) (lf 1677910035) (lf 1677910035)) (node (lf 1423205656064114740) (lf 1044942872669577284) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876131) (lf 891810587452260388) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 85837127663780156267462668) (lf 1044940126038065160) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99739700883462732043010058) (lf 666607514057605128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 8707691958588081111082) (lf 16846250155) (lf 16846250155)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 10200743952) (lf 4630683653) (lf 4630683653)) (node (lf 1515657) (lf 105015977410596) (lf 1515657) (lf 1515657)) (node (lf 761877) (lf 7453313345080875483148) (lf 761877) (lf 761877)) (node (lf 9445854497302006923448) (lf 8560181070686570725444) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 918820095354028164) (lf 12214255662) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 122610043469874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 7453313349478921994260) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 7896026202252887867526) (lf 14630649946) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 1004423676470984774) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 118759872757796) (lf 7315693605) (lf 7315693605)) (lf 3408175)) (node (node (lf 121508719730829) (lf 860288693293219852) (lf 121508719730829) (lf 121508719730829)) (node (lf 42336231399437) (lf 7231925392399170682888) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 8117414167024857743410) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 1135019264605519888) (lf 10134560903) (lf 10134560903)) (node (lf 1548429) (lf 120952655151140) (lf 1548429) (lf 1548429)) (node (lf 9076798002144061472918) (lf 8560172032700990390284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 972892981521170502) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 1135009369000722484) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 122610043519032) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008927827197264028) (lf 972885281584218132) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3326211)) (node (node (lf 119309428007061) (lf 1135030259722092640) (lf 119309428007061) (lf 119309428007061)) (node (lf 12027736550504384708614) (lf 118761349439570) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 118761349333028) (lf 16040927463) (lf 16040927463)) (lf 3277117)) (node (node (lf 1319055) (lf 118756651819020) (lf 1319055) (lf 1319055)) (node (lf 130306960629963) (lf 7305793433487435923464) (lf 130306960629963) (lf 130306960629963)) (node (lf 1007731) (lf 7231970454783723536440) (lf 1007731) (lf 1007731)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 1597486) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 891817739512496148) (lf 10805813401) (lf 10805813401)) (node (lf 16040714439) (lf 7453151215494289850380) (lf 16040714439) (lf 16040714439)) (node (lf 1024053) (lf 1062968271664152632) (lf 1024053) (lf 1024053))) (node (node (lf 1122437) (lf 9150593950447406153752) (lf 1122437) (lf 1122437)) (node (lf 133603213598867) (lf 1044940128051331110) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 882786895388770324) (lf 121510733439131) (lf 121510733439131)) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 7527109351664846848054) (lf 29139004465157) (lf 29139004465157)) (node (lf 138001260109979) (lf 909834889686761540) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 891803990382395428) (lf 17248821469) (lf 17248821469)) (lf 3375385)) (node (node (lf 14698111123) (lf 1004410478170505224) (lf 14698111123) (lf 14698111123)) (node (lf 14564237449) (lf 1062970465587028060) (lf 14564237449) (lf 14564237449)) (node (lf 1925227) (lf 8707755006783841157158) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1044957719029415956) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 133605361344659) (lf 6567788564747913576460) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 8707773033276978577468) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 136349911810076) (lf 13624369291) (lf 13624369291)) (node (lf 4094107701) (lf 1062972119015325738) (lf 4094107701) (lf 4094107701)) (node (lf 53332555816989) (lf 6936741465019331723284) (lf 53332555816989) (lf 53332555816989)) (lf 2056431)) (node (node (lf 3691175955) (lf 119860458373196) (lf 3691175955) (lf 3691175955)) (node (lf 139100906021021) (lf 1062972120760156228) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 1044932977064558628) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 121506572230805) (lf 1062972116733624328) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416455883) (lf 7748299118475156291592) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930667) (lf 972885283060613162) (lf 68727060930667) (lf 68727060930667)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 426000) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 122608700391460) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 8707691942095406694412) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 8560199085085080240196) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 13825065006) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 860290895269298232) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718491165) (lf 8707691946493453205524) (lf 68725718491165) (lf 68725718491165)) (lf 17249050873)) (node (node (lf 10330428900450345598984) (lf 136354475212896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663171) (lf 1062958370959122502) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 909834881834975268) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 8117414157133615939724) (lf 846753702135431180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59929625468997) (lf 8707664918298619166728) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 8560172053591711318066) (lf 7449731119) (lf 7449731119)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 9150287705672744402968) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 129757338239012) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622509721) (lf 8117477196528920117260) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727732019293) (lf 8117513259410799607882) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5570453523) (lf 14630469684) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 1062954527768805432) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232406172) (lf 7748524305053594992660) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3178761)) (node (node (lf 7969822190145161576596) (lf 14497079391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13893165191) (lf 1044950569250971730) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 129756868476964) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 1269903) (lf 1062954524816015372) (lf 1269903) (lf 1269903)) (node (lf 15906480325) (lf 8560172030501967134728) (lf 15906480325) (lf 15906480325)) (node (lf 8255332403) (lf 8707709980683172020280) (lf 8255332403) (lf 8255332403)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 548916) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 909808494965243924) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 8707529812508821061644) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 7453367414664683094076) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 837755296490618908) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 882810541734133802) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 118757188206612) (lf 120410684874907) (lf 120410684874907)) (lf 1056863)) (node (node (lf 86321931657349) (lf 12214730806) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150619963546) (lf 945863680263340100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191840) (lf 828755793682972708) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 1004413776705437704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1044953874094915720) (lf 630578717038575624) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7181262891) (lf 1044953871946678310) (lf 7181262891) (lf 7181262891)) (lf 3408215))) (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 105014500835364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 6789203536828359393292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121032761) (lf 990910677894529084) (lf 8121032761) (lf 8121032761))) (node (node (lf 42333143965709) (lf 9298077833243826683932) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074917) (lf 1004406082942500914) (lf 4094074917) (lf 4094074917)) (node (lf 68725718605901) (lf 7231925398996240449556) (lf 68725718605901) (lf 68725718605901)) (lf 2023647)) (node (node (lf 10268893319) (lf 138552156323916) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 945864786217418822) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 891813885987192868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 88521223348365) (lf 105012755988492) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478226456770) (lf 828737101985251336) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314408036) (lf 1044953872215113770) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162467))) (node (node (node (lf 882786900221427845) (lf 13690830864) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12550758539) (lf 122609103093796) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415315) (lf 8117414146134136815628) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 8560235113882099269700) (lf 16980599027) (lf 16980599027))) (node (node (lf 9346855575561) (lf 16912449582) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 1004410481391730744) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103053766861) (lf 7748479269057321205780) (lf 139103053766861) (lf 139103053766861)) (lf 3162371)) (node (node (lf 119307280507029) (lf 138555109113976) (lf 119307280507029) (lf 119307280507029)) (node (lf 13758931077) (lf 118760812568650) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 1044942872669356068) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 270351) (lf 1004410478438940684) (lf 270351) (lf 270351)) (node (lf 12249124504285601153092) (lf 8117396129536604045320) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856946281) (lf 8117459203021131530290) (lf 62129856946281) (lf 62129856946281)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 1008889885857579032) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1004403883113906214) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 8117513225325939146764) (lf 16711950553) (lf 16711950553)) (node (lf 8389369917) (lf 8560280153176907939914) (lf 8389369917) (lf 8389369917))) (node (node (lf 14161191059) (lf 16912449588) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 882808887433527356) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 8560199058696801173524) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 1269787) (lf 860268901815189512) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 1062972121699680338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 6936777503711955402790) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661)) (node (node (lf 1564823) (lf 860278798225293332) (lf 1564823) (lf 1564823)) (node (lf 15906480269) (lf 972892977360420872) (lf 15906480269) (lf 15906480269)) (node (lf 16846315731) (lf 972885284000137272) (lf 16846315731) (lf 16846315731)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 12483584058) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 1004418175557320724) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 846753699786424332) (lf 1843407) (lf 1843407)) (node (lf 7986667575) (lf 8560172059089269456956) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033517067) (lf 1134992876326256668) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834789) (lf 1004411579963850794) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 6567788569145960087572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974943)) (node (node (lf 83572884127876) (lf 119859250413626) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570860085) (lf 990899682979577924) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 990885382684229668) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 51131384569869) (lf 118756383383560) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829979623499) (lf 7231754255613330292744) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726059) (lf 972875387455815722) (lf 15906726059) (lf 15906726059)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 16912769148) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 105015306240036) (lf 1515687) (lf 1515687)) (node (lf 680005) (lf 8117369110137863028748) (lf 680005) (lf 680005)) (node (lf 136904835801273) (lf 8707908141265799938108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112710479093899) (lf 426030) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 1004411580500721714) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 8560090972305744085012) (lf 8389402717) (lf 8389402717)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 118760544133190) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1044936275599491108) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 121506840682637) (lf 860280996711710732) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058124478159274122) (lf 990866690986508296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 8117396152626348228658) (lf 15906726093) (lf 15906726093)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 16912449552) (lf 4764803079) (lf 4764803079)) (node (lf 1400973) (lf 14497079332) (lf 1400973) (lf 1400973)) (node (lf 135804116066455) (lf 7453367388276404027404) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 8560280149878373056580) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784712) (lf 1008906378532012084) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 945860937456959544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890863261) (lf 8707709960891962720276) (lf 123709890863261) (lf 123709890863261)) (lf 3227907)) (node (node (lf 101715631349909) (lf 9298167931624653324364) (lf 101715631349909) (lf 101715631349909)) (node (lf 56630687948871) (lf 1062960575552520266) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927719) (lf 945866977925742628) (lf 7449927719) (lf 7449927719)) (lf 3440955)) (node (node (lf 778263) (lf 909832137485139980) (lf 778263) (lf 778263)) (node (lf 13758980237) (lf 7453331357280361742344) (lf 13758980237) (lf 13758980237)) (node (lf 1657395039200723052) (lf 990910677223440434) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277173))) (node (node (node (lf 1188959098322862084) (lf 112160387203096) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32439284424723) (lf 1004410480183771174) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117015867454570648) (lf 8560280119092047478796) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139105067049149) (lf 1044953874899468370) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14161240211) (lf 1135019264605519924) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 945860937725395004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 8560235087493820203028) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 6107144219) (lf 122604673597448) (lf 6107144219) (lf 6107144219)) (node (lf 1908935) (lf 127557845901416) (lf 1908935) (lf 1908935)) (node (lf 1621361844068098148) (lf 7305757421183091310630) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3342663)) (node (node (lf 8191210140627507527822) (lf 860285395295158292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8707854107422429315212) (lf 1062968268442927112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389599347) (lf 972886383511781432) (lf 8389599347) (lf 8389599347)) (lf 1335363))))) (node (node (node (node (node (lf 90117) (lf 10940022812) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 882810540257738772) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 6789068428839538032652) (lf 13893198023) (lf 13893198023)) (node (lf 8389599285) (lf 8117513249515194957880) (lf 8389599285) (lf 8389599285))) (node (node (lf 10268778631) (lf 10201464856) (lf 10268778631) (lf 10268778631)) (node (lf 102816619585683) (lf 1004418176765280294) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 801722100888141844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 1062977069904658536) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 29139004497941) (lf 1135026961187029044) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393267) (lf 891820491177246788) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 801731996492808228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833)) (node (node (lf 12550643867) (lf 860288693024784392) (lf 12550643867) (lf 12550643867)) (node (lf 1908933) (lf 129757339123820) (lf 1908933) (lf 1908933)) (node (lf 16712016101) (lf 8560172046994641551398) (lf 16712016101) (lf 16712016101)) (lf 3391821))) (node (node (node (lf 1204363) (lf 13691805772) (lf 1204363) (lf 1204363)) (node (lf 1315106070263537698) (lf 990873288258060308) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7718232147) (lf 990868890009763852) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 972888582803505212) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 119857237147676) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 1004423674591936554) (lf 3557187605) (lf 3557187605)) (node (lf 6510321755) (lf 972868788909555732) (lf 6510321755) (lf 6510321755)) (lf 2105567)) (node (node (lf 1677910023) (lf 8265123232001670463546) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656064114716) (lf 1044957722250641476) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 909824986230177828) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 1044909887320743944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291179273090748661770) (lf 6567707497755597504520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 7231970447087142141994) (lf 15772246187) (lf 15772246187)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 85765396856848) (lf 4630814725) (lf 4630814725)) (node (lf 1908921) (lf 122608163455012) (lf 1908921) (lf 1908921)) (node (lf 565269) (lf 972878683977482252) (lf 565269) (lf 565269)) (node (lf 1153058409375531192) (lf 8707755023276515573828) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1171471) (lf 12482723886) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 990896933328093234) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 7748461254658811691028) (lf 8389369933) (lf 8389369933)) (lf 8658034801)) (node (node (lf 1253401) (lf 136354072559706) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 1044943978019749958) (lf 680003) (lf 680003)) (node (lf 827461) (lf 990895278289027108) (lf 827461) (lf 827461)) (lf 3440943)) (node (node (lf 6936696433977169445004) (lf 828739303625916428) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 59929625469003) (lf 7453286321284087955464) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 7305793456577180106802) (lf 1957999) (lf 1957999)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 1117015860944044048) (lf 11208302727) (lf 11208302727)) (node (lf 1941693) (lf 122610311200804) (lf 1941693) (lf 1941693)) (node (lf 9076798001593970114710) (lf 8707745985290935238668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1044953874094161990) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422740499) (lf 13690830900) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136281) (lf 990896933730746424) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 8117450179329202356244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 119309428072601) (lf 1135043453861691504) (lf 119309428072601) (lf 119309428072601)) (node (lf 98531217821735768159698950) (lf 122610043732050) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 990907372917112868) (lf 16577798375) (lf 16577798375)) (lf 3326269)) (node (node (lf 1564833) (lf 122610043158540) (lf 1564833) (lf 1564833)) (node (lf 121509793849485) (lf 7748515291257270468616) (lf 121509793849485) (lf 121509793849485)) (node (lf 942163) (lf 7748479288848530505784) (lf 942163) (lf 942163)) (lf 3219847)))) (node (node (node (node (lf 548871) (lf 100060054863924) (lf 548871) (lf 548871)) (node (lf 15100813469) (lf 891794096455729172) (lf 15100813469) (lf 15100813469)) (node (lf 13893165199) (lf 972858892767887372) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172049240116) (lf 8707854095871248138296) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 1253513) (lf 1116976278525575192) (lf 1253513) (lf 1253513)) (node (lf 837769598262853778) (lf 1062972118746890278) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139083) (lf 891794094777729044) (lf 138003542139083) (lf 138003542139083)) (lf 1153060608667254972)) (node (node (lf 3557007381) (lf 112162400469046) (lf 3557007381) (lf 3557007381)) (node (lf 7010609527555859234970) (lf 909834883244310596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 118758396182564) (lf 15101304993) (lf 15101304993)) (lf 3424537)) (node (node (lf 12550627467) (lf 891817738707189768) (lf 12550627467) (lf 12550627467)) (node (lf 1908953) (lf 1062977068226936936) (lf 1908953) (lf 1908953)) (node (lf 8255283307) (lf 8117477210822571278374) (lf 8255283307) (lf 8255283307)) (lf 3539279))) (node (node (node (lf 1597587) (lf 14631067738) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1062954525352886292) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 6936723446222775697420) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 972892980850081852) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 138548935098396) (lf 13624500363) (lf 13624500363)) (node (lf 3825639461) (lf 860288695843356722) (lf 3825639461) (lf 3825639461)) (node (lf 6241869901) (lf 972870987932844052) (lf 6241869901) (lf 6241869901)) (lf 2056415)) (node (node (lf 5838659603) (lf 123158993305676) (lf 5838659603) (lf 5838659603)) (node (lf 16980091037) (lf 909835989198389318) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 1062947375842476068) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 103914386186381) (lf 860268902083624972) (lf 103914386186381) (lf 103914386186381)) (node (lf 129207314784459) (lf 972858892499451912) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722712141) (lf 8117450191423830261802) (lf 62129722712141) (lf 62129722712141)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 123151745187856) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 108864469516324) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248672278) (lf 7231970430594467725324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332443) (lf 8707773037675025088580) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892706443) (lf 15033172014) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669463) (lf 1004406083345154104) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890977997) (lf 7231970434992514236436) (lf 123709890977997) (lf 123709890977997)) (lf 17249050849)) (node (node (lf 10330428900450345582600) (lf 138553498501216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1728707) (lf 1062972120894373958) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 945863679390810148) (lf 15638241477) (lf 15638241477)) (lf 3227955)) (node (node (lf 8117414155484147122316) (lf 1004406080392364044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51132458639373) (lf 6936804508817045258248) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 8707746006181656166450) (lf 16040943823) (lf 16040943823)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 83566373748760) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 860285396503117862) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711885015) (lf 8560199054298754662412) (lf 16711885015) (lf 16711885015)) (node (lf 8658067565) (lf 990910678834053194) (lf 8658067565) (lf 8658067565))) (node (node (lf 10134659219) (lf 15033172020) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 1062950674377728056) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 972886381095862292) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 7969822186296669536392) (lf 860264503768612872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15503909063) (lf 1044957723190165586) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1044956066809085988) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 1564827) (lf 1062926485121916940) (lf 1564827) (lf 1564827)) (node (lf 13758931085) (lf 8707745983091911983112) (lf 13758931085) (lf 13758931085)) (node (lf 7718199347) (lf 7305793459875714990136) (lf 7718199347) (lf 7718199347)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1597492) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 1004413777510744084) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 747674506507878412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896983) (lf 7748515319844572790844) (lf 7986896983) (lf 7986896983))) (node (node (lf 5033271307) (lf 10469408796) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 882798991828877354) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 990873288056274964) (lf 138003407855771) (lf 138003407855771)) (lf 1007735)) (node (node (lf 702645114753925252) (lf 136351656640566) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227823600260169882) (lf 1004418178778546244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 882798990016725028) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 1286173) (lf 945830694914506760) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 6567671468958578475016) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1062968270456193062) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 1335408) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 122606686879780) (lf 12282290311) (lf 12282290311)) (node (lf 8929206034056095482002) (lf 6936777489418304241676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 1044953873423073340) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887797105876965343236) (lf 8265123215508996046876) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094074901) (lf 882810542271004722) (lf 4094074901) (lf 4094074901)) (node (lf 51133398229021) (lf 7305712375291212873748) (lf 51133398229021) (lf 51133398229021)) (lf 2023615)) (node (node (lf 12282175639) (lf 117661569302606) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 945864779774967878) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 909828284765110308) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 103914654638229) (lf 76972189581324) (lf 103914654638229) (lf 103914654638229)) (node (lf 8043708269824413548682) (lf 846751500763168776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429734148749317144652) (lf 6936804531906789441586) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195235))) (node (node (node (lf 1105927) (lf 15033171984) (lf 1105927) (lf 1105927)) (node (lf 15772115115) (lf 115461539381284) (lf 15772115115) (lf 15772115115)) (node (lf 119311441748119) (lf 8560136003903971360780) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 990910678431400004) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143082815497) (lf 1135030259721961518) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 891817741928415288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 972880883537641492) (lf 121510733389981) (lf 121510733389981)) (lf 3187075)) (node (node (lf 101715094462601) (lf 8043708269816829296716) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369543813) (lf 122610043666506) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 1062957271447273508) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 221199) (lf 891817738975625228) (lf 221199) (lf 221199)) (node (lf 13758980293) (lf 8707691939896383438856) (lf 13758980293) (lf 13758980293)) (node (lf 70926084186217) (lf 972888582132416562) (lf 70926084186217) (lf 70926084186217)) (lf 3482023))) (node (node (node (lf 1122313) (lf 83570400329752) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 1004406082137194534) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272217) (lf 990910674673303564) (lf 15101272217) (lf 15101272217)) (node (lf 68726792364093) (lf 8707854105766852788298) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 963882476215304244) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 891817742196850748) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 8707773011286746021908) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 1946378259) (lf 666607518017028104) (lf 1946378259) (lf 1946378259)) (node (lf 1630405) (lf 120960776134748) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 8707664934791293583398) (lf 1908841) (lf 1908841)) (lf 3162439)) (node (node (lf 1826967) (lf 1004393986301149204) (lf 1826967) (lf 1826967)) (node (lf 130306960629957) (lf 8117513223126915891208) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 8117450199120411656248) (lf 16846315699) (lf 16846315699)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 118757188427796) (lf 1368227) (lf 1368227)) (node (lf 1843405) (lf 882782497342259212) (lf 1843405) (lf 1843405)) (node (lf 16712130803) (lf 8707746011679214305340) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 100066027552796) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 909832139498405930) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 6936723450620822208532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138689183988937637950)) (node (node (lf 85771907383428) (lf 123157785346106) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 990899676537126980) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 828760191729549348) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 85837127537679366701088780) (lf 122610043125768) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979639883) (lf 972854494452875272) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 7231952432688632627242) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (node (lf 1368201) (lf 122607492284452) (lf 1368201) (lf 1368201)) (node (lf 5570600981) (lf 8707664920497642422284) (lf 5570600981) (lf 5570600981)) (node (lf 1153058410315186392) (lf 7453376426261984362564) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537246853) (lf 117653515960366) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 909832140035276850) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 8707664924895688933396) (lf 6510321693) (lf 6510321693)) (lf 2105473)) (node (node (lf 12282159239) (lf 14362214486) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 122610043633734) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1062950674377408548) (lf 7047258149) (lf 7047258149)) (lf 3244331)) (node (node (lf 103914386137229) (lf 765688908842614796) (lf 103914386137229) (lf 103914386137229)) (node (lf 1679437) (lf 1062924286098178056) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 8707691962986127622194) (lf 16980484325) (lf 16980484325)) (lf 3178857))) (node (node (node (lf 2617434119) (lf 963882476215304208) (lf 2617434119) (lf 2617434119)) (node (lf 1941675) (lf 14496292900) (lf 1941675) (lf 1941675)) (node (lf 9076798002144061571270) (lf 7748515293456293724172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 8707854102468317904964) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971768328) (lf 1135007169977434164) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 1004418177973239864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 7305793440084505690132) (lf 139103322218653) (lf 139103322218653)) (lf 3252619)) (node (node (lf 119307817394325) (lf 9298276018015710412876) (lf 119307817394325) (lf 119307817394325)) (node (lf 12027736550504854511682) (lf 1062960569982378058) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798663) (lf 118760812396580) (lf 7986798663) (lf 7986798663)) (lf 3473723)) (node (node (lf 86441664369572614215221262) (lf 909804096918732812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849541) (lf 972880882732335112) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723048) (lf 1044953872751984690) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3252619))) (node (node (node (lf 1188963496369373188) (lf 113259898847256) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 63225878437907) (lf 891817740720455718) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 8707854071681992327180) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1062968273408983122) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161436819) (lf 981897974504865844) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1004418178241675324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 990910675210174484) (lf 1843297) (lf 1843297)) (lf 3375377)) (node (node (lf 3959644179) (lf 860278797419986952) (lf 3959644179) (lf 3959644179)) (node (lf 1630345) (lf 127557845188703) (lf 1630345) (lf 1630345)) (node (lf 16712016103) (lf 972880884745601062) (lf 16712016103) (lf 16712016103)) (lf 3162443)) (node (node (lf 1318945) (lf 1004400583371014164) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 8707854069482969071624) (lf 1695823) (lf 1695823)) (node (lf 991347) (lf 972888582535069752) (lf 991347) (lf 991347)) (lf 1335312))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (node (lf 6509830169) (lf 882786897200971796) (lf 6509830169) (lf 6509830169)) (node (lf 16040714443) (lf 6936642381429482881036) (lf 16040714443) (lf 16040714443)) (node (lf 991285) (lf 990910677626093624) (lf 991285) (lf 991285))) (node (node (lf 1122439) (lf 136349643374616) (lf 1122439) (lf 1122439)) (node (lf 133603213631667) (lf 118760074952742) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 828743699055018004) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 8707908158857985982556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1946361877) (lf 123152819290164) (lf 1946361877) (lf 1946361877)) (node (lf 138001394393259) (lf 891820484734795844) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585337444088922144) (lf 828753594659684388) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3277077)) (node (node (lf 14698127515) (lf 882810539452432392) (lf 14698127515) (lf 14698127515)) (node (lf 1613961) (lf 1044956072647655516) (lf 1613961) (lf 1613961)) (node (lf 1908965) (lf 972886382303821862) (lf 1908965) (lf 1908965)) (lf 3359055))) (node (node (node (lf 1335435) (lf 13825761358) (lf 1335435) (lf 1335435)) (node (lf 1315106069256880132) (lf 1004423673115541524) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7718264915) (lf 1044912086343516172) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 8117477222917199183932) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 123155772080156) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 1044940128319766570) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555817037) (lf 8707610881700160389140) (lf 53332555817037) (lf 53332555817037)) (lf 2105535)) (node (node (lf 3691192343) (lf 113263388508236) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 1062957277017636932) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 118759201587236) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 86322065875085) (lf 1062954524547579912) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 6936642379230459625480) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 7453331375972059414570) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 10469212176) (lf 9463472261) (lf 9463472261)) (node (lf 1908873) (lf 107764957872164) (lf 1908873) (lf 1908873)) (node (lf 1531274456344330260) (lf 8117396131735627300876) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2056315) (lf 972888583340376132) (lf 2056315) (lf 2056315))) (node (node (lf 3154255887) (lf 1135009369000722478) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 1044940128856637490) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241755165) (lf 972878684514353172) (lf 6241755165) (lf 6241755165)) (lf 8658034785)) (node (node (lf 31337759285257) (lf 138553095848026) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1044943972181205062) (lf 1614019) (lf 1614019)) (node (lf 827429) (lf 1044938474622779428) (lf 827429) (lf 827429)) (lf 3457327)) (node (node (lf 8117288054694580748428) (lf 1004403881369075724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688525) (lf 972875385174114312) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 972885283597484082) (lf 7584211023) (lf 7584211023)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 127556167467044) (lf 1941645) (lf 1941645)) (node (lf 15101272279) (lf 972886380558991372) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 1062968272603676742) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 13825065012) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119897) (lf 990893079467360312) (lf 66524279119897) (lf 66524279119897)) (node (lf 9298167940976811278492) (lf 8560172037099036901396) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3482023)) (node (node (lf 6789122479188201341064) (lf 12818571300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14430101703) (lf 1004423677276291154) (lf 14430101703) (lf 14430101703)) (node (lf 15638257831) (lf 120960775323684) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 1826977) (lf 990868890211549196) (lf 1826977) (lf 1826977)) (node (lf 130305886871693) (lf 972885280778911752) (lf 130305886871693) (lf 130305886871693)) (node (lf 942131) (lf 972880885953560632) (lf 942131) (lf 942131)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 426019) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 1004411578487455764) (lf 15100813465) (lf 15100813465)) (node (lf 16040714383) (lf 8117234002149041668108) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 9298275989428408090648) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 860285396771553322) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 909808493555646484) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 83417800140907063963435012) (lf 119858981978166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 1004413780731969604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821465) (lf 990883183660941348) (lf 17248821465) (lf 17248821465)) (lf 3490073)) (node (node (lf 14698111115) (lf 1004411577682149384) (lf 14698111115) (lf 14698111115)) (node (lf 1777801) (lf 1062977062656868447) (lf 1777801) (lf 1777801)) (node (lf 7315742795) (lf 972892979373686822) (lf 7315742795) (lf 7315742795)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 14631329882) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 1062930883168428052) (lf 30239724199943) (lf 30239724199943)) (node (lf 981902380672499858) (lf 972868788372684812) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 8117513251714218213436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 8043699236229295472668) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825639445) (lf 1004403883919212594) (lf 3825639445) (lf 3825639445)) (node (lf 8389369947) (lf 6789203541226405904404) (lf 8389369947) (lf 8389369947)) (lf 2056383)) (node (node (lf 5838921751) (lf 13691125836) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198940) (lf 909835982755938374) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 846777889042399268) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 121506572230797) (lf 666609717040283660) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 8707529810309797806088) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 8707773023381373927466) (lf 68727060930661) (lf 68727060930661)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 12214255632) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 122608834625572) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248573974) (lf 7453331359479384997900) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 972892981386952772) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706439) (lf 917550) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 882810542673657912) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 7305757411287486660628) (lf 139103322218715) (lf 139103322218715)) (lf 17249018081)) (node (node (lf 84122774184073) (lf 16643981424) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 1004418179181199434) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 118760409694244) (lf 15906676933) (lf 15906676933)) (lf 3326259)) (node (node (lf 8117414157133615890572) (lf 882810539720867852) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59928551661581) (lf 7231952413996934955016) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 7453376416366379712562) (lf 16040911055) (lf 16040911055)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 10200924184) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1004400584578973734) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14564384921) (lf 8707773006888699510796) (lf 14564384921) (lf 14564384921)) (node (lf 8389501021) (lf 1044953874362597450) (lf 8389501021) (lf 8389501021))) (node (node (lf 10403094675) (lf 917556) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 1062972119954849848) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 8117459186528457113620) (lf 778331) (lf 778331)) (lf 3227913)) (node (node (lf 7969822190145161576584) (lf 630578720997998600) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14430036103) (lf 1062964973599031378) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1062970465587003428) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 1826971) (lf 105013292859412) (lf 1826971) (lf 1826971)) (node (lf 15906611405) (lf 972886380290555912) (lf 15906611405) (lf 15906611405)) (node (lf 16577880275) (lf 7453367412465659838520) (lf 16577880275) (lf 16577880275)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 138546787147828) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 945860935041040404) (lf 319523) (lf 319523)) (node (lf 1695949) (lf 801717702841630732) (lf 1695949) (lf 1695949)) (node (lf 7986896951) (lf 972885284268572732) (lf 7986896951) (lf 7986896951))) (node (node (lf 2885902347) (lf 918820090991247388) (lf 2885902347) (lf 2885902347)) (node (lf 31339638579237) (lf 1004410480452206634) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407790235) (lf 1044916484390027284) (lf 138003407790235) (lf 138003407790235)) (lf 1007727)) (node (node (lf 702645114753925252) (lf 112162668904506) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 118760409915460) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 909820588183601188) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 33537050976269) (lf 1004418174752014344) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033081294923) (lf 6789032397843495747592) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 8707854085975643488294) (lf 16846266603) (lf 16846266603)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 1597552) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 105014769303588) (lf 15503646887) (lf 15503646887)) (node (lf 6241804357) (lf 7231925394598193938444) (lf 6241804357) (lf 6241804357)) (node (lf 136905775325369) (lf 8560280145480326545468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887797112474035109892) (lf 9298140883638609985564) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3557072917) (lf 1004410480989077554) (lf 3557072917) (lf 3557072917)) (node (lf 68725718605853) (lf 7748434233061047418900) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 14429659287) (lf 136353267253326) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1004418178912763974) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 118759604289572) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 121506840682645) (lf 122604942032908) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634004080183119200394) (lf 882780298319003656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 7231952437086679138354) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3228003))) (node (node (node (lf 1543577607) (lf 917520) (lf 1543577607) (lf 1543577607)) (node (lf 1053944578863022218) (lf 122609640030244) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164807) (lf 8707709956493916209164) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 1044953873959944260) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 12214255668) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 1004411580903374904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 8117414150532183326740) (lf 139103053766813) (lf 139103053766813)) (lf 3195139)) (node (node (lf 119309428007063) (lf 8265123241897275113548) (lf 119309428007063) (lf 119309428007063)) (node (lf 1026932878448541828) (lf 990902981514461258) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 118760543928356) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 516123) (lf 1004411577950584844) (lf 516123) (lf 516123)) (node (lf 14832738507) (lf 7231970428395444469768) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323242088) (lf 8560199075189475590194) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506545))) (node (node (node (lf 13745036271623) (lf 100065759117336) (lf 13745036271623) (lf 13745036271623)) (node (lf 63225610018867) (lf 882810541465698342) (lf 63225610018867) (lf 63225610018867)) (node (lf 136904298930329) (lf 1044953870201847820) (lf 136904298930329) (lf 136904298930329)) (node (lf 114852675792889672121417788) (lf 8707908148962381332554) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 981896874993221684) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1004411581171810364) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 972892978165727252) (lf 1827035) (lf 1827035)) (lf 3244301)) (node (node (lf 1946378251) (lf 1004384089891045384) (lf 1946378251) (lf 1946378251)) (node (lf 14564253893) (lf 120960775348316) (lf 14564253893) (lf 14564253893)) (node (lf 1621357445551800420) (lf 972878685722312742) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227975)) (node (node (lf 1564815) (lf 860280997248581652) (lf 1564815) (lf 1564815)) (node (lf 121509793800333) (lf 990910674404868104) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 8560172056890246201400) (lf 16309182643) (lf 16309182643)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 13690830883) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 118760074805268) (lf 1400995) (lf 1400995)) (node (lf 15034073292) (lf 909804095509135372) (lf 15034073292) (lf 15034073292)) (node (lf 16712130791) (lf 7453376421863937851452) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 102265050841116) (lf 10403029131) (lf 10403029131)) (node (lf 4094074931) (lf 1004413778987139114) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956933029609626) (lf 7231871355800711905300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 85772108734596) (lf 12483166266) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723570810909) (lf 1004423676336767044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 846774590507466788) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 85837127663781805736280084) (lf 990896930509520904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 8117197971152999383048) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 972878685990748202) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 702645106632753168) (lf 4630618117) (lf 4630618117)) (node (lf 1908903) (lf 105015708942372) (lf 1908903) (lf 1908903)) (node (lf 679957) (lf 6936804511016068513804) (lf 679957) (lf 679957)) (node (lf 1153058410315186360) (lf 7748524331441874059332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112710479093893) (lf 123151745187886) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258023) (lf 945860937054306354) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057741) (lf 6936804515414115024916) (lf 68725987057741) (lf 68725987057741)) (lf 8658067577)) (node (node (lf 14429642887) (lf 138552827412566) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 990900782491205702) (lf 565315) (lf 565315)) (node (lf 893029) (lf 882808885621522468) (lf 893029) (lf 893029)) (lf 3309867)) (node (node (lf 121506572181645) (lf 860285394758287372) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132458688581) (lf 6789167505832317108232) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676941) (lf 7231970451485188653106) (lf 15906676941) (lf 15906676941)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 981896874993221648) (lf 4765048839) (lf 4765048839)) (node (lf 12684976269) (lf 14967046180) (lf 12684976269) (lf 12684976269)) (node (lf 8191327264458147414166) (lf 972885281047347212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 8707908145663846449220) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 12482723892) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 118759604346936) (lf 1515577) (lf 1515577)) (node (lf 139103053652125) (lf 7453367392674450538516) (lf 139103053652125) (lf 139103053652125)) (lf 3293443)) (node (node (lf 101715094446217) (lf 9298167939321234718810) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027664488512300269574) (lf 1062972121162809418) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986798631) (lf 990902974870536228) (lf 7986798631) (lf 7986798631)) (lf 3506491)) (node (node (lf 1319067) (lf 945832893937762316) (lf 1319067) (lf 1319067)) (node (lf 130305886871749) (lf 8117414143935113560072) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200706664) (lf 1062968271261499442) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424633))) (node (node (node (lf 1188963496839159814) (lf 117657945423896) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 92487031319406406334308386) (lf 1004411579695415334) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 67626206978123) (lf 8707908114877520871436) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224522429) (lf 8560280157574954451026) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220629) (lf 1008923970718318644) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 118760075132988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585337444088922204) (lf 1044953870738718740) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3408145)) (node (node (lf 6107389979) (lf 1004393985495842824) (lf 6107389979) (lf 6107389979)) (node (lf 15638143175) (lf 127558315868264) (lf 15638143175) (lf 15638143175)) (node (lf 16712016103) (lf 8707709970787567370278) (lf 16712016103) (lf 16712016103)) (lf 3244363)) (node (node (lf 2214830105) (lf 1004403881905946644) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 666609713080860684) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121114677) (lf 8117477220718175928376) (lf 8121114677) (lf 8121114677)) (lf 1597456))))) (node (node (node (node (node (lf 90119) (lf 1335342) (lf 90119) (lf 90119)) (node (lf 6509830161) (lf 1004410478975811604) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 7231790286609372577804) (lf 13893197967) (lf 13893197967)) (node (lf 8389435445) (lf 1044953873154637880) (lf 8389435445) (lf 8389435445))) (node (node (lf 10268778629) (lf 138548666662936) (lf 10268778629) (lf 10268778629)) (node (lf 133602945163411) (lf 122610043371558) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 846758097832935444) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513899808129212)) (node (node (lf 3556974613) (lf 1135030259721961524) (lf 3556974613) (lf 3556974613)) (node (lf 102816351084699) (lf 1004411581708681284) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305049) (lf 846767993437601828) (lf 15101305049) (lf 15101305049)) (lf 3293461)) (node (node (lf 12550627475) (lf 882780300131205128) (lf 12550627475) (lf 12550627475)) (node (lf 15638143173) (lf 1062970471157170268) (lf 15638143173) (lf 15638143173)) (node (lf 2040041) (lf 8117459196424061763622) (lf 2040041) (lf 2040041)) (lf 3457359))) (node (node (node (lf 1597579) (lf 13826023502) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 1044940126843371540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63227757748243) (lf 1062926485121433612) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781975) (lf 8560199080687033729084) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 10469900316) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 1062954526829281322) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 6567806583544469602324) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 5838675991) (lf 117661435084876) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 1062957271447494724) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 990889780730806308) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 103914386186389) (lf 1062924286098661384) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233317385788735498) (lf 7231790284410349322248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 7453367404769078444074) (lf 1941613) (lf 1941613)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 376848) (lf 10000343173) (lf 10000343173)) (node (lf 127555698213000) (lf 107758515421220) (lf 127555698213000) (lf 127555698213000)) (node (lf 1761367) (lf 8560117989505461846028) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8117477227315245695044) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301739535) (lf 13690830894) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 1062954527366152242) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 8117396136133673811988) (lf 8389369885) (lf 8389369885)) (lf 8657969249)) (node (node (lf 10330428900450345598996) (lf 15033303136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 1062958376529264710) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1062952873400696868) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 8117414157133615939732) (lf 860290892316508172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59928551710733) (lf 8117369107938839773192) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 8117450195821876772914) (lf 7584210991) (lf 7584210991)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 7526974227183351070744) (lf 11208351879) (lf 11208351879)) (node (lf 129754989936780) (lf 129755190755364) (lf 129754989936780) (lf 129754989936780)) (node (lf 136904298930391) (lf 972888579582279692) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615725) (lf 972892981789605962) (lf 8389615725) (lf 8389615725))) (node (node (lf 5570256915) (lf 14362001460) (lf 5570256915) (lf 5570256915)) (node (lf 12416639129) (lf 1044940129259290680) (lf 12416639129) (lf 12416639129)) (node (lf 1135028616763637916) (lf 8707745989688981749780) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3383707)) (node (node (lf 7969714099905612644488) (lf 107764958093380) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503843527) (lf 1044950575089516626) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 127557845188644) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 1269911) (lf 1044940126306500620) (lf 1269911) (lf 1269911)) (node (lf 14832738501) (lf 8117450172732132589576) (lf 14832738501) (lf 14832738501)) (node (lf 7986896947) (lf 8117414170323392626744) (lf 7986896947) (lf 7986896947)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108116120) (lf 909832138022010900) (lf 123156108116120) (lf 123156108116120)) (node (lf 113813078204559) (lf 8559955859918876213260) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 7305793462074738245692) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812045835) (lf 10469359644) (lf 1812045835) (lf 1812045835)) (node (lf 1089971177395601554) (lf 1004406082405629994) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 945837291111481364) (lf 138003407855819) (lf 138003407855819)) (lf 1056879)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029082) (lf 945863686705791044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272225) (lf 801734195516096548) (lf 15101272225) (lf 15101272225)) (lf 3522841)) (node (node (lf 14698373275) (lf 909832137216704520) (lf 14698373275) (lf 14698373275)) (node (lf 1908873) (lf 5460866824533992112136) (lf 1908873) (lf 1908873)) (node (lf 7315742763) (lf 990910676418134054) (lf 7315742763) (lf 7315742763)) (lf 3359063))) (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1062972117538930708) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089988771729391762) (lf 6789167508031340363788) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 8560235109484052758588) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 8265060165114212745244) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 860290894866645042) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 6936777493816350752788) (lf 6241869853) (lf 6241869853)) (lf 2023663)) (node (node (lf 10268893331) (lf 136353133035596) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 1004413780866187334) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 882806686598234148) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 121508719730843) (lf 1004384090159480844) (lf 121508719730843) (lf 121508719730843)) (node (lf 120410416439435) (lf 801715503818375176) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 990910676686569514) (lf 68727060930637) (lf 68727060930637)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 12482723856) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 111063492804644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441748167) (lf 972880883000770572) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 8117513256112264724548) (lf 8255135803) (lf 8255135803))) (node (node (lf 113259295359110) (lf 16643981358) (lf 113259295359110) (lf 113259295359110)) (node (lf 135801968418983) (lf 882806688410271800) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 7453331363877431509012) (lf 123709890977949) (lf 123709890977949)) (lf 141304157634784)) (node (node (lf 101715094462613) (lf 16912449648) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940561512599404548) (lf 118760813355082) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 129757943210180) (lf 990899676335603748) (lf 129757943210180) (lf 129757943210180)) (lf 3359031)) (node (node (lf 270363) (lf 882782499154460684) (lf 270363) (lf 270363)) (node (lf 59929625468941) (lf 972878683709046792) (lf 59929625468941) (lf 59929625468941)) (node (lf 131407344877774) (lf 972886383109128242) (lf 131407344877774) (lf 131407344877774)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 10200973336) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 860288695038050342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136903762043033) (lf 972892977628856332) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389500989) (lf 1062968272872112202) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013707411) (lf 16643981364) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 882810542942093372) (lf 136351858475160) (lf 136351858475160)) (node (lf 778327) (lf 972888580119150612) (lf 778327) (lf 778327)) (lf 3293449)) (node (node (lf 7969822190145161560200) (lf 1004379691844468744) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 127008023109831) (lf 1062964968028889170) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1062977062656868388) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 1237135) (lf 122605478903828) (lf 1237135) (lf 1237135)) (node (lf 14832738445) (lf 972888579313844232) (lf 14832738445) (lf 14832738445)) (node (lf 16577880243) (lf 7748515317645549535288) (lf 16577880243) (lf 16577880243)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 945837291984273428) (lf 352291) (lf 352291)) (node (lf 15101190349) (lf 828739301008506892) (lf 15101190349) (lf 15101190349)) (node (lf 7986798647) (lf 8117450201319434911804) (lf 7986798647) (lf 7986798647))) (node (node (lf 5033385995) (lf 1008892084880834588) (lf 5033385995) (lf 5033385995)) (node (lf 3825639475) (lf 891817740988891178) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956933029675210) (lf 1062930883167944724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 974959)) (node (node (lf 85772108734610) (lf 117660227125306) (lf 85772108734610) (lf 85772108734610)) (node (lf 33539064504349) (lf 122610043617348) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 118758664650788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 51129237020685) (lf 118760074706952) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829174317131) (lf 6936606350433440595976) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726091) (lf 7231925411090868355114) (lf 15906726091) (lf 15906726091)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 16644333688) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 122606955348004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 761939) (lf 972875385442549772) (lf 761939) (lf 761939)) (node (lf 141303956054201) (lf 8707854098070271393852) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537246859) (lf 9298167905236374257692) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 891817741525762098) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 972875385979420692) (lf 6510321741) (lf 6510321741)) (lf 1958079)) (node (node (lf 12282159251) (lf 119861129461846) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 118760544919622) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 990893079265738788) (lf 860261) (lf 860261)) (lf 3326247)) (node (node (lf 103914654638221) (lf 1004393985764278284) (lf 103914654638221) (lf 103914654638221)) (node (lf 8634058123378647646346) (lf 118756382900232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980484331) (lf 972878686527619122) (lf 16980484331) (lf 16980484331)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 16643981328) (lf 2617319431) (lf 2617319431)) (node (lf 1548459) (lf 14496030756) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 7305793435686459179020) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1062968272469459012) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971784716) (lf 918834384642424884) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 1004413779926663224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218701) (lf 8560136008302017871892) (lf 139103322218701) (lf 139103322218701)) (lf 3219847)) (node (node (lf 88520954912905) (lf 9298140910026889052236) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 1044946177043005514) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 990900775847247908) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 188431) (lf 909804095509356556) (lf 188431) (lf 188431)) (node (lf 15906480331) (lf 7305757404690416893960) (lf 15906480331) (lf 15906480331)) (node (lf 1657386792662171752) (lf 972892980178993202) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539313))) (node (node (node (lf 13745036271621) (lf 102264782405656) (lf 13745036271621) (lf 13745036271621)) (node (lf 63225878454323) (lf 882796792805621798) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711884953) (lf 1062968268711362572) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180253) (lf 990910679370924114) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12013756563) (lf 1008918473160097844) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 1004413780195098684) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 8117513229723985657876) (lf 1827031) (lf 1827031)) (lf 3293453)) (node (node (lf 3959660571) (lf 105012487553032) (lf 3959660571) (lf 3959660571)) (node (lf 1777863) (lf 122610312216668) (lf 1777863) (lf 1777863)) (node (lf 1621361843598311524) (lf 7231970444888118886438) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293511)) (node (node (lf 1826959) (lf 1004396185324437524) (lf 1826959) (lf 1826959)) (node (lf 130305886822541) (lf 1044953869933412360) (lf 130305886822541) (lf 130305886822541)) (node (lf 1126035163082014898) (lf 8707746009480191049784) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 13691543628) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 118757188689940) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 945832893064970252) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 972886383780216892) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 112160655638556) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 1004418177033715754) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 7305658332095684329492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (node (lf 1423171021246464028) (lf 1044942878508122180) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1876163) (lf 882803388063301668) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 85837127663781805736280076) (lf 990866691188293640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385855918146) (lf 8707493781512778776584) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 8560118005998136262698) (lf 16846250187) (lf 16846250187)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 83566373568528) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 122607894986788) (lf 12416508041) (lf 12416508041)) (node (lf 761925) (lf 7231952416195958210572) (lf 761925) (lf 761925)) (node (lf 1121531562716496056) (lf 8117459212916736180292) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 13758603405) (lf 138546787024942) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 118760075051058) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555702301) (lf 7231952420594004721684) (lf 53332555702301) (lf 53332555702301)) (lf 8658067569)) (node (node (lf 14429905047) (lf 123159932829786) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 990900776048754758) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 909830483788398628) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 121508719730837) (lf 801717705861644300) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928551710789) (lf 6789203534629336137736) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484301) (lf 972880885550907442) (lf 16980484301) (lf 16980484301)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 1117004865827602448) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 120959097602084) (lf 15906201741) (lf 15906201741)) (node (lf 9076798002144061571222) (lf 8117450174931155845132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 972888583474593862) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 918836583665713204) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 118760075100216) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520908) (lf 7748515297854340235284) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3318163)) (node (node (lf 119307280490633) (lf 9298276025712291807322) (lf 119307280490633) (lf 119307280490633)) (node (lf 12027736546106338197510) (lf 118761350226002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 1062960569982205988) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 1319063) (lf 118760074739724) (lf 1319063) (lf 1319063)) (node (lf 112713566560397) (lf 8707709954294892953608) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 8560280139982768406578) (lf 1990771) (lf 1990771)) (lf 3449251))) (node (node (node (lf 1188963496839159812) (lf 119856968712216) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 92487031301390908245950482) (lf 1004413778718703654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398212635) (lf 747678904554389524) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 1044956074325377116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 29139004465171) (lf 117655261069364) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399648939) (lf 990895278490615868) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585320401457348640) (lf 1062968269248233492) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457297)) (node (node (lf 10537361555) (lf 860280996443275272) (lf 10537361555) (lf 10537361555)) (node (lf 14564253833) (lf 129756869156972) (lf 14564253833) (lf 14564253833)) (node (lf 1908967) (lf 7748515307749944885286) (lf 1908967) (lf 1908967)) (lf 3293515)) (node (node (lf 2214830097) (lf 860290892853379092) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 6124985642184786214924) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389550133) (lf 8707773031077955321912) (lf 8389550133) (lf 8389550133)) (lf 10939990040))))))
set_option maxRecDepth 524288 in
private def p26903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbcc6db82f1009a0eec290851d0182008c1484f1b828601ea785c065179e34d477985330dbe15347048e950e521b6c37a87250da61dec3b98dfb0cde3794785826118853c2e3368e050cca16341a08093078e0e9405a847b03263cb236fc065179e34d477985331d2a3c6c0328bcf1be215cc2a78ef30ee637ec1a085330e5a1b7c3b7834f07760f041de844308723c2c6218e05198a380402581bd1e42115c08a816d041a16ec2744f1b9be2147c28e8443087233147008f21085d190e10987250f76190a785c0650ae60e42321c5770c0a089a31fc6430d3e18fa779c0351a691dce779851f0a361dcc19e833f1be237e41e9840307691dce7798065179e14cc28f851b1dfa37c469a83d3076a3a5439286d30ee63c2a784c2250e513bfe3c787ed0e113bf6221843f087233147028e0101e23bfa779c53300463bf46f88f291de63c2478d4f2980ca2f3c0508c43006214cc3b786df0e5a3a5469a4efd80ca2f3c0508c43006202ac6ce8217004614cc2a68d351c12163c74a87250e521b4c36d87b10f8a3c5c7028efd1c020d0c2f185170aaa0dcc6fc4efd8a3e147477e4f178cda0f3c2da4f11870a37c2784c3cb077a3c42032cf171c1201941328c4280cb3c2478b8e090a9a37c4032802307820f2c6fd8f1b9c0a3bfe28f851d08723bfa784cf171c1214cc032854d1be23bcc3b786df0e5a34d478d8e949de70cf41a7803d188602747794d758cde16d2398c7c30fc21ec2032c5330a42147c28d80651a6a084c7948df10a9a0124704802d1e56331401f8f31047635d42ab87310e4a1b4c3d884411c0a3c241a0858d0a2d3c266fd83db1e113cc62f185e51c0203ec6db4f099e120eda795c0650a42147c69a8f2b1e5237c4024802d01ba084c299851b01de36dc2f282230e4a1b4c3a4828105e23cc412a8d9c9e6334d410980650a42147c7958f291be2012401680ef1b6e1794299854d1c12088c39286d301e238043d883430b1e145c2ab8f2f847635d2111c213044508a6109803b04513cb61f384e69e57148428f82b5054233146db804701de00b2794cf29008e3bea794c0650a42147c791802c9e4f084c792c2b104513c8e2218cc51e4310e40788e009e3f163c2d94f1d841205a278dc54d1a6a010c6f8406580ca34d40218df10a9a3c5c7044f19869e16d43b682258fb61f12032c0651a6a018c6ba82150a660892398c2150a66089469a4065803a014c0328df91e3637c42a68e090e4a1b4c3d8873100c635d410a8555067e14cc290851d04620adc78c8d9d0b1e145c2f2828f1b6d3c6e39286d30ee6155419f851f0a3a0d842238439085e380278cc0651bf2155439286d300a61cb436f876f0ee60cfc2998f171c12153412f85bd1be2310c1af834f07f60f047718dfa9e2f15cc2d383850a9d3c1e0218f069e2b1dbc36f8f138e5a3a52788cdfb0142310a787c1bd1e1b012c0604f0b87f6100c6fc855500b20d7a784c441087a38142428e009e0f14cc74a4f059a6a00ec10985330a4214741e68f071e0a3bac1148db7198a0ac407782911bca0bc417f8d9d0122163c12787390da61f0c30485b49e0f0f3419e851f0a3a1c94369877b088610fc21c8cc51c0a3804078843108f612146fd80930b1a0e92782c2190a6634d415082289e0718ac09f82d69e03084c1144eff9c023bf624284309df7110c6624ef98ef61f843b44ef78ef61f843924ef5807a085c2a382249de70cf42218cc50046004c56f8ae1069e10fc01e80371c0a310c5e781bd01360454778c157029a07e2777c52d0a3a0d561fa83549ddb17cc33082909dd7151415a82289dd318ac09f845e8e0b1cac3e587049dcf02d43bd87e10de5047632a849a822f047400a81169dc70d247714ee58b1a0f0c2da4ee38b4602ac1da4ee18cbe0c32769c0ed01d607e2746c5770e6f3b4c398468b834a06c405b81f901d61cda344c6890d3a1a2a39bc21b018200b40d281b11d191b8e37187369dbf1cd43bbc7a10eed3b763f687cc9db71f843bd4ed9868a0d5276bc6d30ee53b563b98ed38fc21eea768c7e10e713b3e011811a9d9b0e046104ec78b1e3b1a765c13503f13b262aa835e8f7b0fcc1aa46d78dae1ef2763c7c30b693b162da877b0fc21f0a761c0ef02351dfe36f877e9d831f84398474b8e963afe3ed873a9d7b03c408d40db81b63aee3d48eb98fa61bfa09ec139027a00b275bc13b026e00b275ac131025e00b2373c655030a126a372c5c70d8e13b406282070a061e8c3d486e70dca1e6c37f87d10906035c1e385d89d67028c12a491381de0a3a43ac91305ca0b8443a491392260b7c4424eb1882a0dc2757c1df03ce0722756c183050a0c2a755ceab1be60f046fe4eab878a0f2c6f64ea9841204cc0b64ea7830206141db4ea59d4a37fc1e68dec9d4b0f1c1e08df69d470f347084ea18d4a1a8c74fc1a9036a07e274ec1e103d2072274dc2b11a6d31466288c55079638da628c3cd0792314274ac21304493a4e10d8525050a08da748ce931d2a3a4274ccc3305423062749c2a91d253a5e352869d03060c3a74ac29705563472748ce911d270a741588d1a9d2334b41508db29d1f019c746c06b03f13a2e173813302d53a26025811a807300e47448031006a2ff2744c039174200ec5c74039806600e401f8b909d0f3a1c63b83cb1d013a1e1e683c918e5) (q (ReplayFast.packedGroup 6 0x1ed63f687b48dc31fb4370479b8fda1e6a3c7c7ed0f1d1e163f687848eab1fb43aa474f8fda1d3a3e5c7cb0fb11d863e587608efb1f6c3be46f58fb61bd23d8c7e10f611b463f086d08d371fc434d47eb8fea1a6a3dcc7f30d351ede3f7869a8f6b1fac34d45178f6a145a3d9c7b30a2d1ec63d885168e471ee428b47218f6e145a0edc72103b51c7e38f81da8e3b1c8c0ed471b8e3a076a370c71b03b5003e370800e8dbb1b7400746d98db2003a36ac6d5001d1b46368800e9e4b084c29e8f249f37013c76c42fd86620bf217cc33105f10bee19882fa890313b4240444b89de112a226c4ef08991006278840087430d041d043a586820e921cfc341073d3e66275850089fb13ac27e44ff89d613fa3dec3450f793e2e27a8f8a9eeb0cdc7ba411d89ea04727b0c4f31ec10d561a2835488bf13dc22f4f67843a3d9a7a8c3371ea13d761a58f5c9f2f081c2814bf38b222fca798c3491e613cde2fa8f368f8b0d243e24f878a8208a2776c21f1dd93bf61a48efc8dd70cfc3754eef809a3bba770c3371dc11b9e26a86e6882713e4209449789ea125a1dcc34907710ece1a483b287630d241d84913843e244a16ac33905a90b6619c82d885b70ce416d442b869610aa189c33706250c3619b830c86170cdc1854237843608da759c21d1d650a2e10f828a851f087c1474433869610ca216c34b0859118e27b846288c313dc23042d386720b4a16bc33905ad0a4e10f8292851b087c1464291843e0a4212ac21d04a90dc61a38370876b0d241da43b786920eda218c34b0861116e27b845a88bb13dc22e451189e6144224fc4f5093d126e27a849a893313d424c449d89ea1272753c3491d4d3e161a38f8685d70bac7c24f6b88da3daa7acc34b1eb13ba627b8ee8839b087c0e64f0386723c0a7cac1bf022d3e4e0a38f918f4e1c2e3ef870a8f2f1eb43cb47518fbe1d427c7c183038515962b685650c791ef62a687bc9f1b0834239816c9f17063408e4f8980c601bc1c84f8780de15bc1b84f858672188409982d69f073e0c21e843919c13e0e67a84431c99360632a84d50d0910be1a5842e9aff36042218ca299433e0c65084431afd3e0e21e843919393dae09a8f6a9f0305dc0ce4f7f888610f47284f7d8d8a3dee25d8f719ee23de610087af033a1c663b387189eef05f4327842109013dd632b830c8a0b13ac2824c2d994635ec0ca8c2c9ee70ce409982d28fbb1e9c3ef87dc9ee313ac10084bb0a01250649d842112813dbe34f86a70d0110be2fa842e9edb060405b81c29ed713dc313836b08c110be07d842e9ed30e4420183709ecf0d242d185309ecb13cc239820d0d9614421aac04d06a90c3e19b830e9ec707740f381649ec311cc10685109ebf07940f981649ebb03c42184f5b89ee13cc23c4f5989ea13dc2154f578ada15a435c427f843209fa7aac20902c93d4e1a580f1085d3d4632b830e9e9f0d2c21747bf8aaa01642bb807b0f7e1bbe3d086ee9d3f1acc3588e9e9dbb176c39fcedd0e7d3d36062826e8dc715742f382bd0a2e08c437187b886230cdc1884f4b866e195c1884f49830607227a3c5390aed3d1610b8091049d31ee1c8840906e1318e758839098b331646318c5f077e31ea631cc591e8a0ef46314f45878631666368c690792316243ac8751e8a235417188ee9e8b21d4437445f826a117a72dc3c50782396a7a1c1dd03ce059a5f9c2170132093a3b7c7a10edd2e7e0ee81e702d91c1e3d087068e772fcc21c8be68dff0f241e58b9e8cc7148c29286628253081c36384eb0b8e0cd406282f10f461ea43f687d30e361cfc3f586ff0fa23d0413780d701b217642ed82490aae015c04880310b1e14d4127873d0e761e843ed86dd0f6a1ccc0078517046204a430a81db0d3605c432283109e83171c19a80c504d9140e27586c70a051a2e05f80b70d16019c0164f3f8a7a00d47934d758a7a35d279ec5410b1e085c0488229049a3b443924f3b9e0e1b2435c4f39868e13e427b83708e931f843a4416f8a8a14f46a9416b82d6077c0b74f3781f610ca160c33305813cd6369876a9e6700dc1a74287805a3adc14382d69e6302841d94f2b8fda1cfa794c4eb0a06066c791c7a50e271f9c3894f21826a05b2785c5db1dba1e12783c6530ca214c2782c59b0b9d3bf605083b49de705e424147e38b8e176a3e2c0a1076d1eae26a877b86561a223b9c7ad0f5507362fa80fb051d072e0e581dd03991cc628b87310b69089e29d82268dd7157c02e83608dbf01e436dc7270da71f8c37540658dbe0194703854b1be21524704877300ca381c36d8de50e4a1b4c3bd854b1be215247048f0518860cf428f851d1e4610e477e8e011bf610c42c6847b074a026412e8d9c8db71ca436d87c500ca381c2a58df10a923824299866f1de616d477e858d1bf53bce0328e070a9637c42a48e090ee70efc6fd80651c0e152c77e8df08e73012c0dd811a8dbf0194703854b1be23c1c69a406580ca2f3c69a82131de61dcc6fd85330a42147436f854d1c12163474a87250e521b4c36d87390f8a3c2c2da8ee5078e3814621825904c236746f28099049e0bcc1788db71e4206f4662843d052203ec7004f2180ca2f3c77987731bf61b7c2a68e090a6634d474a87290db61f142c68f0b0b6a0f1c62182591b3a084c39286d30e72026412782611bca) (ReplayFast.packedGroup 6 0x93c3a582809503024405a4a6b85e628c62c78f4492f728c45408a6b054225ea4f8c6f50e5125ee4f8824312f529d60b382ee92f727c4544908b14ea010c113872d0e4e1bbc36b897a94f706f4744497b94ea0ce484a82ef0286022c4bd807b00b229ec1bb8a84a12b2a24317907914f60ddc849c6a50d6618ea845c9f121162a2429d89f1067200d4113872d0e4e1bbc36b90930c5e0bbc0a19094a12715dc2aa9092a12b01ec02c909386e629ea848c1c3032a224a846c62f05dd422e120897a94df155402c836093e329bc84689f114ea422c47790910c622a22848c1f103c6022c1c3816ca0831a94359863c93e3410422189f0a0f315547a35041a11a2a140af897b2082050c537907900b20df453d508f81e20462846ca6f067221d4845c6a50d6642262c3863c95030cdc19c81cd20522a0421e89f0a10f171c2ec5085866219243da4e698696208c4138829105a10841ca84ab1cd13fae2f98feaa107192433a5081807e088283fc20d026a144434f84609fdf03247f7507d879a338283dc13502cd40d610380c7206a141283cc0350a8a0aac83bc07b0db63c0283ac20520e7051c38587a70a0941c60c78661093541be3669066a0db05dc32482f8a0d70c9c7a5468789ae1b2c2df83270d0d41a636084a71f31419e1058510a0cb081c8025063840e1412161c619025a0b0a830c1270c1e112a82fc4c9033d41763978722833f0c6c0cf505b8b8a176238ac7d10e29416609f8462a0af191c793505582fe070a829cc590fca391c1e68e72a0a303e407a81f8a09f39bc63b83c11cad413625e84bf094a22d2743ce871ca5052636282050291412e25a83a4a0930cdc0c181f8a08f060c1884fff9d263ffa810c12d204141168148e90a087013c08c5015a02a0d3a7c8c3291f213f362688fcc8e33060c7a842fd9e821c6417e504182c2057c123503f84163d2281ec1ff0d7e02c48014ffd8f6a3ff281dcebb01ad1c7e38f80d69fab3f540c4828aa073015c1184fd5839a40e4146471784023f520cec71703393bb61488eed0bea126a81cc5f3093540de3538eed05ad04de09b82d2a06b0ffc819c7870f5140c605f902f864a3d22816c2d30c4a0a42815c7d50bb140a6077828aa04f04fc2305025826a1182793c6c11e4d408e1a583490931408630c82c08eaf007408947418e3a1e2a38bc7170eb91c663ab8740833f05dc3248719033d1c6e385871aa03f058408b501d80ae155c779501b82f212023d9c6d70f653f8e20083ff0aaa3f8c1d2501982f60be280bc24f00ae1b7439e50158aee404e36b876aa023197c12983109fdb0cdc7f6500f808e017c016500d99a6110c70a43a98caa0ea2805c185099e07227ebcfd707fd402610481c8a00f1e743d25005818e035a801c5af1fb11e3e3c787a30a0940060bf818100593ffe166828e8e3f3ae438f4ffd8f9a17627fdc5bf0d113e460c18f4a829714147c8814a8dcb05f432786e49ff31be43e44ff784aa099a7fac3950f0a0ffa7f9c6230d713fc61ca8fef8b920ffa7f6c65b061e3fae2f786b89fd317241364fe78aee3f9636b87269fc71dfc3904fe1807a02d27efc5a104a93f7632f83109fb71b443928f009fb303142e387d69faf3da406b4fd589821b047cc4ecb89ee3b2a7e9c111021e00b27e8c7890f713f3e2348f209f9b19547e5c18507513e867d085d8829314147c881489f931cbc3b84fc79d7614127e2c0d71e823f0e79586fa9f8307bc0b24fbf841a14427dec661093d3e9609982d68fd317147d247198cea1c643f44fbb833e3d367a680d69f7305f42414fb783c207bc0b34fb582660b62793cf271f313ece0c2849c9f6317141ff4faf8c8e120a1d4c3a909393eb62a08fab9f0e3c2678485b49f533cac136468f8faa176a2eec18f0cc212722ebc5dd0d1e175a7d3c7730e8d3e9606383fe9f473ae406c4f23833e3c8c7cc4fa19eee14127cfc1790c8e10842404f9d9f323dde3b987d49ed31e1437d4f4d9d721c52799c64709013ca60f7816c9e4f19d43ec87a49e333e5c78bcebb01b10186093814680bf017c03081f89de71b7439040db81b63e5a775c1db0f711f5e06b85d90e061f5a764c36508c13ac607d85f505213ab60b38e5b8022007408d47f58a7a19d2094c33702511a2e025868a8c87150c32147f386923da2143c339050d1fc619e8f188dcb129437246e3842a1b8a3f7c2011e51140636285008fdb14f478b47e789da3dda3f2c3c71cb51f8619a8f4c8fbf0cf479947db89da3bca3e9c33f1d911eb601f8eea8f43151479342278426089a110c213044109b619a826c849f085c127424d842e09321d3c341074d1e7e19c8eac86b70cfc1ad4361867e0d82161c333058508c610a823084df0cd4137426b866a09aa1d1c34107450a0610c828084fb086413e4767868e3ac21a7c33d069d0d7619f835c86bf0cfc1af4363867e0d8a241c4ed09050ffe27883fe8e3b1d9c38e475f8ece1d7a387c7670e1d1c0e3b3870283b71eb40ed47178f5a1c5a3c4c7ad0f111d963d6879e8e031eb4380470d8f5a1c32007c765001d1d8e3b287628e5f1d9439746f98eca1be2378c7650de11d363b2874c8dbb1e8436e46f78f421bda3e8c7d30fa11e1e3e987868e8b1f4c3a2478d8fbe1e323c9c7df0f251f663f387e48f3b1f9c3ce47838fce1e0a3abc7e70ead))) (q (q (ReplayFast.packedGroup 6 0x3c02504c43f170d25fe377890880c725fc03189ed93da14ec29c8a4493db2c7c2a38a6480c725fc031897a934b148c2e047958f0e1e524c1d0a90f81259611d897a8af30cdc19c80ef052508fe843873f0fc1018e0318219047e15e452247d387f610722bcca6506721f4c477863114b228f41778161088627b211fc063043242d435283390d6608fc5a18b03008615e4317863b0c7a3c0439386d71e8e10e422185511662282411b80f102c2004408c4579a16a0ce44778631166e2b4c17781610886282211fc579047e1f4c4b280431e021cb437781430886289c5bc815f121226824b2c33910ea0bbc57347d38d4a1acc11c863c847f1f4c11f89830c5e010c4b28f009307010c19c82ef02863c0439686ef1212110c4cb816112e1242602c807a8fa7155402186a506721acc31e88ef216208ec3e980591e021c943968ed70dde0d8403d8447028621d423c8507087e2b8a3e9c631130515e635286b3163e15e44c2823f159a18f42fdc63111dd15e62aa8339006a0164780872d0e4e1bbc36b807b0aee050c317887505de2b3210cd0d10432434413a8a3905460a744f68a410bf619fc2bc4643828642322fdc337065a06fc2bcc43f14bd0a56008801d0231018e03190d104320a5453282a115890a5686890b504ea292c5338a390bca1f4a13ad0d105420aac11c8aaa843329141508ab280c742d40318b03163e29142aa823b130a00d478087270dae15dc31882391599018e85a86430bca0a5410c8a4b168e018c2bc90cb16561cb41df876f0fbd018e85a8b4704ea018c484858f21722a5a10cc2950bf6299c0218219134a08fc5748f010c62259639386d720f1086602185550bca086419e80592176432476b87b1069e0d7c21f843907f60e5c5c38b6d16b2121485745fb852a17942fd87d3847625dc4b2855504320cf41978a9b149e42e451a858f0fa61c8214aca65171608ec4d0829513ce0f347c38fc90fbd190e3218ac51e8a10e45b34643a16a190c55b8f4508722cc2321d0d51e8a190c21c8b6c8c873d142fd843914a517ee02182130aaa0cf478086430e5a1c9c3b786d7069e41e42ba85fb0b561ec286bc059028a01ea86ad0b515662adc51c8ac70086089c7eb898184762602869cfd71d29434619b83391dfb0a341458525003a08da14ac0431dfa2d5c1df87df0ee21cbc11c8f01052a2b9a04fc09f04a93bf685a8b4300b2010c19c90d11d2a004439282371dae3bf2868c0a1216a2d0c02c804304723a54573872d0dde1dbc03d87df028a0f240608a27037a2e1277ec5230aa23bf41fd835ea19f0244059498b84762612484c23b131d018e021833d00c608644c5427580860cf40318219077e16344848275131742f43914063a16a0ce42a88555046e018c4c54909877e010c78082778e5a1dbc1a74275866e0ce413b827512112bce78a834e8af3010c85a90b9152e3a54396872b0e521c9c377876f0ec2089436b87df07920f3459e89d30af216bc11c826115a62bcc14a85b185e60c822bcd0b521722a5c2c781f106721acc2ba85790b6215443178665046e014c03d8143166e141c23c84df090a118a54dc0370aaa016419f8219077e16341a787690ee21dac76b87b10de22a6a866c523046d1f4e85c8a350b1e00dc2aa8059067e08643bb86ef0ede1f4c1b0807b0fbe0fec2238143079242bc52c8a5f090a141c52984790bd618bc3d887bb20f13f5e01b872d0ede1f7c1e683bf1fad432601a8f14a17b1cbc74a4fd78aaa0164392872d0e4e3b5c37786d70fa601ec03c85750406031c2e88fd6a17700d42aa805906721ba439287bb00f6089c2bb814305ca18bc1778ae8a1730cdc840c5a301560952553c55500b208642c78e950e4a1cb43938ed70f621bbc54dc6d70fa60d842f585e90bce01ec2ba85770b8a418436187970f7125fe4bd90b5066e0ce484085190a66146c28e854b0a9a08dc029801b003a018c12a829312fe0cdc19c829304aa2a6c55b8a39158a2a34563833f0aaa084c01a858f1d2a1c9476b87b106c2178c85c4a9ba17a2a6c1c08b7895370cfc2f28219066e09542aa90bb1dae1ec486487d3154e0fec2c683b5153542ee39290bb219700d41508226a193155419f8ed70f621f4c2c8858f07f60ed45ac497f934a262c4d0897712fe26042c7833f0aaa084c2f282a10f621c9411147b38f6615da863c58f0f61431611e897aa187005476c5081a10225ea860c53b1fce089a36dc6db00f542fe36d8e94a17b0e0459b5081a16a0cdc19c8ed90022004c00a802f009e012402682370a4614942a8857f04aa0e044ef86b303e211847a7833706720a4c59b833f2102289c4b889ed13ea27e450a853b00b2084c04880e9216e3a52840caa1067e02444cb908121770e0452c508180b20cdc19c82930426420476b86d106c2038406f90b9888e3d3c55e50818e4a420474a829f0a762b1285bc6dd0e5942d619c90b38ade01bc11b50b195be18c45bc50af86720ec41d98523003608da856c5970f89412e049904b016942ae00d80c0a1531cbc11150a78a963e6a852c0930e5a428e37b80b486b715541ad50a1890a1f1284fc0990b220e9284ec0930169426e00a80230181426628384e8a12f0f341a75095866e16643de801304a9422e1fb8ed89e8b0cdc19c8a8981f617d41494a858b2e1702002c003000a) (ReplayFast.packedGroup 6 0x2d1a5c3c0ef02312dae0648fe896471aac3518f9b037e15343414a29964628a45b6843916d528a62218a28970b1b1c7cb8b799eee176a5b6c4f709ea2d9e078842c968f0d2c79b49d5837e138a4dbc9d51f0a26da5a1c4f509f22cde2cb83b0965713cc27a867f09bd2c7e36584db20cd2c66330818f06212c0e18d887695d33a4c1474ae785021d2c5184ae395c60a841518ba095c72e8c15a8bae958f0bc45184ac58dee3c4a561c655092d2aee3928ab78a763a52553c5970769039e2d183b6811f0d0c073808f0da12a360b1815503f1297e26f818509d1294e26f84e91473061424f43a3812616341d14a358326139a515c55500b20d7a50ac5572071283e2aa857687470f1c1d14a038d4e1a7c34149ff8c5641624fcc0930b1a0f1c76283a293eb00ec01a8b98831709440c5830a936303a414c828113623c024d5c4851eb9262e2a380431e01027e04f898b1355274e2a285e51e0209fc4d8c7490e4926ae13089cc9317027c130898a93430efc4f4498f8a8e010c74a409f813e2bbc22189fe813f027c4e6898b888626aa4bdc3bf0b1a16d213ac063042a0cdc117822d0e461b442c4808d04a9027e4b583f7013e0fdc5598299066e09644c08a90813f027c22189f8813f0a644bd84430a8e010c4fa90b904ea027c5078a2b0b120efc7808729044a35d24bdc29912f5260617988dc92d70fdc4b58a4114720a744b58a4107ee28e44d88259146a25ee179833711b925de1f190a08e9b0a043a6872292d709844d84967867223524b2c2650d050fde486896508863d141fb4965921a280c7a2843d161d243619b83392051027e19b809e8faf16bc3eb45b380c608ac12343fd80ae01ea1fbc43914290f961f290ac84eb0cdc2cc809e825710f4501406392f64344095896b0b6624341fb853b00c625ec4de83f104ea4352095c96b12ee16cc48683f70a76018c4bd90b502560ff485c83d713022adc5638ab3151a3f5c77a43fd8b6625ec8688aba825725ac4868977006a16cc1fb853b12f642d40958981156e2b1c8698ab28257024c1a0896b121a25dc01a80730b660fdc29d821312f642d419785a70432089c392872d0e4e3b5c377876f0dae25945598b0312ce2ba47a2855506c20d7c48486d100f215d42bb8b0f025617141fe820301ce1b0c0ed902a92d724344bb80350b660fdc29d806307760fa41f583d307ce260456389bd15762b0c2c680931d2a1c9439687291db61bdc112896a930343444bd47ed8b1e1fb24bbc97b21a216cc4c0897a8b67018c4bb83eb0b6519ce85e87c88b67262c4bb85b3121a0fdc29d8063077625ec85a83d307ce3a5433987250e5a1ca44e98b2b167a3b6c37b8225134125ae1d280b5096a3b92339c97b0476262c2d9890d07ee14ec74a867312d61ca4112872d0dee1c9476d806312ee0f9c1e985b3121a0fdc29d83bb133a263c4d0cee50b1a412a339c90d0b660fdc29d8e950e5208943928ed70aaa0cfc031897707ce0f4c4c5832f00b20d842778aa713422dcc5a78aa11dca095c3398afc93430e044bb498b931625dc1c08b7e931725dc1f4806292ef25dc2d9890d07ee14ec109897b216a0cbc4c580731d2a1c9439687271dae1bbc3b786d712ca259c58189cd15d20cfc2aa8909152e0d8403c85770406049c36880d101ca03a438e879920c1262e2d9890d07ee14ec74a85b3121a0fdc29d806307761cb43b7834f131625ea4bbc5b312f625dc4c583f712f642d4581855512ce02bc486853b00c60eec19780591d2a1c943968ed71db61bbc1b0835f121201e41018127018e0fc41ec83ef164a2c2458c871f0b1a11fc04b83a492ef16cc48683f70a763a5448683f70a76018c13bc3bb04ed16ce4bd823b121a00d401d804300c626141f5896a87ef25ec11d90c5134216cc1fb8a53163e25943b8872f12ee2432529c5b307d6018a1fbc90d218a018c4f6854107ee2e2a2d9d0c50b662e2c52990c500c60fa44f64a53a18a16cc5c5890d134200d474a90c500c61cb43b7896507d22c7a4b2c90d006a018c1dd834e8b6743144f3890d134200d403183bb0a8225942d98b570126294c392872d0e523b6c37b876f044a0e9405a85b5096a2e141f3834f163d294e486854112ef00d474a45b3a18a259448689e70a82268401a8063077642e45528e9501221c9439687291da21bdc112824d016616cc2da85c70d7e3b743f049658b1e163455290b916ad24364bd823b12ca24344bb803113610016179800492cb25944868063158a294a486c90d15c6018c529c3eb148926e64dc90b913b128f62aa8574921b2b9c4d88a6700c62b8c52283bb218a29944bd90b514962cdc51a858f07a6293c0f586ad07ce127452f8091042e14d42aa8339047608e44bb8a3d00b2294c37486f30f761f0c4848a810aee3b9417184b51219294e19f8ed70f621b441b085df084e0374223843314a52cde8628a650a6a2b8c5228063077642e4527809307ce297c12b8a41033219cc598c0b51ff23b92574c98500b22c0a573cae300c60fa4522473d8e7a1bdc5404ae3a18a299429c8063077625ec85a823b069e1dac36b87710de21da476b8a4b12ee01642aa907912120d843178143088e296420d847895a70bcc548406392f608f40314ac5808600dc4bb4aab8a4e095254dc1bd01812a5e0488093152242e45844a278556)) (q (ReplayFast.packedGroup 6 0x27cc11488fb07ca27dc01a81431e02284c3968a8b0dde422c4c690d908722cd24f9c6a30d6215cc31e837f09e613dc07e8f5f08f10dfe5178ba30aaa0dfc59a8a37087a27ca51bc15f13ed28be5178a3713ed293611d8a7c946f022c7af4a2f83e61ac416b85570aaa144c2a883e513ee050c0af897d006a3c0439686ef131a29f403d8053046d263679c805300f525f627b84f9131a3e144be4a138a263c04396876f14260e0486c4a138a2613d427c834f07760efc7988a7e93ef15cc35184f309ee1ac44dbc63d08f11ce627b84f91f0a1ce453949af89ee13e456a8f8514e123ee27b84f9136d1f1e01a80570e9b42fc03d47219d821ba2339c0ef009604621f2c4f709f229321ccc6f10ef10e5e01a805720ed097e11489af0e4228bc51483f114a2281c4f780430ce613d41f28a13068214ec10989f309ee1f1c1a783bd0872289450c8b2b06963cdc2168a0113f6037415883970e9a0bcc12f439789ea13e41cc839711f51f1e27a83e514260d0429d821313e61da43d8859104bf097c4fb4721845226bc3e389ef042628dc3398a2913e614ec1a087210ede29445038043077e0d3a528c229135e13cc27c83eb083928de2c6858f142640ac4fb47c7a0b2284a339c4f709ea178c2f28a19168e27ea06dc20701b50f6e10b8535218d08a61148b43045228a45288673146e40ac4fb853507b6281c01e83cd0f8d28de3398229144a10fc7f48a068ce729443398229145228dc5318a8f1fd22922547cb6d086a295251bd02b146e0f6c52483cd007a14d43e3c34f0b1e02441e6803d0f8d29a68098f468f7f00c43df4a5194d219ce1148a2914a219cc5178a8b151e2db45b84a8b89ee13e42ab855515152a3e27a84f9042614ec54e8a8f0b120ec41dd803b1d2a1cb43b7834f07a62ca254ec03b15752a660118112951f0d0c55146738ce643423f6c7710df2433a339c229151e0eec01d8a290a760f541e98673153a1cb43b7834f0fda2c72339c03b0a7619ca547c229205629444fb902b155228a429d821309ea13e4547908d07660ec454f801b0b12148c1a18f391532155454e87251547178c3d84a8fa0562aa45148a8f15ae0f4c5518a95086a2db454f4ad787aa13cc27a84e0951f00ec29d902b09ea13e40c98a8f037e2a8c1e78e950e5a1bdc3b780b5011a0ecc1e9834f15292a3e0c9803b205602bc0f281ed03922a3c56b872d1e492b5e37b83d5205613d427c83b30762023428d80b51f360f3454a4a9d80762a72528cb43045126a607781128f8f13cc27a90a884532d4c27a8b7709e608a44d48a51078e2bb4049858d145214d45a686650b6a1f1c37b80b50326138457b8ad716952d365a98b77045226a4514853515da2944049858d078e2bdc56b84f309ea137c5a5c3e714922d2c4bc838d14b92bde27984f50e5a1ca437b8f1a95af28a44d48aed153b14d474a4a5195da26a45288a2915ae2a7457b4ad796da2d342f185350cde3c94158872b0f96182c317863115ad2a765b68b4d0bc6084c1a18a2914fe14d412b8e95153a431c39250a98ee21db437c8f1b844a02d42da8b5d83263c4a5a5ca2916a62ddc11489a9078e16340498aed0a6a13cc27a87df0fe21dc433286f921512bb601d8031007a29241c28978935326a401d8a68935328a44d487710e5e42f24d4caed13522d7451490df14d22d2c0498341042614ec3688e9501ba1cb43778f1b009e437459450df8e4a42f278dcb4b1e36046285ecab714d12bb61208aed14d12d2e27b84f900b2015c545cb4b1f0a2a2a576caed14521a8c358863d0c620aac477422996a62ddc11490b516da437a114cb6d04513c5629d90bc845300ec514853b04523c548714229945214ec10990e1216a2c3458990d9156a0d042f582a104521c943d8859104b62a52870d0b514522e8c12d90df042614ec01d90e10e4a1cb43b790e3161a2c4c86c8a950682178c2c887b0a1c7437421c8b4ca1c300ec55b50df949210e452a4a4d8aae1554519ca331f0a293286ec3c1069d2dde5a98a1316ee281c01e8a290a720f041a790d107da28bc049876d044a13cc27a90dd0326138c332897aa1bb281c01e8a290a722df65be834ea14313cc0f281ed09ea42827e8cfd108012d4e5a98a2521b72ddc21f8a0693e713dc27c85570aaa27cc7c28a0c96ef0e045104b5396ee436c1c08b6d086e2d8a56bcad716a62cbe0b08f5a94ff13dc27c85570aaa29fc7c28b2ea1b72ddc21f90da8e831d041ff4fc79f8e036286dcb6d086e2c4a86cc4f709f2155c2aa8a791f0a2c1a59dc47f08fa3baa543c4f709f22a1c7c28b3aa1ab03bc1484b7796ee2db45b2838108722c72869c38116ed434627984f90839432e7bb85d8a19300ec74a42298a7608a282cc4f509f24162862c05d0abe0d7a845c04d0a9a422a77ac04d0f7a3bd285dc4f709ea10b47ac801d0a4a3ce236cc6d90efa0e8a773cee707492df63b886f9016928a65be8a289deb1aac35184f309ea0fd426f8ef509c12df61c08b7ca16b0fcc857c54d1f3542b633290a989c6064c05a50a189c22cac0e1508d89ee13d427c83b30762008c83cc527086541661ec8f30a09706fc270502b89ea13e4772c0ab0b460ee25a1c3d716850f6e1ed8ee49fd30f4c7724f138cca138a77ac1c10d053b9627a84f907660ec40098ec58a363b625d1c4f709ea) (ReplayFast.packedGroup 6 0xc7442451579d6227fa8aac05d0461420e2d79082a2a7077c2885151862e0c644554469899e3eca0b4c46902d1453e2c985c0a29b234445c83191185452e2dd8530a29303547cc514781f610c28a2c4cd0d01450e424885705ca2102426c84d10ad0d8e02e8362a2831b04200513f802e0094060513d86d201c2855c011215544ee2c787f0a2731af44a55137862e247a892c0a7224944d60788114a267313c71183c11c29339e1e08ce69e4f16bc7934d2b992e0a8c695513191ce23743f388e8a25f23b448e8317114d251e362894690d3042c434512d854232ea6c2c05900ae3612895c5af125d44a6100820510c9449e1508dc4a24b167412a4fe99fd223b288fc519223d36ce65e82a31b6543de55d8286a1e343dc87851238aae3612890c88103fa2292810d02104e6246a63dcc7b0ace0e4288fc51b0b9d447626484b512a9446e30088f0a21f1adc35486b50d42443a88cc59b0769445e04e809b03f144560088013019d444e07b8301051544461399020a21f3d5c11b510d85423772885c6051125442610e821f10563f3c40c5105a20a1c22308c0590899140630887530ee61c342808441028d441e58c84e0a20b05e437051038a4a149c2e751018d521abc142910105b5118e1bb8462a203079c18950ff8436087c16a419d99660c6c0bb819ca1f700d436f89ae8b9717342e5413f827e43ec4ff4c559c52315470d50fd9c1237c41e68c42a1f717d416d50f98096045287bc34b068e116a87ac21f069617d4298507385463492327c1270f1e10f4839417d8c9e05f424050f38a823a52878c13d08c132366448c8d077e325a83eccff20fa302a873d0e711a143be0088236a1db061421850eb89a21272874c3cf18b9256e4ad860511f13e4e10281251f25439e30088cea1cb180430488eea1c7141c31d50e189aa3eca86fc023003a033a7c9cf9309fd3de609f82da825b04b42254d299ef23e62551cd29154501e602c8a6f073201e286ec103028d34a615182b51a514366210844a9573008c0c08ab8a1af079c16d46d58da61b52867c49d092e06247a750c78c1e1132861c6c70a0942fe0928146a17b12ac49f4c8b8d8e13f2551caa319292aa65548c8aa1531554860507f860e07e283bc3650b9d1c6e38d8146a0db3a946248c3f077e31022f0c5e10f610d8e2af8362a0b3063c0c38430a0af00d44d780590dbd409e09f82d895e7010c579501387022c7a06acebb01a93bde7418c75079a3952562c3d307ce12720e7c03b158a433a0d1cef7074906860d081cf0345402e35486a10d053ffe0bb810b1ef93fc60bb8f7c98770a8461d484d909a0b844244fe991060b944a64d2185463202645cc8b054634826afcd53184e0f046af4fd789a21a027e7c18f06251cde1e48c1a8aeb1cdc2ba4fcb8d8a3e7e10285049a07128434047778546340a375c7350eee1baa79ac0331769352679a87de989b31341df8c4a983b30746a483c7183530761e683bf183931561e08c548e431c8403c4f598b1a1fc24d8c0df136d1a2e10d868a8a5b17ac4d8414b840a052a143c52d050d1fc629f87f09467128c51949d38542274a79cc53f1fad3cde2539056847f171c11f4ad780d63ffa2b0c56115ad2a3e1008a8e94f3081c53c4b2389ba2c8a4bdc53f12f53c6e0648ff09c4b12bc7cf450189d614025a6c54716992aee09d8aba93eb010c4fa4cb988d241fa659c31b20d91a1e32b868696ef082c80543a989a20ea25b8c20d1f9d2d4e2698fca8f5b084c3d646e789ea1b9a5a6c043069d2d2e29c87de849b02442c7824c96873b4c08d4b41808e057c08c4b358c56409a595c5610ac61ae2308c611058110067cc903308012bde1f78023002a06e40604af5830a126a576c1e703be071256bc5930a9214c256ac06903f12aee11982d885370a6c65b829919210a6e157829b1a492ae608c81c495530a8415a8cb295470a8415a8cb8953f0a846e14a9d9fd60a42547c4a91f312a2e54583c9077e3892545ce1707863842434c10710d12a1e25d8cfa94ff29fc541c10b020a21ba53fc865020e224a53ec5a30156137426a83b68b97172c2984a79818a40ec7cb4a73818e17142004a7187aa29b6054848d076d298e35086a90d012946364863a949b12947cb4a378b8a2e12519c7e7200e13fa517c42d1427147486149b78bca09fa3c7c6c5040a1e3c830498d856a0a8c51d497d8886292247dc03321ad10ce35184f309ee1ac47af89b687cb0f9427b84f914650f961f28573045223ec12f8b6d0a2613e427b84331f0a10dc21c8b411dea2c1a219c57304be2db42898a7d08722a1c1ba8a7887cb10cc4be803507ca10f428943e587ca13dc27a834b1e6e10b47ac898d003a149415089d31e720adc11b8a7c87cb038406f83e50a2617d44c649af806a2ada39ccf150f8110ce1bd8a4c87cb13dc27a80dd01c210cc289437f86fe15542ab8573150e26bc509822904be23ec1f2816100960a84158898d01de044c0dd873915e9284e2aa8557150e0e0422190d8931b13dc27c898c935f15542ab89af06fe0aac1f2437f8aaa155c5438a1321b20dd453e823906fd284e22185550aae15cc12f8b6d0872144a1bfc5550aae0dfc54349f7837a13824f9c08b02d9263655c8f8514d9144e27b84f915063e1459a437f8aae15541bf897d145e2e8c28985510ae6)))) (q (q (ReplayFast.packedGroup 6 0x9f652c804308722d7c7a28abf1f52179429f85a7067a018c10a86ad066e1a9418a866f1e4a1a0c39287290e9208944bd8b4f21722a842c782f304fa1ec411788c49eb319bc7ac4fa98542296254dc04b01422a6a79ec5270861380615a82a1143a40a455f4cc3887210fc5af848516e52de627b8ff28faf1afc3eb4b258a3a170222cc45906e11c7619981250e392c3e0f181f102cd120e7cc900709052c261bb841295df1afc84145d78bae3e5a569c3ed0b8107460e88fa90f9909f62f282f304f92b3631086409567171c54bc6c716f2418a548c487085529168b98cc292b743944ad49cda28e27fa4c2c823103e00b2391c0e92371179e88f914e8b07165c1db457d90f2242c16f88e28a5315f42c185308a3f37c4700843b1989145629183b084ff14a428f85c084d3188416b422da002070a071c08b02d5016e28387e4801700ec11087251da20934134858f0a821ca411287491d821cbc10a81cf1e3e07fc35f80e30462002c02d85e70e45038e28a855d04fe1ee407181da8257291419b812b045a2614577829911b926161168a4504ae09841318a91139a2c94405ca311da21c94870422d8256291440589cd00760a84116480b84b20984569422d8256291419b822d05e62a44840825b04b22c2459289cd0b1a0f1c2a08f87152e3eac396831b214508b6587833900c629140958ab3159a0854577825704c2098c54889cd164a2a5c7c38f3d0e4a202c11688110da1202e5228261139a2a5c031833910162612587c12b067209e446a4ab385722352095c33706722acc544902902562c3a4c2d0b7048226122f3c5e71dd52b4e5698aee9de33b4c0238b43023206a47784e7b99fe395c21d8e7aa1a7163c2da4b1d8aae0ae42bb87bb1d821d24118800904fd28968698a251639476e10b80910da13bce10a8ef296cb151c0218e950e5a1dbc1a783bb21a128962218439144a2db45b251d980ca380421c843d1be23e6c6624cb5888610e465a51d78a9a2a121efc3df009a03027f2c53b135e3f9450751d5830a082c26781c6a3a712b43f346738e32060c7a48673038d406e257901aa3a3187c22d51058f3a1e420a3d105028d4716266811c831b06348e251bd808a46f28e7c0a50769473609a91cb8412059a8e4c18f0cc20c3a8e3c61f08d63b228e2c18900593ef60c78fbc8cbb196432e85309533004c54c400389e213b40014b75887e2dd28ddc6cb0d093be601e91bb1df20d3a8e1c4f109da02642c883a6a383187c31d4f099dae0d6c59c47758e5e43821d0c58f1e11000e3ba8ed70efa1da41d08003069d46ee27884ed237546fe2f282a104f946f6050802c873f13c4276858d073d0d6e27884ef06b546ee04983a082f701641ae40959da20254127817b0da146e62f5827e9ff713747fd51b7803a08cc14551b58b1a0e928d9c725135d46463bc872f135d11be237807e819303248c851b18672188435c40e78156039a747ce8f046d32c68d882b5054232c261ccc23054230e28d8cc890546347a8d7cfeb051946b62f885ed0d71352e21b8d4aa35710e46b151a9887e110c6494ae187962d2a56fcae115be07e277fc105028e3bfc22551a78c3a186c29851a58b8e1f828a5c5b72295431e70084391be1160609390c68af715ec2c051a38d4e11ac52850638d8e418a858c2450c7d16062c08f069a431b243404d0f97fa0a8c60a44619a42343a214d0b111dd01fe30f846080fb10a424f400180fe000403e51a18ad61ae28cfcf430389467636684750a21466e35f895093e30b9c754473f93e22a022ecc5c70bb21cfc13751918b923fbc8c8826ea33304cc0b24705807e3c04382810c9ff70cac7fd51978b3e0ec28cac23905b5464e5b58fef23231e243a350b78426015c85b82208bab0e542e286bf0b5e12c432385d50faa1d943c4848303a7074c1ff518f880a3b8a8c6c54d07d217028c5c54d07e617028c4c6c70d82253a56bc0f315ad45de2a39176a2731b1489c49478d86251a09fc62b027d089e01a8226a1c3150486450778caa4382813c62b204d1c661948718967713b459d474189e21d02734c3491cd1318e83b8c6298f741dc63d5187832a37928b1d16321853f267e48f868fdb1fb41a75185891206428c1ce15169a35028bdc0490f790ebe1d784e0a19745ec60c4c8f8872110c6474c8b8d8e432c6454f9d8d8e3e742ec46df8a76016436f5181806245fe1e687f0a2fb159c20485cea2f734f41e08d3e8e43015c3904ef380ba3bca8bcc05700b23422661ccbf0872330a5a6c98b1f922d328bbc53f0a7235ba8bac53b0a82151c72e5173888610f46f74ba9a2e62e9c21c8ba8a2e7110c21e8be2a2e3352c21e8c88a2df015c36f516d8a8214d46b341459922051469a46df806a1b7c780516b99c205146f851699d6a05b28b3ce57087239ea6c4c05900ae36228a3c5f5228d459601f8ba6a2c71b1c5bc51618716091a894c46d1e4144868949120a2bf41442164cf799ee10e46714af38a8e2bca7bbcc8b0baf3ddc2eb4fa18d8e3e82543c105150d457635086af0c7944962ab90c0a0ef0d1c1a283908f071e0c3d250538ace41da791ca3909bd392e0f381ef015a3ad235ac59b080a0ec22cec6b70d6a167412a9125014607e262cc2071e451f9662c90530fca0f3c1e58e4aa2b70c6448a4f23816212fc791515990b2) (q (ReplayFast.packedGroup 6 0xd161a2834907f21f944114827840e3e72400c6c509f9175669382971a6d13261a4834b158510d62e28fa084ff38bc71a84351c31067e41187fd104e20d4013801906920d2c2ea819f04fe201406084c9105a1954266849689931ff405885c5018e0d1c1a4834b072a05e470084b318d2275c3a088010a0e047c093845d105109fe58f8dc309b61194734419f9046209c41a883b04fe1afc2d78e6f10461ff4013801906920d2c40280c1099202c40cf8c6d10360e546ea4e6f906a16bc41383491b8620b41ca84b11ce6141c73745d5868a0d1c0ff8203100a2004045847307222c7c2b9883b0baa20b46e1c4cf1b853b76106919c9c031ff4013801906923d9420d847309b6208c0608805072a02c46334dd59f7a20b2671ce4f087a338a6e7ce770872394a6e6c43b19f5370e0c2902296d741947e18b6a9b330ac46924d5f8be210aa694c5af1f39348e1049048983b30746af4cc3898e22ba65bc015002606bc0c84b7f85620acc14e8c8296e719ec33b86b896bf100c5534b59864a3e3a5a7c40b22292c7610084a91a512bf65c583cd13cd2afe1e683c116b1168605483b8860b168418282548b27164c2ca86b8954332441508cb694eb16f42dc853094d70b3483f46418c421b243204a69a2ea45dc6a985351aa129663188d66946b221c18c887692430c744904a1d888633fa4f9c43918dd277e0df811a936f15ac30f8370932f02dc54c497f87c22a124b4ceb11e052386325901a816705e405948dba066418a3cac60f024e171406383ff0f2a112a45fc5e5052e2c72315c62b1ef122765348b4a912312148a3473d8e7a28c2055c89d01560f344488bc1079e371c1dd8779117e0e2c1bb85071b92370c3e98a2a917f02ac1e68dc4913b0f34055872f21c2347a448c3cd015622423bad051090a457c33384530a4e1dd2213c05906863b5c368842714dd22461c68dc48eeb29c40fc448b8b3e122c1db466ba102095c18745b1a35a10c22a5c0a5080e0eca1ccc3991211113e245919681570f1c1c08dd30702113c65b8381079e37641dd838107063e6c28d851d1356376c1c083850706152c19f83c70aaa375c6928bc50cd6178c05591b307b636622a5c3730702373a227c3bb089e005476c854b0a36008c2d883c70cd70e043ba8dda889f19ac2d883c7079e113c1c0843d1bad113e7a7889d089e224445f8667070e375245fc3871bbd22766e986671bb122467a784471122199c44e8d269123348c4488dcc913b3744448d19114dd20564bf872c8cd716c41dd85270a3a3b64009866a8f934644515466b878e19ac3bac3bb06e60e046e78d251ba60ed4338d19107f628aa335c3830702376a2d8c3850b61199e24284308b630e045e2455985420ac415a8cae8a07110c70b442988ee038a1aac20d02660b9c4f9432f83fe02c47ec425d8b8e3b747a0422fa2ae3c0a059c2010952140c8038480801702cc57e8355001604ac1c1825d16fe0cbc550809114b208bc01d85b10e5a1bdc05a83cf16e602cc57e81f1066e1a940f183390d66199c19681bf0c761564214824114e9199e52c822f01662bf41958559112516c652c825d21c22dfa197c0b304ae2bf212ec0b304b908be0598afd065e02cc57e822f06ab09844ef422f94b21504117833701662bf40c9832d06aa2dcc33283cf0abb16d43ba87c886ab0cdc2c7858d154242045a7422f866e02cc57e8193065a19fc5bf853d06aa29642ac89df04ae2a842c786651f5602c4005812b00c60e141174559866e0ce470043558166098457e42759126454444e40b38166287419b83390566296401f854506aa3c04392872f0ab22dfc337843d11c2205446d88bf16be3d1455f80df0bca0bcc13a45598166287415985590ab90d5618a800b02561ab435286850d0615341aa86ad062a1a94341868501662874159800b02560cdc0f181eb13be070c0ca8891087a2d7c7a28abf212a0bcc550455d8166287418a81e303d642444ef40b38166296213cc0bf039102ce19b833920522afc14c800b0256013c18a86ad0d4a078c0f5855d16be03c408d80b30a222dcc34281c90ce2241c25b80bf11f102ce005812b0aba2d7c0788545066e0ce48148abf0bca0a6418a86ad0d4a42d453d8b7f0d06277c33788e100761e84059881511b622fc13c87250e5e09d613a8aa08abb0cdc19c9029157e0a6418a800b02561ab4352843716e642d45bf86830cde23c22acc00b211604aa1fac3f51f350c7e0498199078a02d2117d16f132d002e52c822f157e010c0058b7f0542156457e87a10e561d8418f86650b62157218fc00b16fe0c7c2aec25b15410c7e02187a1087e2dcc39587610e4a3b441178abf0542002c5bf82f317e62d3c18f83e1198628d22acc00b065f098c5bf427d8a92170212ec26315f908be7a2843916bd02ce53582991da21c947c3400b8a7e0cf4031821512d20cdc197843916be3d1455f85e51f522964021827d15fa002c550908104ba2d3c4ef858d077e024c7c38fab0e4a1cb4333866b1db61ec437b83a30abe15742ac80b3018e3f42005ca590086110c50e843f16e610e45af80f11e8a2afc7d485e50a7e0cf4031821512d20cbc2c78f010e4a1cb43948ed10e921ec437b82250ab208bc4db91bf01ca0bdc46289df079a2a0400585b4918b03c453d422f80c608bc1268a7b13bd) (ReplayFast.packedGroup 6 0xadc2bb864300f5042615d826104c6064c014801f004a005c417841b0a42261207fc20709d6201c06282bb062a0cd43fc8825103217246538ed5105620e4407817909521c5c36082fb1e6e45043d18201163a16343da86070bfe1ddc1ce810901fe156c779500386560aea800c127024a1baa7faceb502cd2b560368ad49fe7063c3309071085e0c3a7edc2091ec6070a7ecc2911d2134761518d1c9e3303340164483817602dc09e420182f208042414623840e3c6222dc45b166a188c1474fd38caa1a0a0e9c4b10b8a074a694c4bd1a513f4619581ca94eb013c84746eb8dd600822b3c56723411f9e3f388268033006453a4fc78032452a294c0190a513f0e00c91bc8cbb006432e418d80320632116c01904593ee600c90008af700642bd4faf8032469a7d5c01922d1392e00c8e4a8b9700642e54561803215827d4c0191fa53e7600c900e8d1700643454f3b80323cea783c0191e0d3ade00c8eb69d6b006475a413d803204f2016c019005914c600c853087c30f8459b4777843e086c15a87769f0300a400b81189ef3047419646fd83d61bf277cc6bf200539ce1e08ef88a5f14bc73942878a5e0a1a737c1871cdd11662b58458952317c4548435588e60d527a2c65521d51e8601d87a087bf02841ef43dd87ba475a03ec18900f9186e30d8a508c9f08143274f25840e4522739c62521ed0a1e31282869b97033489e4dc388e62c7a615cdcb015630d215dc8330dc61fec15d8dc3163e30ac41742f781160bda6e1c7fb185620bc2398dc29857081c6154dc38ff61b8c15d8029002e1ffc1018c2b105e136c6e182651ce5370e34486e29857201c2e380c5043a418c7d087a90b4e3ae46e18266903f0e2c58f42bb8576200a348c029002e046a15dc7fb1e4a1b8c615821f043a3dd461988330576099489f84d70d110aee0ff86e3100e087413385a70b7e207c19780b10d221b0c15d88370bd6205a792c21f043a1b8c7ba8819062e203a615c803043a1b8c4178f251066201c6158267015e1fec25d8a789857201c2e385a70b7e30ac7ce4f258402200a619c81902ee200a615c803097e207a15dc807018a0cd410f821b185630cc15d871e8dc71b8c41c4eeb806a4302371c609101d0bee32286470c92442215fc2bf03b5092e17c824b05f517ae10f821b05d20a02296c03d150100162f580050a59092e12586e29ce704640e5446f826a11ba17bc21b1ce50af617b82bb057a3baa78bc47120dd14ae32484b1072a3ee2290c8330a5600941da8f170a421fec40180b103fe20942e280c70fae20e278bc7fb100602c40ff88250b8a031c06b882b1fea1bea290c521002e133476c87e48fcf44143f348318c3220c26e0cd430542370276ac21f043a0c9c7ba4e7385da161c1234ca7831e329a737c283062539a60508f0c9c6f155c29d85769c5f1abc350863a9c5b18742b84e2984ae0c4a712c4af098e12ec4ae4db7863623c26a4c20103fe214a653c21f043a19841894c71893e126432a84e8904f18644134c69815e099a5f9c5c717e5319e34e863c98bf1b2431e4c5d818e3f1a5f9c22b04dd140610281250a0120d634f8834828f13b40a34a8b806e009a0a3c105028d23867558c449077385c21c8e2c906b1a9c3424831904e44148e9482d951638a470d83bd1c6d1b5636a807a90531b0c1974827884204b2411cc5f087231c240dced5141d1fde06180d68fdf031c3fb42a798b202c415387ee901332041508ca6900b081c78b41d38f121d941ca81d31f5d016e02d819e8ffb0c6c7c040e98bd603a2214c2ed08511fde1ca8fb08e9702c453c47138836139a37ec1ed0d7113fe4f98c5c8503188416a40e981d20bcc140874b17e513260c1830a869710e4733400f801e1e041d34349842600ec0498fda868f084c2a0858d20ba3c0206ac20701aa13fa0cfd04f033e39141e38c5c868b0a846db433b887235820cfc3bf079a319a015c5551139009e6a4807a8043157c8aa4019803220c420d80190dfa20c200ccc6910760cec264882d033e02bc41a88090ffa00ac0108027003229e425284a9130a02fc402433b833e02bc41a87fd101212841a58a791061067e3fe8c6910760cec4188713033e135c26d8e24833f1c4c634883b067620c436587fd068e0d241a287f7104602c41318805033e3a7420988138d521a123fbc34518d216fc41d4713867620c41a5834518d220ec2df86fd8832067a1a5cc69107620a441688090ffa031425084db100a07fc0bc80d70dfa1c4c0cd810b10250cee41a87fd1012209c2508a790ffa31a441d834b067620b437384d11c490cee3fe8835040e20242e384a11f3a23847cb8c69170a14d44fc87a31e561f842ab8f410b1e1e6c41d87f70676206c1dd84dd0e62201432587da903711ec40488350ffa12847cb87a31e563d0412484fb18d220ec41184e10dca3e4440d4e25904602c44024827906a31a441d84c9068a20b42d384a3104d23863fe8207106a1b1c40485c7018a31a441d87f700560084013833b003212847ce8f97170a10043d187a90a6a155479587850f363ae47a08fb101b202442c883c700621cc44c285b509ba13443e18805105a109c4704e01818a375610380d69b8702bc06b4c6d840e40ec7cc48279012171c41387fc98d3182440949d7898208043608e25200e3e62414c4cd0991))) (q (q (ReplayFast.packedGroup 6 0x18e4514837f21811a6613c8a2507ce0eec13c8a2509e613d478981ed85fa3e1c39482250a82434c7d68a950b1a40ac58641e581fa09e451284f303ca07b427a84df09c20cac0e145e38b6a178c1c089888bc7110c019896f0b6a07cc4ba822902c2178a019c0330d2309e45128ef513120fbc34682f7888625d2019c5b5071628a41bf8279144a3bd417e84f309ee0fbc17b868d0066097c4be84790d1f18bc860468d84f22894303c4f309ea27da17bca2905ee16d40f982fd02860584019825f12fa1b6c11345e38c723d6a2dac99b09f3297401a82fd04f2289427984f90b6a151c20e83bb07de0fb41a789e31f922e0a2dac279144a13cc27c8b1707ce1072290c7270dae28f20fbca5516da27ba0f9c1e503e614840fb81ed15be0e042218ad08a4307dc0f981e503da27f456f85b50a422b422dac279144a0e1c77a8229138914865b6843915b50fd62bf85308737265421c898886a7178c1ed42fd87ea0d4c13c8a2505fa0e6c260c1bf203d0e6e1cd8353056a090c12f439b873610f44f742fd87ea0bf413c8a2509e613d45608a5d098228840df80ef09c2046c1dd804f0a41130615a8a5c88ff0f3457943f587ea11fc121835287fb00d41fe447f85fa2ac452182b5140203bc13c8a25045229ec4e543f587ea0ac42ff82b1056627bc13c8a251dea26d4303822887eb0fd452a82b115f50fd620f8b6d07350d4e2da835315960ac451f43538b6a07cc1a981ed03ee079456f43538b6a0bf4556835309ea13dc5a38adb070e0fd21a9c5b509ea13dc17e8aad168e2b6c1a983f588722b421a9c5b506a60fd415a8a3e87eb09e451289fd04520fd44e243538b6a0bf45568279144a11fc33f8a3f0a9e0ad41a989fd01de277a23fc5b504f2289427984f5147e0ad44ea89fc85fb0a7423f80fd04e20bf223fc27109820bf413c8a25054206fc23f466980221d5a303c279144a0f9c853447f8b6a11fc08b44c18982290a2dac279144a181c5b685b501de0aac52a82a9148606fc08d804f0bfd1916023808b135116d614b85b48c0f0aac15689ee8bff10e452444a791d223ac25388f0806700cc020803712e900ce5038033131117ae15c87228b6b0aac51d455b9c520cb2002c2f300090ee683c83b88a432bcc58b44c185420ac4558439b89ea13dc17e8b470736286213cc6a30d56128413c84c10d0109e613c84f309ea389429084a3095a22da290c4f509e6389445a84b91165130621b84c116da110486d44c1a1a210fc1f48b1284f309e41958521095a1304279894a8a43130427984f5127d130613c84f50972128c195894484f3434425081e503da09e223fca5d08fe27ba254c92f10f20b94471448181fa08a223fc161147d11f622e8955095a256222ec4b90946255a22dc12720e9109e1f288b1094e22b21f2c4a90982255a1cdc2b514a90bf64c689ef054227ea17cc4bb094622b217bc05700b20f9215fc5e30bca2c4c5d18ab4850310c4328868484e71364837421f817e072a108cb0310c904b630c812c83b334ac15a912c8273206c53740ff88b604e422e401f803e203a014c5c71a51007e00f8832804b0ad4656401f85ee1fec40382bb043e098c130842705e2007c34686bf102e20e4139832b1866200c34882fd021632ec6008c830a7a084200fc4270576201c13185c707360bdc14087fb01fe00a400f8025002e205c1398415130a0764195852083b30bc440380c505760c541968c3310061b240ff80b103b23eec3228d0283b3201c06282bb062a0cd417c87590eba1d6c3af87510e8a1f8415f81d90d320b0215fc2bf0fd5109e15d8521064e20621d0c6551fad0e7635f85af210d0e6e302883685f71bcc54042f78c0a17ac41b42818c0a087c10d82dd05ee0a0441b42f785ee0b7c40b42f78ffe181417b8836846326bc01a87250e5a08c4393421181560e8487041098c560bba07fc83302121fec46d883301fe1fec4128109040e201c2e387e914e60bec78d8fa1100e156c1cd839d06820314108847d1f2e188c53c8a370f4600c402c85350aaa1e6c2da87310f86192c04a8427090111f6403855b040e12a423e847f0bfe419475c87a9218517fe1a08207100e031436384eb0b8e0aec18a83351566430c62e85350f4600c402c8f2b0eaa1ed439e824b04dd156e1ce8207018a1b1c2e38f4116d61d1c79587730e021f347cc8a8f01b2421c2ed80310a6a2cc217dc7fb106603fc41287e90212201c36385c70ab61d1c3ea8f41210e176c29a82fb07860f1c53c45c9897e1d2a17dd09f1db63b1a07fc7fb1066042440385c7040e3e844128807018a172426086230b8e1c5c3d18f2b04de015c3aa82070d8e1dcc2d684eb05760c5419a8401067e0bec3dc80ff02ee092a2e4c8070b8e081c69480c50d8e20942e4868f100e03142e382071a5217243a3826f1e8216a42d686c709d6181c3c5870301b2035c02b87f90bfd181e40380c50b8e081c69485c90e8e09bc7a085a90b5a1b1c275833504221fa453983410132017430385ff20ca29e437d84a70cd21ed47f186150c261baa303c2070d8e31722ffc75d05760c544038335042200c439e8a810c921bcc3dc8095049517262d482070ee61c043c4906901b2035c01887e901263b9a2adc77320c5042608486e28a43182441c41098212400c40142319d821bbc100c6d70462) (ReplayFast.packedGroup 6 0x224042801f005909e61158278801f0d04007414783fa051a1a4c34106910a9e25f82a6812b085c04a4673865219ca594c1271dfd193e362864e8bff0ce42ff4b238412467a144c4c3116d061e0c38288963b394c2208ce0962f0ac414e8d269627252c261892a961b0b5c87f8eb694330aec7d488ac8f07286410d82d287a30f443c18f98960f17d482c8eb09607238c49782e112152bee1df8dfc85130aec14483108eaf1d5c0f94adf81ee07ca56dcbcd079a2f4a56ac8a511d60c5c48d429f830e0c2a14dc29b19a6350414f8dbe95a330841e38d5a959744dc477428984a60a241874ac19b6e2372490d15112412a865508bdc956b21bc7c988d4956312e44984aad814e09524dac9b519c522c625b88b0954338d46a18fe51c412a7617e85b0916312e425d88b0936326c40fb4a9581520eca547c797104d2a36009858294d7110c21e8e1284f3018c13c434786820d1a52ec1e7015a3ada52ac42f1f05292618881870eb60c323abc18d0ead12be17c8955095e22ba17cc4b705f1189e313857094870cdc0f94a3f894622d251dc06d026a0dc22bac5570aea2852165c2cb028128a662683c71d4528962708fd309d128866f48c3d079a37822b1c5630c59287630f8140943318a416b4a0d8c523e92503c43d1c79197e3f2895a8cb711540fb46338d8618ca189c3130cb6197a44dc8a911260b8444d491982f224622d2c6a70b4928067d7863a8acb159431e8621046d16962d2862893fb03cc3ad49fb8cc23f3a4fbc4f31e9d27be1bb8f8512d325a477449e38c6231d24efc023019d1a3634687e4931719e44c549d58c5207da4e8c6a706060b5a4e5cd1b054632124e2c46d239903fe0e680fe89cb3ef427249b588861a424d8cb790c4e14c23b9c7731291055e550815720e5115e22b81f29337081442041398c6204e232fc65f0a61265607387e4932313cc4c6c2fd1e9d262e33e81f69313339c6794985980e30441df8c0892ff11042218df292fb10fc66349798886110472946298c52189429849758cba063424e459f8b3e07da4b7ca1d1cad255e5bc8f6680572aa4658802b15c524ee3c7893a91b718d431b81f6917f37943188e32915b08240e148439f5e18f241fc15102b607ca41ec6310a6e22fa41cc5711e0d20de41586a718bd20ce310863c905f31c4270482b8d921a0a412ceb703e5206e0f481e1038d20663538c66902f06e40d681f2901f155c6bc4807856a32f2144c2890a61182e75a860a900729f428387ff882610722b0d1030ac11fee32d830e8ff309e411b47eb9f7207ca3e5c7cb107e042c41e47cb820a041c42147779e0e1a023baceb51e391dce170890e8ebf02b401644978cba125a0d1c58d03451d76180830704cd1d6e1bf828e8927124c37e47598cba127237dceb10bba2d1a0abc2b515410536025814d02ae13d437d80c1034a017a3abc0a9076d1d162a4897e8e4718bc872471783c23f02383c339026607ca380cb19228d15662ac8d1d190d1bee00f84f500963ea406046e38d9613342884169841a04d40b446db88063e122f5c2970bd51ae6035806703e51ac615189b08d57008c08c46a3884e06940f9469985422aba348ccf7086e10fc66f468f814e07ca346c3b50766167c24d4145828a2eda006c00d15a9159e00685668d1700348d74593801a164a2d8c00d0b61182e0068d228c0f00345b945ff801a29aa2f1c00d151916d600687748a27003477844f9801a457a27bc00d153913d6006911689e700348d64481801a3a3a219c00d2361109e0068b4287370034595437f801a3faa17ec00d20a10bde0068f9c857f00347f6405f801a017a13cc00d1ead097e006868a8453003479d41f9801a3b4a0fbc00d0d7107ce00681f883db0cac0c284d5201107968268426821b1b3423391c0801b0794006810d071e07b45b1843b04f22894510822913c60fbc30341ed821a07945b68443144107960f283850019079658b810d871a0032019c55f0f610036086899b021a0794086800d131200cc17e8b4d07760f041cd908d132100360f6810d001a0b7413c8a251dea3d6c4b7838709023d7a0f6c10d001a0b7435186b10c7a0e1c4c481ed16da0bda0f6c10d07350796348896e821b13e400682dd04f2289427984f5021a137c27081e5070e2c8c21941e583ca003401984f905ba1a8c3588439088607b40a190891eb507b617e898b0e5a1bbc2a38035072e24242898b6d217628320f2c4f509e6043413c8a2509be199427c800d006600d417e84f7057e1514780872d0e561bbc3e5860b0c5e18c423c8a2902860df44848b06821b00cc17e83bb169a00d413c8a2509e613d408685451e021cb437b83ef07da0f544e88b29161a07b404990ac821b09e41f38a2480672974019838112f900ce4f781f7006628a41c385fe806725e4006837f0ae609e451280fd045226d477a868d14920eec318889c801b16d4006803307022922019c033001a26d42da81f3021a18e42218228821b00342da81f3165e110c4f7400d96ca178c01a85b503e60bf4006810d1452097c1bf81610d1e3d6a086c639070e2cbc503400d806616d407e81f30bc6003413c8a2507da4282006c279144a079400683e713a1003613c8a25001a0f9c594400d877600d417e84f309ee3e1c39687070dee1a640c980b5001a04340a184790c5e)) (q (ReplayFast.packedGroup 6 0x11cc44a850320a344bc6198ad4a09f171c45c4d5f981211ac52ec6551abd123e6e082bb05de0ce431482db0c56077c0f78a5d08f213e424791ba98b710dc62d504d92963e844a750498d961a1435386a91e0e0ddc2b84e4f84fe2ada6a5d049087e352a186c30d06161a740ee85109c8f0a2c345828d01e610348814dc789e63d4a4c6c465083610645928f4f21be26326d5c43f209903a66e38dab1c9e03a47234dcf9512373a826c4371ca122d626184c5095622d2824d1ab1a9d39f672c84391cf92f8e21f843717c52a2621f8a889203098c3b0825b04ca366444a84c9041207240c288f50b7e0c6425184b9120523d648088f5094623da18cc31911d51e8613181170ab222523b0c43f1c291cae6d78dd906420bcc300891e85033604140432198e636bc6b28dd90f420bcc39587610641226658c91472091225682684b7097612e444a85bf1131413644b84c7098a241c2df88f6a0930c3418585f120b1140e2818cd4986730cc45c503ba17a24aa815c4c5114912be25784ab098a22ca558c4b71561408e45b84ad1165406e32b868aa00f401c1c8500f8d4e1abc4d84901896e12ac4805009839206047d4500786ce1072801c913051e04bc0b348d991b243546df4dc19b82451a7f6c1cb1e9243527f5cb251eb91966489865902cd370658c8eb086d716e41b5905306fe006255bcb171b8109fe13f82b11fd509fe13f8e991b4a1bdc3968ab7087e34f2380c7010d22045c7a490289fd710fc65d4baf853a2eba3ebc5c50fad3f9e60283c1199d3f5e21591031da53f3e7e086771f933f2414691030d153f261888a4903d2440c71b4fc1964a139c58c828c9f5f358468b8d5b01d234927cec42d13ee13342f34e4d964a39342734edf9dbe0082538c59714e1369654080b50126369268aca81016a024c68a4dbf9b7e366614e8d989b7f36fc1508d408d671a9c35786b31361290e521828e9c9b2c641484a89886e3932380c70115113e4e5ca83c1088633ba3abc597080e1d5a47ec1cd0576138433b8b19031a1a2c202849e91b329542ac487191b223f443888970c3227f27b3ce2f0eb6156273ac3c1079a39d27afc9cd1e053d6e25e8beb894a25125cccfa91ea921b645c88cf05ca21b237fc6ff17d60f3c5cc4eff9dfe3f6a67ccf7f19f210e46724d498cba127a013c03700ae009a422cd49040e2112661c8b1198625627abc3ad0c5136a63b988ea995f0ab414b8cae857f0afc7478da89e77028c41f4f37875a1382794cf070d053c8e00681f3014600b278eceb500e13c6e3148fb49dff02ec05b8ef59d6a3d52347c0a30d1d36a615f8da891e702f405c8eb491bf03bc27b48d786020b4a418c8d711be23cc47a883111f13b5600e80cf01e539a620381f2901f15544074e1b87b239a270bc19f09512f9e1e68be69c17110c5d54b958886302a4bfd159108925f64bf897d197d2b6e56d8b949bdb07bc52e4cc7998e0ad469b4afb95f623c2624c8eb11020b944a44c459daa31141e583cd1c15311662483c9188931466288c4b1c360f3c70b445188a23c8a656c29d056632b257dc88705ca25421dec3bd1bda0f2457d4dff8d4e15c21decdf71c160ef46ff4957a172255a779cdf3169a34da696cd2d169a3782778d09b21f137b66f983c31bd93b9e27a80c09dab37dc6f983cf187d3b4e279842a9a3f0a5c68f4ec785560a5c5d74eab9c2a10e47154ea39b6a0a846974e8f84a614c2729cdf115e634d271ec0cf03f1084610888869c6f03cc1474e29809e109a710cd231a39384e51d83909bfb013c7d541f183c607c40b64de983c23ca22a9cd65086e3582226c55308991d062e287409baf34d45a68df09b8b18a416c4db7877e39aa6d4cfdd0a6135e600d801d230a00326b9c5390a7e3832695cf850721349e2e38fa09a470aac1548d40900f201c6964d1d9a6a0ac46f24d1b81e60a4251fce25097228fa404d15b1261038606f80e11bad118640482b508c1340e1968cf709c52aae555826699ef27ec12b91c88633246c18c894a991f323c8b84cf38b2609f2673ca63107130ee61d8c2699c711ac59a4cdf921e24fc49c87e7123533766b0843d192101fe235807e90cf042c0838866994f329c4714cbd858a0c040f94cbb853a347a60ac29d182915665bf8558994f24c418e889e988337147268e4501d236a261ed13323052a6e0f38a9a836f063424f41ab836e06ac0f945a58d5e16924e6c9cd08f12b7e148910309ed03ce0798ade936b07e408c4691936a11043484acd8d9a2b320d7c301035e0cb24c4caa711c33aac4708c3d077a31024c2c98513120f1c1e68cdc98cf14ec7f38e948927124c54e4a4381ee03cc521828c8b3f0edc2cdc59b0b3d3176242842c8e731ce471b4c4d867218842c949a58a32269261eceab187d210e2dd8842985330a40558d729867171c6454c118d9a438a604c6c90d09275619c89d49747186c7e34b838d9a1072183c4d503950a4e1838aab05252de672a844319f92dce353869d0c752db607391c921012dae35786a90bee172a5b2c3ed21312d8e58e8b4d23512d0e3648a009663394c5a68d64964b149c5924b2f99a611047184b2985622d3254dc1df038514061718500845b0aec11649fd83fa2ca232cc1f113f90f9625f83e488b315ec8d143e387c62a6a036c06d08b101f632c807c9657) (ReplayFast.packedGroup 6 0x99403e85090832142c2678b1f07c2269459285e703ea2dcc60882ed1f92187c4db8ed3002200741a581191ecd07d61778a3b0cb2059c243816280fb01b41208243001e0e4407483ed063e128412d826304ca169c803841d06d2102c2018365081201f426f8b2514be2c6414680ad14320bbc5b98a391ea615644758c3311d901f6121831f01d2098c15d825b04ca19ec26a8f910c0e2e8c769868b05de0f041a5406d8482090c007839101d20c7c12d826304ca01f428484190a16002c07483ed048608e418f824104c60aec12d826500da07d431d82ed12fe26da0fac3ed0bce2c944d28fcf05de28ec0b38e5b090e0dc40b183ed0ebd01b62dd85b700da2d0c177407d87220fb415d9007083a13a4270840306ca102433d8fc7163201f41458163001627da0b1cdbf0695003e07483ed048608e418f824104b6098c13282dd0a0e0ddc20e800f05de11ac0b1822d03d6078c0fa86b70386104c07e890d0d56165c1db84d51046164434c8a408b23018c19b8319056228d48c490752002292a116c26304b60904074831f02c60bbc31a850707da169c11681fb036a164426f8b2516320a342ac848b8916413c47645918b4e181c2e1848b0ab237043d0448b91d60db67d088ec845b0c7c17786350c6e18bc07483ed0a0e1074120825b04c6099416e890109be2c9452f8b19051a070c07e86ab1ea627cc245882306da0636304893082c70bbc31a863707da141c20e901f09d213841078b19031a12842d38e470c0e15642e188eb191623b2007c3ed0a0e10741bb816102c6055423680510072372c11684e1001e06360fa86b7082612143d0400f8576141c1f6816302c208b4270818d163211ec274867b02aa10741fd84a10b4e1d5c47e85e318e2156420689f711c6037482890cb1362084c7078e11189635dc6d1805d0126164400749b188863f9a3afc59714da2d7c0528eca80db16ec2db867722fa1d7c2b389b100da3ab41b84839829e07ca1e0c559029e3a7a1b6c36d1d3220e486583c11c3a389c7f28bd886db0ac465d843906d927ce46d84051471240613182bb04b616ec33b84d50c0e3e4420685cb1c8e13e42fb48d9836a06a40f9475f8cee181c2b385ce863f0ba43af833901d2090412d826307da240459289a504860e4446c82390a12106428582e712ea0dc400e806900220c7c08c87a092ff139c08b8b191af21e824bac62b12bf370477448d989be2c641c8841d06ca236482949018672090413182bb0b7616dc33b867b0c5207dc8be824307211d7e17480e904b6098c11c82e70ebd1aae00986aa8f43328467c8ba9191e1d862ab805704631514118475f8a0e2d2a32dc62b1b8227fa243cf5d090e196c6e3436d86da0f0460f472b934a2a146a4434b8696310461e434b93e630f47d78b4d07820d2a380c41d091f0da420584030ebd0db621c8d5886d71b3c1b540e984c6099424781cb1d5e03a4121825b1b9e37041b68b7318121cac837849307760f5c7d987008e57366422b4701894e2cc2249cb25083a471c7a9436d84ca098c11c848f01d2373c12d8dc10926072c078824304820bbc088836c89273abc31582db0d3e09fa247c0e90486096c1318265091e0bb45b98c090423045c6e7900d113237045bf8275042225fc3808b63020a02c4606448f8926090c0748241072208e412d826304ca373c8068b1d091e22646e08b7f05de2d8c1dd872b1f26106419c862b0b2e2d7c59b917d00462a9c36589f68e57096c13287a10e55124e0748117091f096c13185a71b9e115c44c8dc1225e123c7b28f61083609d44bf8ca70d760cbc8a6448f84c6115c12d826512022adc395436d83960db45bb841b163e3faa1b6c3911d3a3abc0e582bb091e1b3c13f836d06ca00b47dc841d07ae02b2247c3910b7616fc20e90071b960d94201897516cd115e3b08e30863f0c7c357845513ed0c7e2c9917d13ee124c22b40e984c6099424781cb02c2064c12182390482096c16e80e90c5e0ba431b863508e211ac13f895f063d2a7e15d85bb1e0e1a1218fc37705020c7a41ccd3d054236f218fcd4b13ea151474a872d0ede20e41dd83d71c9e0c7a4afd0291226240e2f990469073352c07e8b251226208c55b82b117c636ac74c8fe515c22a7a411c8eb15622ad22f8c4b715690a0615d85bb107109fe0e582bb01e20a045b38f53030a149428e8b250be207243ac8b5303c63c146e340e98396058474e8eaf03260bbc19c8b4b08ca082c5bb84f903923d240fc8181023200bc19c82b708361064286858315be0b6c35386851a96151474a87251d8203a455b827f098612ac302895e81d30c7c07484c30956240a074c73b107639f44118a1501d20f046c54b4b88f218ac6e09064863f352c4fa85451e021cb437b876f20762f8c6d58b4b18b63694540831f1b4d40ee39d883b1cfa2d2c074487185764122281d03b096e128c494448f85ba407c247905d05d20bb4281470184ea131c478450388e211ac107825b04c6099434887010f42107c44c85590a0621c413a8211020a2ad2184c1f30612346a832c37713fd4176247901f04b6098c3488dc120b31564829d11b11dd357e75b82da954f18ac3488b251e9e008c07a82db0d4e433c20c8aa690731a143548838891f16dc2dd82650482407c028823904b6098c2d38691113237042ac8d5f091e))))) (q (q (q (ReplayFast.packedGroup 6 0xd545b88b9f1e961f9a0cac5a7063e0084132834b1a3a06521e8c383048d065608b8194878b257c78141959126310c6f2819519890d2e25491431a460cba1a4c57f046a091a18fc5bb0b6e007c18f86290d960e2c28388fd046a2a7a197c8ef11da1b0c449832f10d90c7e2398875022e008423286cb0702141c54f86850a4a19542158a44859342cc12341eb81e60a2a070c93b05620acc6484049a23a2562010c00f07d20074010820b04c609945bb825b001e1534024862f0d9a11c48378b1f1f3645ec1c18373231a0f748a786b716b241548498c4d153a0a2c7b389010696151421e80e11cc22fc463783491ccd012600e80210416098c132800f215e072c35b8b590386136c0f58b251a364162010c00f07d2003c1c08021003a0b241068b25001e15342e0825b04c6007c7cd8ed9002a01247a1907b1fba3d3c13a872b09ce2cba164c021164a2694007854d0b82453c00e825b04c60c7c31786cd189a10641648275051a090411c82430c76187c7cd8ed90ab200441b88e1f17b635047198d7b0abe3baa18fc00f0042096c131826505de08e42a685c10b2a2c941ee8f9b1db225d400a8f4f20b239348678281850224ec1e288e2850322d46534021803a096c131800f0a9a3e6c76c8015009200841068f651f6e3d0c371907b09421c1c7a5828b0ab21f9a010c00f0a9a00742db801f0042090c4b14021801e153476c8049005e00547cd85b7003a096c1318265003e0bbc11c8243056e0ce4314897506e61b2c2db884b050210647ce85cf0aa20c7c66e82b104421c944498ec1185a008481c8bec8697324467e8bab1fca33aa1a4c05906910c7e669843d1c55007600e800f063e0f7412d82630a9a0fa41c08373231a0fcc8a78b25082607a47ee82e9051a098c132854d1f361adc1e8827506950fce1f4841c803b003c1f4801c8697098c13281cb04c636fc44a8e3083eb0604056401d801e0e041318265003a2d7c0e5831f04b61b3c007854d229e1704164827507ba169c1c28b091f6e07d2164c595066e3b841a58a4883eb0f140fa401d863e1b3c00783dd04c609941f990b52316165416484e914be00740e1847903c611442c943d18d6e13a2164c31f001e0fcc8c58b250d9e0f742ca90b507e6096c13182650f7a13a452f84df002a070c4568a3903c60bbc7a78593059225d21a5c339058e164a18fc263003e003c2a685b70472090c1a58835063e1b24500837505010c7e0078381063d0c862e488ec863f098c1a582410b7e199412d8265001e2d8c18f82e71e863d2c0e5854d1db200541458559112a0c84718431f84c609941a58b630396090c11c800f05de15342db831f106a007c2d383730ae214c44fb836f165d0d2e2db800f0cf62d2c007838106950db68239106869719dc33d800f216a128412085b70b7e096c13182650a9a169c4418b0f05ce3d0c7db8f4b115a0d2c2e190b50942169c3de801505161564414836d040e204a1a5c34d0d162c242ac834b07260f444144883883a08e400f82ef0c522cc44ea85c30b96440425089411536135416d8b47110623ac5bfc93b056233724a0d12106de0db449dccd3056a3502441cc8b129a250449d888296c716fc5afd0af001d2d4e5c882b5171d1396272832c84f309e4877481b903603025a5c01f0a9a0e041c18a0087a30f444a388458d8e25321e8c84507a10db61b68828878b313c71183c51c612d0e651843d1b1922d645a88bc8fcf237447488d50fce239a598c37307022cd245eccfb087a39da2f3c01f06e6179c20e475996ce06143ac4071917a3a740384b0986e61ffa570c50d0d9d2b4e2a285430a6e3542560c2c7060607da55acab511d52ab619b828a954f1a7c807856b0ecd144e28981c2951b007c84d8fc294970a845e0495992b212cc4ae4563964a158c67948ff851617cc188406980d2033a45dc8bb210e23fa51dc6c304b928664e6810893ef18a414290d71ea127ce78e802c920b01646c348bd857640245914897950a1b92425c607050120a647788bd112e241447b88291095277e72d842713be046a4d8c473072125fe10584d92061258e3668a0092c3082c490c1c91e922ab2486c5090b262b4a480cfaf1a8123f6365850706ee0a02469c03700822e8242aca5f143213a2411c0b7017600b2257c0b7017608247d48ff485f30be425747599ea62d9c29287589027322c42a47a182c22e1a3afc27511321a42074c84501d117de7e38f070bed042608484788dcb2c2420e46b783d207840e1440b88160e4234cc6ab02323adc07782da87830f041c84309858a0b1c18486fd03e5196619b82748c4f106469542758c4e248413a4627958209d22f3c3e1082516462e387b8894b156426488ed1172212446e88e90dca23aa0fad12103e9123e82688d30b8e2582243d1390d821b1c4b143e181963c621e0c59322fa07da18bc8e3113e0c5c48a436fa24203a21b4c2851ee90d2e6df88e2863f1a84409422d951a1d5a0fac92d118e349c4954163894a24dc22d887e81d344bc56a8fa10b8e22e44618317111d01f61b7862680db29b4734401d89d2297c0b088ac801f090c18f80e90482098c15d825b04ca0fb4007839100da00740f581e32126070c177890d0222043c247841d099e2c7c1f08b251eba058a00ec06d0482090c007839101d20fb418f825b04c6) (q (ReplayFast.packedGroup 6 0x16ec2db81cb060e2a6c250867b003e3e0c20e8dc10f061f9c3598ec88197061c00e825b1f2209942dd85b7003e04741168209011644a40f680cb141a23d43f340cb821e044410490d5205214bc19c818103921c1c33d80cb15bd08b608e80fd030e08b423c8f03046721d447185f111d508b608e801d04b63e4475890290dce04ea0fcc8ef128e450c476823f117104760c3801d04b63e4413283071536047425288e2832b081c42441879c421074748801d04b63e4400f818721aa17bc8228abb067203bc75886e704ca0e341bb838b048e0b340ca820902222e6411683e103e9065612d8f91208a3a4475886e71399061e12d8f911d223ac437382651536388408ec38d06ee0e2c7aa89cd1dfa091a074c8731a4e21aa042cb9f03f1015620e837908250076140811d053e061c00e80551d22065420e80e9010a0a1c403827504b62c6409dc3771399021604282330276372a074c187003a0a7c0ca841d1d22007c02a85a70b6e16ec3148abb054e0a1414380e9100d0a1e1408381050d0a9e31485310b9615fc11a83670ae10a1e0c3801d053e065420e8e9105020474107801f00aa0ce42d384a9228609941c5838d048e01441668757065e0aac8654281853e061c00e8e20832b045c08ec29f030e007412d8e911b8204740ca854d0b7613a43484195830e007408e808b0e2e0b241408187003a0a7c08e841d01163d8c38b805506923a44132825b0592007c2db8f4b1f8e3c6c8db83811d2237040288287058602b208ec25b053e061c00e8e911b82099485780ef0236004c08e851d0b764354274895b1632160c17c832111c1047616490af04b60a7c0c3801d1d22370402a808b0692007c2d3811d03d20a047e382a706d20654074c0e915a90a9e0b88339003e16dc314860512920c3454f86bb10ae22a4153892e861b169c25086070b86322c4a6430b8c62351208ec01d1d2203bc08d80131cb642bc12d8dc10672007c41f830b019e16dc314830d023a0be4190834b9d36379a190cd4b054a20ea186c4e10c0e104463842c980aa022c745829f030e0074748825b06720b2428d851d0b0a15342dd90d507221b3c58c841d22fa0d946e384e11b9d0b2602a808b1d160a7c0c3801d1d220d245cf801f0616022c1a48e910b6e43d4774801f1e36096c5cf8f4b236e0b22185cb250d9e453c15f90d48593022c74590af067216dc3148f1b047a31ec3038dce85870ebc348429f8b4e061c41488ef128e225427e87a90fa222e484388ec8503453c44b4055830e00742d3805510ea045c12d8281100e0dbc58c84e105f2331a140c8751052224c4718a830be101560c3801d01160154164846d0502156414f854d070e3b641238011002a2ba477e429f8ab207345228559039a0aac64742818b4e23bc44a8829128e200414f87a70f5215cc3a887d1048e22ec115828105862352140c829109a2c0c44d83211171015672d82c908da022c0a18187003a0154748904512263a4c8b04055850242bc72d801d0b4e23bc44a8829128e0a7c40085730f4e1ea412387930fa208ac11b910f1176018c29289a50ada183c7a986070e76088402a861085930b2408b8187003a169c13280e110ea20a447188931886461c2f842c9830e0074045816b173e42bc1648b25122613a412d830b04ea115a14fc29f10510b260c3801d011605ac8578b9f0b4e096c83590451052225414f857305920e4214fcf7711d90a0684d8e888443352c4fa82210e5a1bbc03d821197c61cea0fcc01f0e020e420cacde10872378a0c3c18703f200840ca826504220e0419c811716ca143c4c686908423269410883890a9a0e1c76c90ef048d084643a89a512b60e2c1c68247046e2d9420c801b1311062e6578db2830f07e40ca818b04b609940c383850421061e0ca829f031600841a5818704ca0c3412d89a5048e08cc2b1854d07ba0f1400f86fb092e0a0214fc187031600841a5823d053e0b54169869f22a50a7e813838314a9061e0c5802103f206545928875030e096c186828f051a03dc7ee80650b81062e010834b032a0a7c1f985930476409c0c5838514a9062e0c581371655164e0ca802106960fcc14f825b134a091c11985930ab23c0c4778451117e462c77082748b270a7c1f98021048e08cc0ca825b06720b3c2c9854d1219164e4d28563878a11421f9c245032a09f42cc8745053e00841a5801f04ca08f41f982d31bda0e0c02843f384fa16642c283f3050639321f9c01f164a0a4475880f70e56139a14fc021069607e40ca887507e6091412d8fc10ab2062c4778b2b117e0a7c13a43f3804226940c38247216608dc1c880110f79061e0108b25134a161413e85950b32061c77082751bc9061e147818705190c360108e9104b623bc18683f288a30e4420c8370869707e408b432f85520cba18fc473041a106418f418b9d22062c1a543f384ea22fa1a5c275117e23ba18fce1302d907e61aa808b08e608340ca8b25004205ac6f481f1173e07e4147831f0d3a0c3c13a808b1bd207c40b581f9164a0a3c0b6801f1d2223bc45f858504fa2a142cc82651c96013c899895a863f2c941aa89a501162dc43168473041a05b40f885931ec210642b1918b1c2506561a581951eca008418f86cb1d22096c106841901160d540f88fce8697096c0ca8f65099a0c7c25080210116) (ReplayFast.packedGroup 6 0x81c4cd436d955a1d6a1b5c1a702250da619e833f1c750d9e1508db486970e64515434997720a845e3432f978a0a845db431f986e0a8461042d984c60062153c0831fe907965f5845c832b065447540498092079445788b7096222ca13cc1f70ae2197212fc10f047d08861108907098623da110c4b7097223e210fcdab1cf907c61a582a9054d006601081f107d2007400c81fa83f314ec4c1857683e300640fd801d0b7e00640fd821f011600742dc801f03f2091c16c801f003a07c41f6841b082a1b3c2b084f31b9d07ee2c3863e83f3006400f822b047a08ec0318f890c7e0e4410f801d0ade42cc18f85b90b7a2a9c631836b1f4903a654c8e3d022900661c0838d04ca07e423b8471003203a412d837703f6045c119889483f7161c40c8c090c5e2a8408b875e838712dc25584c312b9006613281f908ee03a40e586ab0b0e206412d90471d3a3abc0c98c0922ba11c4235862f003e0e341bb838115a607ec1dd85bd07ae097c7d982210642006401781c31a9508862538d4b042239f45a68fe51c7d07ee23884930dca2bd42c140e987da03a20e1caf31d2a1cb437b82b11b4a312a074c01f0442161c0e1847101d213a20e1c5b7038503a6143822108e210742c3915d1032099407486e503d207bc06686b70aca1b2426f8493093d03a61108587003e165c07481c38cf6210a074c22108e229c412d858710320db413285a709be2c94242847107020a1c1c68587208211dc235862f01d243540da8e910d72159435d827881d3070c11981fb11d6462428280e90f4e1ea43c987d11176049c6478cf917523f942268eea864341141194293a1562a32024c3e50091029e053829280fb173403e430d89f6121a185c4dd1005092e349824a857b0cc415e429987761a32140c1ff1f7509fe02586a2800b0a64002422183f20fc400e4219947e408a0fcc01d07d2096c140801d043e11cc236808b0442087c0458473001e0a1c11580630716007420a85bf0d9e0eec13f815b1cb6277c10c88ef112a07e47798275113218c473e4219802a0864748427f84661d7c18542218b7e1b3c00785bd0286007c7ed820902223abc13f903103920a7c0c0805300324114110430b83f223ba00cc5b91b8a14bc11a801885b315241fa425f8eb214747a9421f803a106c1f4800f043e0eec2d3825e859308cc4d48e90858708cc4898e9084bf388412f8e5283f334b40fc8b4d06150ace21f8bb4853f3ee40e44287871a4582141c1ff08690a061f6801c843f00741f4801d0836003c00e85bf0b4e087c4779139071609e212fcc49228621b447682071a4d087e00e821f001e007c748825f022d0866007801f082a0e2c88a824704322b7c7498019069238da12fc0ef04b6097c48989030515097e00780ef0b7e1b3c19c825b082a0e3456f83490f3e006210fc21f0836007210fc00f003a169c1f6821f0466448424541f98c6238620b1c28f051a03dc7a540cb85ce4662042c38b0015007601080cb134a007400f8163010a11cc0fc90af003e11cc0fc811104b609940458f8d063e3abc3a28e4a83f308240fc8f6d01761dd211fc22b00c6097a042c265003a058c0658b25047e0a04857810f0222082400f8085039206147dc84310106014c0a18220810b099412d810f022208240d484df215e2c9400f808b22523d3c3958549010a091c0a8822b00c608b40f94281803e09940fc423f8412007c748823321aa03bc489811103061c1c116c3e10839058e14380cb164a0a7c74890d5003a096c82381830d4e2c641328579122603bc11685a702c6082c7f686ab02320b0c141416381fa137c757834b03920b640fd822b1c420ddc11f8f5f2272058c301848e82c7058c22e423f919e253411f8d2710c508fe4a685c7047e1afc826422d853e032c00e82b304ca096c4778b250b4e21d48a188ed045a1b0c1058b7710da08fc843822b0faa1d941648eaf1fda0a02164d027094206a43559131050713241418fdd165609f4123422d895208b462484bd15f50ace00e80cb164a0a7c74890d5030615e448980ef04b6099458c8fdd04fa0acc10581c90d560464595824705870b3446c841922290ace2548c4909be0aa47ad82a78556350a14fc233050f032c829428191de21d48a188ed05a61b0c115823f10d909e61c68247045622e4476823f109108ce11982ab05520ab46434233900e0ac41598c84845b23bc624914311da18c42eb40cb8042032a0fcc2091dfe3db482a8187810e0476041802c8197007406590130196007400f811d030e022c857816a830f032c8578187003e0074065811d04ca16ec2db85a703962a6c33d86771db245ec008800b03f21fe41e841f9803e18a41a4878305b243d411581f923b1047612d8f9104ca16ec1c3838906ea42bc1238eff039611e433d86771db208bc13c40cb803a16ec065820b163e207c6e186cb09b619cc20c88711b022a7c59b8265046a3f4443a904511c2238a065c01d04b609947c8818701960474104808b173e3c840f68ea9039212843f3411d84b609940c380cb023a03f400e8f91003e1aac1168281106a3abc16b8232850303f4250867b0cee1354140887515690a062dd85b70c523c0c4ea82d516ce15a42fb422d8016169c75880ef21aa431c5448dcf165619442f78c49228623b433d83c10ae6175a08ec01d1f22))) (q (q (ReplayFast.packedGroup 6 0x1e5448441db808e057c89a408f8f2e076c047844a844714ec29089ae840b14ec02c85988317024475f86f5044a28c405a831b21a504de758862a8147167c01185b080ab0cac31686890112019402a8e091be214f4051813721f9028e0328df10146310c09bc1bd1df5028e3328193014637ec53e85f11b39028e049897b1ff23f8202ac4db065618b402a8a0318be11e4344900b05760ddc051846303de120c185826681470cac0448137039a1c6415280a3195a062a051c29b1ff6136c1958055011218b480586891406317c35d86a508f204dc1bb8453039a1c64152838d0942081405180af102e030c183884881471c64032832b09b6199435b830b11c623b451080a3091616ac4c08222854b18b43d5832b0d121aac0de8aab1eb904de26d813685370cac31680550536019415d854f1e5208d4152429b80aa019431680891ff60cac80586830ca6136c14d854f0cae280c62f868909420c8447788ed10921b0c15290b304760e441698ea50dca030c183cc6d11d50b4e3d5832b0d123fec53e87c504cd0a9680582bb075e0dec123429b8d06195c19088e2811318b402a832b011220dc43a413b88060e42044c4db011204de09b84791e060a6c26a813a853718b43bd413780aa035636488328113015432084db18920ce4316806500aa0cac15d82a505363ba40448137015e02fc05b914309523adc25b82d300e62cac06a817f0186205c0f98e7703623732169c24707223e1436d840b102e36dc740413785363ba404482a50c5a019402a830702322e1c09b823504760a5416943079dd2022437383390c5a019419582bb1fa216541eb84a8811318b40328055002202ec0448247046a0b4e63187f31c2d0a6e152862d00ca0154195866503260a6c009802f0176099c53482d3060e3ac48a382f109aa16e4579834f1a821dc43b18322860f1c6478182550a4e3d4a169c0bb00ca0cac0288307153608ec8a382d285370cac847843b0bf60a6c75880fb1b8210bc1289027094e2cd221dc06500aa2de2152c06500aa3954152843b211e123c67042a580ca0cac70a862d09b6312405d82671a9a09241b79143054a21b447690c30bcf3e9c7a0443b80ca18b41958f830d562e1c5018b0c87af39ec1e683bf0bce10ec67783d720f9179e6378e6707af02dc0d681b90a962092111cda1185e2ef48c08d9a814736d46dd83cd1861019616c832b09b63fec805868900ca099c53e80a31f36146c1b987ff009e3fec26d8eb30e3203bc2f340cd8d12236475083d681470cac7fd900b00ca099c35b868914fa136c584406581463fec3d5832b0ce6146c3e286891dde06f405b80bb015e280c80580550576136c1b9838121e210ac20e8b0907f6030c12c80e11406294429986890942033411c806511de450c624894718d903362b48b4319ba088c3928ed7019a431421e8e60819b33f467f8cab06a633d2051c32b0d1206e40de80b701760aec1c083851fe90156195862d0d1201540de80b70176280c3d582bb07060e2c1bc90f101c2136c52a87190ced0156195862d0b860cac316868904ce29f48058ffb09b6028c35b805481470cac15d862d04ce19ec05184db1ff61a2453e841d019a3ea4853838b033e12a41218e528cf70cac31686891ff6099c53e900b09b6015233bc8eb11ba06544748a3311cd170e15d85c28ce702fc05d8ed88c231a042bd86108c673d74328868089b70cac26d86890c5b0cac00c4629a32a0bba308c8190d01181e01d90a5219117c62f8852c8bef2a042f8cff921a517be7988a95038917b668382a11ae1175e7a78dce8b9f063c4fd8ad703e50c261848a428b9b07348388fd486a70d0c1a94433886628720ebc7a903ae3e8a210c6bf0b5e416a0eac60f0c8e108483087910f261e743db81d51e65172e58f81168b8715ec415424f8b1e093a2dfc03d16f916f655f89a113b116e674385b921d2395a2ddc16b041a37f22dcc3cb079231da2dbc4cf20cd16960fb82c70d1502060408b9e8b3300d43a645978222043c10e802d1f723cea2cac4dd039515a62b491231cc5164e7868f0f20cd066e0ff80b10335118e2318478840b08144754583879630ea2bcc6c92016406c4154205840a21ba2b8c6910a0e3e0a2b5c093012236b22b4c5550abe36422b2c6811ede339a2b1cf570b49115622a856b0bda18b22b0c1a710710bfe17f81ea8abb110c50342a3930a110c151433b867635322a6c24302d515265798a4a8a6f15042ae452f8d961a0a287c2bb0a9e3ca2249c14f092513f633e86ce89931f743194495a1021f92054c4050152125437e44b1812646d20b7c54302dd129e10d806f0059129605483b4892b12541db449380a2392a079c0f30925127e1588bae892738dc881836c891f0ab42fd448d891a2a52243ce75078e392222ec4570562307222bca2918a911362268c6118fa0f2463c444d889a39741e58e84889b0f3c1e68e58877303e405484910771104e8388f78882314dc29e8d6e87e72f241508bba800b36bc7188dd91d02359473b858f00090fc66b582a11bbd0fa66e882a11aad0f966ec82a11ac90f7647f900287af1ab434143c18782080c42943c5936e19a40d4800c85470a8c61543c186de22021d7c6831bfe3ca21cccd01079a303a1c4cca5079a2ffa07fcb3501fd079622e84bd03c90dd65588b1286df) (ReplayFast.packedGroup 6 0x144e005859e8357002c0d544f98016166a27bc00b131513d6005883e89e7002c46d400d80160032263c00b0acd12be005868a891f002c2f14481801616d2213c00b09f1108e00584f687ef002c27a43c1801613ca1d3c00b09010e6e0058426872f002c1cd42fd80160bf202fc00b00bd08a6005822883ef002c0fb41f3801607ca1cac00b132108667128218870f016454543618016440c279435f80162b7c0118ed482c7058c7ba434780263b3a1a0c00b052a033c4da433983fa42fa19bc1ff10a1093600582090fd5078e34086550c65017602e8ccb0702334a02ec24d174a08ec0058c9b067a0b6466c8c87066e333402e855f03c6335c23f8c0515e60eec1e483bf04b233546678ca9131e1c9476b83db0a6e0d842118cd0866f09341bd8ba483c7078c126cc87049a335c16c8cd9135e334c79c8377199909361c58cd283c709145d241cf83ce235a0cbc3350b2104ae52c8d34813f155c24740858682024c36c400b895e002a031c1970bed002e03182410016027c095844312e1002e04f806304820cdc095800b098210fc4ce4063810a018c1158247071a002a080c5392029027e0958037010a018c19c89ed02020fdc4b5809f03c6279c4de82a1107a0e5c892864313810406095808513da0cdc0808073068e018c2ab80570672098c0e78a67079a22743218a8a839f1d840314101815e018c02b8037067a29940e780d304ae098c8648aa515fa2e2c392872d0e52024476891db0dee089405a81010499073e057825704c62a9457e81ce866f0b6419b4347810a16ca19bc0850256018c19b83f712d6027c02181e3138e279c4de89e904ce0ac42ab85e504920d1c4dc433782560cdc0578c69210216f41af812b015e16f401e8af3149e3d64520435f94ce2ca4580424d879a3c7c1268a310a5a434c26386bf0ffa1c543f1435d82de0e1c208430d87162c52157c48501cd0a3e5488f8284df0fe420a8ee482ff110445e4115861a3e6204cc17f09223cf47534033867e00ca046c5c704dd01ae7b78a50809b02941f083b4805b0e541df83c7005a31841c08c74805b00b401783c10a820eec1ca83bf090e01340258ce500d63c0439287491dae01145f48011087a394472a8507083a0ddc1fd8e4100b243141ae835f1b06111c2a8842f046e372415b86b080d70abc08a402d872a0efc026848707820eec04c8ce5051e163472a8507005a138423d87ad0e4a3b6c20e80c107f602341d3402d9caa3dfc5f4803f0382386479f87251dae070415d81b9035a141c09580b7083a0ddc1fd8e4100b243141ae835f1b06111c2a8806b085e12040168dc9056e03744e9428f871a395208ac2611c3102661ca83bf009a121c1dd81bd213606f4095811505a63952026c487070201341dd809919fa06f484d811a81330f04243838104260e541a0803f0f5a1c9421e8e79070a3bbc1b98bf71cc6016414786d1013209646d8428f81ba037c7a78ddb166a0a3a243c395077e0f0c72c83811cfd0f061ca83bf1aa20e046b34395878231ac2d38395090d0f061ca8e49079239c41dd83c1088633c21e0c04b037a14ec0de804b16ae0b4c7364395870239b213fc1e304fd068e2a081a2829b078c0a6436f8d960e5218dc6af0635022616e808881ef0dbc1e040a781ee029a1b4c34106d10bd628981c880e3082403842bd85ea0af2320cf810d3101b61ea806c843b087479142bf85760afa14fc2bb053d181e40488e28be33b7c86243ff982e2bcc61f43958caa45120ebc0af1e49066e26783251fe505e60638179072a066c38887850f360ffc34a87da8293075c0a445eb85da18fa140c0c5016205dc14045b1809e3af21fac58507e916ae7498531046a0a3a2cac08b2395153649686bf12610e8e2ca83a28a6f25dc24285270a9610c457b82fc896b09142a641a3878e024c87081a30b1a0f1c30384b50a6d05a612081688b2b3c543c04547878e33ba290ca3510dd01ae11580632156019c035881689873b844fd81bf09cd0ae615c8e03087237ca15cc43f086e37ba100c7690ee21dac76086f1040109de0de868883c702bc257896b03c609dc0b0800a84ef09dc257812b131e1c943a4826107ee018c19b833900960c8475e852105722abc2f58ac884ef078c13b86a5037a3d820f1c4af0256018c19c804b098606f44c787270dae078c121908f05de087c31785571e8d078e0f182770d4a1444031822b050d130e02584c30a77265c06044c3883609de130827685732af403182b915b109de26184af025610e44628af9015e12bc4b584c3037a0ac409586a50a8e010c1328f0104ee2892290c6ad0d4a259432c42b98572259a261c4af025602bc4b5806304ca263c3928ed709860eec20e83fb218a28241df83c916aa100c59e44c3825602bc579896a895f0e0400544a7a19a0952247ce8d1429118e478832b112509ee326827b203110ee07f842e830f007c257411d8412007c4569055030e3d0a04ec209003e071c0e58f43013a05fc022811c87af082400f832516b23db405d8eb485ef007c17b8faa86d703b41b5437f85422efa184c37f06110ebe2618aee86471c4c271431b8d3e0b1c1b6430b8b8620da183cf870e5a1bdc3928edb0076163404983a51f5a02d423d8b5c8013002403a870485a7056c0a88ee6854b151401a8a268537283c51e8a2b14de)) (q (ReplayFast.packedGroup 6 0x114e69a8e051c12310c0d18dfa886f3aec83143f780262ae20cbc3f90839000e001819683ab000c0ea408f8006023a15ec00305790fbe0018ffc87bb000c38d43d980061c721e1c00321090f06001871e8763000c370439f80061a6a1b1c0030f710d6e00187b4861b1b24308420180ae155c1004277837609da17bcd37054236e2179cb1d12f210fc67d42af829e056413f42a785d20db2152c3090ab10a361ec800a84970fbc15741db93fe0ddc77441c5899e061410581c482f7106426783b28273113c28481f6818303040a7815907ed000e17b813905b2000c0ed817b139e2c9c58d8441086e2c545028b11148e0a3439282a51e7e2b3c1258af0851b3b5c76d828d16160f0c1cf428d81e2386c1bb823f160a0a3453b417b83b6000c09c82d9087e0a9c5ba8b8913ca298417987251dae05ec1bb8b3e85e70a9479f8ae515fe092e0b081bb022d076e1ee8003087e2dd41c6899e8007000c58a8003061a076c1578a05148e1eb43928edb087a2c440058b0b23860964549400383b60c341258003055f012c0de82d31de1000e12581db061a0e340018377055d000e21c80030886002c50b40038a860b642218973145a28440bd83bf00050abe2218a0a8497076c1258439118a2d82125c443143d076e1868139139e076c22189ac83b704e416c89eb136610e44ee89e10a0e0abc4ed858d077e092c3c08edb0e5e1f0c0ed42af890a412c09c89c909da13ac24282af112226ac35a89bb113226fc1e082f30a12248a186c13905b20eec1f783d513d6273c4ed858d04961e0476d872f0f86110c4d68139087227744f089b303b704e416c89eb1aea272426081bf1386076c152896c851b13c4277836282730b64146830d164e2e041c5813917190c3616c838117010a3614682f786e60e0c1c0838516720bdc5bd428d86b60c341ad837907162ce401e828d0ed23b5c1ad838f071605ec4cc435b86b62c8401e83b1051a2d143b48ed702f6268c1c68b7a86b70d6c01e83b1051a04e4784876886b70d6c1eec987071a2c521adc35b135e291a1adc7251dae0d6c582837716290bde4cc835b0ef21cbc4d78a5a82730ec417b85431ce60b64277838d07ba2d6c5a489a70272110c21f8aeb145a2e2426080f1090a141c1ea8c5d0a96137c270845301990f762a18e73007a0f3414687691dae0d6c59683dd087e2cfa1eec4ed09d6121428383d512a90ec617b85431ce60ddc16c84f109da2dd45c08b51090a0f541e6840312a50bde01e843905b22dbc14687691dae0bdc599837716c10bde1ad817b16d20e3c4c942a7887e110c511429f807a0a3629f909682f713c4277817a84970efc1cf408d8b8e03142d485ad09d629e43118f9700621e8c79587551e82023439e8a8100ae421437980950495021e16c825304cd020e04380831f521dd2128cd2f079a34ea118cbcd15e62ec20fac28b14260a320a6ca2f0855047613091d4809b11cc02640538022006c153404d809a0d540458053138a472c09881871646082426784a1064a3edc0f581570fcd014e0458355009a106c26d82d90412050c08881bf034e144476e869d0832014c76c838306e61464299851b0a3a32e47a9849b0762053408e83a721ca07d4255894483eb07d46ca8bfb1ada3a146c48557046107d6243855317ea1f1c1028d86829b069c0dd8111021e08246f482f704ae07d208ec4db083601340df8edd12b5014e02681bf1dba06ec26d841b12b60b642dc404d8836136c16c8209003e014c05d80b71d6a094408781bd029a06942c9827f0c661a7465c8355023a411c1ee86731db214cc28d851d009a3d4c23480051b7e20c425588e884a3007c02980bb016e3ad42ca411d84b2014e10480531eda0472029c41b05b2099c1048111053e06a404584571db2429c28c865900a6190c2de40538286106c26d82d90412099c088829f0352022c12884571db214cc28c86590c0e2ddc073801f1f563ea4176805312b6388c1e38c190b322e5a303cbdf1a8e1f1c6be445784a2106c26d82d90412099c088808b16ee039c00f84570c0e3eac176895a8c0f16f40a781fb12b5094620d84db05b2099c14f81a901162ddc073866f0ce609440cf86068ce70444104801f1f563ea4121800d136119be104841b05b2099c14f81a902223b6428c86590a3a14cc853841b09b60b64104801f06aa17ac1238913029e16f47d4805312b6050c3378d690b322fe2337c6730cde23c41588c148ce702ac14e90528cb30d541d3429f82222ddc20d84db05b2099c07382091e920a7c32c86070fca3b6428d89208cb3020c10481c9173e3abc76e8b770836136c16c826701ce08e432a837300e1195622b895a8c9b22b40c0811c8c87053c12346338412007c0c380b7017600340d28ff48bc71afc82f402593960a840124537935e34420bfc17f117a10dc67a4227844e00d440a400b801614da2e7c00b13690bde00582f685a7002c16945bd80161a3a051c00b014516d600585ce8af3002c2bc45a580161692184c00b061116ce0058cbc8b2f002c2cb4561801615822cfc00b1c5103ce00580f285ff002c17f459b80163f5a0f5c00b03d50f1600583c48b23002c56040e9801603a213cc00b04f10bd600582f48acf002c46c455f8016277a036c00b00d9150600588de8a77002c76945398016205a10ec00b0439) (ReplayFast.packedGroup 6 0x92418c405b809e012c16c805a8373011c02782dd048e01640b18117046a060c80881b905b2153a0dcc017002a004429885ab0ff5058e0b182dd008e091c02c8235005208bc367895b04c6013c2a7825705ba012c00b801304b6044427487e5089a10740dc82cf0ac608640d685fa84b7045c7ca87e5083a101c0dc82d1093508be0b1826300b20b7402382470052013c025825b06aa045c7ca820b034e0c943f2822f080627ba117c7e505ba004c008822f08320e44067911905322b841ca425b86aa12a20b1c31500b200a4193832b022e0d54046c0fd011a058c815891b114a232c140885282c702340b1910b1151058e25b816302ee3df44228f7082c7213c461874b1239023644f892b125e3fc448a405985ba011c1238029009e012c0088237221e148c292856d011a244c6d4816304c6096c27b8b03096e113402c85fa84b7098c43a81111b52013c025801305fa22c42748cf700b2238c1db87e482c700a400882dd008e091c11b85250586414c014808d009e011c16e8011048e08dc02583050a4a244c0b18cf716da1c6412d84e1061f1f94581430585ba011c12380110096004c2538318811b0b740238247216600a4023804f01190bf61828874811b26c443a402985ba011c008808d0b0e091c11b861d05fa00a4366863c85fb0044023824706d208da0fcc57703f21eec6b68d6306a63462014c011011a0b740238587048e08dc18e838f0a4a244c40c830f05fa0cb4182819301ee00a217ec32505f90c3e0088047048e08dc29289130a32148c2e0910f0096004c1338ff716da0c3c0f486e4871f00440238247046e149429185190096004c1b485c109be13a40df891319ee3fda1b4c61d18bd02362c3862105ba023431e436184ae258219ec8d10513182445c408d85ba011c046824684d31314144408d863a1b342358b8305b211dc07b86c90d421a7435d82dd009e012c0098117032602347a98b67085e149c1348cf703be07bc7fb86e5090200a61ba8059031a23b445c8463005223aa046c117011a3e542788a5f036a0c6420390810bfe19aa046c11703260ddc16c822b15ea0dd419e86e506d21f940618e9d125624c44968851118e176418a808c867b101c073849b04ce0b3419280590ced0c7616e81fa860b044419642fd88ee045a17bc663072d0a4e233906e84471a9c4e8854105ad085e88a855e83731014242403b842e00d401d81b91d9a00da10bc1b9006e0e040dc8b9b007706e401b803100760e045db4213829e05640f94037806e27d45da8031183506e61c68241216106b602c82f682831aa47ef83050a9e0afa09ec361086103d686f82fc81ab3b8c2d1806c8143039c18c408f855618c4854408382c2188a02fc16109e611e200ec3ed0cfe00742c380d480b30b7415585d4808b11ac31f400b808a002c1dd84531ca5002e022800b179e0e141f68058808b01140478df100be002c5e782d9071e0dec7048d731c0e37e4041834f0aaa16343b887f10df202846ce825904ae375c6218de5063a4272050cdf100be0d3c3b586d70ed216343f8833d01420f6a041c045011e37c429f805f069e1db4112876b0dae1da476b833d00162f3c6fd80831dc60e3c1bd8d9d1c0e37e410b858f21a615543d880a18bf215da041c00b179e0fec2018df9218a3cba02fc0431a6901160058bcf1e22011402f82d91c11017e1a6800b179e169c1df83c921fa37ec70280a102f60a4a022c01f00162f3c1c2841d1be20b64704821321fa0efc1e480451bf6381420380a105260f8c0d681b90a72020c02f813d1d6e050407a851e8427002c5e783851ca5023e0058385179d01666f8843f1c09002e047821300b237c47048e530776002a02cc0590706381a109c265011f0b6402c8e07070643f4729405995ba0b6470482230ba6174433d83731bf20f046218d350062155402c833f0a6a084c4d790571fca081439280d101a63b5c537860f024e023c1b1858b0bc10f0633d83731bf2016419f82d91c122b7405782591a6a367401a89af20ae08142c7872504063b5c04a8a2b14de031c09383c08cf70b6433d8e0884470b6470482230cf737c472983bb21fa002e1df83c9001637ea111c3731bf2088c69a400b9c0a002c1f1851e88a70f9c1e983eb08a504e620c813886ff0dfc5d8467385720aac6a5449b8936099c337c1a7036607ca32ec3d3072109ce23382728cb3161c56640418086234a01fc041007e3cd21decc451e620ef2321c87505de150a319c84911da22e455988ea8c4703bc82146118c0a23c2303c6370d9d03e607c90ec8b7307dc18184228137026c40d42a5854a08ca2d6c66d13f116563cb8362898f085480e4397872e131c1c8459381162e7a2a9c64105dd0016740853d0009036606280d91ed23fba2a1c5530a860b6466445538aa632fa2a1cc8515e6150c2a9c3811989150e1dd8cbf148a25f41e683bf1806002c6604533a03e156201bc03d006e010c5c8451d85ca24d2278c50714a506360c688e289df049c86c430d803e0c32276c38507a107f60fe82e521b913ae2d685a90f6511d6176847503f513062179027039912ae3658fbe86330b6413341e583ca0c6224dc1b104fd125e04d82af0d55121e2218c90890b07dc32e85128183012c0608ef088d300d48b243ab8756125a22bcb9b17de2edc5fc81a317e9)))) (q (q (q (ReplayFast.packedGroup 6 0xaac0b140b9916209a466140b781ea04f2044c1ff0162022204dc7e1202e09b204cc0671dfd003e045800f04b202dc0f480991f2201340078067041202fc19281c71632137a04cc04d00ce02dc4758fb70412032c04c8949001e180c4a580bf01760cac04d84a109aa11b466f40b7809a082403380cb121e0264007801f138a24e46d480b7017202f4479860b03e6039c0c28753151e24fa05bc0670412003c05b8053030d02de03389c504120134065800f003e02ec05b860b1dea123c0c2850319bd02660338428801f013400780990656252a04cc04d0c1223aa007c04d11d6019c45682091f1e013406181cb09ba24ac03280cd20aa0aa414e800f148a0b6404c82e70515026665a8c2a801f026458382a3001e08ba066c05d056a110c69e40c3809a00a205ac0c303ae1ada02fc6ff0199001611c80b500be019c0258b87021e422c12c8a750009043e02f81bd0096019c8478dce816b017c0de81b100ce012c83785110d3e154a002c1bb037a09dc0028dbf017e088202fc10f0362019c025805f08f2125c03384190681017e1bb80bf022209dc02587a1037606f4238805f06ea2adc471405f80ce06940de81bb021e0444317863904ee02dc05f804b211e06c42e78471047204641c0854f02de18d431b87a10576437c5b5805f04f238b428982bf028220b40f2821f156e02d40fc4111a116003a087c04b0f4211ac232806704720422066cb9d17ce2fea05ac5550aae361a029c01f00a50236007826680e340b47da4067821e0444033814f00e206a453d80b502ba058404682090042099c10e80cd01f30f9c1c840cd80e204440878067029e01342b3801f045901c6033802100e202d40338161021e04440268209003e033411682ae819b3d240e482670302095428d85271f3603e46e7407180ce02d40ae81610412008481880bf0472099c038908106e60fe205ac0670306007c0d38209016a00347d480a50222043c1f081bb037e01341b982d9032d02d6033801f021e04440c183e102ba058404680b5014a0e4432e8ec5076902d61958067037e043c088818304c60bb411c801f07c206ec0ae82e702c201340c98143064a095c814841d0776115c6c29053063e00c403d86ed0da61bd439380b51a2a43cc2b5406780ce11dc033808d0bd502061d38081046d019e87280670c222544033c08b00ce02341234067819a019c75440cd811a0974123806784be054416c832b0632165c03380cc84bb0234123806504b742cc1c8408d8116090c1c589f1009a161c2b9800b109a36a40468ab300b5094e155834481ab0f5406a4033842a00ca117c2a91959010e02184688437086c2d54211878e0c1a0a9c153092503a633480e880e33abc03841d5895a07520f3c43303ed05e6259817883730aac1b340a989f202a20d0c04b05a5060e0ac856082db0db416785b882c70a5c1568c8280071e5c0014115897a3c9a073d02111d502262d785e280b30ab41558c96803b044400e80890679011e30488d0803b011c088801d00b2022416e80e70142182442440e785ba2164050c0c51566418c2b987a31e562fcc1234059802a0444044841b11d600a6304894a803b022447680178c12253a00ac2dd009600a400e8573047a00540888089228621d4254886d204e3fa400b83250306404413e82670492097451d919a802f171c19a801700b2021e477860912a10166172911a802f21dc443888510fa192435e85af0c1e0fba00ac017003a08f416e8117002a3ed47b9862521a9005601480fd109a023400a8315018a226c58181ff098a02c47a681a0802b00a400e8017002a01642b982dd0096004c16c83191fee3f7c293852f1fb218ca02cc2dd065a0c848294017803a08f401482dd008e013c025801300b2098c193811702de021c00b85270142130488980e709ce13a47de84190769039e0a184131b9e352c108837d08e616643e382f9120902862938cf709ce0edc1874017803a01640278047047a095c1938117010e16142bf857305ba005c48983f519ee0c4c2618f5d03ce352c7c682ab0c65021e16e8f73050a0b740999027002a021c16e8286810f0b740b6820d09d2175a02cc11700b2007411e802905ba012c00b80871f6a189418c825307e9021e426808d045e021c0ff889a811b230445c82e1119d021e062889b01623f1402dc91111da0b844a64059803a08f401482dd0096005c08b80870b0a3c6c581401d80b200741aa805b005212a200ec05b005212a402d816300b20b7402382470052013c0258017002a004408880a101ce13a400e826704b60232073c0a100b6058c0238029009e012c18c808d1fe61774236813b1dc50236088831701190286014805b02c60444270804f00960b6418c80e70d12329c32a405b82c6016c0888115014213840dc40a185ba00a402c816300b604540508047048e0b64135804b00263fdc29390d514063e92135c04b06320b640278017002a004412dc25319ee153c2d540a18266011c1238235009e012c00a80130022215436781b9206e0b6418c80a10fca153c8c789571fe506e6027804b05b2265418c411580b20d5402dc05b0112045a02dc163009e012c0dc805b01430b6424a831880b700a4023804b05ba091c1158163022e128408a8b770142016a08ad14310da031407b8c49022a1e8c795826b045f) (ReplayFast.packedGroup 6 0x136c47880db11d2111c0cd88dd0c920cc447686bf00a621bc09380b50b8a04bc20f81350b2a112a09ac0db11d204a4267860f1e2e23ba097c8ed09b623c435f84cf030a02d42e2884909322bd41c9869d0fd216dc3c3839f0c1e11c4477412981b623a4029886f109223b405a85c511d61b1c0888f9f07261e9c3d190770f261e144788a7306b2039408fc41f08923ef41e188dc81cb02d4476884911d621bc093820307f62034408878f0896184c14084eb0c65036e029886f088e2124476880d102211ec06d88eb0cee1b1c7cf8325025222e206dc0b507f611ec20d80ba816b239405a841911da212447581951172171c20a88e30b9234a4478846304ed02d647280db11de039447280b510de0b8c43a82dd1f961e9c3d187931e5604bc47385810be223b408f8848825f23b442490270456047e8d288b881cb239447780b5025e21bc4758fcb0f523ae43d18f2b0f4e1d444248203029201dc3d788ed023e1b0c40688110c9e239c1b288b909160cd406285c71c021f84136822b0492024407288d5142a18ac4ff865b0e6a3ac415d832514fe41d2072c3d90a020b0415e80e515cd04be20c88e4823f2a5c8618697099102d620c88eb00a6224c05a841511c502d647680b51091036e20c88ea80a7013402940bb91c6212447688e911ca1fbc3c287cd0176108447840bb909223a447688e311ca1fbc3c287a3149a23ac3c5870309b60b8444940b58b9222e204ec0c70fad014e08f816500a6098404e405382ca02bc033811f11d62124250805309aa23b447480db1f2e01cc3d38e8b026a1e4c17b88d480a705940338209023e014c475884911e21b040e084a100ce0db405d8187025e093403980b482cb047c0eb832b11e2019c21490e4823f23ac0ca884908ee11b447786c50a0a1e8c3d4879b1d72047c0aa860111e206ac0f68165094623a20d5c0af0fee06aa0b2c067041207b489883291f1d047e475847711de1b140ca85050f4e1e4c23688e70c1e019c104808b02ca466408f88d50896209c20f88e90dce414a17bc82711cd0b7e0ad855e84ef1b2416f802105d23f4c41586890cae128418e87e705be0bdc17480211056194c32b857905da156413b86ab1fed0bde16f802110560c741748a030b86294434484a10cae15e43648fd305ee1f9a16fc2d90615085e16f833880e304cc03841e183c2085a170c1ff05c102a627c80a887af0ba432c41ab8c5a06aa1e5c02104cd070e0e1847c84471a74111409d80ce02721e4c0051d11007e195801e8183001406041318a3604c213bc62d04ed0f0603383d68343019c0d043bd8c5a1eaa1bfc2d9033d0d8612c836086eb0eec1de42f78a663a42111c6a9044504e620d8138851f3b1c1bf417b89b205ea0eac28f05e5060e35e81d48263148c1ba40e784860bb40c184dd009a1b3c0c184d300ce473426e80e702620f9c63183d705ed0efe033816a876b10dc6ea43ab9a9e39648548e3e874f10bc64741a5a2860692116c00b04a608b214dc23705360e9a1cbc80520c50e564f18c42871f0c1469e40438c62150a020c451001a0e4201fc041008600fa02ac3c9192500b60168e82803f007c02a410f803e043a1bec01f13e50dd600f83aa86db007c4114369803e1592126c01f04990d9e00f83f486b7007c6af4353803e16ea1a2c01f0eed054e00f8152836f007c0db4279803e09e2189c01f06250d0600f84828667007c2944321803e15ea18ec01f08b10c6600f8faa8453007c1144307803e14c204cc09917aa0e045ed409981322eca132c093213a064c2c687690eda3b6c11283a512f611ec789409997b609945cb803d013211fc5ef409981320bf40108bcb06ee023c5eb426597b60e045ea830707022f541328bdf1766092c5ee83c915e502661c58bda80ab026402a414982923f2a0a0c33302810c5e2de8fdf0b3a13ca160c1250c2a0d6c2f482c0861f1c8450a43058702350217ec2fd1c320c14183c44300b90c1618282d9060d0c16132830f060a10fc71a430f860e092c719430798a6351471c82fd08fe3862182ce1905fb0e0471940bf89ba02fa004c0b1001102f602780bc85c302c480242d38d560d020b6c0ef02d90b462928235122506f603381bc85870ad42a142bf81ea157a0b1c1630a2d0aee09081230db90abe535805c855b382c5f242a3890e353214ec03d0fd90a6e008836a82fb23a40be88dc85330cb413a805c815302a4252429793de42ca082c879020a227a148d12b12a10a166b68c23079a353a140cd27086a232213ecd6d184e0f2c6a941e7889e12341d986b50a9607cc00d802303cd06ee0dd8b8684d7013c0dd42698d3a156a087c10f1d1e0a4212fc66d0bed09763f490331f2d095628e88e484a30b64622422f85361b7a116c2971a490886449886505ca22a210fc251182d074636385c70bb607448b1421d818e17147858fb0807f00fc64441f98bae373c07882f2835706ac29c868883cb074c3ea905a83af019c32640bf817e3f420e4c0671ea9071e07d8422837b0fdc1a041bb80ce3b0a0d8ca7500ce16c20d4c4db022e407c25541018aae04020d2c1170f96150a09ac13501cd060e0338b228303019c4e241638efa46d20a0c12507b904462e286c72069043e293828504a903d60ac820e81cf019c8e540c388da10ba05ec0ef2086019c08d4025804a)) (q (ReplayFast.packedGroup 6 0x25fc0b988a913f6032415b85cc81af253406b8951125e063c3308857119e171c062903d073a22a43e68f2b04da0924192831081af198436584cd064e1a12064c85703fe253435f88cf018a40f40018417126a1fa410e80d90192464c3c58785142a1c0c3e6873301ae416c75f8a3082e7215c4a68249119e3d043a38f2b0f121f343f4839d126a105c0014165871a05941c282a282cb02ac1c68165070a18c45bc4165871a02ac155863f11dd010e0218cfc82c70fe432f415d856a3392054c0a909f210542d0411d823a07120a4c3d51e6e10720a0c3d5080a050435a414783d20df20a0c4cd0839034e14f876d044a1dc437c87691da20f3429e843f053a28c454090d301a60672081c1030b7d04de20390de826b019c16f412f97ea363c73f87611ac904b6430885f10ba060c42d4129865609da093c1771231029637d81568047127c04c401b8036008c05282cb03e5047e09b8ee8822b302c2a38cfe81ff220400788a481cb095443d40db838a17ba063cdf51a72383423f8c46816b06cc1694069814a01a2059c09501570e340054095801602541c08bcc81370f1c2584095812a0b645e94095812a10fc5e840958156026c04a40ab869a169c56d8230812b0d3404a85428137092c005409588862f32016c00308e603040ae82d9033e0e0c1b9802d17de2e6c1e38bf8805b00b4060819f028602546328c7715a2089c135831e812b00b404a8e65040a35a204ac3c71cbe0814568407794da01b48e781f280a714940fc400380ea063426d889f00a6249c001892f00ee049c04a87990e1e07f40224095800624bc029892700ee01d40c6860f20c2107c04a91c509de24a204ac17100a6249c03b8003125e418420f892d024e01d40c684db113e0cdc307885109de24a4266818f158624541c9841906622494063874080ef21e403a80ab0319000e029892700ea11c41eb890b0c321b34463892d08ea21e403b84db0b6e24c42a6892909de191c001405380a624bc302804480a7014c03a4077812e01d6463892b016621e44288821103a24b42e380c5066a081c86183971a4e2acc1da87a30f5e01d403b8f2b1e821f842c78091016a025404d82fa816b0f641d88a1505761cd204dc0c5013502ce49685c710a203144958207103a20840a190c3072e349c55983b50f4614d479587551e821f842ab80570165026e0bb8173013502ce2c78091006201ec36a86e90dda3b443d8818b04f6093a055c419009a11cc10686e30176025c302892e813b0b64055409788e20b6404b809d015734841908b72813b11c404b8475022e1b3402282f302fe0e0c304841f021a18ec31f88ab110e24f430682dd13f9025e23885870c7e161c0298475022e29fc04b84710d9a011416e809d09ce0a6431d860d0c1221644558887127a02c44fe841f18163e0c1ef8fbc813b161c0298475022e29fc04b847105b21b3402282770c3613345b982611c5e10ac66e82a1013a0c9c2d2409d83b202ac605409788ea0b6444f8045021621440ff881d104211c408b887900a6249c0938cff143624b42c38cfd0a6a174c2e88419124a031c1eb890b0afa085c30c8141028e1c24386836302ea1d3c3c282c10b163f8a029c61f08e21b342c3863a808b21240298893016a23b404e88eb0976097402280db077603942c6809707ce0fac1c08c731f5a359204bc0b5109223b40298893013a23ac25d825d01ca163406d83bb008a23c41c985c503fe031c363840105b220344088097015e0fe451b84d10aaa14d447487310c9610940594097816a212447680531126027404b40e580a6224c04e88eb109223b414180b481b702743e980b4808b02d442488ed00a6224c04e88eb097609741c981ff0d8e3e643d185c5018e100406d88e713ae23a4072811f00890396029889311ce275c47484bb109223b405a81ff0d8e3e643d1875504ba0e4c138842f19663ef446e404580a6224c04e88eb0976212447681ff0d8e3e643d3879301b6239c09688d5008a0bac09740db808a0274475884911da02d40298893097607fc36385c5018e10041ab846f21c9011633280b5109223b40298893013a23ac25d825d072621bc53f811705324394022841f1f7a23a427189d7150e11ac473404580a629fc872884911da02d4449809d11d612ec0ff86c71f32031c2c387a70f1a17142008357088a0d3406d88e708d60114120839081b7212447680b500a6224c04e88eb097607fc3638f99018e1e9c3c985c508020d64072409d816a0fec16c809d11e2106c1b780ba813b2124029889303fe02d4476841b11c602c404e4097818e23ac36384bb18d9014e42488ed016a04a44758111072604d483b88f1025e04a4475884900a621bc10188ed016a17140888393026a41dc47884b9030a11ec3638f9f0f461e1453983570f4a1f643d780db11ce031c40688110b0e11ac671807f01fe474446a81df03de0d041ec80970292237432483c30c2a185c08a831515360bd40d88390822b1b1c08a86750fea16a40b14149864a472209ac05310de04a447580b5109223b43638f9f0f461e1453983570f36036c47388e9094604d42c3846b0c3e03fc8e8863b083e05f41928e96826b02d41fd80bb025e3fec478412f8e4623ba094c0db11ce02d41fd812f017609cc094412f81b6239c26782930253136c82940db8252) (ReplayFast.packedGroup 6 0x11340368761054230a2036c28501b2160c6a9406182de0114030806d069e1dc437c80a11826080461240a18a5a10fc68c406d9a26353c6a9825f18350186579803d0542365c39f8c34803b0e0400e403d8a8a3a5200ec017064a00547ca8045003a00f475882b8807b06b421f80e4803b005c00a8f95003a423c3398044805302846244017808a005c74880ef1682005c014823d050d00a600b80451d22091c16880bd01de005416c854f00520b2487c801104cd00a600b80451d2202f416c854f048e0b44077823f04ce06ec008c0110026043c11b4017807a08e400a8017003209dc1de8a1905dd005e1c08021007a001411c824304820b7400a804501fa018400b804504ce00dc2838047049200a4082806d108101e6010804500f218146334079871e30646a383cd0c0a2272030c037008a0084030809905fa203c628860518ce02ea030c045002e008401b82dd00f20cf402282670492064c082806101fe40fc290406184ce09247a087470eca1d0c385810504060184014820b16ee119420d84191e9224dc49e8917101214ac49940799082211c757802104ce092416e80450b8e01b4429820b16ee0d847a485a3062e106c22e8465025901b68c490750296116c0e88125024601e418790fb1a1100f608b8015802a05841434015847a02e401e825702c2056c1c080671cb60d1c23b846d08e60b640af8143008a01b40648015082a033c27a83b90ce5005620e8407073600540b982510cca256a064c3f90fca01d2036c15f070202e401e825702c2056c0338e5b08e60b640a88143018e03a427480c90cca01b2074c0671cb60d1c2398415026a033c27a80d5035e340a06ac32709a232da064c4e9002a138433c8ebd036d031e0a483d500ed01b601b80c9077601b483640b982b6019c72d834702a2068413f8415019d00f60b0815b0702019c1a3847708da11cc0af81510286011411e8e9101860b645348267008a031c01e81f10d1202e410c80e902623fda01ec0d508ba0aa4155838f013234fc6a3803d1831031e5348045012a031c0b180d508ba042c1ff4163808a07c43448163017203a4840410b821634bc69d803d1a65042e579810a82e700dc12880c882e32bcc088d179151501b620e814900d903265348095019204443ef8df4807b00f43ef40c98192025201ec7710df200f41324169975a0ad45dd413985560b0a093ce8318ea39fc736853d0b59035e13b83150d920e841938045024e035a08ac3bb12a20a444a189350d7e079204bc8a7115622844518097084104162f39062801b00341b840e99fe609ba072cea30372347a02cc059058634ea05dc89d071d0096012804480d3103c03440b7991e0ac415740b18466011204bc1d30fa9006e44688890033006400d80970a0e172a04bc0970036006426684d7083200b6016854b091a084a04bc01b0032142c26d8097009e1064074801909ae006c04b8f9b0a320e141c182470a0e142c1aa8080812f006c00c8507099a142c26b84db068e045c04583191e4237a42138015218d006e00d83830ae2006420c84cd0a161b2c05b401b8032141c00d863f0162136c0d284190032133426b809702e6150c254822101ca05e44a140978162136c0d284190032133426b80970a8612a411080e502f20114172887e812f136c53f401b88320064266850b0d9602ec00c84d702d209840828373012e10640588507099a142c26d82ef166a04540a08139091a006c1d9411585b229fc08a41698032141c070c0e10089041600c84d70005025e00c84d709b6025a058c10502d20064082838501621334365853b0ae1041600c850702d6142c7db86cb01620c2408240b18032050405885070a1605c40ba816b02ce098412b815282eb05c400c86af0a0e0dec8128019099a142c2b88427085a106486f417180320e1428380b109ae142c0b38133064e07d4082c157008902ee05b857081630064285850701620e142668fb705b2135c365900b054a106405d40b18032141c25a82d90d96143c7b580190a0e0b6436581d50d0500660588689003202c613180b10472041469086530ca205c4199806a82e311c4082c0b10d963d840d482ef020a14440ef8f6f0d02298c16d8657038e05fa082c6cb07020ddc1c5854f06d102c67b2817109da0c340ba86cb016204140b8902710e905d626d8116820b106c0b886cb09b6041420c80ab07a20dbc1ba4105820a150c0f184ed057105c60b8830d0d963d8426d811714fe190a0b9c86911dd05c6365817103be14441c58381046a1b2c2a7834482e31b2c7b782d70d020dbc32986510446451c11a8367068a153c1c0817e822303241a78d2f021708146f540d9850a0f3c39b40c98ee21db439782250192434c70689af1a75032629b8d9e81631a0452e8690810f021c044894910ae253405880c911523f3483b893507260442064c94d011225243638045019205c40c78acb01af042c7bd40c981622534044894910ae3d141d48393126a12ec12e40b18112252442b894d00ea0ef445485c9119d0226064891f129a215c20d892f01ae22a40448951099a02c40228acb098a042c06c8f65022d0366606826100b9035e42b804d110a080c4a6841b09b6254449780c9123e233c1ce8ef90f9e02bc3ec8b77062a0eba064c0d70d0e035c0c78661099612741c982f112a2))) (q (q (ReplayFast.packedGroup 6 0x401c80231a1d01761308257008608e4022815700ba083c000806305d202740e6802f14fe324a031c0010072104403286651ad204bc6488c211a2e0f3c031406585de0b1c19686cf0eba0c0c2d981f7081a10745628219025d017620d80011ad204bc6488c21079e219a02ac0011acd010e745804502ae07340008cdc807b0dcc20e8aa907f60d2a019c0f909d1008e0008bb7000210446858d671ad232446aa8d251a2e0cfc2f280df0b1e024426340218002015464b401789ce0064270400981020a6a000c017002a0024022800104a5005e00080090049004e00c82691f7d002602282b10472090c00080a10012098401182fd0ec217b2004c0450042090c0048013002a02844fa8239007a1cb43b780210a8a011400080a1065e0c7c8938017079a3bdc3b08d92802f0004050832f0fbe449a009c001056a076465882a108fe3002004c045000200241c082611b7d00260228243047200040048013002a36fa009c2430472002400a804f0042011400080131f2a005c01981b300860194837805c80cb090c11c8009002a013c02282ef00ca144434f864080cb008402ec001063e0f9403a83cf2219010e00481b31f2a013c20a81bc80670dac00a82430226156c07586a716e618a200bc01500420cac0358f6f15320d6c1774013848608e4004800100ce005c67b83271e5a090c11c8017064e000467b800900ce0564027804500260dcc01980358832157a019c0010142012420e834907e219c41f44013848608e400940178012019c0a7815903620054050832d0032005c00f83e71f3620bc28d8076802f0024033832d003205640d88015008a00042cf81e90826004c17c83e4802700240ac804f00ce157c1fd801500420f4c0938021008a000405082a100262f1c1f98b9303462f0a009c0350042000400b8ddd186e068c6e94009808a000415a80a115c62a8c1508761193100060008261001200060008013006602f40704033808a000404182b1056a0172004c001017a002412b8013047200040228021014200e401e8065056a1c942a2804319560dcc2fe858f194600cc67540438706028401c82b506e6010c67e4065856a33fa021c73918ce155464f402f865a41c410c4013808a000405e813880130e04000c0450002010c00481cd05623aaa004c065037600bc009800901de0f241218045004200041e5854f021e154415880a1013201e417e40658002011402182b12019010e0008015008a0ac4066400980020182003c47906ca0eb44e64001800200248899029002a001c12180a1064a045c008c21308160782004c00705ce000400a81171f2a0c947588dce800f000412b8261000e08f42608015008a004481482f105b200245799167079a13fa008c007047a000426080ef047a028413089f5002a011416c816f1d2a1cb43b7801100e20bc40049167053e13fa008c0150086045a003c001002a02841238f8905a208dc00081bb04c2005402282d90a9e02841238f8907220b4400380ef059a0b3c0088b4f0936045c7c6806505e20c9c10d80090d9e13e41bf8af280cb028416c8969065a31ec3f984f7019100261558008808706fc6e740078b0e001a004cd9b1bee202c61f4007811a0006130800104860004003823900420114004816f15e6010c3b087c7020e0e62021c2b507110026050816908fe2d4a003c001008a001c121815d0ec208e415a8c9c800f028415a8ba680030b6400080b107162bcc0048377000e110c2a1400988862612003c0a115e600fc221843f073210e40478ce9112233b2000c2d90272028401f816f1e021cb4377806502d602e48b581fb07fa01ec0008d7f047a001c442804300120e52003c0a102d645ac43c816f007e04e4780872d0dde01ec00387251db6153c1c882470ade0bcc7c183d5228e43d423d8589074a3912032c38b0272028401f80bb019e0ddc065846500c9032e050803f02de3a5439686ef083a032c1fd8deb0f9237d2067c0a1007e02ec0b78e950e4e1b5c39686ef0e4a3b5c1bb841b0196150c6fb8c3f1bd625f46fa843d042208ba065c0a1007e032c0678ce5011e336a067c8fb0aba3904721844101f617d431883ab0cce084471d40cb980e23ec62b40bb814202545f4808f06ee2f8205cc0a1055902c65ca847f12dd02861208073014202ca057c397189102861558044811b005431f4065804a10bc2b8405781f2107200fc1dd03d2167c7a1400f801e01143028856801f022c0c08047001e011400f805705ba028202bc207018a171c83183b5156604141cb8d270f4e1e8c29a80310ea23cac3f0855700ae01ec37486f11da23b043e08a31142a15dc30191111279007e0628065003e0cac1da8105015e092404640a18116082403380cb03921c5c1e081eb0049011e02280a10032011a050c8cb01420c5405888cf21ce0cac1938045111e3ffc46140b1867a232c42388cd0d8e028418a82d902520c9c44788c302ee316406b807481430a244688277008a1814467406d801600542a14061808a388400a80b080bf01142ac81cd016d007613b86c9064e12ba00bce6b1aca31cc1d18e80802b0ddc00a81170702005414a86ab002e007411c8243064a069c0c9838d04c63e5412b826100be03bc8148eed05d20b144e6866f0832033a02fc037008a01841a4805f0a920aca030c04500c2) (ReplayFast.packedGroup 6 0x31ec20481db027a04ac043400786e600241308005000e006e023800b801600367f480292285001e000814302d60efc0d884110256001c250802e801300140048015001900260028045048e13ec00483910836189c859896916e20c9408b800100350026000800504c2095c123841908360024095800b09523fa404481148037051443c80010256016444585af0035002620d841901c6164c6f483bf041a0d4c1aa8009015a0cb42da8514802f00041d38024802700140fd40118002036413e400f800229a410f83770002025469883871a5d0036000802508ca10bc1c08c8e800f00cc0008bb9184635ac3df8d56800b09040038005070201140078239002a0034008801308d6000413083a70ab1004e1bb82ef08f2098412c865a8023005423285070832143408e859b0d21003e003800500260112003c0010022003c0228005002a00341bb8239000e0eec20d80170c5e11ac1d3802b1545005e00a82ef021211e44e681db09a63ac419281ca800f0ddc00a8017003e107420280150a9e001c31b86351c5a08a413c80a309be1a42003c2ef021211e4003813f00fa0c1a00fc20b0a0e106406d400f800201140068005001e005405f801104720d740268607077608240a18377082a007c5ac835e803f000457181111961003e002815508ee003400a801100a208e4000804d028610746e5824d080e3074007892c80230e04002c00d00220014130804504b215646e08b7e8023004411c801f006e29a41dd802d069e00046b38bb70402342a00fc001002208e4010862f003e107409d8037183a359c68581011a99007e0108239003e00441c8800d04161b3420c906f0b6e079c01183c51821008e02280178002307400b810710f100860008239003e0044006802100aa1aac011817b0005008e1778055052a082c011902f023d008e02984508043000420e813b183a01d200fc011001a0114033804d0412059c7db81d7083a04cc09d815305fe055a008c3730022003402280e706a2105400f8b87016a36fa00fc001002203e40068aed008a039c11c841b003e01fc32e80a519b9007e07b82ef06e6000415b865d01f2295c6108d671ad22edc6858d5522da35946ad803122f2285410a830f0aea0cfc375809f01261cd406885d10ba6183c377877f0dba242404d8121167500461b9801f047200340088021083a0fec01d8023009e06c43558f9b02322dcc28d80dd01d600d40da8f9500ee09dc5294035800201ac57a81c3076e2ee46868d6d184635748bc82150109008e022800119ba10ec0ab4021801a007c11c80110416106408680208023000417782b7004610741fd801080470bbc598820b08320086010804f05a5008600081c5029a337200fc00d008a019c01c83730002019c026814319ba10ec551803d15c5004668585f11aa90036008800d0472007c0008015070200fc5348a7f174231fc64a8c8904020d3c0108c8d051a323a00fc045001a0044009c261002a0e042ac80c3016d004600680150472004400b801314fd005e0008a6900722e8463f8c97192a2ff46448201053d004e00680150022004c173805e8027003400a801304e2095c008801f002e29fa00fc00100722e8464b8bfd1912034c6404017802600340618011000200546474013808a00340088257002a00e40008d0f196207642308013053e19943b4832d1da22b1a009c00100ae343a008c381001b008c00680c10096106c20a82be801b008c0088013003e006407a8017022e03bc18d839105ce400c0e6852508be0f2c053800d0425007e0118117002e008c077831b00260e440ac82ed05ce400c0e690290a4a149c2f9845f0eba01048be86cf03ed005e0088dbf0089004e00080110046013c0d883050026045c08d814f02b203b400b80190091005e02781bb04ea472419140138046013c0dd8011008a1a24000830504ea47246108b170432066420d8419012e227a008c0230026004408b82e7064e40a2008c023022e007c0118013003203d401a801103d20e6c02180d5002d010e0008489067500d60008023006a03b41a3801f00260c9c0c8833b003212440644035803e004c00c80230086084a00fc023022e008c0d88013003203d40a78035003e01261f380c7105d00d611c80130046013c0d88373006a006407a811b07360004011841100260064332804503c204dc1fd841505f230e46b689f91ab900d620981891f16051a009c0230026045a016c0011a99004e196802302b20b9c00980ef12260734180831b0a4a084c22f80bd07220036205800c80270bb4196802304ae08e44fd803500261b3c27182e70086084c0008391005a0fe405484551a9500b6024812e8027008c20d8419005a00040098a9500073074001403580460cb412b89fb02b208e401a821909c604ba01ac04f0069015e65881d908c20f3489d405580020a8a011c00100460a8a021c391081601a40cb402381c2010c11c804504c2095c02e8023041e0004208837307ce015c0ab80630c5e0ba471781cd003a13942038a430bbe01546b48d0b1a2e35842b4858f042a0d0c3d9406380020dcc0ab805707f60f9c20884fd09d2199419386790b4a05046b48c2113f2356a011c5090832142c01182e91c5e055c15390df01e5008e28584190a120f9c1b98019065a0bbc01185b30b22445488f8ed88047)) (q (ReplayFast.packedGroup 4 0x161c023801104c20e0c16c800d0016045a000c045008e000c11e8011002a09841c182d902de003c0a183bf0002001400c8327000e03c400440078286161c1c1857300e20a2c426805b0ee60a3c07285c7170a0de444d84bf02e100160018383001e08f40088015173e0efc2c2857f04ae0cb418984c10011000605980070002009c002401180060e0c1c58054801f090c001c2d900050006000821e8013000419d4007800234ba002c0011a09000e002806100060e34002863f04c2000c00280ab00e6022c43a8047001200640b28385000e002e0df841b002212a2003c23b0c8a001a004d143018a02bc7f44007865a073c16a86a70ab5000e0038005000600540048c5f0d5e188400e802480130014003866504c2095c00180150072002c00c804700120032005c0011a76344460b858f070245fc69740098702002a001c007000a006431f801b00020014003832704c2091c00483911f12096c2b7829712d21d9c2018002801305ac0278045037608b2003c005000e00241c0846b002a005a004c013000f000412b8261008a00140048007070229a4023800b001a34440368c17001e087c69780910205002e00a846d002d001e0048005008e002c000800504ae001c1238391216601bc00486cf02d60efc5cf832d026627442ad8e6f02da) (ReplayFast.packedGroup 0 0x209140014001801e018400880fd001e00040368003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26903 : (runProg 6 (evenMask 217) (s26903,get4 s26903 0) p26903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h32 h42 h44 h58 h82 h84 h86 h88 h90 h100 h104 h106 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4080 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z6128,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),Z6888,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z7673 u44 44),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z5008 u32 32) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1260,Z6270,Z1260,Z1260⟩,⟨Z2318,(R Z7038 u82 82),Z2318,Z2318⟩,⟨(R Z3224 u122 122),(R Z7844 u44 44),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u42 Z466 42),(R Z5577 u90 90),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1479,Z6526,Z1479,Z1479⟩,⟨(R Z2477 u44 44),Z7170,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3397⟩,⟨⟨(R u79 Z646 79),Z5978,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6683 u44 44),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u100 Z2687 100),(R Z7357 u44 44),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4519 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z6152 u44 44),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u42 Z2084 42),(R (R Z6912 u44 44) u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3051 127),Z7701,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5140 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u58 Z1297 58),(R Z6330 u44 44),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2348,Z7062,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5662 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1522 u22 22) u32 32),Z6559,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u113 Z2529 113),(R Z7218 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨Z696,Z6018,Z696,Z696⟩,⟨Z1893,(R Z6731 u82 82),Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z7432,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4740 u32 32) u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z6190 u82 82),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u58 (R u42 Z2155 42) 58),Z6974,(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨Z3122,Z7738,Z3122,Z3122⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z5432 u32 32) u87 87) u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1364,(R Z6432 u44 44),Z1364,Z1364⟩,⟨Z2364,Z7110,Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨Z562,(R (R (R Z5744 u32 32) u96 96) u120 120),Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6588,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z7243 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3538⟩,⟨⟨Z717,Z6054,Z717,Z717⟩,⟨Z1931,Z6808,Z1931,Z1931⟩,⟨(R Z2800 u120 120),Z7584,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4875 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z6219 u82 82),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2240,Z6998,Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R Z7782 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5531 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R Z6476 u44 44),Z1398,Z1398⟩,⟨(R Z2396 u106 106),(R Z7132 u44 44),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3327⟩,⟨⟨Z607,(R Z5870 u120 120),Z607,Z607⟩,⟨(R Z1789 u36 36),(R Z6655 u44 44),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3602⟩,⟨⟨(R u79 Z744 79),(R Z6083 u44 44),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1958,Z6839,Z1958,Z1958⟩,⟨(R u58 (R u49 Z2917 49) 58),Z7633,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),Z6134,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2009 104),Z6893,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u58 (R u42 Z2984 42) 58),(R Z7680 u44 44),(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z5052,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1280,Z6282,Z1280,Z1280⟩,⟨Z2328,(R Z7043 u82 82),Z2328,Z2328⟩,(R Z3228 u122 122)⟩,⟨⟨Z476,Z5589,Z476,Z476⟩,⟨Z1492,Z6538,Z1492,Z1492⟩,⟨(R u104 Z2494 104),(R Z7179 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3432⟩,⟨⟨(R u79 Z657 79),Z5992,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1859 100),Z6695,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2700,Z7368,Z2700,Z2700⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4532 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z889 u22 22),Z6160,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2128,Z6919,Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7710,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5146 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u58 Z1301 58),Z6344,(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2352,Z7071,Z2352,Z2352⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5720 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1536,Z6564,Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z7224 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3491⟩,⟨⟨Z704,Z6024,Z704,Z704⟩,⟨Z1899,Z6742,Z1899,Z1899⟩,⟨Z2755,(R Z7448 u44 44),Z2755,Z2755⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z6196 u82 82),Z1023,Z1023⟩,⟨Z2203,Z6980,Z2203,Z2203⟩,⟨(R u63 Z3128 63),Z7745,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5456 u32 32) u87 87) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,Z6450,Z1376,Z1376⟩,⟨Z2368,Z7116,Z2368,Z2368⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z590 u44 44),(R (R Z5748 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6595,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),(R Z7249 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩,⟨⟨Z721,Z6059,Z721,Z721⟩,⟨Z1941,Z6816,Z1941,Z1941⟩,⟨(R u63 Z2826 63),Z7594,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4919,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R Z6228 u82 82),Z1141,Z1141⟩,⟨Z2275,Z7012,Z2275,Z2275⟩,⟨Z3185,Z7804,Z3185,Z3185⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1429 84),Z6486,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2400 u106 106),Z7139,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3351⟩,⟨⟨Z614,(R Z5935 u44 44),Z614,Z614⟩,⟨(R u100 Z1798 100),Z6663,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2633 113),(R (R Z7285 u44 44) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u79 Z748 79),Z6094,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1962 104),Z6845,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2930 49),Z7641,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z6139,Z811,Z811⟩,⟨Z2019,Z6899,Z2019,Z2019⟩,⟨(R u63 Z3025 63),Z7689,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z5103 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),Z6310,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,(R (R Z7048 u44 44) u82 82),Z2339,Z2339⟩,(R u63 Z3235 63)⟩,⟨⟨Z496,(R (R (R Z5605 u32 32) u96 96) u120 120),Z496,Z496⟩,⟨Z1497,Z6547,Z1497,Z1497⟩,⟨Z2503,(R Z7190 u82 82),Z2503,Z2503⟩,Z3451⟩,⟨⟨Z669,Z6000,Z669,Z669⟩,⟨(R u100 Z1868 100),(R Z6714 u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2719 49),(R Z7389 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4540 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z6170 u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),Z6959,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z3086 58),(R Z7723 u44 44),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z262,Z5164,Z262,Z262⟩,⟨(R u58 Z1306 58),Z6408,(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2356,Z7097,Z2356,Z2356⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z5724 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6578,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7229 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨Z708,(R Z6034 u82 82),Z708,Z708⟩,⟨Z1918,(R Z6752 u82 82),Z1918,Z1918⟩,⟨(R Z2775 u22 22),(R Z7480 u44 44),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3765⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4850 u32 32) u72 72) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1057 86),(R Z6204 u82 82),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2218,Z6988,Z2218,Z2218⟩,⟨(R u127 Z3151 127),Z7756,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z354,(R (R (R Z5463 u32 32) u87 87) u96 96),Z354,Z354⟩,⟨Z1387,Z6456,Z1387,Z1387⟩,⟨Z2382,Z7122,Z2382,Z2382⟩,Z3317⟩,⟨⟨Z595,(R (R Z5752 u32 32) u96 96),Z595,Z595⟩,⟨(R u100 Z1751 100),(R Z6611 u44 44),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2594,(R Z7254 u82 82),Z2594,Z2594⟩,Z3575⟩,⟨⟨(R u15 Z728 15),Z6064,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1945 u40 40),Z6825,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2860,Z7601,Z2860,Z2860⟩,Z3829⟩⟩,⟨⟨⟨Z139,(R Z4975 u90 90),Z139,Z139⟩,⟨Z1235,Z6248,Z1235,Z1235⟩,⟨(R u100 Z2285 100),Z7023,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u58 Z3196 58),Z7812,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6495,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7149,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3359⟩,⟨⟨Z618,Z5958,Z618,Z618⟩,⟨Z1817,Z6668,Z1817,Z1817⟩,⟨Z2645,Z7321,Z2645,Z2645⟩,Z3641⟩,⟨⟨(R u79 Z752 79),Z6106,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1966 104),(R Z6869 u44 44),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2955 113),(R Z7647 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4470 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6148,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6906 u82 82),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3037 63),Z7694,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z5114 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1293,Z6316,Z1293,Z1293⟩,⟨Z2343,Z7055,Z2343,Z2343⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5658 u32 32) u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1507,Z6554,Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z7198 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩,⟨⟨Z691,(R Z6011 u44 44),Z691,Z691⟩,⟨Z1879,Z6721,Z1879,Z1879⟩,⟨(R u113 Z2733 113),(R Z7418 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4550 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z6182 u82 82),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z6967,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨Z3117,Z7730,Z3117,Z3117⟩⟩,⟨⟨Z282,(R (R (R (R Z5420 u32 32) u87 87) u90 90) u96 96),Z282,Z282⟩,⟨Z1343,Z6416,Z1343,Z1343⟩,⟨(R u42 Z2360 42),Z7104,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5739 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6583 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z7235 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨Z712,Z6042,Z712,Z712⟩,⟨Z1923,(R Z6760 u82 82),Z1923,Z1923⟩,⟨(R u86 Z2789 86),Z7574,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z6214 u44 44) u82 82),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2235,Z6993,Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z7763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5517 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z6470,Z1392,Z1392⟩,⟨Z2389,Z7126,Z2389,Z2389⟩,Z3321⟩,⟨⟨Z603,Z5813,Z603,Z603⟩,⟨Z1782,Z6622,Z1782,Z1782⟩,⟨(R u49 Z2607 49),(R Z7266 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3593⟩,⟨⟨(R u15 Z737 15),Z6070,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1954 104),Z6831,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7623 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5003 u32 32) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1247,Z6256,Z1247,Z1247⟩,⟨(R Z2291 u106 106),Z7031,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3213,(R Z7834 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z450 65),(R Z5558 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6510,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7160,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3380⟩,⟨⟨(R u15 Z622 15),(R Z5964 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6678 u44 44),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7344,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3651⟩,⟨⟨(R u79 Z757 79),Z6118,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1975,(R Z6876 u44 44),Z1975,Z1975⟩,⟨(R u58 Z2966 58),(R Z7655 u44 44),(R u58 Z2966 58),(R u58 Z2966 58)⟩,(R (R Z3931 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4146 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z6130,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),Z6889,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u58 Z2978 58),Z7674,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u100 Z176 100),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1273,Z6272,Z1273,Z1273⟩,⟨Z2319,(R Z7040 u82 82),Z2319,Z2319⟩,⟨(R Z3225 u122 122),(R Z7846 u44 44),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z471,(R Z5580 u90 90),Z471,Z471⟩,⟨Z1480,Z6534,Z1480,Z1480⟩,⟨(R Z2478 u40 40),(R Z7175 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3399⟩,⟨⟨(R u79 Z647 79),Z5982,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6684 u44 44),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u84 Z2688 84),Z7359,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4520 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z6155,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u42 Z2086 42),(R Z6913 u82 82),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3056 127),(R Z7707 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5143 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u58 Z1298 58),Z6336,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R u42 Z2349 42),(R Z7063 u44 44),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z517 15),Z5698,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1524 u22 22) u32 32),Z6560,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u113 Z2530 113),(R Z7219 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3467⟩,⟨⟨Z697,Z6019,Z697,Z697⟩,⟨Z1894,Z6735,Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z7434,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4754 u72 72) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z6192 u82 82),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z6977 u44 44),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R Z3123 u122 122),Z7739,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z300,(R (R (R Z5443 u32 32) u87 87) u96 96),Z300,Z300⟩,⟨Z1366,Z6434,Z1366,Z1366⟩,⟨(R u42 Z2365 42),Z7112,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u63 Z3269 63)⟩,⟨⟨Z565,(R (R Z5745 u32 32) u96 96),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6590,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z7244 u82 82),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3539⟩,⟨⟨Z718,Z6055,Z718,Z718⟩,⟨Z1932,Z6810,Z1932,Z1932⟩,⟨Z2806,Z7588,Z2806,Z2806⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4899 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z6220 u82 82),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2241,Z6999,Z2241,Z2241⟩,⟨Z3175,(R Z7788 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5533 u32 32) u90 90) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,Z6478,Z1404,Z1404⟩,⟨(R Z2397 u106 106),Z7133,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3328⟩,⟨⟨Z610,(R Z5872 u120 120),Z610,Z610⟩,⟨Z1791,(R Z6656 u44 44),Z1791,Z1791⟩,⟨(R u113 Z2622 113),(R Z7279 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3604⟩,⟨⟨(R u79 Z745 79),(R Z6084 u44 44),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1959,Z6842,Z1959,Z1959⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7637,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4371 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u79 Z788 79),Z6135,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2010 104),(R Z6896 u44 44),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u58 Z2987 58),Z7683,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5054 u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1282 u90 90),Z6288,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2329,(R Z7044 u82 82),Z2329,Z2329⟩,(R Z3229 u122 122)⟩,⟨⟨(R u42 Z478 42),(R (R Z5599 u32 32) u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1494,Z6539,Z1494,Z1494⟩,⟨(R u104 Z2495 104),(R (R Z7183 u44 44) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3434⟩,⟨⟨(R u79 Z658 79),Z5994,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6702,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2705 49),Z7373,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4534 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z6162,Z917,Z917⟩,⟨(R Z2130 u106 106),Z6921,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7718 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5147 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u58 Z1303 58),Z6402,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R u42 Z2353 42),(R Z7077 u44 44),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z525 15),(R (R Z5721 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u86 Z1546 86),Z6570,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2536 113),(R Z7225 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493⟩,⟨⟨Z705,Z6030,Z705,Z705⟩,⟨Z1905,(R Z6743 u44 44),Z1905,Z1905⟩,⟨Z2756,Z7449,Z2756,Z2756⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4822 u72 72) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z6198 u82 82),Z1038,Z1038⟩,⟨(R Z2212 u44 44),Z6982,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3136 63),Z7746,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5460 u32 32) u87 87) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1377,Z6452,Z1377,Z1377⟩,⟨Z2376,Z7118,Z2376,Z2376⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z591 u44 44),(R (R Z5749 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z7251 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3557⟩,⟨⟨Z722,Z6060,Z722,Z722⟩,⟨Z1942,Z6818,Z1942,Z1942⟩,⟨(R u127 Z2846 127),Z7595,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4952 u87 87) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),Z6242,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u100 Z2276 100),Z7013,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u58 Z3188 58),(R Z7808 u44 44),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,Z6487,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7140 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3352⟩,⟨⟨Z615,Z5954,Z615,Z615⟩,⟨(R u100 Z1799 100),Z6664,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2634 113),(R Z7287 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩,⟨⟨(R u79 Z749 79),Z6095,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1963 104),Z6846,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2932 49),Z7643,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z6140,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z6901 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3030 63),Z7691,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z6311,Z1287,Z1287⟩,⟨Z2340,(R Z7049 u82 82),Z2340,Z2340⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z506 u90 90),(R (R Z5606 u32 32) u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1499,Z6548,Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z7192 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3452⟩,⟨⟨Z671,Z6007,Z671,Z671⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z7390 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R Z6172 u82 82),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2135,Z6960,Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R Z7724 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z270 u22 22),Z5183,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u58 Z1307 58),Z6410,(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2357,Z7098,Z2357,Z2357⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z5726 u32 32) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6579,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z7230 u82 82),Z2541,Z2541⟩,Z3501⟩,⟨⟨Z709,(R Z6035 u82 82),Z709,Z709⟩,⟨Z1919,(R Z6753 u82 82),Z1919,Z1919⟩,⟨(R Z2776 u22 22),Z7567,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3767⟩⟩,⟨⟨⟨Z88,(R (R (R Z4855 u32 32) u72 72) u96 96),Z88,Z88⟩,⟨(R u86 Z1058 86),(R Z6210 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2219,Z6989,Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R Z7759 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z364,(R Z5505 u87 87),Z364,Z364⟩,⟨Z1388,Z6458,Z1388,Z1388⟩,⟨Z2383,(R Z7123 u44 44),Z2383,Z2383⟩,Z3318⟩,⟨⟨Z599,Z5791,Z599,Z599⟩,⟨(R u100 Z1754 100),(R Z6612 u44 44),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2596 49),(R Z7255 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3578⟩,⟨⟨(R u15 Z732 15),Z6066,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1951 104),Z6827,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2870,(R Z7607 u44 44),Z2870,Z2870⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4976 u90 90) u120 120),Z141,Z141⟩,⟨Z1236,Z6252,Z1236,Z1236⟩,⟨(R u100 Z2286 100),(R Z7027 u44 44),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3197,Z7813,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),(R Z5553 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6498,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7150,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3372⟩,⟨⟨(R u15 Z619 15),Z5959,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6674 u44 44),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2647,Z7330,Z2647,Z2647⟩,Z3642⟩,⟨⟨(R u79 Z753 79),Z6108,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1967,Z6870,Z1967,Z1967⟩,⟨(R u113 Z2956 113),Z7648,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4472 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z6149 u44 44),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6907 u82 82),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u127 Z3045 127),Z7695,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5116 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1294,Z6318,Z1294,Z1294⟩,⟨Z2344,Z7057,Z2344,Z2344⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5659 u32 32) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1510,Z6555,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z7215 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460⟩,⟨⟨Z693,(R Z6012 u44 44),Z693,Z693⟩,⟨Z1885,(R Z6726 u44 44),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z7424,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4552 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z6184 u82 82),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u42 Z2145 42),Z6969,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3118 u122 122),Z7733,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z5425 u87 87) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1355,Z6418,Z1355,Z1355⟩,⟨(R u42 Z2361 42),Z7105,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3264⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z6584 u44 44),Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R Z7236 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3521⟩,⟨⟨Z714,Z6043,Z714,Z714⟩,⟨Z1924,(R Z6762 u82 82),Z1924,Z1924⟩,⟨(R u86 Z2797 86),Z7576,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4870 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6215 u44 44) u82 82),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2236,Z6995,Z2236,Z2236⟩,⟨(R u127 Z3163 127),Z7764,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5520 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,Z6472,Z1393,Z1393⟩,⟨Z2390,Z7128,Z2390,Z2390⟩,Z3322⟩,⟨⟨Z604,Z5816,Z604,Z604⟩,⟨(R Z1786 u36 36),Z6623,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2608 49),(R (R Z7267 u44 44) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3594⟩,⟨⟨(R u15 Z741 15),Z6071,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1955,(R Z6834 u44 44),Z1955,Z1955⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7624 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5004 u32 32) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1254,Z6258,Z1254,Z1254⟩,⟨Z2295,Z7032,Z2295,Z2295⟩,⟨Z3217,(R Z7835 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z452 65),(R Z5561 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6512,Z1471,Z1471⟩,⟨Z2454,(R Z7163 u44 44),Z2454,Z2454⟩,Z3392⟩,⟨⟨(R u15 Z630 15),Z5966,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6679 u44 44),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2681 100),(R Z7348 u44 44),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3661⟩,⟨⟨Z758,Z6120,Z758,Z758⟩,⟨Z1977,Z6879,Z1977,Z1977⟩,⟨(R u58 (R u42 Z2968 42) 58),(R Z7662 u44 44),(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩,(R (R (R Z4006 u32 32) u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4148 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z6131,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2006 104),Z6890,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u58 (R u42 Z2981 42) 58),(R Z7678 u44 44),(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z5010 u32 32) u96 96),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1274,(R Z6274 u44 44),Z1274,Z1274⟩,⟨Z2326,(R Z7041 u82 82),Z2326,Z2326⟩,⟨(R Z3226 u122 122),Z7849,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z5581 u90 90) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1482,Z6535,Z1482,Z1482⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7176 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),Z5990,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6690,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7365 u44 44),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4522 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z6156,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2089 42),(R Z6914 u82 82),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),Z7708,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5144 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,Z6338,Z1299,Z1299⟩,⟨Z2350,Z7066,Z2350,Z2350⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5717 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1534 86),Z6562,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3488⟩,⟨⟨Z702,Z6022,Z702,Z702⟩,⟨Z1896,Z6737,Z1896,Z1896⟩,⟨Z2750,Z7436,Z2750,Z2750⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z6194 u82 82),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6978,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨Z3124,(R Z7743 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z308 15),(R Z5453 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,Z6438,Z1370,Z1370⟩,⟨(R u42 Z2366 42),(R Z7113 u44 44),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R u63 Z3270 63)⟩,⟨⟨Z579,(R (R Z5746 u32 32) u96 96),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6591,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z7245 u82 82),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3540⟩,⟨⟨Z719,Z6056,Z719,Z719⟩,⟨Z1933,(R Z6813 u44 44),Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R Z7592 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4910 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z6222 u82 82),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u100 Z2273 100),(R Z7004 u44 44),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3177,(R Z7789 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1410,Z6479,Z1410,Z1410⟩,⟨Z2398,Z7134,Z2398,Z2398⟩,Z3335⟩,⟨⟨Z612,(R Z5887 u82 82),Z612,Z612⟩,⟨(R u100 Z1796 100),Z6660,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2624 113),(R (R Z7283 u44 44) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3613⟩,⟨⟨(R u79 Z746 79),Z6087,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1960,(R Z6843 u44 44),Z1960,Z1960⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7638 u44 44),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),Z6136,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2013 104),Z6897,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3018,Z7685,Z3018,Z3018⟩⟩,⟨⟨Z194,Z5056,Z194,Z194⟩,⟨(R Z1283 u90 90),Z6298,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,(R Z7045 u82 82),Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨Z480,(R (R Z5603 u32 32) u96 96),Z480,Z480⟩,⟨Z1495,Z6540,Z1495,Z1495⟩,⟨(R u104 Z2497 104),(R Z7184 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3437⟩,⟨⟨(R u79 Z659 79),Z5996,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6703,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2706 49),(R Z7383 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4536 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z6163,Z934,Z934⟩,⟨(R Z2131 u106 106),(R Z6927 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,Z7719,Z3068,Z3068⟩⟩,⟨⟨Z244,Z5160,Z244,Z244⟩,⟨(R u58 Z1304 58),Z6404,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R u42 Z2354 42),Z7095,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5722 u32 32) u96 96) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6571,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),(R Z7227 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨Z706,Z6031,Z706,Z706⟩,⟨Z1911,Z6746,Z1911,Z1911⟩,⟨Z2764,Z7466,Z2764,Z2764⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z6200 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2214 u44 44),Z6984,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R Z7754 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,Z6454,Z1381,Z1381⟩,⟨Z2377,Z7119,Z2377,Z2377⟩,(R u127 Z3296 127)⟩,⟨⟨Z593,(R (R (R Z5750 u32 32) u96 96) u120 120),Z593,Z593⟩,⟨Z1712,Z6608,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R (R Z7252 u44 44) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3561⟩,⟨⟨Z723,Z6062,Z723,Z723⟩,⟨Z1943,Z6819,Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z7597,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z6244,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u100 Z2277 100),Z7014,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u58 Z3194 58),(R Z7809 u44 44),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1440 84),Z6488,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7141,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3353⟩,⟨⟨Z616,Z5955,Z616,Z616⟩,⟨(R u100 Z1800 100),Z6666,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2635 113),(R Z7288 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R u79 Z750 79),(R Z6102 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1964 104),(R Z6851 u44 44),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2952 113),Z7644,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4419 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z6146,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6904 u82 82),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u63 Z3031 63),(R Z7692 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z5106 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1290,Z6312,Z1290,Z1290⟩,⟨Z2341,(R Z7050 u82 82),Z2341,Z2341⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z507 u106 106),(R (R Z5654 u32 32) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1500,(R Z6551 u44 44),Z1500,Z1500⟩,⟨(R u49 Z2515 49),(R Z7194 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3455⟩,⟨⟨Z688,Z6008,Z688,Z688⟩,⟨Z1873,Z6719,Z1873,Z1873⟩,⟨(R u113 Z2731 113),Z7393,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R Z6174 u82 82),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u42 Z2141 42),Z6961,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3107,Z7727,Z3107,Z3107⟩⟩,⟨⟨(R Z272 u22 22),Z5186,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u58 Z1308 58),Z6412,(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2358,Z7101,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5730 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6580,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z7233 u44 44) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨Z710,(R Z6036 u82 82),Z710,Z710⟩,⟨Z1920,(R Z6754 u82 82),Z1920,Z1920⟩,⟨(R Z2778 u22 22),Z7568,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1075 u87 87),(R Z6212 u82 82),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2229,Z6990,Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z7760 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1389,Z6460,Z1389,Z1389⟩,⟨Z2384,Z7124,Z2384,Z2384⟩,Z3319⟩,⟨⟨Z601,Z5807,Z601,Z601⟩,⟨(R Z1763 u106 106),Z6614,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),(R (R Z7260 u44 44) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨(R u15 Z733 15),Z6068,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u104 Z1952 104),Z6829,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2880 u40 40),Z7609,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3831⟩⟩,⟨⟨⟨Z146,(R (R Z4980 u32 32) u96 96),Z146,Z146⟩,⟨Z1239,Z6254,Z1239,Z1239⟩,⟨Z2287,(R Z7028 u44 44),Z2287,Z2287⟩,⟨Z3201,Z7815,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),(R Z5554 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z6500,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7158 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3375⟩,⟨⟨(R u15 Z620 15),Z5960,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u100 Z1846 100),(R Z6675 u44 44),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7338 u44 44),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3645⟩,⟨⟨(R u79 Z754 79),Z6110,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1968,(R Z6874 u44 44),Z1968,Z1968⟩,⟨(R u113 Z2958 113),Z7649,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4517 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z6150 u44 44),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6909 u82 82),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u127 Z3049 127),Z7697,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5127 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u58 Z1295 58),Z6320,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2345,Z7058,Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z5660 u32 32) u96 96) u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1519,Z6556,Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R Z7216 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨Z694,Z6014,Z694,Z694⟩,⟨Z1886,Z6727,Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z7429 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4733 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z6186 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6971,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R Z3119 u122 122),Z7735,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z291,(R (R Z5427 u87 87) u90 90),Z291,Z291⟩,⟨Z1356,Z6426,Z1356,Z1356⟩,⟨Z2362,Z7107,Z2362,Z2362⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5742 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z7238 u82 82),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3524⟩,⟨⟨Z715,Z6050,Z715,Z715⟩,⟨Z1929,Z6781,Z1929,Z1929⟩,⟨(R u86 Z2798 86),Z7578,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4871 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R (R Z6216 u44 44) u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2237,(R Z6996 u44 44),Z2237,Z2237⟩,⟨(R u127 Z3164 127),Z7766,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R (R (R Z5521 u32 32) u90 90) u96 96),Z406,Z406⟩,⟨Z1394,(R Z6473 u44 44),Z1394,Z1394⟩,⟨Z2394,Z7129,Z2394,Z2394⟩,Z3325⟩,⟨⟨Z605,Z5865,Z605,Z605⟩,⟨(R Z1787 u36 36),Z6624,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2609 49),(R Z7268 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3595⟩,⟨⟨(R u79 Z742 79),Z6079,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1956,Z6835,Z1956,Z1956⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7625 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5006 u32 32) u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1257,Z6260,Z1257,Z1257⟩,⟨Z2303,Z7034,Z2303,Z2303⟩,⟨Z3219,Z7837,Z3219,Z3219⟩⟩,⟨⟨Z459,(R Z5573 u90 90),Z459,Z459⟩,⟨Z1473,(R Z6514 u44 44),Z1473,Z1473⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7164 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3393⟩,⟨⟨(R u15 Z634 15),Z5968,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1852 100),(R Z6680 u44 44),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u84 Z2682 84),Z7351,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3665⟩,⟨⟨(R u15 Z759 15),Z6124,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R Z6884 u82 82),Z1990,Z1990⟩,⟨(R u58 Z2969 58),Z7663,(R u58 Z2969 58),(R u58 Z2969 58)⟩,(R (R (R Z4008 u32 32) u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z6132,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),Z6891,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u58 Z2983 58),(R Z7679 u44 44),(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z5011 u32 32) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1277,(R Z6276 u44 44),Z1277,Z1277⟩,⟨Z2327,(R Z7042 u82 82),Z2327,Z2327⟩,Z3227⟩,⟨⟨(R u42 Z475 42),(R Z5583 u90 90),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1490,Z6536,Z1490,Z1490⟩,⟨(R u104 Z2491 104),(R Z7177 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),Z5991,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1858 100),Z6694,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7366,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4524 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z888 u20 20),Z6158,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2099,(R Z6915 u82 82),Z2099,Z2099⟩,⟨(R u127 Z3061 127),Z7709,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,Z6342,Z1300,Z1300⟩,⟨Z2351,Z7069,Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5719 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1535 86),Z6563,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),(R Z7223 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3489⟩,⟨⟨Z703,Z6023,Z703,Z703⟩,⟨Z1897,Z6738,Z1897,Z1897⟩,⟨Z2753,Z7445,Z2753,Z2753⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z6195 u82 82),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2189,Z6979,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5455 u32 32) u87 87) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,Z6442,Z1371,Z1371⟩,⟨(R u42 Z2367 42),Z7114,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5747 u32 32) u96 96) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6594,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7246 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3542⟩,⟨⟨Z720,Z6058,Z720,Z720⟩,⟨Z1934,Z6814,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z7593,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4912,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z6226 u82 82),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2274,(R Z7011 u44 44),Z2274,Z2274⟩,⟨(R u58 Z3182 58),(R Z7803 u44 44),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1428 84),Z6482,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2399 u106 106),Z7135,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3341⟩,⟨⟨Z613,Z5915,Z613,Z613⟩,⟨(R u100 Z1797 100),Z6662,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2632 113),(R (R Z7284 u44 44) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),Z6090,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1961 104),Z6844,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2927 49),Z7639,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z6138,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2016,Z6898,Z2016,Z2016⟩,⟨(R u63 Z3024 63),Z7688,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1285 u90 90),Z6308,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R Z7047 u82 82),Z2338,Z2338⟩,(R u63 Z3234 63)⟩,⟨⟨Z486,(R (R Z5604 u32 32) u96 96),Z486,Z486⟩,⟨Z1496,Z6546,Z1496,Z1496⟩,⟨(R u104 Z2498 104),(R Z7189 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3439⟩,⟨⟨(R u79 Z660 79),Z5998,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6713,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2707 49),(R Z7388 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R (R Z4538 u32 32) u96 96),Z35,Z35⟩,⟨Z935,Z6164,Z935,Z935⟩,⟨(R Z2133 u106 106),Z6934,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7720,Z3071,Z3071⟩⟩,⟨⟨Z247,Z5161,Z247,Z247⟩,⟨Z1305,Z6406,Z1305,Z1305⟩,⟨(R u42 Z2355 42),Z7096,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z5723 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1553,Z6572,Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R Z7228 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨Z707,Z6032,Z707,Z707⟩,⟨Z1912,(R Z6751 u82 82),Z1912,Z1912⟩,⟨Z2767,(R Z7479 u44 44),Z2767,Z2767⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),(R Z6202 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2217,(R Z6987 u44 44),Z2217,Z2217⟩,⟨(R u63 Z3140 63),Z7755,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5462 u32 32) u87 87) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1382,Z6455,Z1382,Z1382⟩,⟨Z2378,Z7120,Z2378,Z2378⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z594,(R (R (R Z5751 u32 32) u96 96) u120 120),Z594,Z594⟩,⟨(R Z1735 u36 36),(R Z6610 u44 44),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z7253 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3572⟩,⟨⟨(R u15 Z726 15),Z6063,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1944,(R Z6824 u44 44),Z1944,Z1944⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7600 u44 44),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4968 u32 32) u90 90) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z6246,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2278,(R Z7022 u44 44),Z2278,Z2278⟩,⟨(R u58 Z3195 58),(R Z7810 u44 44),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6494,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7147 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3357⟩,⟨⟨Z617,Z5956,Z617,Z617⟩,⟨Z1808,Z6667,Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z7290 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨(R u79 Z751 79),(R Z6104 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1965 104),(R Z6858 u44 44),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2953 113),Z7646,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4426 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6147,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2058 104),(R Z6905 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3036 63),Z7693,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z5111 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u58 Z1292 58),Z6314,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2342,(R Z7051 u82 82),Z2342,Z2342⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5657 u32 32) u96 96),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1506,(R Z6552 u44 44),Z1506,Z1506⟩,⟨(R u49 Z2524 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨Z689,(R Z6010 u44 44),Z689,Z689⟩,⟨Z1874,Z6720,Z1874,Z1874⟩,⟨(R u113 Z2732 113),Z7413,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4546 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R Z6176 u82 82),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z6966 u44 44),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨Z3116,Z7728,Z3116,Z3116⟩⟩,⟨⟨(R u86 Z281 86),Z5189,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1341,Z6414,Z1341,Z1341⟩,⟨(R u42 Z2359 42),(R Z7102 u44 44),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5738 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6582 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z7234 u82 82),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,Z3506⟩,⟨⟨Z711,Z6040,Z711,Z711⟩,⟨Z1922,(R (R Z6759 u44 44) u82 82),Z1922,Z1922⟩,⟨(R u86 Z2788 86),(R Z7573 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z6213 u44 44) u82 82),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2230,Z6992,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7761 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5512 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,Z6464,Z1390,Z1390⟩,⟨Z2388,Z7125,Z2388,Z2388⟩,Z3320⟩,⟨⟨Z602,Z5810,Z602,Z602⟩,⟨Z1765,Z6618,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z7261 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨(R u15 Z735 15),Z6069,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1953 104),Z6830,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7618 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3832⟩⟩,⟨⟨⟨Z152,(R (R Z4991 u32 32) u96 96),Z152,Z152⟩,⟨Z1242,Z6255,Z1242,Z1242⟩,⟨(R u100 Z2288 100),(R Z7029 u44 44),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3211,(R Z7833 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z449 65),(R Z5555 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z6504,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7159,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3378⟩,⟨⟨(R u15 Z621 15),(R Z5962 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6676 u44 44),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7343,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3649⟩,⟨⟨(R u79 Z755 79),Z6112,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1969,(R Z6875 u44 44),Z1969,Z1969⟩,⟨(R Z2961 u122 122),Z7650,(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R (R Z3930 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4518 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6151 u44 44),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z6911 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z7700 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5139 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,Z6328,Z1296,Z1296⟩,⟨Z2347,Z7059,Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,(R (R Z5661 u32 32) u96 96),Z512,Z512⟩,⟨(R (R Z1521 u22 22) u32 32),Z6558,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u113 Z2528 113),(R Z7217 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3464⟩,⟨⟨Z695,Z6015,Z695,Z695⟩,⟨Z1892,Z6729,Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z7431,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4737 u72 72) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R Z6188 u82 82),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6972,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R Z3121 u122 122),Z7737,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z5430 u87 87) u90 90),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1361,(R Z6430 u44 44),Z1361,Z1361⟩,⟨Z2363,Z7108,Z2363,Z2363⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5743 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7240 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨Z716,Z6051,Z716,Z716⟩,⟨Z1930,Z6806,Z1930,Z1930⟩,⟨(R u86 Z2799 86),(R Z7583 u44 44),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4874 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R Z6218 u82 82),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2238,Z6997,Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R Z7771 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5523 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z6474 u44 44),Z1397,Z1397⟩,⟨(R Z2395 u106 106),Z7131,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3326⟩,⟨⟨Z606,Z5868,Z606,Z606⟩,⟨(R Z1788 u36 36),(R Z6654 u44 44),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R Z7270 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨(R u79 Z743 79),(R Z6082 u44 44),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1957,Z6837,Z1957,Z1957⟩,⟨Z2912,Z7627,Z2912,Z2912⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5007 u32 32) u96 96),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1259,Z6264,Z1259,Z1259⟩,⟨Z2304,(R Z7037 u82 82),Z2304,Z2304⟩,⟨Z3223,(R Z7843 u44 44),Z3223,Z3223⟩⟩,⟨⟨Z465,(R (R Z5574 u90 90) u120 120),Z465,Z465⟩,⟨Z1478,Z6519,Z1478,Z1478⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7165 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3395⟩,⟨⟨(R u79 Z645 79),Z5970,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1853 100),(R Z6682 u44 44),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7356,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3668⟩,⟨⟨(R u15 Z760 15),Z6126,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z6885,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u58 Z2972 58),Z7665,(R u58 Z2972 58),(R u58 Z2972 58)⟩,(R (R Z4078 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26903 ok26903)
