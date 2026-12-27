import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s24103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810743601377476654) (lf 57349) (lf 57349)) (node (lf 1053937981793255562) (lf 105558753935400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026216531) (lf 801715505831755784) (lf 63228026216531) (lf 63228026216531)) (node (lf 14020102025499227619420) (lf 1098999263142838352) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5033517067) (lf 112163272949836) (lf 5033517067) (lf 5033517067)) (node (lf 12416622741) (lf 8855274924974350483510) (lf 12416622741) (lf 12416622741)) (node (lf 68725718491165) (lf 101160438923276) (lf 68725718491165) (lf 68725718491165)) (lf 3490065)) (node (node (lf 12147925125) (lf 7600869285471334072336) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 122609103093823) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 9003001981259928535060) (lf 1908841) (lf 1908841)) (lf 3195211)) (node (node (lf 1319055) (lf 810733700471226396) (lf 1319055) (lf 1319055)) (node (lf 129207314784459) (lf 1099000916571226162) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 7748515317645549535288) (lf 16577896691) (lf 16577896691)) (lf 3506559))) (node (node (node (lf 1204363) (lf 1135002774548742190) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 131948912214056) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 891787498379329544) (lf 64327672045637) (lf 64327672045637)) (lf 14093889000144529899582)) (node (node (lf 5301985295) (lf 113262784872526) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 9298239979323086733370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337443753263136) (lf 1044946171204288524) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3309861)) (node (node (lf 12416458901) (lf 837748703581650960) (lf 12416458901) (lf 12416458901)) (node (lf 1597507) (lf 122606686879756) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 882796791798988838) (lf 7449960523) (lf 7449960523)) (lf 3391835)) (node (node (lf 4362346513) (lf 918820091662532636) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 122608834707526) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528305913909) (lf 9002956965054864048184) (lf 66528305913909) (lf 66528305913909)) (lf 107212048072720))) (node (node (node (lf 565253) (lf 107214464286772) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 1135002771931168814) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191374874) (lf 828743699054886924) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658067569)) (node (node (lf 10035389081661512728584) (lf 138551552344184) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953526455) (lf 112155958083660) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 7748380189865518874644) (lf 1990891) (lf 1990891)) (lf 3277107)) (node (node (lf 12550643867) (lf 927820693847523344) (lf 12550643867) (lf 12550643867)) (node (lf 13758931077) (lf 1004410478975811604) (lf 13758931077) (lf 13758931077)) (node (lf 110016824881924623630630988) (lf 8117396148228301717546) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211625)) (node (node (lf 30239724216359) (lf 1134992876326813724) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 122610311331932) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880247) (lf 990899676335702084) (lf 16577880247) (lf 16577880247)) (lf 878304192388087836))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 927840484922605620) (lf 1482805) (lf 1482805)) (node (lf 6241869901) (lf 828755793682972684) (lf 6241869901) (lf 6241869901)) (lf 3285391)) (node (node (lf 14161436819) (lf 918813493921382416) (lf 14161436819) (lf 14161436819)) (node (lf 12953542837) (lf 8855419053356566134862) (lf 12953542837) (lf 12953542837)) (node (lf 16443580645) (lf 7748515297854340235284) (lf 16443580645) (lf 16443580645)) (lf 3473729)) (node (node (lf 10537361557) (lf 1134986279257047056) (lf 10537361557) (lf 10537361557)) (node (lf 1908933) (lf 1044957720237375526) (lf 1908933) (lf 1908933)) (node (lf 8855513644349823500462) (lf 1098971775352274986) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408249)) (node (node (lf 57728185999399) (lf 864791188308672552) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 7231790284410349322248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332411) (lf 9002956972751445442630) (lf 8255332411) (lf 8255332411)) (lf 105564055535656)))) (node (node (node (node (lf 155655) (lf 918829992434565166) (lf 155655) (lf 155655)) (node (lf 892971) (lf 1135012667535654952) (lf 892971) (lf 892971)) (node (lf 102158438020455122562727954) (lf 7305739390291907379208) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599029) (lf 990907373990936658) (lf 16980599029) (lf 16980599029))) (node (node (lf 13624369291) (lf 1080976073842098252) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 7600977392753112088630) (lf 1499191) (lf 1499191)) (node (lf 139103053652125) (lf 1098979471933243404) (lf 139103053652125) (lf 139103053652125)) (lf 3326229)) (node (node (lf 5838659591) (lf 8855247882485865283600) (lf 5838659591) (lf 5838659591)) (node (lf 1581247) (lf 1004400582565707784) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 765703201487142950) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457359)) (node (node (lf 1269903) (lf 9297969746852769595420) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 122607895183416) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 9002893914660080746552) (lf 16577880275) (lf 16577880275)) (lf 107212047712272))) (node (node (node (lf 1597587) (lf 878304193998700596) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 1080983764853276712) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879364) (lf 945830694042075144) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2105567)) (node (node (lf 13892722831) (lf 119859854393428) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 918839885153534016) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 120952453726220) (lf 942183) (lf 942183)) (lf 3309863)) (node (node (lf 1515669) (lf 864770298930003984) (lf 1515669) (lf 1515669)) (node (lf 680003) (lf 122608700391436) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 891803992932794406) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 10805813393) (lf 9298077833243826683932) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140421) (lf 122609103142986) (lf 51132727140421) (lf 51132727140421)) (node (lf 112434528969722038816768052) (lf 9003056044246666379320) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1080971122617221136))) (node (node (node (lf 1006706695) (lf 918841538581725238) (lf 1006706695) (lf 1006706695)) (node (lf 63225878470707) (lf 8855274923874838855732) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 990873288056143884) (lf 121510733439131) (lf 121510733439131)) (lf 1056889)) (node (node (lf 3422724115) (lf 7084252365015470014480) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909034) (lf 1135019264605585484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990819) (lf 765693307761541140) (lf 1990819) (lf 1990819)) (lf 3473719)) (node (node (lf 12550627467) (lf 9298086833846011674640) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 1004418175557320724) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960527) (lf 8560172049193664806954) (lf 7449960527) (lf 7449960527)) (lf 3244397)) (node (node (lf 10847144912192706764806) (lf 95665565057064) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14765629636) (lf 666607512983797768) (lf 14765629636) (lf 14765629636)) (node (lf 66528440295481) (lf 8560235113882099269700) (lf 66528440295481) (lf 66528440295481)) (lf 927848736091652124))) (node (node (node (lf 1122313) (lf 1080971125435793466) (lf 1122313) (lf 1122313)) (node (lf 3557187605) (lf 9298086853637220974644) (lf 3557187605) (lf 3557187605)) (node (lf 68725718605909) (lf 93463857414156) (lf 68725718605909) (lf 68725718605909)) (lf 3482023)) (node (node (lf 46732801122323) (lf 981863889644093456) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980074677) (lf 131948912230484) (lf 16980074677) (lf 16980074677)) (node (lf 7047274567) (lf 7748524305053594992660) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 14832345237) (lf 918820090991149084) (lf 14832345237) (lf 14832345237)) (node (lf 127556637982856) (lf 1004403883382341674) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577380161132323242088) (lf 7748524321546269409330) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539321)) (node (node (lf 7046766601) (lf 100061329932328) (lf 7046766601) (lf 7046766601)) (node (lf 7583965263) (lf 6272640657369000624136) (lf 7583965263) (lf 7583965263)) (node (lf 16980599019) (lf 990902974870585418) (lf 16980599019) (lf 16980599019)) (lf 113260637044776)))) (node (node (node (node (lf 1138821) (lf 107214061338670) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1080976068271767592) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 8117396129536604045320) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249050845) (lf 1098993765584830546) (lf 17249050845) (lf 17249050845))) (node (node (lf 42333143965709) (lf 113260637093966) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 927841586850152502) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763637916) (lf 990899676335603724) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3490077)) (node (node (lf 1499287) (lf 7527091316375616405520) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 1004413776705437704) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 801731998506172454) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3391829)) (node (node (lf 1564823) (lf 819740902141902876) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1004411581708681284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 909828287046959160) (lf 16309182643) (lf 16309182643)) (lf 819744752043212816))) (node (node (node (lf 1409359877) (lf 927840490224205876) (lf 1409359877) (lf 1409359877)) (node (lf 16174669969) (lf 138546787581992) (lf 16174669969) (lf 16174669969)) (node (lf 1540295949585891398) (lf 8117513223126915891208) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 2056415)) (node (node (lf 13892706439) (lf 119859854393430) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 9298086860234290741312) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 990907372917112844) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 1515657) (lf 864770301345923088) (lf 1515657) (lf 1515657)) (node (lf 1728707) (lf 122609640030220) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 1098969576328790054) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490145)) (node (node (lf 1368227) (lf 9298086840443081441308) (lf 1368227) (lf 1368227)) (node (lf 51132727140365) (lf 1099000918181838922) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554908754100) (lf 7748524331441874059332) (lf 138554908754100) (lf 138554908754100)) (lf 1135014318145765392))) (node (node (node (lf 4764917767) (lf 981884785264377910) (lf 4764917767) (lf 4764917767)) (node (lf 102816619602099) (lf 7600923348458071916596) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855771) (lf 828753594659684364) (lf 138003407855771) (lf 138003407855771)) (lf 1056833)) (node (node (lf 10134659219) (lf 8043483056850111528976) (lf 10134659219) (lf 10134659219)) (node (lf 12550824091) (lf 1135019264605880396) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181)) (lf 3391803)) (node (node (lf 1286173) (lf 1134986279256752144) (lf 1286173) (lf 1286173)) (node (lf 13893165191) (lf 1004400584578973734) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 1044928579018293290) (lf 16175194347) (lf 16175194347)) (lf 3457393)) (node (node (lf 1035927981531652258) (lf 918833285130780712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028197556295) (lf 882780298318807048) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515448) (lf 1044942872938086468) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1080971123422527516))) (node (node (node (lf 9740061023700435124228) (lf 918841539252813888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852204085) (lf 1135006070466052148) (lf 7852204085) (lf 7852204085)) (node (lf 8389369941) (lf 1098971775351734284) (lf 8389369941) (lf 8389369941)) (lf 3227913)) (node (node (lf 10182981059645553156114) (lf 6641611572038928285712) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16980123805) (lf 1135026961187029076) (lf 16980123805) (lf 16980123805)) (node (lf 16577798375) (lf 945837291111841812) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 270351) (lf 1134992876326158364) (lf 270351) (lf 270351)) (node (lf 58829174300683) (lf 1004403883919212594) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132188991568) (lf 97863783284786) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3391869)) (node (node (lf 3959808043) (lf 1135007169977434152) (lf 3959808043) (lf 3959808043)) (node (lf 5436448785) (lf 8560036922513145774088) (lf 5436448785) (lf 5436448785)) (node (lf 16846315707) (lf 9002956974950468698186) (lf 16846315707) (lf 16846315707)) (lf 13086933032)))) (node (node (node (node (lf 1138823) (lf 1080959579020197934) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 1080977167783411752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 882780299124572168) (lf 51132995624981) (lf 51132995624981)) (lf 1056887)) (node (node (lf 1171471) (lf 981897981551394894) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 8855364999165921312826) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241787937) (lf 1044943972181000204) (lf 6241787937) (lf 6241787937)) (lf 3490079)) (node (node (lf 1237141) (lf 7084387473004291375120) (lf 1237141) (lf 1237141)) (node (lf 11806492703664705568800) (lf 122604674187272) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582820) (lf 8117396146029278461990) (lf 131957033582820) (lf 131957033582820)) (lf 3424599)) (node (node (lf 8191210140627507527822) (lf 7527136358968959959068) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928820162635) (lf 1004423676336767044) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867109) (lf 1098979471933440056) (lf 68727597867109) (lf 68727597867109)) (lf 918841536031588368))) (node (node (node (lf 106501) (lf 981883685752750132) (lf 106501) (lf 106501)) (node (lf 16107552912) (lf 864786791604420654) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278171) (lf 990866692060708872) (lf 51133398278171) (lf 51133398278171)) (lf 1958079)) (node (node (lf 18143082815497) (lf 119859854639194) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023605) (lf 8043708269816829296716) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 127550597431308) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 6107144219) (lf 8855355968876922372112) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 134155384815628) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 6789203553321033809962) (lf 68727060930637) (lf 68727060930637)) (lf 3195235)) (node (node (lf 335877) (lf 1134992876326518812) (lf 335877) (lf 335877)) (node (lf 59928551661581) (lf 134155384815696) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 8117477227315245695044) (lf 2023543) (lf 2023543)) (lf 878297595318222876))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 8043699249423435006004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029609626) (lf 91264834125836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371)) (node (node (lf 12013723795) (lf 810727101253877776) (lf 12013723795) (lf 12013723795)) (node (lf 16845856923) (lf 113257751412814) (lf 16845856923) (lf 16845856923)) (node (lf 893029) (lf 8117396136133673811988) (lf 893029) (lf 893029)) (lf 3350935)) (node (node (lf 10478164982626875818004) (lf 8855419019271705673744) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277897) (lf 1004413778718703654) (lf 13356277897) (lf 13356277897)) (node (lf 16040943823) (lf 8560280135584721895466) (lf 16040943823) (lf 16040943823)) (lf 3277173)) (node (node (lf 3825541159) (lf 1080962874132037672) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998051014) (lf 1044909887320064008) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056315) (lf 1044943972181082182) (lf 2056315) (lf 2056315)) (lf 98966985670696))) (node (node (node (lf 1122437) (lf 107215269593152) (lf 1122437) (lf 1122437)) (node (lf 134702591025331) (lf 9298140896832749518900) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369885) (lf 1098976173398310924) (lf 8389369885) (lf 8389369885)) (lf 3326221)) (node (node (lf 10537312403) (lf 9297942718657935556624) (lf 10537312403) (lf 10537312403)) (node (lf 1135012671697354908) (lf 1135039055815180400) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16577781959) (lf 8560235087493820203028) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 516111) (lf 9297942725255005323292) (lf 516111) (lf 516111)) (node (lf 99740291233316286277107722) (lf 122607492530226) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 945853785531105330) (lf 1990771) (lf 1990771)) (lf 3506557)) (node (node (lf 129205167055019) (lf 1080966172666970152) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618231379) (lf 765686708812726280) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298289549712696230074) (lf 1044950569250865232) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 131954482479144))))) (node (node (node (node (node (lf 90117) (lf 819750800632234030) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 105558888153128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026183699) (lf 7748434226463977652232) (lf 63228026183699) (lf 63228026183699)) (node (lf 14020102025499227553884) (lf 127550597431376) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11476787339) (lf 112163272966220) (lf 11476787339) (lf 11476787339)) (node (lf 16443187381) (lf 7527136373262611120182) (lf 16443187381) (lf 16443187381)) (node (lf 139103053766861) (lf 990893079265738764) (lf 139103053766861) (lf 139103053766861)) (lf 3522833)) (node (node (lf 99516339626117) (lf 810727103401459728) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 122604673400840) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 9003056024455457079316) (lf 66527500754985) (lf 66527500754985)) (lf 3293515)) (node (node (lf 1564833) (lf 8043591149838238384156) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 1004410481391730744) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 8117450199120411656248) (lf 16846332147) (lf 16846332147)) (lf 95668450910254))) (node (node (node (lf 1335435) (lf 1135014320159031342) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 8053751848) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 891787500258377736) (lf 51132995510293) (lf 51132995510293)) (lf 2105595)) (node (node (lf 9731956875) (lf 1135020366734786638) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 7600977398250670227520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193522637078560) (lf 111057922768908) (lf 193522637078560) (lf 193522637078560)) (lf 3326245)) (node (node (lf 1319061) (lf 9297996761853464100880) (lf 1319061) (lf 1319061)) (node (lf 565315) (lf 122606955347980) (lf 565315) (lf 565315)) (node (lf 8255266891) (lf 7748515307749944885286) (lf 8255266891) (lf 8255266891)) (lf 3473755)) (node (node (lf 270353) (lf 8043699236229295472668) (lf 270353) (lf 270353)) (node (lf 59929625469003) (lf 1004418178912763974) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329169461) (lf 8560280143281303289912) (lf 68727329169461) (lf 68727329169461)) (lf 107212048089104))) (node (node (node (lf 13221666949) (lf 1135014320561684532) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 7084369478396991160372) (lf 32439284441139) (lf 32439284441139)) (node (lf 12765696388745191309338) (lf 882786895388639244) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056893)) (node (node (lf 10035389081661512712200) (lf 702640709391581200) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12953526453) (lf 981896874993287244) (lf 12953526453) (lf 12953526453)) (node (lf 1925315) (lf 9002758786880050085908) (lf 1925315) (lf 1925315)) (lf 3309875)) (node (node (lf 14698127515) (lf 8043708236831480463376) (lf 14698127515) (lf 14698127515)) (node (lf 1026932878448541828) (lf 1004411578487455764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 8560118005998136262698) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 30239321546759) (lf 810743593928343592) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758972100) (lf 1099000919389798492) (lf 13758972100) (lf 13758972100)) (node (lf 16577781943) (lf 107759387934788) (lf 16577781943) (lf 16577781943)) (lf 878307490923020316))) (node (node (node (lf 13355901063) (lf 107214866645050) (lf 13355901063) (lf 13355901063)) (node (lf 3825639475) (lf 8043708256622689763380) (lf 3825639475) (lf 3825639475)) (node (lf 8389369947) (lf 882798990016725004) (lf 8389369947) (lf 8389369947)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 927820693310341136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953542813) (lf 1080977168320561230) (lf 12953542813) (lf 12953542813)) (node (lf 16443547845) (lf 8117450179329202356244) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 14832345243) (lf 810733698323644444) (lf 14832345243) (lf 14832345243)) (node (lf 1613961) (lf 105014501408806) (lf 1613961) (lf 1613961)) (node (lf 1974385) (lf 828760193340211250) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 57727112241161) (lf 918834384642424872) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465229) (lf 666607517010395144) (lf 5436465229) (lf 5436465229)) (node (lf 8255266907) (lf 9003002008747719229510) (lf 8255266907) (lf 8255266907)) (lf 107215269134376)))) (node (node (node (node (lf 155659) (lf 918841538044854318) (lf 155659) (lf 155659)) (node (lf 7315218445) (lf 927853678659469352) (lf 7315218445) (lf 7315218445)) (node (lf 133055538421954) (lf 7453313342881852227592) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980599005) (lf 9003002015344788996178) (lf 16980599005) (lf 16980599005))) (node (node (lf 13624500363) (lf 112163273244748) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 918834387595395126) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944780) (lf 909834881834975244) (lf 138553297944780) (lf 138553297944780)) (lf 3375389)) (node (node (lf 5838921751) (lf 810727105817378832) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 1004403881100640264) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 8117333095634495160358) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490127)) (node (node (lf 1564827) (lf 7084369465202851627036) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 1004418177973239864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 891813886658396216) (lf 16577880243) (lf 16577880243)) (lf 783715955024183312))) (node (node (node (lf 7158066364012550996100) (lf 864790095440904244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 119854821228584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200348022960848916) (lf 1044909887320621064) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2105535)) (node (node (lf 11745222795) (lf 131954482479188) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 927847081992372288) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 127550328799244) (lf 942187) (lf 942187)) (lf 3522857)) (node (node (lf 12416458889) (lf 864770299064221712) (lf 12416458889) (lf 12416458889)) (node (lf 1614019) (lf 122608834625548) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 9002902911963730853926) (lf 16846250187) (lf 16846250187)) (lf 3408225)) (node (node (lf 12953329821) (lf 927827290783072284) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162629) (lf 1004418179181199434) (lf 59928820162629) (lf 59928820162629)) (node (lf 112434676543674628493180980) (lf 1098979471933669432) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 89619862323216))) (node (node (node (lf 1543577607) (lf 927841589735833654) (lf 1543577607) (lf 1543577607)) (node (lf 11289920813158069854226) (lf 837768494790950964) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 121510733373595) (lf 81371108376588) (lf 121510733373595) (lf 121510733373595)) (lf 8658034753)) (node (node (lf 5570207763) (lf 7526974222785304559632) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 1080976068271849548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8929278100447367282850) (lf 6789203541226405904404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487)) (node (node (lf 14698111115) (lf 981863889644453904) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1004423673115541524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960495) (lf 882798992701292586) (lf 7449960495) (lf 7449960495)) (lf 3285391)) (node (node (lf 100617059360903) (lf 1135002771930857512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 747672307484426248) (lf 1695823) (lf 1695823)) (node (lf 70926621122665) (lf 9002956971651933814852) (lf 70926621122665) (lf 70926621122665)) (lf 107212853379100))) (node (node (node (lf 22541129293831) (lf 107214866939962) (lf 22541129293831) (lf 22541129293831)) (node (lf 7852171315) (lf 981883680853753908) (lf 7852171315) (lf 7852171315)) (node (lf 51133398294557) (lf 945849385739436044) (lf 51133398294557) (lf 51133398294557)) (lf 3383707)) (node (node (lf 46732801187861) (lf 1080943082922639376) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980074653) (lf 138546787303508) (lf 16980074653) (lf 16980074653)) (node (lf 7047274535) (lf 9002902902068126203924) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 990879889489084564) (lf 85767544438812) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1004410480452206634) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 909824986633027634) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3187075)) (node (node (lf 57728185999369) (lf 981884780365135912) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465169) (lf 6789149491433807593480) (lf 5436465169) (lf 5436465169)) (node (lf 16980599003) (lf 111057922818122) (lf 16980599003) (lf 16980599003)) (lf 113262784528424)))) (node (node (node (node (lf 1204357) (lf 107214061355054) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 112158239719464) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 8560117987306438590472) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549853) (lf 1098999263142969436) (lf 16980549853) (lf 16980549853))) (node (node (lf 5167521805) (lf 113262784577614) (lf 5167521805) (lf 5167521805)) (node (lf 101717107957911) (lf 9298086854736732602422) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297830044) (lf 107759387836428) (lf 138553297830044) (lf 138553297830044)) (lf 3522845)) (node (node (lf 12282159251) (lf 819734302790434832) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669792) (lf 122604673957896) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282196226605860028456) (lf 7748434242956652068902) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3424597)) (node (node (lf 1826967) (lf 7527109337371195686940) (lf 1826967) (lf 1826967)) (node (lf 1679437) (lf 1004413780731969604) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 990893079265935416) (lf 2007157) (lf 2007157)) (lf 878304191582781456))) (node (node (node (lf 73733) (lf 927848737702264884) (lf 73733) (lf 73733)) (node (lf 16174817425) (lf 810743596075876398) (lf 16174817425) (lf 16174817425)) (node (lf 1540295949585891350) (lf 8560235080896750436360) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2023663)) (node (node (lf 13892968591) (lf 131954482479190) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 1080969471202066496) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1098993765584617484) (lf 1990885) (lf 1990885)) (lf 3408175)) (node (node (lf 828750302433935496) (lf 9298023783451228373008) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1613893) (lf 122610311200780) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 9002956955159259398182) (lf 68727060930667) (lf 68727060930667)) (lf 3514795)) (node (node (lf 1400995) (lf 981870486714220572) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 122609640030288) (lf 59928820162573) (lf 59928820162573)) (node (lf 134706416615604) (lf 9002902928456405270596) (lf 134706416615604) (lf 134706416615604)) (lf 89620666974236))) (node (node (node (lf 4765048839) (lf 100066497855542) (lf 4765048839) (lf 4765048839)) (node (lf 100617462112403) (lf 8855301945472603127860) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675210) (lf 882796790993436684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050865)) (node (node (lf 10403094675) (lf 8855139796094808195088) (lf 10403094675) (lf 10403094675)) (node (lf 16845856947) (lf 113255469711438) (lf 16845856947) (lf 16845856947)) (node (lf 860261) (lf 7231952420594004721684) (lf 860261) (lf 860261)) (lf 3473723)) (node (node (lf 51129505521677) (lf 1080943082923016208) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035941177349128326) (lf 1004403883113906214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 93465736773674) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 927840484519739432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920481182758551566) (lf 891787497707765768) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13872496543863466164280) (lf 9003056050843736145988) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212853674012))) (node (node (node (lf 1188972292462395396) (lf 927847087293972544) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325255864341) (lf 98964100268084) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820701) (lf 828760191729549324) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 10182981059645083369476) (lf 7527055287578597376016) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980025501) (lf 131949449314388) (lf 16980025501) (lf 16980025501)) (node (lf 15638257831) (lf 81371108868116) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 221207) (lf 6641611578635998052380) (lf 221207) (lf 221207)) (node (lf 58829979607051) (lf 1004410480989077554) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194345) (lf 1098976173398556722) (lf 16175194345) (lf 16175194345)) (lf 3416479)) (node (node (lf 3959775243) (lf 864793387331960872) (lf 3959775243) (lf 3959775243)) (node (lf 7583965201) (lf 747672312182259720) (lf 7583965201) (lf 7583965201)) (node (lf 16846250203) (lf 990902975944425546) (lf 16846250203) (lf 16846250203)) (lf 119857706909736)))) (node (node (node (node (lf 1204359) (lf 1080971124630487086) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 113257751363624) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158341) (lf 7748515291257270468616) (lf 64327135158341) (lf 64327135158341)) (lf 1056879)) (node (node (lf 3154255887) (lf 1080977171206242382) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 1080966172667183162) (lf 135801968418983) (lf 135801968418983)) (node (lf 193522637176912) (lf 108858899480588) (lf 193522637176912) (lf 193522637176912)) (lf 3178789)) (node (node (lf 12416376969) (lf 7527109330774125920272) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 1099000913752653832) (lf 1581241) (lf 1581241)) (node (lf 1925227) (lf 8560118003799113007142) (lf 1925227) (lf 1925227)) (lf 3490135)) (node (node (lf 2214830097) (lf 864776898415689756) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921869) (lf 122608700719172) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727597867093) (lf 8117513249515194957880) (lf 68727597867093) (lf 68727597867093)) (lf 927831143100301328))) (node (node (node (lf 4630618117) (lf 981891933230809140) (lf 4630618117) (lf 4630618117)) (node (lf 131954281660560) (lf 7600977388355065577518) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978123) (lf 9003001974662858768392) (lf 67626206978123) (lf 67626206978123)) (lf 9445859000902036996286)) (node (node (lf 44531361882121) (lf 1135026965952036954) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279119913) (lf 8855365009061525962828) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990887) (lf 134148204101644) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 6107389979) (lf 918813496874467344) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 1004393986301149204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389533805) (lf 801734197529428010) (lf 8389533805) (lf 8389533805)) (lf 3260771)) (node (node (lf 827433) (lf 9298140883638609985564) (lf 827433) (lf 827433)) (node (lf 59929625468941) (lf 1004423677276291154) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147479) (lf 909834884116725828) (lf 8121147479) (lf 8121147479)) (lf 810737553593761820))) (node (node (node (lf 13355786375) (lf 918836589504331834) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273753084066) (lf 8855355988668131672116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956382669815962) (lf 1044926379994693644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3187075)) (node (node (lf 14161207443) (lf 819734300642836496) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 1135020364117213262) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 828743702544842772) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 10478164982626875817996) (lf 9298140877041540218896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1908935) (lf 122606687223846) (lf 1908935) (lf 1908935)) (node (lf 16040943791) (lf 990885383758381098) (lf 16040943791) (lf 16040943791)) (lf 3309941)) (node (node (lf 2751782921) (lf 98964099989544) (lf 2751782921) (lf 2751782921)) (node (lf 999912930287337614) (lf 74774038544392) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615707) (lf 108858899562566) (lf 8389615707) (lf 8389615707)) (lf 100066497314856))) (node (node (node (lf 1187977) (lf 1135014321366990912) (lf 1187977) (lf 1187977)) (node (lf 12148170901) (lf 1080962874669400116) (lf 12148170901) (lf 12148170901)) (node (lf 68725718556749) (lf 882806686598234124) (lf 68725718556749) (lf 68725718556749)) (lf 3375377)) (node (node (lf 12147925139) (lf 6862999522521609830416) (lf 12147925139) (lf 12147925139)) (node (lf 138551351525532) (lf 122605479125012) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577781927) (lf 945837292856688660) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 10551816850932691550222) (lf 6862999529118679597084) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 120410416455883) (lf 1004418177570586674) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679251) (lf 9002956961756329164850) (lf 7852679251) (lf 7852679251)) (lf 3539325)) (node (node (lf 129204361715851) (lf 102262634922024) (lf 129204361715851) (lf 129204361715851)) (node (lf 63227757764691) (lf 8117333079141820743688) (lf 63227757764691) (lf 63227757764691)) (node (lf 2072701) (lf 115455969345616) (lf 2072701) (lf 2072701)) (lf 10939727912))))) (node (node (node (node (node (lf 155653) (lf 837765199141748782) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 1080969471201902632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 9002812823478508863496) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020102025498824900700) (lf 1099005860212703312) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13624270987) (lf 981896882039767116) (lf 13624270987) (lf 13624270987)) (node (lf 16443154581) (lf 7600923349557583544374) (lf 16443154581) (lf 16443154581)) (node (lf 121510733389981) (lf 1044936275599491084) (lf 121510733389981) (lf 121510733389981)) (lf 3277077)) (node (node (lf 810733704834072708) (lf 810727103535677456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 1004384089891045384) (lf 516151) (lf 516151)) (node (lf 66527500738601) (lf 1098959680724369428) (lf 66527500738601) (lf 66527500738601)) (lf 3359055)) (node (node (lf 1826977) (lf 8855247889082935050268) (lf 1826977) (lf 1826977)) (node (lf 129206375243915) (lf 1004411580903374904) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662547) (lf 8560172056890246201400) (lf 16443662547) (lf 16443662547)) (lf 878287698908119056))) (node (node (node (lf 1597579) (lf 819754099167117364) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 138546787287080) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 909801898767892488) (lf 64327672045589) (lf 64327672045589)) (lf 2105591)) (node (node (lf 9731956871) (lf 1135020368882270286) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 918839882737614912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1098989367538040844) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 12416360585) (lf 7527136352371890192400) (lf 12416360585) (lf 12416360585)) (node (lf 581699) (lf 122607492284428) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 9002893904764476096550) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 532513) (lf 8855355975473992138780) (lf 532513) (lf 532513)) (node (lf 51132458688525) (lf 122608834936902) (lf 51132458688525) (lf 51132458688525)) (node (lf 112434676557187077582389332) (lf 9003002001051137835064) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 981891930814890000))) (node (node (node (lf 107762072748165) (lf 837769597188259894) (lf 107762072748165) (lf 107762072748165)) (node (lf 63225610018867) (lf 819754093865517108) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510733439179) (lf 81369229328396) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521)) (node (node (lf 87970662170760) (lf 6641530507245635469328) (lf 87970662170760) (lf 87970662170760)) (node (lf 105565532897460) (lf 1080976068271833164) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925283) (lf 6789167512429386874900) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 12550627475) (lf 8855364976076177129488) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1004413777510744084) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 828755797172748330) (lf 7584211023) (lf 7584211023)) (lf 3342697)) (node (node (lf 56628540153895) (lf 918829986595848232) (lf 56628540153895) (lf 56628540153895)) (node (lf 14765629642) (lf 127558314983528) (lf 14765629642) (lf 14765629642)) (node (lf 135805928259766) (lf 1098986069003206724) (lf 135805928259766) (lf 135805928259766)) (lf 918841536836894748))) (node (node (node (lf 13356032135) (lf 107214866661434) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 8855364995867386429492) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869853) (lf 891806189405683724) (lf 6241869853) (lf 6241869853)) (lf 3318163)) (node (node (lf 1220629) (lf 79170474672144) (lf 1220629) (lf 1220629)) (node (lf 16980123835) (lf 9298239990318203011150) (lf 16980123835) (lf 16980123835)) (node (lf 1892455) (lf 8560172037099036901396) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 10805813397) (lf 819740897712603164) (lf 10805813397) (lf 10805813397)) (node (lf 15637979273) (lf 122606687453222) (lf 15637979273) (lf 15637979273)) (node (lf 62129856913489) (lf 7748461271151486107698) (lf 62129856913489) (lf 62129856913489)) (lf 3449251)) (node (node (lf 3825541129) (lf 927841584031383592) (lf 3825541129) (lf 3825541129)) (node (lf 62127843434573) (lf 7748299118475156291592) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255135803) (lf 1044943972449714246) (lf 8255135803) (lf 8255135803)) (lf 112161125400616)))) (node (node (node (node (lf 9518817189505810874372) (lf 927837191689322542) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 892941) (lf 112155823800360) (lf 892941) (lf 892941)) (node (lf 119860928987282) (lf 828737103596027912) (lf 119860928987282) (lf 119860928987282)) (node (lf 141304224719069) (lf 1044950569519480914) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 909820593553129611) (lf 1135019267223158860) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407855638) (lf 927841584434233398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510666272924) (lf 107757508788236) (lf 121510666272924) (lf 121510666272924)) (lf 3391773)) (node (node (lf 1237139) (lf 9297969740255699828752) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 1004410478170505224) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 8560054953404329705510) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244369)) (node (node (lf 1826971) (lf 7527091322972686172188) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 122607895412792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 891813888537444408) (lf 16846315731) (lf 16846315731)) (lf 810737552788455440))) (node (node (node (lf 1089541) (lf 878307492533633076) (lf 1089541) (lf 1089541)) (node (lf 12953444497) (lf 131949449314344) (lf 12953444497) (lf 12953444497)) (node (lf 12544308438262509879316) (lf 74774039101448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056439)) (node (node (lf 13892706443) (lf 13087211604) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813353) (lf 927847082126590016) (lf 31339772813353) (lf 31339772813353)) (node (lf 13060808272824844976194) (lf 7248412684) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3391789)) (node (node (lf 1319049) (lf 8043645186436697161744) (lf 1319049) (lf 1319049)) (node (lf 1630403) (lf 122609103093772) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 1044926379995037734) (lf 16846250155) (lf 16846250155)) (lf 3440993)) (node (node (lf 1319057) (lf 927827290917290012) (lf 1319057) (lf 1319057)) (node (lf 44535388872717) (lf 1004423676739420234) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554908754148) (lf 7453376426261984362564) (lf 138554908754148) (lf 138554908754148)) (lf 107212048367632))) (node (node (node (lf 2617319431) (lf 100066497577014) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357093109778) (lf 9297996781644673400884) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 138003542139035) (lf 1098959680723648524) (lf 138003542139035) (lf 138003542139035)) (lf 1056881)) (node (node (lf 5570256915) (lf 702640712344371216) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 8855419052257054507084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 801722102901522452) (lf 7315726437) (lf 7315726437)) (lf 3522871)) (node (node (lf 14698373275) (lf 1080943082922999824) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 122605479493652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927759) (lf 9002893906963499352106) (lf 7449927759) (lf 7449927759)) (lf 3375473)) (node (node (lf 127005875364007) (lf 819754091852234792) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 765686706262343688) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306077753) (lf 990899677409542212) (lf 66528306077753) (lf 66528306077753)) (lf 107212853395484))) (node (node (node (lf 9740061023700435124228) (lf 1135014320964337722) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64324987412501) (lf 1080962874132299828) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 990885382684229644) (lf 68725718605853) (lf 68725718605853)) (lf 3178761)) (node (node (lf 10182836931262867980292) (lf 79172890591248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953493661) (lf 1080983764853276756) (lf 12953493661) (lf 12953493661)) (node (lf 6912794663) (lf 7748542319452104507412) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 270363) (lf 1080949679992406044) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 122606955888682) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242064) (lf 945853783786258482) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3219847)) (node (node (lf 10920940896786378440712) (lf 1080963973643681832) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843434513) (lf 747672310303211528) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 1098989367538090058) (lf 16980598971) (lf 16980598971)) (lf 10939433000)))) (node (node (node (node (lf 1335429) (lf 981880387217866798) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 1135019264605519912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995625029) (lf 828737105475076104) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975708) (lf 1099005860212736104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5167620109) (lf 113260637110350) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669491) (lf 8043645209526441345082) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 1098986069003108364) (lf 1827035) (lf 1827035)) (lf 3359007)) (node (node (lf 12282159239) (lf 819734305072136208) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 1004418174752014344) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175145191) (lf 7231952430489609371686) (lf 16175145191) (lf 16175145191)) (lf 3490133)) (node (node (lf 1564815) (lf 837755298235498524) (lf 1564815) (lf 1564815)) (node (lf 44535388921925) (lf 122608700489796) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867123) (lf 1044936275599687736) (lf 68727597867123) (lf 68727597867123)) (lf 864780748316999696))) (node (node (node (lf 4630585349) (lf 107214463991860) (lf 4630585349) (lf 4630585349)) (node (lf 12886327440) (lf 810743598491795502) (lf 12886327440) (lf 12886327440)) (node (lf 1540295949585793046) (lf 9002956938666584981512) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2023647)) (node (node (lf 7600842263877932630150) (lf 138551552344150) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 927853679062138956) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 120953527566348) (lf 1876163) (lf 1876163)) (lf 3440943)) (node (node (lf 1269787) (lf 7600977371862391160848) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115702338) (lf 127558314950668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7584194667) (lf 8560280133385698639910) (lf 7584194667) (lf 7584194667)) (lf 3539297)) (node (node (lf 1466531) (lf 1080949679992766492) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 122610311200848) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135041812513980596) (lf 909834882237677636) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107212853018652))) (node (node (node (lf 9597689991) (lf 1135007172595253302) (lf 9597689991) (lf 9597689991)) (node (lf 133602945179827) (lf 864790092555223092) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191345281055680184474) (lf 891803990382395404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050817)) (node (node (lf 12013707411) (lf 702640714760290320) (lf 12013707411) (lf 12013707411)) (node (lf 12550758555) (lf 981897974504915022) (lf 12550758555) (lf 12550758555)) (node (lf 7852630117) (lf 828743700665794580) (lf 7852630117) (lf 7852630117)) (lf 3506491)) (node (node (lf 51129237020685) (lf 79172890968080) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630405) (lf 1004410480183771174) (lf 1630405) (lf 1630405)) (node (lf 16175194319) (lf 8117513241818613563434) (lf 16175194319) (lf 16175194319)) (lf 3506545)) (node (node (lf 1035927981061849222) (lf 98961684070440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920480632667160590) (lf 909801896485683208) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872528070710259417144) (lf 1098986069003436100) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1135014318951071772))) (node (node (node (lf 1188972292932182020) (lf 927848738507571264) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7852171285) (lf 8855419039062914973748) (lf 7852171285) (lf 7852171285)) (node (lf 8389369933) (lf 97861903990796) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 83418980840616371454885892) (lf 7600842263873569800208) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565599989916) (lf 1135039055815114836) (lf 105565599989916) (lf 105565599989916)) (node (lf 16040911047) (lf 1098959680724140052) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 221199) (lf 7527055294175667142684) (lf 221199) (lf 221199)) (node (lf 99739700883462732043010058) (lf 1004411580500721714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952553) (lf 8117513246216660074546) (lf 17248952553) (lf 17248952553)) (lf 3441021)) (node (node (lf 7181131819) (lf 918836583665713192) (lf 7181131819) (lf 7181131819)) (node (lf 12396716465226540220432) (lf 9002758780282980319240) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846250171) (lf 9003002010946742485066) (lf 16846250171) (lf 16846250171)) (lf 119859854393384)))) (node (node (node (node (lf 1335431) (lf 95668451344430) (lf 1335431) (lf 1335431)) (node (lf 11745452175) (lf 1135020364117164072) (lf 11745452175) (lf 11745452175)) (node (lf 46734814781461) (lf 8117450172732132589576) (lf 46734814781461) (lf 46734814781461)) (lf 1007735)) (node (node (lf 5301739535) (lf 1080977173353726030) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 1080966172667199546) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520221159456) (lf 111056043720716) (lf 193520221159456) (lf 193520221159456)) (lf 3195173)) (node (node (lf 1237129) (lf 837748701165731856) (lf 1237129) (lf 1237129)) (node (lf 1581217) (lf 122605478772748) (lf 1581217) (lf 1581217)) (node (lf 7315742795) (lf 828753598149492774) (lf 7315742795) (lf 7315742795)) (lf 3539287)) (node (node (lf 4362346525) (lf 7600977378459460927516) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 1099000917779185732) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867061) (lf 8560235107285029503032) (lf 68727597867061) (lf 68727597867061)) (lf 927848735286345744))) (node (node (node (lf 172037) (lf 1080971125033140276) (lf 172037) (lf 172037)) (node (lf 131954281660560) (lf 927837186387722286) (lf 131954281660560) (lf 131954281660560)) (node (lf 12765696388745191374922) (lf 1044909887589253128) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2105473)) (node (node (lf 10035172900632860393480) (lf 131954482544752) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023593) (lf 927853681478058060) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 7231871355800711905300) (lf 1892547) (lf 1892547)) (lf 3162419)) (node (node (lf 10537361555) (lf 9298077826646756917264) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943859833552900) (lf 1004400583371014164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584194637) (lf 7231952432688632627242) (lf 7584194637) (lf 7584194637)) (lf 3309923)) (node (node (lf 1315106070263562244) (lf 1080949680529866780) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 121509793849541) (lf 122609640243282) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 9002920942854914785348) (lf 8121147447) (lf 8121147447)) (lf 878300893853155356))) (node (node (node (lf 11208351879) (lf 918841538850160698) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 918833288083767348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 91266713174028) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 12013756563) (lf 837748699420753936) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1080977167783477326) (lf 138001260109995) (lf 138001260109995)) (node (lf 958565) (lf 9002839851673342902292) (lf 958565) (lf 958565)) (lf 3408193)) (node (node (lf 10478164980977407000588) (lf 1080943083460100112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630345) (lf 1004418176765280294) (lf 1630345) (lf 1630345)) (node (lf 16040911055) (lf 9003001993354556440618) (lf 16040911055) (lf 16040911055)) (lf 3252619)) (node (node (lf 7046766631) (lf 1135006070465789992) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998050958) (lf 6567707497755597504520) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615675) (lf 1098987168514834502) (lf 8389615675) (lf 8389615675)) (lf 102265520603176))) (node (node (node (lf 2885787659) (lf 927853686511222860) (lf 2885787659) (lf 2885787659)) (node (lf 16443154611) (lf 9298239976024551850036) (lf 16443154611) (lf 16443154611)) (node (lf 51132995575837) (lf 891813885987192844) (lf 51132995575837) (lf 51132995575837)) (lf 3408145)) (node (node (lf 10537312389) (lf 7084360451406527102992) (lf 10537312389) (lf 10537312389)) (node (lf 138550948823196) (lf 122606687084582) (lf 138550948823196) (lf 138550948823196)) (node (lf 15503777959) (lf 9002956945263654748180) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 1319067) (lf 7527082315773431414812) (lf 1319067) (lf 1319067)) (node (lf 129206509478091) (lf 1004423675128807474) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679219) (lf 1098976173398786098) (lf 7852679219) (lf 7852679219)) (lf 3359103)) (node (node (lf 837765199679471754) (lf 918839882200645672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834460741651) (lf 8560054936911655288840) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727329366109) (lf 1098993765584617552) (lf 68727329366109) (lf 68727329366109)) (lf 138549404860456))))) (node (node (node (node (node (lf 548869) (lf 864786796906020910) (lf 548869) (lf 548869)) (node (lf 352269) (lf 105561169854504) (lf 352269) (lf 352269)) (node (lf 102158438002440724053245970) (lf 7231952413996934955016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139105067245789) (lf 134148204101712) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11476885643) (lf 1080976071694614604) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319124) (lf 864791192066850870) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766813) (lf 101162317971468) (lf 139103053766813) (lf 139103053766813)) (lf 3293461)) (node (node (lf 1237015) (lf 8043591143241168617488) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 1004393985495842824) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 6789167522324991524902) (lf 66528037642281) (lf 66528037642281)) (lf 3408207)) (node (node (lf 1269911) (lf 810733702887145500) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 1004413779926663224) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 882806689282687032) (lf 16443662515) (lf 16443662515)) (lf 89619861667856))) (node (node (node (lf 1335443) (lf 837768497676632116) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 131948912230440) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 9002920909869565952008) (lf 64327135043605) (lf 64327135043605)) (lf 2105583)) (node (node (lf 11745239183) (lf 13086933076) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 8855355995265201438784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 115454224498700) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 1220745) (lf 7600923328666862616592) (lf 1220745) (lf 1220745)) (node (lf 614467) (lf 122607894986764) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 891803991053746214) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 1319069) (lf 918820093944234012) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 1099000917913403462) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676557187077582389300) (lf 1044936275868319800) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1080953530431176720))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 32439284424723) (lf 9297978767246163886132) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 945837291111350284) (lf 138003542139091) (lf 138003542139091)) (lf 8658034801)) (node (node (lf 1204243) (lf 6862891436130552741904) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 112158239785036) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 765693305882492948) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 14698111123) (lf 927820696129224720) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 122605479264276) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 9002839863767970807850) (lf 7584210991) (lf 7584210991)) (lf 3178861)) (node (node (lf 10847144907794660253702) (lf 95663149137960) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120960038027460) (lf 134155384815724) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528440393833) (lf 8117513256112264724548) (lf 66528440393833) (lf 66528440393833)) (lf 927831143905607708))) (node (node (node (lf 7305658333200028598407) (lf 981891933633462330) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 927840487338524724) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294605) (lf 909820588183601164) (lf 51133398294605) (lf 51133398294605)) (lf 3326211)) (node (node (lf 46731190509587) (lf 79170608889872) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550840477) (lf 1135020364117508174) (lf 12550840477) (lf 12550840477)) (node (lf 7986815079) (lf 9002893894868871446548) (lf 7986815079) (lf 7986815079)) (lf 3547567)) (node (node (lf 14832378013) (lf 864776894657396764) (lf 14832378013) (lf 14832378013)) (node (lf 1908873) (lf 1099000915765919782) (lf 1908873) (lf 1908873)) (node (lf 62129722695761) (lf 882803388868755506) (lf 62129722695761) (lf 62129722695761)) (lf 3506553)) (node (node (lf 7046897705) (lf 100061195714600) (lf 7046897705) (lf 7046897705)) (node (lf 44535523155985) (lf 9002677715489687502856) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980599027) (lf 1098987168515063878) (lf 16980599027) (lf 16980599027)) (lf 112163272884264)))) (node (node (node (node (lf 1106053) (lf 95668451049518) (lf 1106053) (lf 1106053)) (node (lf 164933992267788) (lf 981896874993221672) (lf 164933992267788) (lf 164933992267788)) (node (lf 133055068520594) (lf 7748461248061741924360) (lf 133055068520594) (lf 133055068520594)) (node (lf 17249050869) (lf 9003056058540317540434) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946296333) (lf 1135019269370642508) (lf 1946296333) (lf 1946296333)) (node (lf 93696104730989123407757334) (lf 927841584568451126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 945863679390810124) (lf 138553297944732) (lf 138553297944732)) (lf 3473693)) (node (node (lf 1237127) (lf 7084369458605781860368) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 1004411577682149384) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 765703203366191142) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162451)) (node (node (lf 1237135) (lf 7600878299267658596380) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 1099000916973879352) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 909828285167910968) (lf 16846315699) (lf 16846315699)) (lf 878300893047848976))) (node (node (node (lf 872488965) (lf 918841538447507508) (lf 872488965) (lf 872488965)) (node (lf 16174817455) (lf 1135039055815114792) (lf 16174817455) (lf 16174817455)) (node (lf 47834326425623) (lf 1098953083654373384) (lf 47834326425623) (lf 47834326425623)) (lf 2056431)) (node (node (lf 11745222791) (lf 138551552344148) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136309) (lf 927847084408291392) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892581) (lf 134148203872268) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 1515681) (lf 8855301925681393827856) (lf 1515681) (lf 1515681)) (node (lf 1663171) (lf 14965932044) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 91266713518118) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 1581217) (lf 8043708243428550230044) (lf 1581217) (lf 1581217)) (node (lf 59929625501773) (lf 122609103372362) (lf 59929625501773) (lf 59929625501773)) (node (lf 1135041812513980596) (lf 891820483728162884) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1134996725959720976))) (node (node (node (lf 4764803079) (lf 107214598225974) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357227327506) (lf 7527136372163099492404) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 120410684874907) (lf 765703198936973324) (lf 120410684874907) (lf 120410684874907)) (lf 8657969217)) (node (node (lf 5570453523) (lf 702640712478588944) (lf 5570453523) (lf 5570453523)) (node (lf 12550824107) (lf 9298140910026889052236) (lf 12550824107) (lf 12550824107)) (node (lf 7852597349) (lf 7748434233061047418900) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 8043618171440365453450) (lf 79172890951696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503843527) (lf 1099000914557960212) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 891806191956049962) (lf 7449731119) (lf 7449731119)) (lf 3408241)) (node (node (lf 819750800901554310) (lf 864790088797028392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028331806791) (lf 828737101985054728) (lf 61028331806791) (lf 61028331806791)) (node (lf 13872528070710259515496) (lf 9003002007648207601732) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 981891931620196380))) (node (node (node (lf 1188959098322862084) (lf 918839888039215168) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3825639445) (lf 98964100251700) (lf 3825639445) (lf 3825639445)) (node (lf 6241820749) (lf 1044928579017981964) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 1134986279256391696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123829) (lf 119854821228628) (lf 16980123829) (lf 16980123829)) (node (lf 16040927463) (lf 9002920916466635718676) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 270359) (lf 85769960357916) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 1099000916034355242) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 1044932977064804402) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375485)) (node (node (lf 1400875) (lf 100063611633704) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 8117315064743311228936) (lf 7583965261) (lf 7583965261)) (node (lf 16846315739) (lf 8117513259410799607882) (lf 16846315739) (lf 16846315739)) (lf 13086916648)))) (node (node (node (node (lf 1597573) (lf 981891932828155950) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 113255335444520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 9002839845076273135624) (lf 64327672045651) (lf 64327672045651)) (lf 1056891)) (node (node (lf 81000833945388945089052676) (lf 113262784593998) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107859607) (lf 8855355991966666555450) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 108857020432396) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 12416376981) (lf 9297978747454954586128) (lf 12416376981) (lf 12416376981)) (node (lf 1441222253865320480) (lf 1004423672310235144) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175145189) (lf 828753596270444582) (lf 16175145189) (lf 16175145189)) (lf 3408215)) (node (node (lf 1826959) (lf 8855274910680699322396) (lf 1826959) (lf 1826959)) (node (lf 51132727140427) (lf 1004418178778546244) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528306159701) (lf 101162318168120) (lf 66528306159701) (lf 66528306159701)) (lf 878307490117713936))) (node (node (node (lf 1409392645) (lf 107214464008244) (lf 1409392645) (lf 1409392645)) (node (lf 16107700398) (lf 837765193840148526) (lf 16107700398) (lf 16107700398)) (node (lf 51133398278219) (lf 8560280116893024223240) (lf 51133398278219) (lf 51133398278219)) (lf 1958111)) (node (node (lf 1187857) (lf 1080983770423492698) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 927853679196356684) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876131) (lf 1098999263142838284) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 3959660571) (lf 918813494458548240) (lf 3959660571) (lf 3959660571)) (node (lf 11953868503918561476612) (lf 14966161420) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742797) (lf 1044926380263669798) (lf 7315742797) (lf 7315742797)) (lf 3162467)) (node (node (lf 434217) (lf 85769960718364) (lf 434217) (lf 434217)) (node (lf 51132458639373) (lf 14966161488) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554908639412) (lf 7748542345840383574084) (lf 138554908639412) (lf 138554908639412)) (lf 783715955829489692))) (node (node (node (lf 10134560903) (lf 864793393975787578) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 918833285667848244) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 909818389160312844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17248952513)) (node (node (lf 14161191059) (lf 9297861653864642740240) (lf 14161191059) (lf 14161191059)) (node (lf 16845856939) (lf 1080977167783460942) (lf 16845856939) (lf 16845856939)) (node (lf 7315693637) (lf 7748461254658811691028) (lf 7315693637) (lf 7315693637)) (lf 3522875)) (node (node (lf 85837127537679366701088780) (lf 1134986279256768528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15637995717) (lf 1004411579695415334) (lf 15637995717) (lf 15637995717)) (node (lf 16175194287) (lf 9002956957358282653738) (lf 16175194287) (lf 16175194287)) (lf 3539313)) (node (node (lf 8486322024707295297670) (lf 981883680853491752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 74772159496200) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710125199416) (lf 9002920943954426413126) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 95668450738216))) (node (node (node (lf 1122439) (lf 981891934036115520) (lf 1122439) (lf 1122439)) (node (lf 12416622771) (lf 981883682867068980) (lf 12416622771) (lf 12416622771)) (node (lf 6241755165) (lf 97863783038988) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 10182981059645553156100) (lf 783705505637187600) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138551351525556) (lf 138546787582036) (lf 138551351525556) (lf 138551351525556)) (node (lf 16040911015) (lf 8117513229723985657876) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 188431) (lf 783712102706954268) (lf 188431) (lf 188431)) (node (lf 99740291179273090748661770) (lf 1004413779524010034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753663541480) (lf 8560235103986494619698) (lf 140753663541480) (lf 140753663541480)) (lf 3473789)) (node (node (lf 102816082649227) (lf 102260219002920) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 6789167505832317108232) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 1044946171472969802) (lf 16846119099) (lf 16846119099)) (lf 131952334995496)))) (node (node (node (node (lf 1597575) (lf 107214061633582) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 119852807913512) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158293) (lf 9002893888271801679880) (lf 64327135158293) (lf 64327135158293)) (lf 1007727)) (node (node (lf 5301723147) (lf 113260637388878) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 8855419042361449857082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193522637176864) (lf 990902974870536204) (lf 193522637176864) (lf 193522637176864)) (lf 3260709)) (node (node (lf 1515671) (lf 8855274904083629555728) (lf 1515671) (lf 1515671)) (node (lf 2105537) (lf 105014500835340) (lf 2105537) (lf 2105537)) (node (lf 7315742763) (lf 9002839861568947552294) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 270365) (lf 918820091528314908) (lf 270365) (lf 270365)) (node (lf 59928551710789) (lf 1004413780866187334) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528306045013) (lf 945857084065988664) (lf 66528306045013) (lf 66528306045013)) (lf 89619862028304))) (node (node (node (lf 4630683653) (lf 98966986227764) (lf 4630683653) (lf 4630683653)) (node (lf 16107700368) (lf 95665565368366) (lf 16107700368) (lf 16107700368)) (node (lf 12765561280206010400794) (lf 765693303332175884) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 8658067577)) (node (node (lf 10035389081661512728588) (lf 1135039060579942512) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639157) (lf 9298086866831360507980) (lf 12416639157) (lf 12416639157)) (node (lf 1892515) (lf 747678907372978196) (lf 1892515) (lf 1892515)) (lf 3195187)) (node (node (lf 10537361547) (lf 927820693713305616) (lf 10537361547) (lf 10537361547)) (node (lf 15369609413) (lf 1004403881905946644) (lf 15369609413) (lf 15369609413)) (node (lf 8389501005) (lf 828755795293700138) (lf 8389501005) (lf 8389501005)) (lf 3178857)) (node (node (lf 1368103) (lf 9298239962830412316700) (lf 1368103) (lf 1368103)) (node (lf 120960038027460) (lf 1099000918718709842) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986667575) (lf 945863679390908484) (lf 7986667575) (lf 7986667575)) (lf 819744752848519196))) (node (node (node (lf 13355835527) (lf 927843788759089210) (lf 13355835527) (lf 13355835527)) (node (lf 8929061900174174208146) (lf 9298077846437966217268) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241869909) (lf 801734195516096524) (lf 6241869909) (lf 6241869909)) (lf 3219847)) (node (node (lf 14161240211) (lf 864770297587630096) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 1135020364117229646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827461) (lf 7453367392674450538516) (lf 827461) (lf 827461)) (lf 3440961)) (node (node (lf 10478164982626875768844) (lf 9298239956233342550032) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15637995657) (lf 1004423674323501094) (lf 15637995657) (lf 15637995657)) (node (lf 16040714415) (lf 1044928579286925354) (lf 16040714415) (lf 16040714415)) (lf 3375481)) (node (node (lf 31338833174537) (lf 837769590141796392) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 6789068426640514777096) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332443) (lf 8117513257211776352326) (lf 8255332443) (lf 8255332443)) (lf 107214866432040))) (node (node (node (lf 5033271307) (lf 112161125466188) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 1135006070466347060) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718556701) (lf 909828284765110284) (lf 68725718556701) (lf 68725718556701)) (lf 3457297)) (node (node (lf 12147990677) (lf 7527082309176361648144) (lf 12147990677) (lf 12147990677)) (node (lf 138551351476380) (lf 122608834625599) (lf 138551351476380) (lf 138551351476380)) (node (lf 9076870068535266164902) (lf 990873289130475540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)) (node (node (lf 1319063) (lf 7600869292068403839004) (lf 1319063) (lf 1319063)) (node (lf 113813212455051) (lf 122607492759602) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 882806687403638840) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 1053944579064422562) (lf 927847081589604392) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026200147) (lf 765686710691774472) (lf 63228026200147) (lf 63228026200147)) (node (lf 114852675792889672658419804) (lf 120953527566416) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138551552344104))))))
set_option maxRecDepth 524288 in
private def p24103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c82388c7730e211b463b986d08d5b1dcc35647398efe1ce2333c77f0ccd1c7e3bf871e8e0b1dfc38246cf8efe1b3a362c77f0d891cee3a587588e1b1d7438646778eba19da34cc76b0d3119663b586588e1f1dac38746218f02188239cc77d0c4112b639d84ac8e6f1ce425646998e6e12b234bc73d095905ee34c817a8d2b1a5c0bd46678d2a05ea006c6670019198e331800c8cbb197400646598cb20032779c3c9071d3bc6021834285970c0c16542cd86060b321bac32706e90de6193837888130ca42044ee583663b92691c1a51a453ac60d88eb09d07068c7414eef8ca20c62738c32f1ce1104e2c884129c7306d471c4a87890e2a1a115c30f04550f8624b83e083fb06cc0fe4201836608020ffc1b303fd114e24a845287230cbc1c8438b865e0e2a1c4c32f07110f6e24b83da87b3125c1ec43df892e0f7a150c30d05410a9618682a4854f0c34153440b8662102a16fc30b05bd07560d881d483a306c40e841d78362075a101c1b3040509660da825884bb06d412e440d866210320e7c1b1039d0a7e186829e85470c34151425b836a096a12fc1b504bd08160d9820486a70cb41a9438d865e0e321c7c32f071d1046198841088b7125422d4457892a115a22ac49508a9116624a84589dc30cb47704eaf86623aba74ec1b31d3939360da8e4c9c4f010c7134eed88e23ae2775c161033130ee61d833a9dd3032c69945af89c2146425d85ae9dcf1b2c38dc7330e351b1e3b286c68eb716a419d86f10eb534960648d32997b32f46924ee5843a020c1004ee380ba39bc0e94ee180ca13f41a94e6f815e02ac015433b86460cea00fc4bd003e074a691c651093d33061f78e6e881f0cc42074cbd997a33042138d22997b107c20d8cbc9dbf11cc75c4edd883e371a76dc427083e372238bc6491dae0fe438f87210efe1dcc3948717093e05bc2194ed98c9211cc762819f0e6a0564349c6e70d253ae60d28eb89daf04ec2f28ed587f21102769c07b1da306b40994ecf8aa615442654ecd861a044414f4ecb833e11cc764c649093e173c763c72d0ec71d943b14ec5833e11cc24f4ec389e61462760c21b03fd3afe6808dcf083a382a75ec6250c5a1852699c323007e03cc61d833a881f16442074d25998634cc20e8d249d772d3c5df841d1739103e070840e9d73194424f8e550cd13ade09c83f9087d3ad60be818702653ace0c2819302653ac602c81d49d5f12542054ead89f613dc31d4eab834e04ca754c33101ae103a753c331081d3a96274804f0a1e01cc751c7430ce71c9c3394dc582220a926d9cdb31b7a0f346e24ea1836213cc0e84e9f8136086274ec52f0116080a74cc63f0b3a180274bc4d10a1d0cde1918336873f3a5c74c8c91073e32d274cce971d320e746494e9b89a20cea74cc3a31d2f328c64f83b519153a5632086009d270e941d08dcc9d2300ec747c4d706791bc639386f08d0f1c9c3434e8d8aea15cc31d4e8b8c260ab261dc6f30d131b643444c1d986230ec20d8c1c8bf312e425d85f893df13f44f74e8981d60562743c547060e026c10b474f8ee21dcc3a743178602069418b4e858a8e14ec2b64e838c9a0fcc2504e8186460eac26b83389cff0cb424b83528d7b1dac35e4e7d835a39ee05480c49cf3137426c8dd488270384209428d860a0a3273bc035067201bc73ac66f0dd50c6618083189ce700d419c4e71828604fc1c54e6f87e60fa449a4e6d8db61ac63bf86b09cd7060c0ca80c49cd312840ab8e678e561a363b9868c8bd317a42f384ca83a706c40e949ef836227ba732cdeb1b8639746da4deb9bd60e841cf8cac9bd737ac1dc8c9c9cc7138428c4e6182ea02fa72fc139088539761d3839f19190f7624b80b307b9396e72d8dc3076e32b272dc3b5077632326e0cca91bfe0ee46e04e59834a0c6472bc4a11cab1b8c398c7330e61394e18282b10633069418c4e51861617d42a8863a9c9f125418585f70c7539362c880e104b9392e2c085b281eb09b421380c901e9392626981bc9c8f06b4062476d8d3a19be3b6866e9c8b013c0394e438ca61852720c65b0dd116ae2fe84250b5538fe16a81988e931d743a44e3d842202dc2b182389c77069c0d782f48cc319843ac85aa8dff1bfc3b586e89c73163c2fb825e9c6f1a7c342c74b0d0938d62ea86c50efe1d7a001c399000538ae1978e2a822f045c0cc4e2b8a5e022c1c640d3800a38d2068c0d301a206621eec55f07b9001e24b855f07c1000e00380031c5538d62be824a9c67125c1ee46fb8e4e1bea37ac76b0dfd0d0e19583428cb7196c37a4e278656389a718c021020938be37b87009c5b001c000874189d20d2a32fc65f0e811b0633086c08def197c37b4e2b8a3a0dda353c6a70eda1afa714c76d0d4d389e27183428e07035408246658cca1c0a352c76b0d493896275850e9c47035c08240c381863886397867f8ea619fa70fc115022600aa087c10f021a00aa543c5eb0286115a4f7c06503a905e60bc81750bba0b34301866b8d9e1dfc3b7466986020c5a2dbc54707de193404d81a309421ca4397866b0cd21c7c33f8751088602fc1d3856c8b63023c05e42ad8b6e12cc2d842ab855a0ae415582b713dd0ab670f8a87055a281a70fc2af0576278270ec421082a368270dc3f91105386631586291c2f01740308198979300cc01e80391791) (q (ReplayFast.packedGroup 6 0x395e39884a29ab3026c05f4d5388f2190c2504d51826e177416646dd8cd2180c39e86dc97f303f45fc4d4183e20b3268cc1a51cad342e77e856c9a1306f4634c6a30de529fe71084a294ef1ac433d4a73831e04ca537c5e506da110a533ce1f0549297623c8a4a94ab17dc22d4a4b833e0fcc0478e831e1e1cbc0ba867f017d28d62df810b0869276e08882a2930f151478246ad8e3e1a2a349c14d08b11a3e1c883c28427180c349877a82f305e453986ad04260bc41758a550ca2069478986e30e621a3c25148419aa620fe1068c688d1f29540d28f130db61ac42448653108220fc3478a4b046206a451a83c903e229dc1b180c4921704ec2f282cc8d1f242c11a83eb0aae299c2bb85170a2a17a478e86148427261c780868f130e067c0bc8e5714aa08cc109890a8d1f261c52e890b1e023c24109c19f02f229cc4ed82e5045e292c51a808f026e026c0f8815b0d161a3c358867f0426076c05e4a5d930e3c0478346ad82f229cc52e8a7f05e20bac52a81a514de069478986dd0d5a292c1f8890b046228d40f88eb9075e0ec41074a7f94ba29cc0bc8987033e11dc53f8e5714aa0b94119822f1496242c51a8095026e026c5fdc15b1d3e02fa53fca5d130e11dc0bc83f11e16242a539ca7314fe39747844bf981f200aa53bc0990152085c2a78a6694e729fc0bc89db14e62fec1718a4b0bba0c6c119822f121628d40d181f11e5e297453b8d191a7e079c0f281d91aa22fe46848c3989e6393a53bc45d14ed2fee5398a7f02f2261c1198f2d121529ce0bc8a7f1e4e242c18d822f14e60b8c72e8a35149607c41f88a5d0346276c53b8c391a3235045fd81e703b2356468585151c9f01640e94d199d3a0f1261cc0bb03ca320a53bc5dd0c86121453b813b059a1b54398849e94e73c9c4858179045e28d404d831b07d6299c1f88a5d034629fc4c382fd08f2023c5398c3900d216c433e868d02b604d409c8a770bee3c7a61cca350136276c68c85b1182219ec0ec86b10426082461c4d198aaa276c0f281e903b6368c68c851506b6074c05883de94e705e4793890b05fa0fac533855507e2297432b8a7f130e11e40d18643093e123c539872d0bee05341bd8e4f08b61c641ec85b907ee0d142184f2f8c8611d429f8e919d221282796c1a30c8611e4250872b0e5e1a3433f808f1cc339840ad4f2b8aae15da794c4f303a53c9e11981789e3719143344f198286116253dc189018915a62ed844282f329ec0bc856905e20bac52a864f034a19a436d86b1047e29ec5258f1903523c6a2b4ca7b130e15a452a819d1e4e3c0472b4f1f86f611622b4c98714f605e41728a4b026e3ca42b4890b011e3c047874f1186f63c42787c19f1e1d15a64ed8a7b02f20b945258f01033e193409b84a10e561cc4346815b041a081c35c86d50eaa0b3430f822d0ad228d40ee821482f329fc795817914aa069478f8e5d1cad3c7e53d83f307d2242c53381a900f639ea0bcca7b14fe3cac1718a4b0a7605e42d58a35045a242c72e874c9df70dec1ee474d8c823c7c74145ab8bba16ac2a381f10e9a1ac43678efb042d05e629d864107e6242c1168a350a8e07c472e85dd0c0605e43b786b1042d3cae53d8a7f0c82261c7948479033e128429d8f1e9e5329ec793c3f307d2242c2b88a669e4b0dec30dc14d0bee11622b8c07b1cf915ae2b8861b0ad53c8e0cf84a09e4306747904f1f8e561cbc39e874b1e3d3c8632786689e3f180c30f856c9e3b0c3c24b83dd0c760df42c084ca9e3701ec0624f198132029c51a85471e2f07c410b4f158d021b8a537ce5708de29ba789c6510cd13c461ee82389e1f3a0c786ce6702b53c1e03d81ad1e0e29ec785c2331e133ae452a4f0787d239ec5334e578ca2395c3344f05813a0f4a781c13702b53c062398a6e9dff056c73384a09dfb3bd42514efb82ea0b3276ac1390bb63b5277cc5450add3bde2508ef58e621d52771c7050cf53b062a782189d3f19fc3474e9b8bb611023a7c74f0c053a4e38c84329d23180c747c73d0e553a1619c86f10d2d39de1e483c306f6123a739c7390e51030e0d183f10126030c250405780aa015c0cc47578cc61a5a341c0bf0ada1a0c3ab4e698aaa0f7a72fc4db0eb539762388a6e9cb715542bb4e598bb6397a729c64308f2127a070c0e10b22097a6e2c00f003604122dbc4610b6d1c5e2dd87169b830c346e24781833e39a23bfc3231ced1df60d88ee28ee7192424f45ab8c823a1226ac4d50b551dc61808e588ed7396c6e045b1833616c23b2c3a71d251d761dc8e908eb300d474d475383623b023a8c3071d3d1d061918e8e8e670c8c7394727864a1d02392c6511ca51b9e1cc8e5c81eb00fc07a4217860e085a1a6c32506990a3e182828e84330c1c10c4213860e084a1bbc32706ed0b2618182c8842b0c1c10a431586020c52189c30106250ce61918338866b0c8c19a433d86460cf2203c329080d0d2e192834a880b0ca420246e58dce1b9236bc6e70dad1b3637386cc8d771b9c35d46ab8dce1aaa341c6e70d0505ee399817a8e2b1ccc38a46918e661a42385c7330e151b6639987248d031ccc340400d8db20032351c6d90d4519e636c86788ceb1b6433a46638e4e198a3a5c7530ea11c263a987088d6f1d4c35b46af8ea61aba389c7650e251c663b287188e7b1dcc3b847218ee6) (ReplayFast.packedGroup 6 0x403624b8b671dc22e9a566c0d504bd2b2e5d683c5205e2eec59a86370c5212545e083a7176a15dc2b38acd15960fe45624e27a0b2389c806905b841a2f02806d05b205618c41e0905d201a08345de500d882a403282ec20d1735416e1068bae9c4f0f147135059a056065c0c2818d092a2d2c5a2816b169210dc82c89b3082a2d041b18b05168e031405d88d0a0b32d145a5902b169218c423983c5201909fe2c380d504fe097a338c67100e1415e05d83cd20a224fa82ac05309da0d2a829c495081a3abc00d84bb1cfd414624a849712820fe44a1504f9d8e175234ac7190d29016e02d8e7ea09b09b46994bc58dd20cd259acbc5041a2cd2330c6610ddd412e05d83cd128526e624a89b908ca2bc2824c495092e411e045852f072141161de90409fbf02ec466475d806e032c194841d1fbe1d72821c613091d410624a849707160e2400884b1068540fe16782f6a07b1254814503b859e0bd281cc3b7067940de2c385b49e0b02847825035833e15bc25050338ca20c647bcc0a10a9e3de233bc6370c5215da338c6770ce13bd632683f31d0615be77a856ea0631bcc33a8e448b23125406380cb01922cc45928591082140be24a80d6a05b109c20e8b39166240ae2c28eae81af035c20650298662104a813c275037940965958ee1164118163218604a04701ec11f50219372407e23189b28dbb19142ed86dca03b11c42cd877320373b1c2e84f4d9e9a143253dc17d14f5406602981c69f4f01fc1d28fa697ff081c5ff4bdd84d609d45ee50178982080a80ac2cf1d39404e3198576a023101c004834ca01b0fdc22e900ca01f17ac229500d88a610dc1d28ac2a01710dc561500985d2080a803c2010972074a802c52f071d400e10d81d2a00304bc08f81989fff122c2498ffd8286116a7fdc00900e53fe6167825e9fef09ac6664fed80fe14747f64ff589d2013c1a54ff3852207527f8c4eb1ed13fbe274850e9fdb0e9c1bb4f7584fe3dd23abc4dd0afa06f412586bd0d35071614182ac8387070c0e287569fd70a0c7454fe9833a3ce27f3c0cf0afe10227f2c0c901d93f8e37287689fc3192c18a4fdf8de61a240774fdd896213042d64fdb809a01b22d4c5cd0b513e9e21b8378963f18e43158b1f1f4d3f662748fd78ace1432717c0711c5b3a8c2864003879a000c7178e2c9fab13a42864fd39c5e0dda7e8c5851d4d3cde79b81bc9f9f09c40de4fcd8df61a5a7e5c1eb006a3f26379867500e53f1e222840a9f8b109c6924e9780823a5c0de4fc1809e3f027e1c03d03ca3e727e0c1e91f39142e74f850a9d2f1a7432f8e969f7f31a40de4fbd806a3eee0278fb49f730c2c187852f011608125b1c03304d6392226acb6309a93ede74f850c963f3ecc58f4f0189a63c047244fb58eda01ca71bc0c904d238da7d9c30d061e3a827d8c03d04de38da79bc6a10de20ce20accf3702b13e9e18783091f4d169e34f873b0b4d060e0c8818302653ebe2c285ac9f5b161c12d4ee79dce3e5271bc0f31c6e39224c0c15513013eae274804f06993ea601e80f31c6e06f274bc4e91d2d2d8e39d869e963f2d8c1068b1e9f4f15dc11b4fa580b2073a783c3030bba1ce22c7c58f1e0d180e2ee86029f47335413a8d989f4302141e14f63834602747b184a29f3f00cc0f284dd04e23e760398f9b8eda06f219bc04d006a01cc73a83369f3305342fb84569d1f190c7474f158146029401545b18b623c5418a4f978c86118c2504de988c20db41f18de89e6b068c1f58f349f2b16fc085828e9aa307c46a84f9388f2056a7c8c47914493e3e26f833a9f1b067c09c84651e1b3c3424f46d1833e1b4277cc5071df13e2e2ed8e909f1316ec2e84f87873e1d946dc83b91be5036e06f80db03313e1623a847708de26e27c1c3f107c6251a7c0c30b028206627a1c0b10aaa3d0a7bfcad907d6253a7bec3eb155d2b9e1f58ae695c73df44ae83eb15c53df61f983e9128d3dee2af80b307bd3d6e0858f5a9e9f3d3c19c4f799cda085a789c1a51e253dde36782cc9eeb161c2d94f73827211ac74446b38bca1aca368c1370bca119416686d102b539860cd86810d2239827b8c09103360fc479e4f6f813a066c1f58f3c9edb388405f4f338c9a068c7994f6b821616fc0bd86cb05193d967b2814704b13da602681c89ecb39347b2825a9ecf14b41014f658b1e115a71cc62d1c720a8a7b1c3d30e121cba7b0c29f0b82097a7afc0d504b13d76238874c9d1f127c74786009d23190c7484e8786620cbc22a46b383e23a1c35982cc9eb716fc1464f598706052c22c4f5786f63d5a341c641033614ec04786829eaf188c3138f5588b2062471946d18d221b52359c6d10d65084e09b85dd0426056a3a6c53b07e61d327a9c13908813d460c484589e9f143c7a6c65f0dd53d2e747849e9e3f17ac78f4f4986a20f6a7a3c4b1098216ca349c20103fa14bc3494f458e321cb27a1c35107bd3d0661581dd17d93cfe27085b29e7b02fc33f872f1aa53cee7108d588e431c843954f398cd2056c79bc6910dc53cd604e80be98d331a419d4f338a8a02743414f3186d60f72793c58b0b8904fe39884a0827b04f409f802a9e3b14f42b64f0f8b0a3aa2383c7210e0d3c2e27185b28b6f04ec2f285b69e130db42a783d29e0f162c31d4f058a9e085a780c50f1d3f197c34e4e5d8dc6))) (q (ReplayFast.packedGroup 6 0x1d1e065841f01e51c060f481bc817319e40a98363017119e627484eb0e8e1c04213841d0cf24032380c74709d213ac25284970e023b846928b51207a3ba433247018e8e00fc252804709d213ac380900d06761ba435e84a909ca2d5c3ad8d2516ea161c13c825d1287006c0ea475b85120a445ba80c904951c063a3803f0e011d6624b8aff1dc22bf2380c4a509521c023a3c0470a021c2e09484048e031d6c19d85031a111a1602c8ff28cf340ac332467196ea3b845a840b986aa02e2332c49716ba3b845d145c789d613a428085c6808f13ac27485010b8e011c32ec0e51d650de60f381bc808f011c81e84e906ba2e8c09380cd06f200f406584a501e61a1437783630676054a1bcc41d06c6054a05cc4e920562e8c27585cb0c6e065c31481850a022e8459580c5017215dc1bc4047808e064c31a82a309d213ac2728eb306ba3ac45ab4047832618d415184eb09d2169425284e503ce049c2e58033037a1a84339865d16ae01cc02381d48cbb39fc02380728b97125c5878ee1160d171e00585208b4b125c5c28ee116a5148624b902489571a9433644a783ba07a4583449980823efa1cec415073a402a21dc04d1f3910e60938368885f0a4412d440580162c72201cb2320922cb21ffcbaf086e2ef21bcc56701760de21eac5a115e902e624b84eb09d202e2005c00b074b4124106820716d90de624a837887430f3482a41c789d601340f181c686f325344ac83f912a50dd6268833886b3125c027804d01732e947708b6480a303fc247400b80160144106902f177a2cd401c849502d20dbc5e3857b091e17ec10380b902520d6205cc4cf04c20a045c680b90b9a169a1b7c169092a410a1accb8d166a2f1c2e6827102f10cde18d828105fd02e60c9863504c239240f381dd03d22da45a98b0b04f6016410d82a3039d025e0d28651062a39546914051966a2d1402880971682134401d83a106721ba437a8b47079a3fb45a6409f8c26122a04bc327166a033431b8629092a125c5a3839b079a025c5a68577099a14742b38fed15c22b7438086f50cca0cfc32f87470d2e2b5c28485410af210042cb85fb1d5e16b467e4097968e025c1b18b04812f065c0c2849700d202ec062893480a32d1459a8b4300a2025c5a08b4d092e3b8459d8359160a01340f1802f20a62d2403f8327019a133428e809f0e7e3f5c5a3409f8cb2100c34c4097968a01441938b35019a134401d83a106721bc45a6851d013e1a5c2fd85791d5e2d241ff8096813f1bb43a483a109a214742a08567168d025e0058b45166a0e8401d84d1067a1ba437a807f06ee1bcc33c8333092a2d1c1e18b91092101465a1805116820d645828b350c6e065c3148185092a2d1c0628b4d0aee02ec2b3895880a32cd403f84d100760e8419c86e90dea02e41bc400b966a125c713800b16962d145a784cf012e2d0401d842120721bcc33a805116863b841ae8b3b160a01340f1807280a32d3c5a58b410842133c01d90390dd21bd41d2807f030a06340b5805106ea0f345a34051819a1084267803b20721bbc39d86e90cb60c9c57d8495086e10ec5a4833108262cf42be809f0b8e172c34c852106de188438d8337086210cc028834a866f125c23289ac819b125c27584e916763b845a1409f8afa16942fe8b4c812f2cd404b8b49086e027a05cc51d1699027e5a38197030a125424b835506c62d0c58280c52095025e03f8327092a3abc20684bb018e006c1b18e7f160a2d0c5a3802f079a013c32e86f71fe9002e7138197030a125424b8acb001640bc04b835506c6031404f8bb317462c541e680bb127e117c4a1409f9c4e2b2c0058097013e105c5dc8197030a0d541b18ba7018a2c6c1e680bb20a1027e7138acb012e10dc82c8acb1c4e002c04b902f166a065c0c28495092e04a40938355018a027c5df8b1b17722e9c21b904a813f125424b85cd17162e245c28417086e0f3456a4097966a2ec404b85cd02522e1a04bcbb1205e2eac20b8197030a125c5d48127018a3dfa005cacb1c4e2cd481786710646134401d83b70016025c5d58bb1082a15ec19e86e90d32125c27584e916b23b845cf4097876e00ec59a84d1064640bc24b807f013e2efc04b84210eb21bcc33a81e91c8a2e8c770833716b9027e1db803b082a3e9c37f833c812f2cd4268902f177e2c54210835d067a2e8c37486f506ee0f345d9400ba05e002c5d5851d1779002e25584a71596389c33883b700762cd42688497082a0cf4374870f15de2c045d881271622025c7f384050812002c00480cd013e02e45ac817b9dc20da205cc6e90d4a0edc01d81e31fe2071c05c8fcb01423daa04fc495092e2ae204bc3b70076134420a833d0dd2196c24b80971fea2e7c7708b5903c60cda04bcb010a9210e42f183b70076134420a833d0dde1cec37986790dd21c3c32d84ab08c616942e385cb0e721884394870b012e0f540bd842f2021025e0b8809f012e128a0bdc70b02f612641e950118956129c8084097876e00ec232809695730f0455c4b9182a2025e1f5809695df389c28e8aef178d29fe1f5809d034629fc0604aef9c4e2b2c3388415086e1254577851d166a17340948b8c8ce32cd45c98b9d20be17340948b8282a7125c27584e916aa3b845c840b982a602e43388096a0bf2e748178b97082e10dc82cc49515dd) (q (ReplayFast.packedGroup 6 0xcea4a1c445071d1dc6068810486f3134402083788eb713bc278863a84f3161c13c85b28eb313cc801428d8b7a0a323a3c05f03311c3e1898e6d0ea11c2e385826904ea35ca385cff719e91bf62c7825e8df7119424f45598ab2132a34ac09b07e63db47414685833e194479c46798ca21dc233bc53b0c8215b2338c5870b591996313862f0c29197608781328b9704e429045799dae1c8424e4521833e056a253c6491f110dce5d8904916dd0dc613c825c8173148405c8b9b0a4202e45ca852101720dc4024850106e610140948b83094e000c5c9904904122daa253c4d31fb21d143518e490412098c5b5865d16e50dce29080b909a601241b88fd90e8a1a8c006803d0b8e39245c18269094e2dca05cc371001a012431b8629092e14042e5804f0cca03a40188373099a15dc05c8fd90ace1d0c56b867307d601c205cc03101722e242538e3716f10dce33285cb06c60dc45db80e901ca01240cb8185031a031433883cd0af241140b58b3706e62f022bcc579165919c602384971fea24fc32d83f30e7e19be269850c8ccb14040058b370a02002c2e58371165e13340248fd90e7e196c7fa83cd165a196682482091645172e1b185010b96002c58145cb86c603a45898501163219dc2b38b13032e061424b8ad707d603144a64579817623921b8c521001a079c2bc80e906e20d8c0728185031a07a45818b0b06360a0c0668e8b161205ac58b826913010dc60f381e906e22c322bcc501001610140948b268a43148428085cb0af2196433285cb0a421344074803f06761bcc35185c68ccb049c20245798092134428080350af2002c2028b371f7a06f41318209164a2c8c32ec2cf04fd15e601a804909a215e232cc4d10a022c0c00580370b8e03a463445cb83ce148629084d1001a14042e586590252101407480cb094e04c469981e904d22c222e5c5cb0cb32c9c1068b8c8b970104268800d0a0204a420280e906761bcc35181bd04c209a42e58659041a04c458c4659895a2c922e5c04109a201242808129080a15e6074903106751486268902b001a1404598800b006e03a419d86f30d46172c5c585210a02002c01b85790379148681581e90a41172e280800b006e1344074833b0de61a8c0f380370b8f09bc0de457984c209a42568b7a8a4304c458a44e78c923e32253c2790959104e56b83eb12990036280800d00162c82006c04901d2139c0068b5509a2010419d86f30cea34cc1378b5302622c1c2538e4488030b3c17e400d88262d7427380e900920d8c5838b5b006210045ac800d099a2d92200cb5b160e03940cb8185031a41145af816b164203141b9c1551fbd00360278325008e125424b83cd15a62b547fa84010dfa1bdc00683730e6d104e07480e50092064c31a8495092e0cc41fb8413054e14845aa836316b63abc2068eb309820084154839116b20f345698a8d0b7e042c77384328a431254198841316a2139c07484d1205641345b344e7892a032c0648b5d20522d42256c29109530c6c162437186c604c45c140e981d20dc42548261095a40ac211841d1d162eea256d02b172e10647458b9889530dc401e84d301d2012425484ad1f822c32256d02b007a134c20e8fc1162912a61b8902b007a134c0238497095210740988b8b03ce06f4350869d0de2197c19c850d00f60e4c6608bb2895300f426980e902622e0c0f381bd0d3a197c023850d172a159c5cd4371807a134c0748049064a011c24a849709522d545ce8275083e2e5c1988413081a3abc5b980c70042006c25d857909820e445c98371161a3ac414481d304961b04256821b0a4a2daa254c4d301d203940248325008e125424b84271d762d9c1988413081a3abc5c080c70042006c25d8579098209a41c88bb10952092c14481d486e3134c192804f0e021a6c32d86590d320dc47fa44a98d8212b428e8bc681d30d8c07444099672101e1068bc681d3012420380e907f72c0c1068b1881d303945e490450666013c22e8325008e134c0f48e451d4a19b433a866f0cb61d1434e8ff5069a143438085bb0c8e098413a826f01d2174432c87670e2a10a41fd869906e23a2c5d844078812101c20c8b151766134c0f48033009e01cc33a87451fb22ef2203cb17176a134c0f484070cea1d147ec8bc088130cac24a8497082640ac2068eaf004213041c884a9084a2c6c5c08bb11772134c0f4803304d20f3420481bc89532f0c58b8bb5175a2df40f483cd16c610267fa86fb0d41101e58b80311c89054e010839081df083429040cd85220b1205cc1e909a609bc7d880091f850126290804900b708345d2404b8d421a1c0764049892e3b84290820d16c9011e27284eb09d201242e5805b0b8e13ac27480490b96011c2728b5704d209bc02586850b490126280865d0e1613a4275804901724032025c4970ce1012627484eb0cba04a4066867902a600d43ac84e7094a12a48158665083a032c19d86e90de61c3c3448675080e1024077813903d201d4039819b0096012434a84348cbb171c034865c8cf3011c27484eb0cf2169413785c68cf314043858355008e098427484eb0172403427185b30b0e09a45ba40b984ea011e27484eb0a02011c09885cb0e1613a427580b9201a139433c815306aa2d5c02384a50952125401887010d361a8435e86870eb61d1c33289430819) (ReplayFast.packedGroup 6 0x31ea837cc81077235fa643cd971b0e0eb4643506d876e0ea46404841907e21041038cac98c708341048c629b7722cc45b83f91155357e6af8cb8872b0e541cd83ad1b750e5664983951945417e0ee8caa9e6f0164828444f8112113c0a74e0f89be010479b4c8f883e323a681ce0f083a340a5becb7d07de417a69ad01b18792fbe5f781e903b634d2835c4f703a13bde3268ef70ad9089e27b8226907f082441f501ba0362f32834c4d3009e01b2833cbd903c22f2a832ca1313fa0acc4f15063a0c607940ec8bf2a0c730540ed8d1c9a8b321c1038d44a037083480d4bcd841a2f3280dc1db2035418669781db18592df65be8a1899171b9c1d983ab1915417e1f48a0a987b417c69b81db1879417e0f481dd17e50cf6210833ca0b3108420a8c3497df2fbc0ee8c36a0ab076c62d505383ca076c68f504f979607745ec4cbd83b632f266bccd319ba106c66b4d1b819610746994bf19a36413c0f381d917e1413e8278c129a3707940f481db1a35374626984d909be3742828c4f703a5413e0ee8beaa09b4134213841d1b4141366c4841f1b012f9e68e82091a0d2f868268be117ca106c5f3504da09a109c20e8c34a09b307c20f8c1aa033076c80c424d875609325fecbfd03ba2fa2825c477180b067c6025039a04a40e2824d04903d6077c69650499b2a078c68b502583ca409281ccd1703b63032818cd951a2e078c6064f41a03a3d02812c1d917d934360f481db1a1940760f481db1a592f361048bcca03708246274d5f840e357a5ffcbff17b54066026806d806601b25acc733006a2d6272fc03f084e397a808c4d9037901d60198074a01b08245fb4d3d841234f2805c04f009a349a801c46515853fe609b8fe89b23321c1cd8d909a17193468546b78da61adc7824ff781b61032685c3ef0a7a342a671ccf70836338a7fac6a50d363922327c64f06293fce3268d0a9fe306947f3c651094639547894fe3868a0fdc7ed4fdf82fe063c0624fdb8b7610c25aac64916a93a5e09a8e969fb3061c0c7808d021d3e1e146817305953bfe0d18efe8ecb166c2388e8e873f0e7c7c3876507760edc6dd4eff812211dc77f4fd780a60722364c6b70d913f0e7f18f88952b176c54a4fc1834a128a497cfc1125d2c8632485bb16413f061f78924954f0fcc1f88aa69f7f16742d089509f7b16ec4894fb1826e301271bc4791c6d13d627a83529f4f161c12e4e3f81520f6a58cc64b16ad213632583150dbe1d8c58c85d50b762132126c4d704992566293838c91c725647d388e28c6f18e431b8f391cfe38fa7d3c3e311c13e76007801101693e6e29482009f2711dc5064f8b86a60da27b5c08703313d8e23980969e3f043c78f802a9d271cb41fb8e9296472c8c37d4f4d88ea118c52c4c6986623e6445d4b0188f231a45804f4b83462d4a79cc52903fd3cce29d853d14bd3c7e07d81328c330afc30c4f1b83460fac2514f198572025a784c4bb09821582332c4890cc9045615182a1022a074a74cc63f033e3a62744c1371d113b1e0d881b50541174e76385d29d3311e42ce8e99093d13be27785188ab315742ac4f018c7e166c2e84ee9829a0bea773c2b31631186612a89da8baf16142d945d38bae18642e94eaf8c863aba76ac14302d53ade2cd86009193067c4644e358c9216842378e349d67120c22c4eb18b4603ac2164eaf88ea126a751c5a10b3a289274cc72d0e561d8c39e85d10c3a3a62602cc0509391b460f886d09d2f0fdc22d4e7f81060802568cad10b42297a383ca6f0e0e2bf2736c5a302f139762ce859b13a938de7a586029c6b406c24d4e27890e3c6247ac3e311e928ee1f583f1147535ce32484a29aa7008400d80b492b30fc44ac4d259e961812684c477012232a263bc10b086531a6733849e980b399c2904bdd995617346574bc385ca0bbc12f4bc18c8611c424f4bbb88f2025a5dac09508ee2eb60cf8f029757116422981471d4d2e862dd84348d8f193424d428f8d8e0a3a036cf9b00d92e7e2748f0080e3013c0388fd48cbb12dc25a865c973301040de4b95806600e45ed4b9389da40625c8ce351f290b4606e82d096fb0f8c508415f97ba2f9c1348c0482bb05740b6815e96e709ac63b4b6d94ca0fac4844b6b859e0bea5b2c45d07912d8e47583e911c52d8603081d496bf09f47fc4b5d890618525adc14d05bd019603281d296b339d403a429780c20a5a4a2c94507c624e25abc3151fc617525aac59d2036128a1eac59d07a92d4e2de8b1096a305340a182fc85a30b4412f4b4b8c7e16742e84297852e0752596c1a516592d1616a8202965b194472e8eee80e33a8c0384b238bca39ca590d04f09452c662de85d4849b00d40388e750e65089e1138560819315f4064824c962f3d3419c45b1834216c22d4c4cf0b511c3e0d0870e8af3117c2bc4b1383be3f6a3abc26b0ead2c4631f901c961f118c7c54b0d87d63d8a584c4d11d2d2c1e1378fc296070fb47994b01833e3e4a37dc19f0df51a560d186948b9711942e5470189a61c022e3c03d0b8d2bfe2668fd895fb02847844a6f827629ba57dc46b1da92bbe2358eb69573137c55c4ae1833a3c6a56ec19f1aa52b4e2418f1e959702a47344a87892a2a1a006c00d16c12ae60208338951b13a42758d26935b0bdc17f814105bd2606268873292b30fac505495389b6)))) (q (q (ReplayFast.packedGroup 6 0x1ea43aa883d1066151401284c30cee124442147a988ba1ea23fcc1b707c2009426187f909230bac10184908ff31a0c3fc845d0e9a1ffa1f3c3e70fa308bc177868308ba0bb41f087c90faa1f441f685450cee1d543d4c7311d051246195832f0786322c4208cc111110f9e3de81b70f69084e3cb839f0f5208bc341808f033611741f0832f0662084c44e809d07ce02fc33e868d20ee3c0c09c88690be622da1f3c32b065e0f9c1e1888884271a0c047819b08ba0f842488213114a21b404e83ed026e2fea109c08f0336190429d821310b22182248c331065e17cc0a8832b065e0f0c24847a98f2e1ea41cf487d83d241523d4c22f0d060f8401284c305ca080c43e88408f3b0cbc85146838d0608bc3d446838d061eb23c4c53b0c051a0e22e86830f0a0f843ce83e90a8a1e242838a8a8d071e2417681b70f1d0e7e3cb839f045e1a0a633c21b10811a0e3d687a90d06141c3c446838f520f843ce87a10f5a191c2a283e90d0615be2b7849a8d0711cc22f87851d0e1e921cfc797073e1a0a41ac6490c9a22f21cfc22f05e20bb441a832b065e0f1c1cf88891eba223a41ac7ef036e20d2341c6830f2d21f61f583f3113921ee0478f6e90f3119445d4877865e0cc480747e78a8a3fca341c3e106560cbc1e3839f0fce21f43e2809d045e22241f685450d06223c17781b7105d21d641787bd107605e404984e690b302741f685450d051f8e23c84630f9d1f0e23c84710f951e5e684845d0f2e0f8443a90c710e20f9c0d187c310f6190c250872b0e7a0cc419787e310ee17cc42c853f0c051f0e198832f0fc621dc2f98859218e21c454387c310f220b63248f0c8fc70f8443a90c710e20db43cb802509860cbc3f18093194606dc104853f105a319c804887a9a130f8443a90c70f2e21c41f3832f1bd221dc7438d090f854326397867f1e69431e195832f078512f6195832d097a0da2862c4851d0d15b629c856c87c3157c196832f01660f82743c1431d0d119e23d846711753b562aa83d894ef3cd453b8f04800f02cc0034b51834e3e022fcc1a71da9160e2c183f485b32d4416c85f8a1870b047664f0d826e11dc04a8f0ca18311cc7864ba1820e2e824d9c46108ee11bc4d950bf88f2067c74850bd88ea11bc51250bb9776230a85cc445091d42de1f58a18a16b0fc448450b3861e02ac0448198a1630eb401d8338a15f0d4c25c8390a15b00fc19c48f5947623d2855c03b09a213ac58b4fab91be0acc46d449989be12626b9c55509e902a60548e329877067c23284a096c313cc34b4a4389120f2239bc2b514851bde0d18d728d2f04445b0424b8afa099c12546639876001228fc1af1c4d0ff62fa82de80fb013c2748329005e133403e851f0e6e1a5c37b866307fa3eaa751c44b029d1c8e045852f04011c26222841087a70984751417186da179409d8a6f08861c8c0b8870907a542a611081d29dd7034408281191dd51fae43a87eb057a2282388c7110e553fa6322813908da3fa2853c46106da110e2508721088542961bd84830aaa3d5277fc3f11dfd04fe326813e9ed707f40418f6aa0f30af4777504d8a8e193483883f30add111e223840a99af413466b4e5d9cba2772568d0791cda2b42851c32b1915324e1d883af192542160679084a143033c3ab509f8c663cdc152505b8756416a84ec4b90962146225ec4bd096a1462840c4bf096e146281ac1b32069352e129829e98c7318c6a5820719251436275850ca0b70ccc3b583ad075232d2287c99f08f22b22125c4eb05160784287873f0d4a1af40e4800904952cce82d8b329af70fbc8404d258c863492667cd7b19a2106c6674d7b884e10746bd4f87828e038a5a5c5dd04860abc7c385bd0ebe2d2a7c3c6c50d9e3e1a7a9c479033e3a3a327d0711caa193a76bc46b1ea51ab62358f730d5a3b5a786c19f1e19426e2418f58a11f052c8475099834e05aa84bc4e30b5942562708576a12712dc26485aca12313842d6508f828e00aa846c34f0aba0f7a7a8c5eb08b529561ec83db0c5e3d422f9c14d14a917be2f785f3099538ce2aa8e32a11702a41ef508985de08d2386c21b00c91be638686f88b5309cc2d450878ce601d27e7c1e71f9d171e0f385c69f933f2419c50858afe092a7e5c04d1f95420e2a2847307d22a2a840c64d0941401604590049c2f385c0eb4f6785ae3d9a83fc58f04b541f683e88af11821684421507d9cda22b42ce88349cdb166c736507b8b1a162431d50799592295c2ce8ac6873b329465b8c95073a32ca335c66b05993f0e33586008b071c3437645818b06160431d43158342192c7e18314a0ef066c047815aa0eb17b416f4ec181423b02839c54507da15b27bcc0b30abe3de41ee50718c9a068c1f984a2a0cb02a456585550ca606a42bb835f01893a8e75181791446168c5185035836208aa7bcce9d045519a60d086689c4f0444099404b807a012c0de4dd3865e0cac1df4d038b423e22589cd031ba517a631786230aed03de28a85170bd103c67bc8f12817302e459a400581ee00140784a8b8c9a40d2018c03116251c5e22f8716844f14a4113470180661c0230cc5c10c3113f62f58e2680cb13f40324a83a0ca2a2c5418aa895170ac415e8a8a95070ad45414e6587660e6463f4c8b9cca0e566458394a0df36540ee8d16990f321c83783ab0766) (q (ReplayFast.packedGroup 6 0x166c31f85dd07ca22c409d87650c0206943b782130d9e350440943e587720db438b85bb0b3618fc2ee87650c02068c0d2876f0f4a084c78387d1102e153c44c43b9874e007c1b688af0faa22d41dc888f0e2e431445d43b9803e22d41b688af07721c5c45d43b9803e22bc1d387d508ce0f941b68d09060611f4452864907c6126c39487350e721b942a788230772084a233c45d1d0e119a23ec01f074e1f5419783311ffa18bc19683d888f7374c44743e5865e0cc42ec85e51ffa22ea1dcceef057a1ffa1d3d0c7003e0e9c2ee879d111d0e9e00f83a70772120423e88ae8773223c23f8880874f007c1b6879d111e220431f859b0c021dbc3bd86cf0dca2b841098d511015007e1d3801f0f5201ec53d43a7803e21dc22e8331150e1f8c1b683a70f8a1f2c3c286490346127c39a86e507e22bec1dc87bd1c6a0aec3da43b985de0f9c83c87b4874f007c3f1887708ba0db41d383b90c92067c762872b0d1a3a2441782ef0e0d0ee6416836c874f007c3d481350fc60db444087a10c923bfa060c56f06d901f66468539194d007e1b6807d003e22a4195832f01820f0c44240c18c9211bc06087a507e2068c18b84a3102e1cd410986e50cd103061968acb046622641f383e31a31007e03e90c701820f9c119836d00fa431c32480a10182084c1f3801f06da131c01484b50656005c19882f105de12342d981051d7e168443a878e862f0fc40d186f701263cea00fc025058e130c1028881102207c411987a10fde007c061809303b6313a060c0a11a461ca438f80c114de1a0c1f24171a0f21fba060c36d0e0a2202050c45f08c2220203ec36d018201f441a81711152028444c83e10fa2205c71e87a481430e9c35883e90a8a02847e087350dca0c5a050c213102e028478b43a78e523b141cf87ce82e320d41b68171074e1f4423d8545077111ee41a8171074e0db423d83e909fa15b42b7c5bb114d15b62f283030e722c8c39487cb1f820bc41f344fd906a05c41d3847b07d20db438b845f0ade141c3f8447b8fa20f961b683b988f6224a1d3c36d0f421c5c3d141718bca0c0c1b681a307e641c439481710b7615e41d3417186da05c445343a78e7215142a3889d112505c622f90710e52068c0b887391dea17243278e3d0426204a0b8c5450a8e225c1f0881280fb0db4301878106da01f4060c8ab116e1c5c459407d82e213f41f0883500fa17941f0883506060db4196832f08c20fbc24d873101822a2c31040c18b76204c2db87a280fb0c0c1b6832b065a0cbc19888a9102e1f4c3d2846f07de126c04d904d0a8e068c34a87290e5e3bdc35887390cfe0e9c1dc82170bc203046d6807d1b6d05c641a832b0ada084c363854507ca05c445487a508de068c58686e71ded15b641a856d02e222a445b87a508de0f8c24d81a5161a1cbc77b867f1d051c1e76f83e68d8f22dc40d83e30e0d180e3e884fd0f5a180c36385450a9e206a363c83502e222a445b846f07c61b1c397874b1e391f4e2dd88b08f5b1e041b6460386da180c3c0c881110a1c1638b88828c07084c3e884fd106a15b40b888b7034a342a0b8c46107c605c22b6c61f0a8a22dc0d283e30276429a27ec36d1126226423dc717112d0db61b684fd10d50db630190c7065e0cc42f9836d091611ea1b6c2eb06d913f6863888b0c0622f41f788ad08de1b1c394871f06da1eb4197856d118213f445c8a6f1cb115b6863888b0c0622f41f788ad08de1b1c397874b108620d42b6460386da1eb445690c7111611bc196832f06622b2c45083e30e0a22e42f98a8710d623043218eaf0e561cf4301836d06621c1445c8a871182431c29f888a8e0b431c445832d0f5a2b2c45083e3115a11bc11983e71a461ca43828afd1c510db63d690c711160cb41978d59091a22e41b68acb1bd222821b6c7d31ab222e409c881f06da067c45690c7111611bc45e883507de35ec3c0873501d61b940bc82ef1e420f9a6acc7d3218e222c19783310be621ac6ac88351e193566435881f0fa6067c3d688ad218e222c237832d159622841f18fb0903f1f4c863809511150db63e9819f0f5a22b4863888b08de0cb419783311182124c3218bc108f61ca4565871f11420db445c85f31e1a21aa3d6c7ad218e222c1f888ad08de068c24e872f0cfe024c6ac881f07c23cd44504e83874e3cd272cc7d11141395619583311b7e109c6fe4ce9865a0cbc1988ced19e20f346744539883632ba23dc4c7096a16b444588bd115a0cac19888c108f614e47048dcd0836384a714c231103d1f9e1f487e68df7192437d4d098b7622d2651c6430cd2395478d4bfba0f20f9a5ccc2bd17752c062f9886c95f716ec3e6413f827e1d52545c54307b122761f0881082b30564334436d86da3962444c8650be622c243cc4df17311afe14586bf210921c610988108d7f1afc714883c8dff0f3485886ff1fd9032e86490708097032c02548598c862c02421c5470a8a22841f0881e907b13b47eb4833862208fa383c4610e0d1fe6614877f1b7d1f8e24188768fa30cb41978e3e8f530cbc1988f50817f068c05f479783463db4250472188f2067c3218afb0e42127a341c32d065e3b52248c7e310f21f52109c213045a0f9e195832f0786322c438439f86560cbc24483c684270f843cb839f0d06084c3e8822f07ce1fe4419883d07da) (ReplayFast.packedGroup 6 0xfc41b833905de1ba41f386bd0d320acc12784e9109e09446b443018b9e10b421484e9060101fe1b6805101421f8c03f88a90f9e0c1c2d082e910750c1e02880a10fc622a41b687350dca1cb4389842d01d620ec0b7c2ef17f61fd203fc30700fe1cb438c836d0b7610cc0b987290e3e10fc1a384270b3e1924084816f020e1cac346876306560cb41bb85d50a0210e419a437786da1734198837706ce049c67c437785521e74014801706ee0414174805086ef0cb4197833119e233a45f281330efe060405d83db02ae1f221a3c59306da192438c85bb0866041c21887630e260cac196832f066210ac0728e55079a0cd42ea8dc905520d9c0998181035e0f6c3f543358b260cac19683310a0217341b4813119ad01fe394871f0e5a1c641b685bb086605cc22085df087e148c218832b06621e843e5807f1b7e0fcc1f588ab0d06224a03fc36d0f3a0c8426d83350dd21bd434c834706ee01fc27343078e521c7c396871906da16ec21981730882177c21f85230c9210c43b1879d0642173c27483b907a2134418343d180a20cac1988dcb0c26371a1dcc36d0b761cb43b186490e3210c42e784e90e521c7c21981730882177c21f85230e261e74190842d08520c0601f84d11d0902863ce801f065e0cc442e83010be602841dc83d10f320f843e2848d011e32c21e8c79d003e217402882eb07a10f863ce801f10ba0bac02843d18f3a01ec05b836d110616ec1dc830101421924198832f003e21742f9832b065a1f1424686fb1bbe371c618872d009e1dfc3b184db09a2173a1dcc79d1102386c18043a7865e0cc444443018f3a007c197833110ba17cc442420587f210cc0b98e9a80a3431c1028051098e12d42d6879d003e0db4197833110ba223c2f9859b08e2122c7004205803e0db419783310182218c45785f30c7e22a42ed820506020f844494301865e014419583011b6a0c04028836d115e0cc4197801f10c617cc454846307721ca42ed863f0182081439c854d0a921e7419083e500a2131c25a85ad074d0c061b68051115e0cc4197801f10c617cc4548463077218fc39485db0182081439c854d0a92131c25a85ad065a0f441808ddd06da1e7419083e58b321654183c69917890c06195832d1b5d0816180830710e101463ce8051218e2202028c205086a107423e847b07ca014426384b50b5a007c1b6832b065a0cbc198848f0be61f042408861079a33ac093836910ca14042dd8eca886b11f423d83e500a2131c25a85ad003e0cb419783311bc20f3424785f310c21a0c71f843488fb0f941b6859b06620cbc00f886d0be6123c23dc79d06da0cac197847b0b360f04447447b87ca131c25a85ad08fa0cc423d8e0a88fb007c197833109221f0c580447b840a014426384b50b5a11ec1e6801f065e0cc420a847d10c217cc27e447d86560cc475f81270d0612f223dc32d066211ec210841b1bbd11ee19683311bc210546f143e58f3a0f9423d847d1d0e014426384b50b5a0cb4197833108e2378c70583cd09fa1a0c71f8dbb07e6374c3cc44fd912e0fe444c447d803e0db42cd907d05ce21b21f2c3e5218e122a1f2c79d003e0cbc198847c840b1e7400f832f06620f94102847d00a20db4195832d066213f42cd88bb0a7236c41e688a50fa21a0c3d883f3117d14e62cd856e89fb131c25a85ad06560cc46e5832f065a36cc29c83f909fa1a0c44b44fd912e1f4427e87a28a7322643e886830f4a13f61f98dba840b0f9402884c7096a16b43ce832b06623a1c29c82051b9e372c21b8dd311090f9602884c7096a16b41b6832b06620f9427e85390ada166c3ea8c6908d6371c2b7c3f9116915b619583311b9e372c21b87cf08fe31a229cc4c7096a16b400f836d065621b4433859b08d2373a27ec4c7096a16b400f836d06560cb419783310be6295443688610b3636ca1f2c4c7096a16b400f832b065a0cbc19883e51b66123c2f9886109031f4434184358f260fcc43443e5803e0db419783310b3621b42f9848e80a3131c25a85ad003e0db4195832f066210d46db8dbd0b36105c83e841f10da0f9466f85f300a111f624285f310b910d626384b50b5a0cbc21a83311be210746778ca5065a375c3ce8127184e02ec027846789be1dfa21ac435065e0cc483e841b084e03fc6764435898e12d42d6843508fa1084233447d886a131c25a85ad065e0cc46f8841508cf123c1f24435898e12d42d6801f06da0cac196832f066217cc43687c10b3611fc6f8841d19de067c093836910ca14042dd8ec887cb0cac19783311b7237bc20d8df48773192424d43a7865e37b2109c5bd05661742102c2e720f9007e3ce801e82db0af43fa401f803e0e9c1b683b90f96166c3e1863f0bba08143b2860102da19aa102c3a706da0ee43e58435042607c43dc401f87ca374c74383b9098e12d400f85ad058e0db401284c311022214050859b086a084c102880b03e235721f2c32f0662007c1f2848b1ffa0db41dc8881086a0f9c014846702220bb41608e3888cf0f941b683b9110210d41f3884916960bb441743e588ba12141f244358bba06943b243e586da0ee431f85dd06060f9406088a9114e04ec1f08893086a18842a788111d72084a21ac7310e361b6424f849b0ad205bc1e6843487c30f843e8868310221e8445590710a8e39ca1f2c3b906da))) (q (q (ReplayFast.packedGroup 6 0x110461e820b0212056a240c4650d0911f642282e910a911ee0d881b320c6082423d81db03ca2f9a23dc1b103662fdc0ec8be8848f06cc123846d836206cc223cd0f040e3172220c1b1036634345fe443f833a11b47f4820b0db9009e03d8026887331440ee8c84804f009c0d881b31a690dde0cf8376886b067c42c443189ae1bfa216c1a50c9d10ae2698fce8693087c1a443e78b1a111a1f2c5eb1d650f86160851e87a3134c2e343b98226352a1d3c0170422005473743778c8638da1a4c5290c6d07ce0f4906881e305a41e4402783e6009c01184c506c20d6c1a48acb071a0e54446887f1dda03c21a4c35b15960d8401184c5059a0f24242839081e308cc4374027802a03c40f883a705d60bc442b81a51fce0bac83284c9004e008c262834909120ddc1e243a785e20d1a1cfc4d70a8103c61788015042208d4178906505e606dc078437786ee0e42078c015105603c441843779d4e2a1a1b6c13b0d650d2642f83e310b502861f880a0868f00541088234866b04441534331836a06c4861432f83e21f72196c1b7104d0c0676687da83eb0afc0da81b11d99005600a830103e607d419683eb0f0d07d60fa82310fd20fa43fb432d83ea1fa2180c1b306022102183d05f18b10c0600a8301060e06c411881b3045e155c115818f065a1ebc118822f0f2a06943d582bd1dde1b8c3988bc10f3d0cb63ca87ab057a0694190850106550c1e0d881b3002a0c042ab822b031e06040c48099045e07d4183432b836a06c44268b190b720a9a183c3eb10e60c1c44f80690ca2068c15e90790b621b8c3e387310ee61174093816a8643194c2bb430790e606d40d88307053e2254154889f062a0afc41885a111210c1e43986510346212c39286df0dc61d8c398889f060e140477343079096227c43982b103622fc444882c50ee62d4c23988a305e61f1a180c301064207cc00a81f507e60c1a190c015060207d40d987a711360fac420430787d21e6a180c015014e391c00a822d20450b361b083c2849321f4827424783b235120fac0b30abe40d200ac1f3002a20241f883e3059a1e2a0f9c1b3108100560f987b7002a201c76f880e83e707cc24482f303ea0f243298361038619942bb41f383e600541238815020e121417b80ff0bf1091e410824708d2203a123c0151d72201a0f9c821002a1edc17d8107002a201c40a846d048e07cc10686dc848f00540d2880683eb005411b41f3802a201c3228fe9102a041c40284791ff1070e26484b70b6500560da81b1002a430c401401586021f5c40e81b3056a005440c90810a0e350c1048da6802b00544028783036a06c40d982330f1606dc40082ed0f6e023c6288c6118e607d40f98249048e06ec0dc81c286030b0c40081b70fad03ae3208788802b0b84172882110020b8c3db84c9004e12dc00a880f0b6a041407585a3063606d466881b119863b34401828b19b9041e0a68106859b15c4406424f8ab608aa107c13b0bca0b3410786af0da505c626f901882df390419c416d884610746cd41578aae427a084c7bb08ca20e2083c1b5036617dc16f40e788b611542f58492818332f45f040a188de19e203fd00d1829014626f8e7880530fa44204025979a2ffa00fc643093d005e1b6864900fe00940508051073e1f8c195832d00f60da4280824f002e03040ab872d0ec6175415e87ee802f014403f824f034a02841cf87e3003e05bc691872b0d1a005c1d387cd1ee60ba441b401780a202843f18025073e05bc03f824f034a0cb4195807b06d214041b685bb1d920db42dd805101421f8c012839f02de0cb4195807b06d2140432485a100521cb400b876310761754177816d07cd00a66918ec507ce0bbc3de401787f20db42cf85bb00a202843f180250fa20e7c0b7832d065601ec1b48501016e1e74014801706621cb439487190e261d8c38f843108661754083817302120aa4769843f01ca041421582ef0efe30a41e687ea80ff009405080510fa20e7c05b87e30f3a007c1b6832b065a0cc443187c110ce0c0443086491d8a01ec396872910ca0da438c871f0b7614042188aef1d960d241e6859f0ff1009602880a10fc6007c1b6802509860cac196832f066201fc2448171060e219c3c983010406192422f81a31bde377c6e38d550ee62194292872d0e5216ec38c871f086605cc22085df01ce1684213882901fe33da183c05105d601fa0b8c051003e0bac431407f80a202843f1807f02de22a423287ca82df117c23987ce80ff014405087e306da01fc0ab86490ee63b140d1878482af0db445486fb0f9501fe028836d0e6a1b9403f830102ae0b940b883e682af055c03f830107f20db402880a10fc605bc41d8f19049f0b941f3416f86da014405087e30e6a1b940b74157803e0e9c453836d0e6a1b9402887a30f9a04e40ab80eb049d055e0d1872b0d1a023c0ab430180a202843f1801f10c6219c1fc886480ff1cd437287290e3e1cb438c805101421f8c00f836d00fe218c3e088670c923b5c30e85df0bc6219421880e70b4220a417783e720f21f7a073c7630e261e741b68321060101fe1b6807f0c921cd437287290e3e1cb4028801f114e0e9c3e68ed70c3a177c2f180e70b42093e41b82ef07ce41e43f840e7914e1d8c38980510f3a007c1b68321065a0cc42e785d1085a10a426880e701d6) (ReplayFast.packedGroup 6 0x16d42568b3a801b10dc0c68b3306de41145d88b39001a0edc0cb8185092e0d8c2ec85b7018a415a1b7c437169e00f400683bb06de096c2e48ebb09be04c42ec833b0de619d4722843704b609840ed84ad16cd00361b78437092e171c770835b06ba003420285d904ea0d542e48ebb0b69171e21b85c71685176621b8b1b04ea2c122e4c437173a09d45a045b78b6e2d1a2dac0330b6a3e3a2e3c275174d16de21b8275177116d673a84068b631db42034513a0ba2ca221bc18d16663fac12d4407806601340ed807286df0fdc815902f076d096e28984070a26096c5c78275167e0dbc5b88261032618d41678f5f159a0a94260875284b7144c1b78b7104c2064c31a8587086e02e40df82a504b60b3c203cb6904122e321b7c2690482144c0c68b3306de2cfc7f583ba86df09ac0c68b3306de2ce40c68b3306de101a289c51304e21022289c513055202e421bc59f086d144e130818d166616c42da861304de098c2028513167916d61378271169d16c62cf8263055218d40c981bf054a09841388b811ebe0b3c5e38b3904162dba2cfc18d06de2cca2ccd03d16e116561368fc48b1b2c9c05d8b888ae30a2c842455b84c60794707449585e208fa235c03f0cc50ede24a83bb2052156c5a443a58afa147a1cbc49516fe40a45de418d872e0edc1d2818d092a0d8c1b080b9037e11ac0948bf112d6119450f446b874a0d8c0c283610326138c0998279074a06140c98133050602e40df8635054e12a21dbc39706c20e941cb83b7083206342358405050a010c0828021017206fc31a819309c63dd41538495092e0d8c094835517e216cc26083910ae216341458b8717120f345c2458d96ee2de41e68b748ae312544f483f913d50e5e5b28396876f0e948158397072615c45cb8423169204a45c58127162a0edc59a80b90af33f2c4c04571874a40ac0c6846b0ae22d241428043020a03545bd8b4906c60d840948355162a2cd45c58bb31746098c1f581f28ae30e940c6902b06c62c545d98b31032e061424a81550176031422f88d0874b0e9422e86310c5218521d2c18d0ae20e944dc457188be12542398471137511ae2b8846b092a125c23989ae8ae3125424b845f135d0e960c6849508f2407a0c6c45d030a06341d2816a8adf24a41f58aaa886f064c0c283670265100e03b802a874b03fc81780e50806002c21b8571074a15ba2b8c39708ba0f1c32c8b368adf125424b8ad5032e06141b18b2f018a0fac4a54437a05e03940058b31166a125422f8417082a2ce459480b909c604a40ee8b271eea275c1318b2488070e5c22e836107910ffe4a5847112b50ede8178b9709be010419c812906b60d9c3798b8b17462c5433a804f03ca01ca1d2c3b7074a08341ff43b7966e2cc4104843708050e5e1cb8495076e15b41798495072e15c42b7845f036e283a2b8ca5908be295a2b7c1b7141915b62b6847108be2b3a2b6cac908c62b0a2b2cf4d14bd156e13a8bbe87770eec5a7826b16790eee13a826917010ede1cb849507470e8c23990028747268c22f899e872f0edc1cb83af07462ea21cbcbaf072e2eda1dbd041076e2e6c1dd8b28876f0ed41db8b36840b1de436c87750e3208122acc5bf18ed15363218e950eea1de43b787630e621ce42e785650935152665d82071ac11506184865720f5147e26d8421076a17f433087408a27138481b4107804e041a1a3c69b20210cbe10b861f1a8107d60478f3c820f0cbc3ec801504220d1c19787d903ea1f6c28987fd0f0e00540da81b10366023c08382e105861f740f88c5f189e0a2c6304513865e1f6400a821121110d1e3d982ed0469041e0a885fb0fc20bec7f481070fe50cbe197802705520c0415787fa865f15040138513002a0d1c18d82e3065e147a2a0c0270a26005410881b50f0e1ecc11a808f063632241358c728a7309d466545238bd62d72180c1b503620c0228fc1b5036634e41358d468a2709840e14511804e1fb227ec0270fc9132e3469076899307c435b8d50898f023c53b406380c61d1a262c64d1e45130e0488e60897b04f40b544b79d72280a25ac0b1005512960d1876481e704e40cf84428013000400480f2893f01040f28fb510f112467e6834a8917144c2528510802f005c2f7447d802e423a09ec017027911ee00b8a6681ef005c07b446d802e3f62220c0171e3d10fe00b85588663005c78a432d802e2fe2195c0170ef90c4e00b8ece848f005c70f410f802e043a015c0170055067600b84ca821307747014027802a042418d819d004e091c0e081b10366056c2364247857e0aa400a824710a6211c32583190db61ac4782857110950426084819c848f00540f8884508fa0b9c08382e10f7e214421f8846833b009c00a8211036608d4170831b05da0cc40ce81c10f2221143df81f1011e0764630419d802a084411a831b036206cc123815b841208346274027802a08440da81b10366009c766815b046a06740e08313065a0b8c0db878d0f76023c627820918b90c4e00a81c1036206cc0f881b71a0e0ad40bc419d836e20920adc027021301ec23d4027802a08440da81b305520c6c11b8235004e0bd417f9075030e06dc41587bb033a0424280832b02f1042600a8211063608dc11a802705ea041c17f81b3036a41d40db882b02620aa43dd819d06261b8c34881350362)) (q (ReplayFast.packedGroup 6 0x198462b416f97a22f5c5ea8bcb02de2f4a330c3cd0cc11f864fe8a0b206627123efcbd703b631623eecbdb07363092363c07b1cd6145c28a81b30aea15cc11881ad0d8e03143b88ee509821f123edce651b211f5e5e7820d18291f561068d868fa732043e8c20d1b2d1f3e043802a8f9b3fc450447cb9fe227f239bc51302f20af439b47c993e228241598a308f8f3514106820918c11b1e0ff84b90a5a012436381fe8f8b13c42e247c3835a1e9c76847c189a601c23dfc39316b11ef671680748f7719e455247b984de09c467a47b78dd60a8a3dac6eb13b51ece1b385b68f63021c5a247a99d6a389c3d447af8a6206723d0c2ff0f420bea3d6c37d0a6106a60d482fa8f57096c73147418c8e17522f8c2df0be21d023d4c4f306b11e9e08084408f4b09dc14080e28f4714ec58747718616012407487708f3b18b43ce46958d2a0fea3d0c27705bd1e7e2e68d4885af14b416b479d8a621baa3cdc0d90c011e662fb8b5a8f2b0f0c1e48381091d0b5e16b81fe8f270dd47534791811e26123c7c02101691bfe03081ce8c17182c37f478d9756102a3c5c6eb00911e2631682d305451e1e02e81d48f0b065c46f4783857e276a3c0c0ef03a91dfe14c80488efb108c20a477b882a109c75f477581c600aa3b8c5f103391dbe23c897c801b1774006476d919a24a45dd89508eb70fc43a9c3eb154518760d184a50c3a2c42255c4ab00e50ffe1ff845f08c625423a3c4711d211d062fa819c8407080c39dc4b90d8d1ce61f4893e8e670f0c24290468e4b10742138cb28e0f0dd406dc0db1d4d1c166218c4d0836311a37fc61100911bf624990b907851bee37d8423084a362237dcd83084e3692210c42119b11be657b8479136d1bd623889c08ddf33646d2841f1b351bae2e185c103391b9e1088015061e07dc16a810f008d1b4e66086d28dbb14ac02446d387e22512363c4c10b891ade1358c748d673efc48146af85aa0bd234ac2d5008d1a460c0818f0b6204ca342c08301691a0e01d86588cd7046409180468cd32f74640424b8b9a133c1254665826e10d2331ce2b1915198626b83ab0b061cca1fac6f907e919662688b16825704ac08d80468ca301342758e2e8c9f0474096804682df05bc1d04645827a011a31dc0d5005518de3b98f451fb518d626984d9197118c60c4818f01c5178e00b85e28c530bfc5b582868c0b137401e90268c07180c74e45c98b7a1722301cf99208d18060c9825c8bdf17bc64d82071a9d17be104820d18c9178e295839088b3005c22c45e18bd6053a070c0e10c3640a22efc47d070602322ecc26f04c633320a4cc5903b232020a2c149028a00aa089c11301c517260e082b51721171e19880c48b6f060453945b5861a044402345b181f604041d345a9835a029c02345a5829a3a722cfc47f001916662cd847f0c0916561d3822a8b23086c391457184ce15c2030c06100ba011a2c7c4cf1c4910562c7841519fa10846704415882a105c673458f99c634022c6c0b31cd1160604380468a8317747a94513855627340bc82b3139d0026004854080c700240314509801241fa256c0092165125e0048b50887700247754409801240021fdc0091ed50eee0048ff6872f002437e4375801241ea1b9c0090b010d660048e16869700243b8425b80121d6a0ccc0091d19064e004858e822f00247c040db8012036a02bc00900ad03be0048eac81d3002472840d18012045a05cc00901a10126004863a808f00240cc400d8c7e3ada005c2bd012d0026004800b06b208345a6400b8012002c0938b1c8013002c1b383bb166a0774004836b017200345e38b3904160dca006cb3501d2011c077803f166a0fec1ba86ef0e7617342d4857b0019011e077800b009204c412d8599171500360c980ef007e2cd41fd83750dd6197c2688047001a142472f85670afa0e5a024c0ef166a13440068d1a8013064c077803f166a0fec1ba86eb0cbe1344023800b00122ebc2b38509009202e45d885cd02622e1a024cb3503ba0eea004cb35077600240ee80488013064c077803f166a0fec1ba86f30d121ba432d8047001a0e8407483cd00120d2a1fdc0ef03260eb41d58b368777003407788790d421bc426f803f03263a048588b3686b3049c00541f38b0e2d7a0c9c0ef00160d9c59a84d1024e0eea0c2cf83157a0fac49d40ef8a260d8c005405b89da1a62005c3fb00b6102400581e50066003426e81bd0d4219cc7cf84051c8a03bc1ac405b8b3e06140c9800b055204ca005c00b001a0fec0f9843b00b62cd40f4820d1c1e0eb45db405b8252137c1ad805b009e0eec05d83ad0efd10ee00581f302522c742c8902d09be003469941f387f600340f98b29166e0d841aa8b3516562cbc0f487011d3e2bfa0f9c00d041a2e6c1b08355166a2e940f98bb6886f3ed438043bb968e003468d8bb3205640f45dc825b16f10dbe25985188017064c0c2800b01ca04ca0f9c0bb03e5002e5858033167e002c5c1836f171e0eec1ad8b851712013c21b806f01762c9a21bc0330cea1bcc7408b8c880b00cc0ed843a8777003459a80b9076f16c4380400b86c2002c593436fa05e2e2c019841b12a616d437985a50cea013c2c6806e84b7136c2ca419787d627fa0c6c4bb0b65003612d8129086e0edc006825b04ea10141b085c9083604c42ec83bb04c2) (ReplayFast.packedGroup 6 0x269a3cdcac7141a141c562447f854217042d640f388ca03ca234c47f1d6108162348204832306443cd42138c96084a3f7c19f1ca50dc62c383708fdb192476243ed87da261a3f5c003020d104622283bd09620e3c01084b3082103be0df80ee82b3066c0ac47b98c8e3be23a9c7531249198e1c9866287532ad41f5893684670ea411943138006041c18947b7857e37023bec7b91f45149629283c2876b322c541424785463b1c12342b98f6e06c414f42b7876a1df415c82b714251df64fe82bb15510ed64e882b7149d0ec620c877d1b950ea61da83a907611f9600c81d28fc73aa422d447b9d8e11ea1dacd971afe0ed46c943b1876231ea06ec0dd008d1f864cd82b513151ebe4e88a1513c627d45a58a12856727cc4ef82b313f508ce1198d828a5b130429687c500910c4e18987ae8ef73afc3bd8edd0829143e7c2850f08e211cc4d445a98d2e06b403085a903a51f762ab906a871702241c547c380c2074a3e0c51703391ef61b98f3e8f1301941b442b7856e0af40bc47598bd601223a2c64b06311d0e08080fb00551cde2da82d11d991bbe82885768d2709ec713466f86e60a1a336c13d0eb118e67ef81328c6b3e6420787988c5706fc0e880ef963e03ba074c4b90982171407445139a2a078c60344f59f2225aa046c187011a091a272cc1103d2368a220c4250ddd0f36239847112e10e8e4d983a287430e844b4846f12d50e862398f9280e30bfc17d878900e10cde1b985ac855711e46924233a0da364c1d68c828463279415989fe83530aac39b40a992de2594159896680eb18ac31c857680df117c4dd4003815206b40d4806f0462000c0328563016e357c03d8e6b14f630f40128e7d00c601d433a874506a6139433740a9835a000c1188723015201ec11942518c4a404a119ca7b1cd6094406241a9835201ec1194331a10e1d0a119ca7b0aaa18e400181ad00c613d20d4c06f0462000c0328563016e15dc315807b14f606a480d8bcd0b06133473e81ad0f7a018c2728352835301ec03785770c561894118800304661c8c05483550e4607bc53d8fdf00ca0f0c64581a9035a1024128c0631dca12e41a941a997e20a9454187e080e3094416f400380de01ec03880030aee08c42b180b70352379464d8c230bde00bc2698f9b0ca200648288d28835301bc03d8071000615dc1188563016e06a482880191f3600942898d5e83530cc41e683310e46144c0d443319c06357c391833080e301ec03780030aee08c42b180b700e217bc7cd801920a20e84266820d18aa0cdc5e943a1841a3262038c06f0462000c2bb807b14f618e40389051035a0182038c56300de08c403d80b707421c8c03843a1841a18d433686930f820e842208bd48f8311045eb466d995619b41cc8ca08d2711045e54331866232e226cc04109d61362336c6931955160e104820d18dd13660ee8658888300cc2c1433780661942001c06f0462158c05b807b00060cdc6af85ef079b144c012433794f618ac05b83cd1bca308c2698b950ca20cdc69443cd816e0f3465c851317b50f363918a7b0c5602dc19b8c3d03521f0470183319bee34dc1cd8330835330b43ee83cc8007000c03d806f046208cc3298563016e06a42f78071804a082426c820d18de07a403841a994f606a4220465183c61942220c62b016e13641068bd3193200cc0f4865118aa0cde22081ad0dfd06a631583370c5618940d44441835a16d470c8083200d06a653d8fdf035a16d404180a5200e06a4153433794f63f7c05b82c5035a09841fd86ff05ce083419b824909b211048084337866e2f22220c6a10d3a19cc32f80751faa2f62001c07b0cda01bc11882330c4a18ac3298563016e000c3e184411abe17bc01281e50f832e543e04441816e1f0c53d8fdf088206a415147c38f863632220c1b3035a3b4c33586ff0086020c0528c3d08811f0e60a8da70a27134c5ca8582800701ec336806f046208cc312862b0ca6158c05b80030bde00943e381e5041a18d4038c209006601c4637400394f63f7c05b81b30e46000c0d482a3035a3b4c06286ff0086020c0528bf10883110428941a9859e06a41fd40038fae1f4c1068c7f18fa321431a80030b051d660a282fa8cdb01bc33646c7895e12ec2d6469398b60cc4650466d80f60da22c1c1e900e114961c8844b0791127e3d8804688cf0eac2c18e8087eb07c44fa43cd97e6308c1988c2487430e64198c3a1079a0fd2144c245107902062928080849b0bfc17d82770f31020604083cd1fa60e820b8c04d03b60932089cd3d1b0d01be0898231016e210403d8171035a03140528f2906b617bc037836118c501be012804f051200d4037866d0cea1a943798e8108ce0eb41988c5d036e20f20b8c11300f600944208233046202dc750835b0bde013c1b08c63006a01bc33a86f31d02127c162826108ce0eb40b846618cea1bcc55c449f804a013c3e382ab093d0cc61d683ab02e305c462e41b98f8e0794012416f861a067437581930229044e1188723015207bc0d985750466158c05b86c7061a01ec7ef8a7b035a03141fd8083014a3b940748759097213042968353059a0d8464581b902de418c15482bf02520a5402283310226102c349845d036e06ee04b8a4e837327f450987e105720aa43e189d082df06e40dd820d02de076c62c8c5518a6))))) (q (q (q (ReplayFast.packedGroup 6 0x389c06a8f7501e22b34150824f01fa0bfc75e845d03721e1442040e981c63b3400482350ae606040d3822b2076038c6e08003020e145c3758573001208d40c081fb06b6044403381230772011401540e3846e002411a835b0aea15cc001810701c603a408c80f10352321c0c8852d043a127a078c5b101f6040403387cf045503a6071835b001208d47bd82370a2e14542ba85730006041c09985b7021a08ac3c988010a5a06741b9819301d206a40228cd7021e022c1668a57156a24dc1f5882881d308dc2b985750a2e14540018107001208d42db822b0a5a06740c9866e81c70d6c0048235046e145c28a85750ae6000c083817d02fe060409181a700ce08ac296819d03260dd407180e9008a00ac0fb82f481d315cc2ba82370a2e14540018107001208d40c0822b0a5a06740c9837302460a1a004c1af045e0c242ba85730006041c28a85170d261ef40048ecd1b82389c0b785c10e6e2b3406a82e505c60b3c08287950f3a3e74249838702e100262ba857306121a4c3de835b035e145c28a822f000603a408c80f100120b94284884118c606e40c883ab075a206443b4191804a318c2f781b9006a1982004c3090006041c004819102c219ac4318f43015a0cb20c8c2fd092618d40b8c76b07462b4470982091ab903c62968e7f0d290026078800881d315d42b983090d261ef41ad81af01d208bc00181330b6e04340c883df0f260e7417882e5108e218c1c98c630372162c40a8170873b15cc1848575035e04cc08687930006041c3498045021e0d6c2db83df1d6a1ef443288630612000c331808b0ffe2b4424980e7076221641ce48658ae60c242ba869306b62f2428b8515072600243ff802518c617bc0dc86618cc23912349c1af10ca1a4c76648658aea15cc18482ef05c20bb4130822f108e2194249876b0b15219611785750ae60b84184884704c20e4c2c5c1b9111105c64b58865011e2392074c1af0a2e03a42c58ecd1b82389c2e08f7501aa09ec5e181708b1708bc18485750ae6162c172888a8b1703a428b83090aea15cc19b888d02e3321c5688d99191236ac6c48c171a3e02ec0b840e9835e0c242ba857301d20bbc172858b1d9a389c06a83968b1703a42ba83090ae60b94117888a81d3145c28a81af045e15d42b98003020e03a47668dc11c4e05bc2c5827b159a0b8c3ca40e9861215d428b85730a2a223400487ff0f8d002611783090006041c17e80e9033a00240c9888f091e0f22447c7990e4617ca446c3090aea15cc11782e11117211c3e348899c1e318a442c0030ead219e72d886690cb271c4fb81f110c9220e5968a08906b20d44b4808f11c1007e0d1801e8df7237c85d88ee88431bec669842119b921ce4398c849103148c823487590ea21b241bc83710fa2d9443f483790be077c105883690ff000c2b1886d10ea238243ec0030ac621b443a887b812e237a43bc17911b20c5c4e1408d831e023243ac87510e602ec60390ab17d521ce5e78c7b006a21cc6284875982602ec642487389d6321432c8c7a87eb0fd44e248718a7e11d465a4813872609443b58c8b1cb6204c225806290df36a468f81e3182d21b68188d951afe345c8558c8090d7282c470896910f62852434c64914fd131e50589c511c2131c4b448678aee15441e1886701121492433c07500c51cce39983c885bb289450088e51946285a031c57706d2018c6b942a183f20c3437582dd054121964e388e514ee285a431c1b911c62102430c18900cd217e60a8d1d03c6369a205c375081521761b990908ea7207c3a948438036210a42dc2851d15216642c80950126233242cc99f011e24da42bc0ef0f8520a64148d6290ab195c72d47ff845e195c17182d703fe3ce43ff48538c26124a428c3570785213e18f82d7009121367d588ec8f0b3ae43c2484b84f640ea424c849179d07ee0fd822a909307a464248478a5a07fa422c3df01623ca241ac0950126230a2afc55f016608aa0efc83520ce07ac0ef8c5a8a27144c6c2424f83f2093a421c019029e018241dc4d109ae369a41cccdb198a082c62048379a862fdc0f18d06906b32145e781e318a1208e3a58822906336540f48c0c905f11c44ea482d843e3e6a09fc13f0ad520ae69f82091b2d20a61358d98904f0184794482582c2018211bc309046d208e29d856a8b97023c2e5482181b2097a187c3f311d901be239847100dd08de1878235846e08d240ece9d07b904260848d2e8ed71dac82d881c903f0fc41f18926903b324c6e683b31921206e51d88f2849f0e9c1274415882a0fa41f9894890332dcc65d481799560834701439b873637ca3abc2351e5608fa11bc003046d033e06780390ead1f3e3e7804682cf059c0b180468ef711f422d46338c661e7220ac95f07d62b9206ec02b01b3036406e43b18ef6105421283b0902b098c66748138dba0e22384c94309821c22408c6dd071d1d6632a8758901f3c241b946dd8a4e1b72406c9b507e62332405c44508192026660893907d62aea403c3f107de23aa402cb6d07e60fa4480480393a60fa44ec478b94b60fcc47f439987660e6464f430d861a1e2a400cf7b0cc5170e2e18e4e86a7170c375837d06a51ffe39d804886df12ec1b747fd926e0fcc56247f9812e24a23facb63216e0fcc5b1443f887e0f7a3f9ca1107e623823f8c9a50a0e) (q (ReplayFast.packedGroup 6 0x584068402780f600a43b7824b01fe03f407c81ad1cf6171c01383010a22070c3ec878b0ff61fa42d082af07d23662125c76f035a18e20f5c29f0b86276a0d9c1e507dd039e0548678818b12343b540b7904a322a014c07b0051029e3e381e70b05029640e824e8147092c5f64029835a031405380030052028c84e8e7e814706b473d80c500521dbc7ef8ed106c2029c0518e6b14f6000c1b7909d104e3aa442081b303d602941c680e6814b02dc1c98331014907ae347848c83670f240dc8b7c814b009463184df16b100a63b78fdf1da206b406280a7014a028c73d8a7b005206cc73f81fd0e4612e425884c11f161ce477883c5091e0b944094029835a0314053876f1cf6000c05b80291ba21b4c420802518c61efc5be40298ede06b406280a7014a028c7ef8ed11cd629ec1aa80430c7600a42d484af057100a60d680c501463f7c0528ed11cf62fc40f587a70fd200a43c542b9835a1bfc2d484b9057107ae0d680c501463f7c76880a5008618ec73d8bf1053e000c05b88410f8e07ac40182af13da0fa44f2416d9b0605b466c44ff88b618bc27f4359837e2c7c7138eb506b113963ca84e48663406c83141eb8f8e160c01281eb06610636257818c8be309f42f843318b0600942f784d306623fba3b7c31b035a204a16dc2230efd021e04382db202e208223ac76f08ea20523b7c76f14bd005610880148603009c180482588960e2a033c0670cd9206618d8234902b11dc4c44813818a029c11a45838b06357a404c5bd1f791dee22d88610ef503de07b85e88fff082463846e7843a1b9a3fbc09712491fce4ab83eb15bd1f8e657827518891806760875112690c2e18586008fc323641f589d28f9f025c47e47b587d628720cbc097032d1ea64d883eb11ad1dd607f8492882b10542cd84128d0b091c316877a8b5f0a0c2d7463f8aae41420ebc0ef03ad17fe31f85fe8acb04f43ba44618aca3d342308a7880c71b1c7d7806287c70f8c1f8893e89ff012427f8016844b0894342479d906207940f38c2a8f2b07940f38c368c6308ac3188594887f021421f475986d20194004458f9c92134c7db43cb8ce63fea1dcc3b907950ebe230847515e1060e61c818283c307842c74399875e0e62058c0b11e9114a61848758845314a4114463b836a18ea3c7c1070006221a3c5c10700061fda39cc0170fc5124619284908307060c3d4406f80de40822f6c6970265104e20983f30e710d461a885ec8f13312465b841f19611e165eb81e919551d760e380331fe91d5e5f887f48e6f20b402447339c3a3622392c08d05451c16553892e8df301d40f48be08deb024c4624229845239fa2c7c5cd0b1d1bae25d85c10229100e03c84028da71e245f84693834623221f7c3ef18391a4615e82b5121d19be06c82588abb0d3c2ae83d88cd711dc462449f87ba019424f4663807a00e4622466191d21c5c46e440589ba10122f6c0ad07bd0c2e18582588bc311f403144f989f23c9a2c5c63505f116061f983eb153113d646283f313090f361e684f48ad7067c251452d946211e44b745138df211cc37a44c78c92174225acdc506961e3c082449f87b60f64058905088cf1b4c404444f837e073c58f88251b8910d640387f2881b1924321864d15f102b605684b4866b0cd416243f586ea3aa21f7d0591836105c60f43cb94e2118c53543b988be11c453c43ad8a0e15aa1d1cb2d1401037e06f844e849f3dec4f7855e800f157c4f7800684671e2c0fdc3ef216903a60e880ef0bda03a20c0c4af097212ec56687b481d306fc58f81d1039e1bfc07780190036178203acb131db633e420d8ce480c7005c22d403b87a639740bc4009801207ec01d82f1049d00ee01d8181001207ec0748075034e195c0b08062807707ec0c080ff007600241e48233055a2b444378dab1b1236a468f8c17099a0cb601a804d1f91077e32b823482d7069c0b5418183f6069c01d816b9d6a05aa08bc705021b1c946478c9480770e8c01d80e983f6002400182510eae08d46e08627030206a407482e71d3900ee01d800917e20ee201dc3a308ba07ec24282350ac600241c981df03f6069c0a8887d106e0f0c436851310be1ccc10e8e9d00760f2c08b8467021a0464196840d181e1d745ef43a3861207ec0d381630cae002403140a9875a02a20fdc00903f6093c00481fb17e20e8c17281af045e0c2432980031cb6204c1fa84c68773321c43f43b5a00a3e6474e43ad8fc20af41588990873b1774252438791da236c15788d8865b02ec82442318462286a0efc1df10e50c5e54483eb122107ee18b81fb070e002424982510ed637045414317845e195c0fd80090926396c0018bf1106a21ac4388a3111de0c5c4e541fb83f60f220fac1a303e907ee004832d073a0f0c1288dc108ba0e1c001848f06f602a442687c9011e1e140fd4387875a00240018563065a0ed42498233070d0ed600480030ac60e4c43a86fa875b0024001856317e20eb41198873079220d21d6c493074700241cec1af0cae219a1c3c83510e50cb60048bf0854308dc335424f8ca622120fdc0a9109a067c0fa81750869064632485ce83030f0c1da417185f609ec3cc416f821e3aaa078c0830b0103a6348822a81c708246634009801215d42b98003020e145c1ad8235046e3dec0718ecd1b8204442e086eb01d2) (ReplayFast.packedGroup 6 0x9c4138613079206d412e827d0b0e0b4413f825f05ea004c01084f9055206bc06c81fd0f66063402e884108f6029c128843489f309f40da82d105ea161c12f825d004206bc16080d903fa1f1a168c827059e0b4427c8079008a04a43e344f985ca209c309827d07921dac15b42d185ca209c30983c90ed609f415b825d0b0e09f416882cf0f8e095c20483a710310976013883104fa09747d682cf0c1e18242e3860d212a13e22e3c27d1f5a0b942e385570469171e13e825d1f5a0b3c27cc467108109762c3827d04ba00847d682e50c26171c3078609106e08ec1ee8f7b09f21e0241bc555212a1832418c8270c260f22416c58704fa16ca413c58704fa3c2a20dc41b1b2503be07781d283fb08740fe41b585d609fc2c382f30c26097c009801b036a12f2412ce2120e1208610f8f38903b183c3048048902b01840ea481382221342333c6230ca626b2182c10b060a1cb439487190cce3a5c2ac475189c20dcc0ce428f851e1d42408c5dd15291b4e0ec823503560b8c40886d3088d20460ff82348da7083411a81ab05c608240ff8c4e8b5f0b3c76641ff83fe18e41fd84b9098204442e2453f9e66296c29f8a7c8a6b16bc30785348a172214288442b83421b4a1c6c64f00110c062e6850b0855080e101838c85870c0451c802711ee0b0c1f58a3d063608e41808a390cae199672d81dd86b60d840ee836700110b0e1808a390cca0b0c3e887a685870c0451c89c7058606dc5194665947e204451f802711ee271c15d8a3305da25dc0478a3f138e0aec51982ef05c229043328a36902328e415e89c68e4f0184393480f8a763bda401c8cd07d626aa3dec6530f790a4e16782928a730834198426b84d61e2c134867884d709ac29c42cb826e0b2a3f4c70100663eea078c0f11ecd10e63f4906e846f08dc21c47e983b2079c696423783b2079c62d412b846e04aa3bfc2370efd03c611b80f08c1b08dc306425b846e096a2e1c2370b850e3611b838c852708dc14941ad846e06b227fc23709fd00a611b8028810f08dc04342db846e0b6a337c2370cdd1f0e11b87c287eb08dc1fa44b5846e12d2205c23708151f6611b885c8fab08dc42b4793846e1e4a3d5c23710851e0611b881081b308dc06c4167846e059a06dc23701b51b7611b86dc8e7308dc4074695846e1a5219bc237066d182e11b860a8c9f08dc3274727846e1e0237fc2370dfd018611b80608a1308dc284443b846e10ea204c23708110fee11b83fa877708dc1dd4397846e0e5a1bac23706e90dce11b8372869708dc1a54199846e06620c9c2370325015e11b8056817308dc05c4049846e0122023c237008d1c1e1118f368d93232c4d3886913391abe11b8706890304e4240406f80de1194239847915e1196e138878a8c8b004471845f1846e0c6c140876f024212a401486af0b6914d611b87ab0c1216ba276c0271249134611b81a70c890d362f882fa851b3dec11a42459ef61c8c39c41dd8aaa3dec422405383ba13b4029804109ae0c8c55c84d909a2383c37485350412196c35286990e4e0d345c9883d1e0a0abc122810b0d920a323dec2370f791efe11b821b05ae08d418e831f0316215a3d3c31b19011d3e02183c88e4b17343c5427584ea0f2a208c3bd0821131e2de84c689a313447a747099f66209a35ac0ad07b519062229004864b233446388d111aa1c5c467405b864a016a071c0e319e50a3e14786b4875f0ebc2b646399e720c2225fc6770a7619043a7437185220dc2208c41106860044009870888df013c7cf43cb807a18141e58fa88047008c25f4195832a18e20c5c18903150d462688fd4803b00741a843af88de0eba02ec05d2151089602e82248d27069401386928bbf3b1c392417182e20bfa184c309109d12fe00c85de86a3003c1a84181897e060221ec5db08c610f23cac19d07020c4a1e3c1751dfd037e06f83c6887f010c711438f871e10fc1c447898f121e543c5841919651e5620b8425188d12f60d384bc869f050c1bd8459069e29523c5cd05041a3132399c2630cf1163e275858e883732040aa8cd48547063c1518786847f08fc3998da4847f08fc6cd841b1b0508fe70e84171b0108ae11f82350aae08aa3bfc1a7004e041c03c80770236059c25e476f843a206231cc0830c711ce61ec822907b5062e0c3818b0d2912462bd84908e6f0a2c85040dd836a3ee404580dc88030984200425584aa1baa381c5dd0c86118c7e1890a8da7192c15e8b568c6706143a982bd11c507de010801103ee1652046c08d0c660a92347c4dd006609c40f281bc8cf319e463c43cb87961a8211cc027047119e61068d7c838702ec0e146518c4a195c19a460d9c96012228ccb2d13e5096e306860704b6146231dc1070026006c25e46399ece08a402445a789ba09c42d381bc8ba7320c1388cb68207040c02245c79c9a3e647b245c39042097c01080548b53158c288c027047d0fa632683e91dfa1ee2258cf430a0214541ad83670baa163415481d300110f061bd83c11eaa157419f801687df1f5463d438d9ece1cda1a3c2f104690cc661f820918950c06188823485731a941a3429f8b36174c5e0429380920a54284426d84f61c0a064c26d0191015602a80b48497119453541c99c0e083465741c38ace19420d6c293010e011a068c4eb039101ee1068d2e8053))) (q (q (ReplayFast.packedGroup 6 0x8d41d38161008d00a618d80f901fa08d41d38028889f058407f81a7089e11ec3e1452d8b820a920d2c1a5034624c2265c4c10f8a1b720fec5570b29070e68f8c171b5636a40e18d98804700440114083810607f20c5c4e30bad021e0be818a803b0624043401b80360072262c0030a9d130e39c819c8963009c08344818fd61e521a7c361096103161c980c483d712141a74063a126018a090c11103d500a60908028810f05f4043430b9e362ada169c30b05360b4a1e9c2870fc20f4c132c78b0cf2099413543ed83ce3edc1e843c186361f1a0e8c31b190503a607481d086a7009c083850300f21b9c16f430f811e24e429d893c83eb023c47f40bd812a136a050c093012a235204dc09b06a6281a04dc0a1017a14b4518896f061e28b400188ed013607d456e817509961caa04dc0bd014225bc1878a2d000623b4047852d045e272404d83c113f62eb42e3868a87830f041878a2d017a28c4050896f000623b40478f6f1436195c1f6824506b6396a1f6c30f145a02f451880a112de000c476808f0c861e647c68a2a87830c3c51680bd146202844b7800311da023c7b78a1b0cae0fc4509822f0aaa1fec0c983c10aaa396c32d85f50f590f06391824510a2396a187c0bd146202844b78343004e0c3a1a9c0a1017a14b475c40bd814225bc36480bc85d7023c1f68ee31e6902f605e8a2d014225bc0138a4b11d90b465da8e67098902f600188ed05a2284c1f880a112de11dc68c8a0709861ae436a822f1392026c05e835285a3000c47680a112de023c1688a1b1e6a19fc370867b013a3c4c50382e513f6171c36542d180060b443fd80f7214a0bac515435385ca27ea175c22f1392000c47680a112de023c17286d113f50b4647680a112de023c503823509023bec51540a18ff602841e08a2d000623b416883f107d6284c50d8f430aaa152c5188321046a0bac07b81990a2e0d4a2a5c0a10c4e281a168c0a1140e0b443138a30878316a4050c0a114260b8c17889fb14621774300822d83460fc479740a18ff6028401388ed061e0fac5168a1b0aaa0bc411782e305da28c44e489fb02f207c437783c10a9502861168a2d01420bc417189fb05da05e411789c903e21bbc00188ed034628c42ee8a23055a11c43a3820d0ba51bbe51884850a9728ac1e98702845b08b41788a30845b1bbc4e4822d11da068c51184710a951bbe2d582e313f50b461788ff1140d0286154800311da0b44509831b140e028451142d1863608d42ab8a071446189c51886530dde117c51582f30a460b4479546ef9d720bc450346cb845e2722364c4731445189e7768a2286a702942c6835307b9180601388ec8687067c23c853b101e187c85f4115822a0d0c1b185c8868704541a186570f950d0e1a183610aed17261b0879c8687155c2aa811500060d841b1879d142623844e28a0b0dee1ca43588f0503de210208ac00306c20d8c12885e90d92150c31385530aaa155c471818508ce2fc40df80ef0fba1724007801b022a0d0c25986010d621b6c20786cb178618cc3a287528d973ffc229856d09c91b261b085770cae0d5414683610aee195c1b1800311c618cc5f8823504361f1a362c08b1c651aae18d824c8d230d9c08546819a4220f46d745c19d9a17045664207996a081c6ad465b8a2a1f02307c5730ea1183616088288083010401c8c8c8bab16143c645c98aae154c2aa87e512b1171e35886cf017910c6013880480ff30546038009181a01fc2c8870d181630242188bce87373ca437740899f420224023439987320e6c65a43a987c60ea22a7c5570aaa354a2a5c53b101e187c3a3453984e217345cf45058f3e3532281c07700f2051227cc31b1359097e01081f704bd136e37a806a899b0ab4736878a838700bc26681c289ab005c20544a388ae01ba198c5390662081c664449189aa1812233c8f510350e6e1cc839a85a701241698396867b0cf4708842519f5111e0138466865f238c76a843485b308246ab42c9881a128a160c2710e650a3e4268691051d056e0ad8446851f23b449882b1122909061e18c8b00d507b6620820d19b507460e886ff05b218aa085c361001102f609b81f1065d01ae27c89a71342000c465806b1332136c59683eb133a3bbc36f8719012e0c5411a858d068a3f6c20b899e80d713e40018657017a14040358e5b0d9101ae4d38969017a1414281850109f208bc4ba80031196136c4d085bb00d6078c0f6898d02163e5414786cb0d8a153c2a5871b0ebe156451a8491094d07b603482c1109202ec3ce40bd89f208bc4ba80031196068c4d3864912d2136c4d08b210b920fac4c6899d058202f405d81dd190902f627c89a70c9208bc4ba8969134217244c682c109b616ec2ea87690d561d7c36786b10ece1a0400188cb0136068c05e81ed040e06dc0df821712fa3b3430f82e104820b244c944f9934e25a43f889a509b626842dd87410ece1cc401390711195136e2e384db1332269c01388cb12d20aec4be82ef09f226a22e3c0031196136c4cc89a712d20aec4be82ef05c226a44c985dd094a267a26dc4db134d13e64d28f5d133d136e15e896888f703fc171818084eb133c0f482748833098c35f439f8bf60e7a19ec41708321e2a17ac26f0cb50a7614e804685a31ef4156427f89b60cf212ec821072e00840fe80d8836b) (ReplayFast.packedGroup 6 0x370c2ad8d7080ff016c1b3835b06c2138403f813903371efc4204139905a409409c8e0f04c2176413182091d163c3c6b583b51a7504e6812819a80ff016c154836706c20dac03f80090271066e60c8d211ace00cc145826305721a0203fc4e1036213cc76187bf04fa15cc260853101ee16b202dc36706b60d8427081d106f201fc6bf8d8b006a135c19c819b0dd21bcc6c786a30a3a20b46b1805b0f7e20aa02dc6a51a2e40e402d828910f10de627e853506e315cc2ba85150ea20a0c7a341d189c2365c29a85730aea0dcc14185b2833738ac1048d3e80ff04e41b0807e82e700245b0834e82730dbc84880e189c2398c27884ef103902460708091033503861b889b5004e253457a81d11e5902461b889b501c205cc09c809101810dc6013837110662aca0e8c0e103372acc013883282e7038409c8027129a023c0708027129a05cc56b809d15e602fc33f872f0ded05ce57980e10c9205cc1bc8aec82e7009c4a68c3b0e561a342e540e182e626d41cf80e102e626d457982e31536066c1768a6c83372bd42ee8027129a068c1ea8e8e81c305cc4da8029004e25342098af307e2030422e839f15ea118c576814306f60bb422a80e114da0ab41e3417382e6117423c846515ea0e5c576417395e60744013894d011e2eb454d83f10182104c0cd85210b9605cc09a8aed0bee0dec574845b0b763a4c3b941d18d1a1cac013894d03361dcc579413983a20304013894d011e120c576813908ba30120e8c45d03a204dc1728a9a83a3009c4a683f1011e3012048c2ef14da009c4a6809105ca074454d439f804e12521cbc027129a0fc4060841315e60de61bc837b14aa1c645748fe3201d0de657986490e5a009c4a6837906f63c6c56b43798906403c2f58af30c921cb4013894d1e362b5c7ab85d50a450dc607f82ed036e29b21a7c0291d5509b6014826c862300a421f42d99a6238143ae8c2e85971adc65742c98bf6133213ec5750c1d0436106878881db0e5c21780211ece08aa060cac7141a030455280ed158216ec0608aa5004e24dc5068ac9021a195c18d827d0cca0ea213ec1a31e5a01ac1768a5705762d52086cac9004e24dc0d18ac50ffa1e6c16488230e5d03b617781b714ad03062e08097004e03b41d480c1158e24dc0d085c11fc21b7c38c83110a1e15b40d38143046a3dec0598ac1068a2e8402340ed8182170418887bb08ba143c2b680c7805217e2060cac7004e24dc0d085c11fc21b8c39886df0ec6192c2168ac50dee2b041d485bb0aaa0d3c190403f844216d440a4005821a1a240028427007e3f94060867901da107435180c71fa20d9c6bb837902623592086c689000a109c01f8fe5018219e407680c7083a108c3518675021a09f460182d905961c046bb42cb8362096c27084f30ac635e46b68e8107561bb416585730c1e1d2419b851b073d0b6660184071a2509f601f86891fca001407680c70182109c7e8867882db12c432d410d9fa235d2060c03f0d1203b40638005083a108c35180e50182043413e82d906e23f440b642d984fa0434060868908461a8c16c84e117de21e216cc68901820394351800508461074086827d04f2103c0b6c333186205b40f2887884fb103c08680c1007e1a2407680c7000a107435182d904fa3e9a16cc33305b2127443c8feb17e1127612d84e104f2002216cc58705360a4443c849d181e0de416c8c32893b1c040f28d9d05b3096c848860703310436207810c83e709f4745410d818200fc34480ed018e001420e86a3021a0d9c0988d9f06f23832086c209041a07cc63540c18d120014213833301820bd4207820d021903063518689000a107421380e5066621e4060840f186a07946d040c1881e030437c82911d42086c16c8e108847108c00244699002210221ac4c50a1103fe07f896d004e12545178469086a2812234ca2101fe25b401388eb05c627e42ee84a5013510d651080ff12da009c24a8eed145d03fe51080ff086a276417085d2886b03fc5108a2702a2009c4758435145e190c39085a308d228a47a983f7029a17dc22b85f30c3e124c1b5837b161a286221ac0ff144211cc17285c681ff28845138473004e23ac0cd89f901fe276474486ad0d1a28a4395849d086a3c443fa40ff93f2288401388eb01fe28bc17785d281ff066c3f78e6701fd174e23985c79d722812234c7ef0e2211a22e0ca0d057a2b1a2d4ca17057a2b622cec94f12520af44724595826e430205bc0b70ed5096e270825b08ed131612c84c50cdd153e0908fa48a3308343ff44db89d613a469543518d7e19e217ac2f5026236aa17ac127004e1e2c17a83671c2a079c1e8869d0cbe0d8c1ae8dd51c0e379c70783510ac6201a23dc1e7013511de3638e62859715d4761426b83ce07945ec41f581aa00a408241d188ee0fc409b8e611dfe074436a861704c60b2a05ec4db017a07d211dc31d04750996135827104c9113e3d580ee878f167418d826482c3190c1e38f7081ff11e40478f0281fb0acc28c40f9804e041c087807700aa1342014c0f901fa04640148497074e0b8c11a402988f603fc15681690232069c07c80fd02c2011c1d383fb01fe081c23d82f7078200a4227854b1ebe0b040bc854f056a291c2388a448a9f20bc4ee4207840e08241068c6c8a973d846e0447b823203e407e81a705e2)) (q (ReplayFast.packedGroup 6 0x158c1ae836310022a3415880410cb100d602788410436002411785570642013c3ce80330fa2026c40b85cd03921f34420821b00060ccc1aa8f7b000200d415684e305ce16b407082dd03a20e7407e404f8aae0c84117884104363d0404d82a911060e8c0e2859b039100d642087bf0c5200d427180e0806b000c01983cd006a023c0738966807b00cc42087bf0872407414440359a32237a019c033195e013c02d8cab10821efc62c84eb060e32b42b1803d09be0ccc19184d90a1a0e4c6f5876b0a6e1cfc74e86410d320b3c653857f18e900ce2c980350fc600cc420403580a62f5c01e84df00fa032435086f10069032601e84df0666010406481bc80fb014c5eb8593009e158c01e8427188a04a464081e508de1a3c64b869d06b6197c65586690915014e2c9813106ce3204655866900f9013e11c804f06b60d743c280ff06b60d745eb8cab00a63204656803d108214f43df857918b1014e65682a900a63fac10f405381ea2f5a027cc9700a6016c1b38caf17ae013c7cf8c8101eb04a407a4053995a00f41998cab192e21043df880100a6316207accaf007a31143f184270932032642081db0f7e316203ec03d195e09c40f38b0906ba325a01ec001191a311401e84e300b60d8c6558bd709a603d464b804f160e320413c8c7504d2032201ecc8d06c23234655807d007a098401c87e280fb042464682cb06c60d545eb87e9192d00f6655803d0002311201eccaf007a107c653807d195900f66578109007a140407a81cf02622f5c26983ca81eb0d54646407d8212323401e84251952104464e83270a3a01f4724869b09a613a45cf85970d310326084803d086d01f61aa8c96806732bc0198c8104e2000407a88790d421bc434d86bd0666010407280c900fa09ec63a81490726322c3208591194e15c462c40c9866632a43b5827e80670004199804101ca32bc1408033195a01f463a82cb074a32a203ecc45195e00041998129019201f464080f504e22752064c12302320d241fa831f0c2203220a4c2611c1d03d63df814881930bdc17f903f058e05440b48c75188a032436186c10d0e1a7c07a81090c09087e41f87a7046a087c64087bf1952098c65785fd048e097c81f82cb04b227741998108848f32bc130828104ee31143318c75048e15f4084849084bf3af413385e71ece097c19a42679c861442131c235043e016c14981c484b332a41e48cad0ed617f452f4247995e098463a857d0a3e32b20fac111063608bc32b909f009107862ee859e803b02cc2af801d0b6905ae014816a83b32f8405d8116839f320464b8cab0a7232ba0d9ceb9155d06c650b83eb11c906b63c8890882cb02241c8413f8aea066428b84d481a7182c0b3848e81a307645fa40659bb601946974035806a0cea067c5cd0135028e29e813e80db06cc11f400182520002010c28317ad0006158800106aa008407d81190246009c021806d0b222102036c1b10d6a210410d82250d29008602181f50052048c082843b004201b4123807389f60172036c0290246010c21d8dc50442073a019c31b01aa212c1678165010606b412c4001856204241b08001025200cc6968d171a62138c1b183551eea2fb46938d1104c61fa2019c35502520d840198e051b2a37642718f0f1eea37e420c8d6e80670d541b1812906c2134c0398c2f1bba013401980a304c20b640368e3d0b1d028e6cc8043062207d46fe860d06a101ce1aa83630252138c7878f7500e630a46068c0108323082039c129076e01cc04d82af0fa501ce01984eb06aa09f47b440018252000201cc04303e90006158804304da164c158810906c20004188860d00e635bc6888d6318ea35b426785cd09d600e4194857b0b4e0c040de869b0d3214cc6b840738b26183418880a300e63202051c3610622099c05185cd02f101ce01c8072814734b46558df90516033a000c2b1021209841b080a3000200e46408c5918ea32ac14580d30d4e0342051c4dd04c20d840de869d0cbe028c6b78d1103c2358a039c4dd037a1a84339836306ca0d5403940a386c60d841aa83391856028c606433984c20ce21b2cc0d17da300439b8c28867313740de86a10ce610147228d26832701741a5410986720ac4084819285270c84288410998ce0d94084820d060d064e19c8c6706e103b60c98277059e03b41494371a0c208343ef433985620d8c19c436f8f7e206421c4339856220642e442b997c6076c65f42138e8a1b7c3b182128563370c1068c8c851304c4141c20d185909ae135884884fb1aa4339807280cf061c0c4806684b717ac84d423d95220ac455741398b3a0fac09c42098a6a0a0c28a8027020e3d1c13e41d18c320a3a02dc36100b6074412d83c883a3016c1e485730aea184c3ec41398b522aaa04fc2a101f6053a03fc52b0aea066414d84ca80b7016c09c807f013d04e6429805a80ff016c12d8515004e041c243807e80e7402c039405b86c21dac02d40e18ce211fa02dc05b06b60de40e8802701c218cc7bd81dd0479038609c837906ce0d8427080e1001208bc41682ef1d421bac2d941d182720de41b3836101c200243df87c6827311dc2b185150f1e01fe7ee827c80b70d6c02d8f7b09c213f403f8e6309de42741b784f10aba422c1c7823d0a5211da03fc37103b9016e02d836706c21384416807f185a) (ReplayFast.packedGroup 6 0x8bc0b483e9014a091a118c2ed05c60a4c1218262843f070c15a81cc83070c0c2ee8bc10eca1cb4398821f0462060c38c85bf146a18842a283cf0002060207ac4b10805009e01380f481db009c0764317804e0c5a032c02700c9013e013804e80a7009c029413f896204fa22ac0270fe506b601381ac889f009c3ab41b1804e06c221fc4b10ac9019e25880668273009c09c41a5804e069221cc4b1098508ee013823a87a7009c1e940a1804e0282187c027061d10de2588502817b009c05e432f804e0cba21ac0271efd10be0138802869b12c41a6442d804e20d20b7c4b102dd108e0138632864b009c19241458962051220cc0270fed105625884bc8457009c11541eb896207aa209c0270c7510462588742811b12c40464055804e0152203c4b109fd101601384148753009c1d443ff804e1f3a1fdc4b10ef50fb601387e087c7009c3d443d5804e20221e8c4b10d090b7601382dc8797009c43d43c7804e0f8a112c02704490ede0138704876b009c27a43b3804e19aa1d5c02707fd0e960138660874712c42f040ad896202b2119c027046507ee01381fa872f009c25a438f804e1bea1c3c027070d0a3e013828e86f3009c2334185804e06121b8c02711c50dbe013856e86cb009c40f4351804e2032186c4b106190d1e0138752867712c433643398962178a19ac4b108b10ca601386b2864f12c43b84323804e1fd2188c0270ed9005e2588016860f12c423e4301896211b216cc0271f7d0b2e0138ae2816b009c05a42c7804e240a15cc02711f50a4e013890c8517009c47e4289804e2412015c4b100550a0e01388e684ff009c46c427d804e230a13cc02711bd09c6013891e84d3009c4904267804e2462131c0271245097e01388dc833b12c40ce4259804e23c2124c02711f1091e0138948847b009c4a04231804e251a10fc02712a9084e01388cc841b009c47241ff804e25420fac027123907a6013893483cf009c49d41df804e24020edc0271211074601388fe839f009c46241cd804e23ba0e4c027122d070e0138960837b009c46941a9804e231a0cdc02711a9060e01389148303009c4ae4169804e257a0abc0271261052e01388ce8293009c48d4141804e255a09ec02712650486013893c8227009c483410f804e24b200ac10f002a08d2083c06f091e081a07cc1e91b5103de7b180c081a32fc402d905301a2305a077c249076630f2001c003020e03da074c22f01d20c6c0da80f9024208bc07481b5063603e437582ef05ca182418e82f10ca63c2c004844f0faa03bc0a5800f0b66371432e40f981d2016c128831b05e2194c11780e90c120b94177861300b6012431c855501f20002085c363026503e600187c7014e081c1c3809b03621f841f58473055e263a074c10b045e0b94329831b035e0bbc178869101d203e40c1410b863606bc11782e503fe0f042c180a70136173407ec5190a9103e66e2818103a503d60d88f7f0ade10ac3fc40ed8c96084c3a286df0ec63e2448983eb151d039e08887bf0b5e0fea06cc111000a0d3a03dc06f091e2fba01ec1c31911008601388d6800b01ec0028021028200f406c82e3035103660d380290222055c6e085b50c4a1ecc2bb403d8042069c0a08005007a08bc0d481cd007d00f62a78fa518720a6c11a85e903e900860d380050006036401e854f1c9e30e425d80210b8500f606c8059000a000c083822f035201e401e40d981ce0d1c06c40e7800a08bc0d48dc10c4a0d9c79540d981c2069c002800300d21b4c07381111d9a37042a5862501b2354c1b38e5a81cf42f404d8003070e192406140e1800a000c083807b00ee01e409e80e101ce06a411782f105c6153c076836306ce193c42a8fa101f103b636987ae81cf069c0d4865705c610d2070c07900ee00a4001810710261ecc2f4825103ea3704110823480f70384001810700f61f1a070c1a70f8e08d417181fe80cb2afc78d893c809f2ac41f58932800b013c176826102a2000c083802900ee01e409e836700ca0e4c1288885046a370431e807b0abe08d40018069000a0a3c53f80c9846201f611e82b5057a2a1203dc07900ee04f410e864e800b07b41b1864f043a0014089406586ce01e4001810700ee04f401482ed04c205441b1835d0c9e08d4000858d043a18cc0898839190e001641d80050de642b2029c92b07d62ab2027c003020e016417682350442047403c84d08097194c2914035835e07fa018c2cf1c760b3c12e402f841a00ca010c1df1cb5000603d82b10066083400080531b2d00060008361102d0006027802106660004019820d19e609bc017810909a60f4435086870062023c0258fe51bf6103c6b8403180660834199800119e609bc027802102121fa41e886a10ce600d4018806480f7014c199804f03360022027c367009e014e01a8818809f014c01a80331082205c3e887230f7e37ac03d800109d6013a029c0350ac600cc42088170fa20dbc3df807b09d61a0c000804f8ac6134c10683ed19e500f61108812806b00f41b08034807b00d41ad8469045e00d402d803d06ce0d6c7bd804f0ca6000c2ab82b1018221040e4821b043a109c34885f101da0ae43858e0e809f194c420804191020f0a01ec03d006a08bc00181071082086c10e810b0be201141ad8067081100f61b38035806a210440b803d0436)))) (q (q (ReplayFast.packedGroup 6 0x58c1b0801b06e200645f84005803600040b18371045e195c04b8115000a061415a8317035e039c046806d0eb10236088807900ee427c1cd85770a2e0232002c101003600040c28367012e045400282410002058c00d822f06f20dc40748125011e07a409084c91d32052417081d082c705bc0028693012e058c08a824101f6006c0008423030a3f8437187310fda0ea20b7c1630036000421181018202045400d8001012e3b841d483690a2e145402d801119ae10842ba857307ce0dd43df831282c7006c000809708461f6a04bc1630036025c000816f03720dc20b7c16f0b06025c012800106362064442865306e2078c0ad822102fe1aac738840882ff05bc40c8097004a160c000837103c6056c110831b110a194c2f48389071612e43d0829702ce0ebc103416f80da058e00d8e2a80db006c008805b00020d84036409786ce006c7158131003600040538370809f0564349804f053e11c404b8144809f013c7b183e282b310d40d8842f06de0c4421585bb17322baa006ceb9001900261aa89ef0011021604280b482af0b54204414f86e6425a030c22500c20a740eb406d80da0ea20a2cf7d02ad04fe26987c701fa00942f785cd1d4904f609e8363027a138c021802900b6048c094844f050a3dd41a5818d1c960a8a09ec05b0252049c1b48ee1089d04d608183ee824b1f1c3df8236821b11040f6410386c61f5a00cc657045e15dc1cd87070aa20064100831b0371040608a800881f713b4069875b00360eda078c51100020a2c1f583f314a2006c52940ed8a86086206fc17b0011036e086833d19fe382420f8e1281af000411c40d380021442062c34d05fd02fe2008264816f04943bf4095812a0c3a057c6570ccd02ae014816e810700a420a400d8136278413c8f4b1411002e288800b003600041d482a9057e0bcc1738067023e00fc0068c3d2036020c74e81670789003601482bf086a0aa41b780ed103200fc10d83310b0609d4012400b85520afc28882f305ce019c01f801b0a16000431e800d0156013c18c86df0e322b9c02780ed001611541f584170ab22a4a055c61d08e20fac0d9400d827a003413481a5030500361ea859b1e0203b43b082670e7a11c400640678036026c16e800100ce04f423883ca80cf18743da403f8a220d8401f82e70aea15cc00d802904c208240d3805101561abc03383b102c61022033c00102a20ea41e18e9d00cd02ae104803f05ce09dc11a80010aea15cc28b801b0a2a00a4098818f015e020c055806d0752040c1e180b7087d01b60368c62816f0ce42058375090101b6198842701f9019e631846b066100fe09881a70052144428a85170ae615d411a803f027e1abc3c983750c5a08741898fc7082500fe01481a7058a044428880670002006c1b0820905520ec422e803f06e206dc0dd83f107fd00fe1b08029034e122401f4067846a00042ba85730a2e006c28a835b06c20b1410482a9075201141e184ad00da0ce422e82db0c2a0124186806705ee0a540fc83fc81670fcc41280be815b02f401940a1814201ac04781e6814b118c3a6409f86ba3dea03fc14f0892037a038cf7b0645007639281ec8037006c2aa80e9064208d41ad858c803701fc2aa801b013e02b442a801d0b6e39a4719908d06aa00242c885ed02fe069c75a807103a900760568855046a02cc204801d057e029416a824e803b02b442a82350b1a04bc2f485550aee0b1400e870d052226b200ec01d0ca102b60ee831b06b60a3204fc07f013e02b41af87b31cd102b642a823506ba163204fc0790aaa006c18d823501660cec095407f80fe195c32986230aaa006c01482ff05f603ec208810104f6051405686c505bd01fe2aa80110aed01061e18089008a08d41e186530a46155c2c6860b081601041c884cb052a0a64318403f8a2e0c6c28a8573103200fc023805d043a01140c483a70c621e9414a84a8808f059c0238ee9091d00fe40c85730aea0664193801701e20bec17b803f008a058c3d281fc80db140419c8027804e16e40cc403f8442034c1e4401182520774036801080270f0c04485248023049c1b08129001213cc014805b1b8a074c117803f0026053406b8011016e0adc060848d047d00460148dc5024e0d84094800909e6016c091819303a600fc009814d002200041e18525208e01fc3e382c1004a07941f6401386c2049c094800909e600a409181931b8a074c01f80130022027c1e18ea3079100fe091803e813f04a4091812706c2002427980291b8a074c01f8361005203940008135016e03040358ed9030901b609481dd024e0d8400484f3024600a402d800101f6040419582a1026a031404f80b701820dc40ac806d0776036c228858903310566014806b030a039422e877505de108c1a384190c96056204fc2a10246046401483c307920224225809e818b00040a682e901ae123c06283c9018201b41b8419389e6064a0a0c13d03821da439a81c9043e070c32485bd0ba207fc16c87ed05260bb4010413d838604f432581c10ed21c740e4821f0b7a025c2e8814103fe105c2ac41c18392087c37281c11dde04f20e0c6cd0392087c0e181c1052605040ff82d91eb6129c118876700421cc43f641c185da00841708263026e070c0cf82630dae1aec0e481cd048609240e08d4103e2187c10a4243839a) (q (ReplayFast.packedGroup 6 0x154c2a8833f033a0d0411785e900121864170862b1042081c07e83bd091e3ebc18083fa802b000405d801180220014001800d0cae15dc2a98551045e01a43ac833f033a17a400480010036005430c82e10c5605045f88643036209f412f819f030500560d78003045e1d6432b85770aa6002400d801907c20d645f883868023000c006822f00d21d6432b85770aa6002400d81af00220ab400c835917e200ec01e40118006195c2bb82e110421f1a006c00500220f241e18009091e112c1c1800d0036005c1548015004e193c1108054802f0024002801107920f0c247844b0706006c00b80270c9e00fc02a40178012001400883c900060f0c247844b070617a400d813108120da402f80b5043a1e8200ac00304a20aa46e08014801b0024002801107921bf4001800d0786123c225801b000206c404d83930ac6005c0138127025a0d7402b864f00ea045c66b801d010a173401b821d04420bd426d820b0cb21412013c0030036037a00bc00d0022006c0028001036200241e486fd055204c409481d9071d003600d8005000206c400480110792123c2c98027002e04440064027855a001400883c300120f242478383003600040d885930006094400b800d0f060afc15282531dc203d41b44017800a0f240f9800507920f0c22583810f3207143df8ee50719003600280110792117400b800c8023001419f80090022123c1de802700c6061c0be81c510b6042a013c02700120044247800905f601b412640278012004401382ff050e048c08c82350b62011a013c00500060024008848f077a0d042f4826d004e09dc3148301021605f4207845a802f002405487c90a820aca008c011000a0f1419f801b1f5e180c0028011055a1b1c19f8009038a0a1406282fb086e3ad2008c011000a0f14004823505fe16c400b852f0f620a8200bc011001205c400540158002006c14783eb00f900461b180110552000400d8139002a0f4c20780da802b00441548eb5000617a400484e500de144c22b82bd0576103c14380f08023000c1288011006a005402080450f06004401a80150082002400b87bf0b15011600185e90012103c1488eb509461392020c1110006094400487b7054e01ec17c840f1f3100d6199800900d204d415f82fe804f002417f4011866600440348135004e005e002800900de005a013c077000a0d0400185e90012006c7ac830700ca04ac10e86aa8023000c0048001002212a408181ed002a09ac27280f90176144c21283288023000c004800100360054008810303da0a1c272826b01f20554207810d085d0056004800100360f340cb838e802300141e28003002a2fbc0088027029a3a741034027800a005e1e2801b208e081a00ac005078a000c00a8d3500da3a7200ac00900de00141e280110b4a0024126806e802304bc20482210dfd000e1b383610022009c00b816d00060c6c002800907860f241c2848f008a00540018209000a0f2418d835b025e0102013c005002e05b41c082cc802f000c104801700960024001831b05521404000801b009d005e2608003000a006c1b0811f025e05941e1400b80de081a001c3610a020024002800100360f0c1e4803506ce1a44008805b1d6a002c0018483088a0162001c03506ce1a44002801100b63ad400585730aea0f2422e85010012000400d848f0816000c66b8026801715cc2ba800507920f0c28a85170012000400d81390016005c247904700060664186829b07fa014c20581d880a7006c000813900120c9403380531dbe0512029c00100360af402982670e2e043a033c09b074a0a0a00bc01707020c3202cccd702b100fe10e87c6806b00141e483c3001203a411781af091e112c38486908017000400d828f07d60322004c00906c200141c9800b01c200241a0834f02d60ef4180803f046a0b8c01a403f800a002c004839301c20d041a7816b077a0c043df8bf10136006c00081b1090a122422e80ab01b2155c11781f7096e019c1d287c9094a3ae4408400b8636001401f80090682221411a80590262047c005849709521dbc1d38257015d016601f88850ca604c400582f680130164004803f863600fa02cc00500120f0c00d83c9090a411c02c809706d20c6c0d3811f011242bc02f822a812f04c40044059800a00241e1801b012e01640d380b70236022411080b4812f006c0bd4009800a0e4c070809706d203640044097800a0e4c0708172811b1214063404b80960012036c76f02ad019602a812a8033048c0218396800b025c0328c8b000201b41aa800502620c6c0328019012e17a476a8371078e0d9407781bf019a1efc046832109f1023600282a9030a1d1436d86b10dbe1d8c32585430aae0de43878ec1047a340c0ef406d86aa0014098831b00ca006404b82bf0016000403687dd01de0cba036c0190642025c249850f07310196002831b00320aa4032841908ba01b406388850ca60eaa036c005063603ec154808c80cb0014154831b01f6006c032806c811b03dc035406d830a2cb2032c005063603ec0d0801b0552192c7f086e30e620c2c002831b01f606841548fe10dc61cc4325801b011a0194329806c811b001418d80fb05520c542cd80c080db221400cc361012e000400282a900360ea418d803f068e3d8c1204005812e0004002839506c6000404b8005072a) (ReplayFast.packedGroup 6 0xdec569825b0a46120c8078147031601fa017c00505ca007c15c800d00de001c0a883b305a1007e003800d011e01bc019401b802a0014172800d0c9a01bc003801b0572044c09b85e5187603cc394836b0d9e35041ee82588037292c239824a802b001c00a808f0035005600a801b83be001c006817904fe141c84182c6802b001c0068a4b08e62984037802f16050036003819f02a2001401d80b5001a018c01f8f2d1e6a006c33e82e50d1a011c7818473012100360038151016a005403c800d09ce05e200ac00702a202d401d800500ea0054796904b003604dc1728046800f001403b80070076013c17882e30036011c2ee822d002a002477d8009000e00ec002804f05e2006c171804700ee0034231813b003e1ca438f8f310ad1001e0028081000e073c1788292800f0204002808d05e227740468007000a0bc4040807700123bec52f806f00fa020c0bc85070145001e002807d0102023417882e3149a0024326806f00ee29e409d85e5013a297c04484610126083c061844303de01a41b5800700520f82046c00500fa0234040898905ca25ec4c1836d12e6258c04a85e5027619340378077013b0f74084836b06fe0df4199844308ba3bca04ac06f01590236040898900de02b42f5800500ee0c7c1bd85230906114c0c583be810301bc03e80770bf614ec58780810e9a1174046898305fa3c9423a408d81021d342fd83b901071174063408180de01f429d8005039e0b8c15c85dd0e8e0b1a03ec005034600ec0e7806f05e20b8c14982b90a7609fc03e80eb0eee1d2c1d6817880fb117406383aa80ef001403180770076077c0e7854505e20b8c14982b90bba12fc23882c680ef01dc03e800505e202040418a691eba2982041c081000a0bc40d180630a8a02340448ff28103050c00282e305e2068c0318047003617747978015090a036a03bc1a300c6001403b807d05e20204023803f001a006c2ee813b013a190c7cb8463161e1ca43cb820b1eed02060408a69014a298a040c0630a8a020c3aa80810cee29e2041c64d03461cc41dc84a08103151432680630daa1d5433b9073149a242c10580c480fb018c027897f12c601f43aa87b902f101f6027864d0346395a03bc2e305ca013c4c187a3131101be0bc83f3058e01dc089845f00de0ccc03e82930bb639b414485bb07f2081421485ff0e2a159c3b3819080fb02ac03182c700fa1fb4394871f01060dac05b406f87e601bc04080ab05250206040806f07e60b1c01482c8810302041b5806f07e601dc08982c700ea290c15682931cda14ec2ed845f1baa17fc20e87790db210f2040c0b700c501be1f982c700ee044c22f806f00c601f43f6819f0e5a1ca438c86b10e3e020c1b583dd04b2151c14485bb07f218dc219834502ee0f640768081042d020e577828880ef0fcc163806300ea191c1bd8083077e1214241807d05261fb4396872b0ec61cf403b82888107018c03a837b016215741998341067e0c1c0f5833507460f9403e845d07ee0a4c3f68e6d0e5a1c4c21440799df6002203bc5bb0b3239b42b385ce80a7088c029404d838e0134255406b9d9a37040da8ebc8007020c1b3813106c601ac093835d00123dec1e183c900f2047403b812d019a12b401580a7000614bc77280dd1f0d022e3e3826f0661020e04180d301ae0d8c098806b0726049c06f83c301163a7418e8f67202a0d4a041c08300bd01ae03580650107027c004406b8262034c019836301060bc404a876b00d60284093841a81430bbc21680a1057602f204ac033024e0bc430982ef01b202f2041c36300f2047403b80090106124c0b3821d1081020e01980830ed6143c03580951bfd037e158882b1c1e09bc07140db8052426206cc1310ef903362228fc7101613040a940cb9ef60022062c0c5003503260488adb019607fa062c293019629a2060c0c10ece1cc424d856b0dee0834238827d05e20732060cf89098e27a205dc0ab04c2026c05782af070e279c4b28473149502de1ee80088003000409e4071800201c205ac001035902460008090815f000407f40ab80020e7a054c0010871025e000823a812b000404a4089800214fa042c001080901f600083b480f700042c04075800208ca037c00103f501b6000840c80cf00041a840658002111a031c0010861017e000832280b30004113405780020b2a02ac0011d85014e0008560809f00044c2404b800209c2023c0011491011600089968083000454f403f8002299201ec001153900ee00081da806f00040de403580020602013c00102d100760008a808037000453e4019800226fa00bc001137900560008a5a8027000454b401180022a82006c00114e900260008238800b00042884003848a411a000c0030002194c07488848003003418d80050006003432b85770aa2154c11785e90012004c3ac833f033a0004315863f04aa37141f04001800a000c00686570aee154c2a8822f00261d6419f819d06aa004412880090002006c5f8802504521c8c79c8087059e0b8415083c507da123c0af8585080d004e1b180050006003432b85770aa2006c00a817d030e004a00ac00d000a0f0c117801b00ee021432740118006003400d800100d208bc00a826b0eb206c400483cd06aa004404d87b50b36005c00c82ad07da02fc07e4017801a001400186570aee))) (q (q (ReplayFast.packedGroup 5 0x38f404780b302ea005401190c10585005686080c88027000401089c1002a068c011897107d226c2006c001001a14ec009801700ce265410985ab03460b0c3f380231355005e7ae84710352066c0a583030bba166c2dd854c802714ec0cf8a5d06ee0aac0fa859b04d100360488471002e1fbc395873d001a00d40f0804a801b1fbc395868d033e023c79681610b960574781807b00260104072803d06f60f84006801c802f011400b839d006d005600a802080030b8c1768001063e06ac18d802904ba001c05582ad04c9000600082ed000e0f0407e827300520cc2000c00900b6164c171831b001e0844011800301a2160c000800f02b600945e4804c8047003c7bc401f805616dc337401b85821f1a007c003005a006c16680230f7e007c007800505de0c7c2c185cd01fa00cc0178223029d00ce3df8005063606e40078261005a0e4c444402f89c61b1c7ee8355019602a2011c7bf0036210424f8056801f001418d8007001e1efc045400f8046001418e802d00360c6c3df800f006609b42ef80730875003e002831d004600bc3c381d5001e10ea017c00500461efc27b818d009d008e002827b05021efc016801b063e0bbc176802f0012088c11081cb07ea041c01183d10067010c1e1402f8f7e0a1407e801f0502049c01784b3006500be00d802d078a1efc14280fd003e0a04093802f006701540dc80cf0b0500be17682ef091e0024111831d063e12bc40a844d0b8a0122016c02d0e1a006c017402d803600b4017c841093e0192016c21b048a0b5c0438235012e016418f8061061100ae1438265000d006e2c8801f0552006c0018841000a00241f089ef037201c200dc02f0b2200ec002831d063e006c02d84f3001201741118f7b017200cc1ab802905de39da00dc029005e00ec1bf8005063a006c05c80f506f600b417082ef0f5600ac0218e76805b164401d802f003e0aa40dc8005063a006c05c858306f60414016874f208604fc1eb804e8077001401d80470b22210401f804f863e007c003803301aa0b02023c52709ee014a01fc59101fa0bbc042805680771644000c001108100be002831b005e164400181b90076216c1038029074100ee002831b0012088c18f831d07c204cc75a86970e4e12bc3048336805f164401780fd003e160c2e6847a8067007c00382d3058100be00482230b2213cc02e835b10820f7c032401f8782001200dc221001100564bc8e3d003100363968719146a0d141ed83d9013218bc1824007800e0544006806f0686005414982fd1496117423a846514f23c9430d8a6906d60baa00ac00702a2001418f82e5002a006c00f802f03a2) (ReplayFast.packedGroup 3 0xaa4018800c80170024170831f05ca000400980310c6a002a009c00905520b9417082ad063e00460078ecd00220a8400981950e763b92009c2e10036001a008c2e1000e0b5400d400d81fa0cc413987c680130c6c00682ef0026001c008864d001e000c309806b0b26003c00480d10046017c04d80bb0181004e18d800d05de06bc32a800300260f8400f4013800e00040078645023214b47af820300350046006801101220c6c1778007001e000c05780d10b42015c81c401180460022006c001000601b400680130032009c0488011011e1652009c003001a01b400980150386098c0ff81371db203941f08140802b)) (q (ReplayFast.packedGroup 2 0xc7c18d8010800706bc004800105ca0c7c005848f029a003408c82a100061e641a4821d07ea223a001c00d0002002415482e50016124c1c982e1055a0c7c0078003006200e40dc802502b6318c028832c801b002415482e505c20ab4003831f0019002e00482a905ca0b841568007063e002c006c265000e) (ReplayFast.packedGroup 1 0x500060024000831b05c20b9400382ad001602fc3e3400b80120b8418f831b0006002c01887c68017002417282e1055a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24103 : (runProg 6 (evenMask 217) (s24103,get4 s24103 0) p24103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h82 h84 h86 h88 h94 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4314,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R (R Z5261 u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2095,(R Z6811 u104 104),Z2095,Z2095⟩,⟨(R Z3200 u30 30),(R Z7829 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4596 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1326 94),Z5595,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2368,(R (R Z6975 u70 70) u104 104),Z2368,Z2368⟩,Z3397⟩,⟨⟨(R u76 Z499 76),Z4818,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5922,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z7169,Z2647,Z2647⟩,Z3663⟩,⟨⟨(R u79 Z744 79),(R Z5108 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1905,Z6448,Z1905,Z1905⟩,⟨(R u113 Z2940 113),Z7646,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R (R Z5295 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2153,(R Z6849 u104 104),Z2153,Z2153⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u15 Z320 15),(R Z4644 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z5706,Z1389,Z1389⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7013 u70 70),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3495⟩,⟨⟨(R u76 Z603 76),(R Z4847 u124 124),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1659,(R Z6040 u70 70),Z1659,Z1659⟩,⟨(R u49 Z2712 49),(R Z7355 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3735⟩,⟨⟨(R u15 Z766 15),(R Z5159 u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,(R Z6576 u104 104),Z1931,Z1931⟩,⟨Z2981,Z7677,Z2981,Z2981⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4416 u124 124),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1235,(R Z5493 u106 106),Z1235,Z1235⟩,⟨(R Z2318 u47 47),(R Z6889 u70 70),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z378 u24 24),(R Z4732 u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u76 Z1426 76),(R (R Z5796 u106 106) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2534 113),Z7062,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3559⟩,⟨⟨(R u79 Z647 79),(R Z4877 u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1751 100),Z6132,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2774,Z7430,Z2774,Z2774⟩,Z3794⟩,⟨⟨Z922,(R Z5192 u124 124),Z922,Z922⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6696 u118 118),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z3057 127),(R Z7750 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4484,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,(R Z5559 u106 106),Z1288,Z1288⟩,⟨(R u48 Z2350 48),(R Z6934 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3324⟩,⟨⟨(R u65 Z452 65),(R Z4775 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1527 94),Z5829,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2569 113),Z7131,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3617⟩,⟨⟨(R u94 Z703 94),(R Z4903 u124 124),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6284,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2855,(R Z7488 u118 118),Z2855,Z2855⟩,Z3859⟩,⟨⟨Z979,(R Z5236 u84 84),Z979,Z979⟩,⟨Z2029,Z6738,Z2029,Z2029⟩,⟨(R u63 Z3137 63),Z7786,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4334,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5267 u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2108,Z6820,Z2108,Z2108⟩,⟨(R u94 Z3210 94),(R Z7838 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z238 65),Z4612,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z5617,Z1341,Z1341⟩,⟨Z2394,(R Z6981 u70 70),Z2394,Z2394⟩,Z3420⟩,⟨⟨(R u15 Z530 15),Z4823,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5980,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),(R Z7300 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3684⟩,⟨⟨(R u79 Z748 79),Z5114,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,(R Z6468 u104 104),Z1918,Z1918⟩,⟨(R u113 Z2952 113),Z7651,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1171,(R Z5304 u84 84),Z1171,Z1171⟩,⟨(R Z2157 u44 44),(R Z6863 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z335 79),(R Z4656 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R Z5723 u124 124),Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R (R Z7018 u70 70) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3505⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4852 u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7368 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3758⟩,⟨⟨(R u79 Z786 79),Z5164,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1935,(R Z6604 u104 104),Z1935,Z1935⟩,⟨Z2989,Z7686,Z2989,Z2989⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4436,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1248,Z5529,Z1248,Z1248⟩,⟨Z2328,(R Z6897 u70 70),Z2328,Z2328⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z414 1),Z4757,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1469 u30 30),(R Z5801 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2538 113),(R Z7080 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3577⟩,⟨⟨(R u79 Z658 79),Z4882,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,Z6148,Z1783,Z1783⟩,⟨(R u63 Z2820 63),Z7450,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3813⟩,⟨⟨(R Z941 u17 17),(R (R Z5220 u84 84) u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z6713 u70 70),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z3080,Z7756,Z3080,Z3080⟩,Z4160⟩⟩,⟨⟨⟨Z141,Z4504,Z141,Z141⟩,⟨(R u18 Z1296 18),Z5565,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2354,(R (R Z6939 u70 70) u104 104),Z2354,Z2354⟩,Z3335⟩,⟨⟨Z469,(R Z4779 u84 84),Z469,Z469⟩,⟨(R u94 Z1533 94),(R (R Z5840 u106 106) u107 107),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2597 49),Z7139,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨(R u94 Z716 94),(R Z5064 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6304,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2881 u24 24),Z7599,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3864⟩,⟨⟨(R u18 Z986 18),(R (R Z5241 u84 84) u107 107),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u48 Z2038 48),Z6764,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3152 127),(R Z7799 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4222 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4344 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5282 u84 84),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z6825,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u94 Z3219 94),(R Z7842 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z262,(R Z4622 u106 106),Z262,Z262⟩,⟨Z1369,(R Z5630 u124 124),Z1369,Z1369⟩,⟨(R Z2398 u112 112),(R Z6997 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4829,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R Z2672 u36 36),(R Z7325 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3708⟩,⟨⟨(R u79 Z752 79),(R Z5125 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z6536,Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R Z7665 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1218 88),(R (R Z5312 u84 84) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6870,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z344 79),(R Z4676 u107 107),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1399,Z5731,Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R Z7023 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3536⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4857 u124 124),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6080 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),(R Z7382 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5171,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1939,Z6628,Z1939,Z1939⟩,⟨(R (R Z3014 u106 106) u124 124),Z7735,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4450,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1262,Z5534,Z1262,Z1262⟩,⟨Z2340,(R Z6920 u70 70),Z2340,Z2340⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u65 Z434 65),Z4763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1479 94),(R Z5816 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),Z7106,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3591⟩,⟨⟨Z671,(R Z4888 u106 106),Z671,Z671⟩,⟨(R u100 Z1798 100),Z6244,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),(R Z7471 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩,⟨⟨(R Z965 u84 84),(R Z5226 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1989,(R Z6721 u70 70),Z1989,Z1989⟩,⟨(R Z3094 u44 44),(R Z7766 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4180⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4520,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1303 18),(R Z5571 u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u48 Z2360 48),(R Z6945 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3353⟩,⟨⟨(R Z482 u12 12),Z4799,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u94 Z1542 94),(R Z5846 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2622 113),(R Z7152 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨(R u15 Z728 15),(R Z5072 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1887,Z6404,Z1887,Z1887⟩,⟨(R Z2885 u24 24),(R (R Z7616 u104 104) u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3874⟩,⟨⟨(R u22 Z1025 22),(R Z5246 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u48 Z2045 48),Z6776,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3163 127),Z7807,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4232 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z5289 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,(R Z6841 u104 104),Z2143,Z2143⟩,(R u63 Z3233 63)⟩,⟨⟨Z300,Z4632,Z300,Z300⟩,⟨Z1376,Z5684,Z1376,Z1376⟩,⟨(R u48 Z2469 48),(R Z7006 u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3465⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4838,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1631 u24 24),(R Z6024 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2695 u84 84) u124 124),Z7339,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3719⟩,⟨⟨(R u79 Z757 79),Z5139,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1927,Z6556,Z1927,Z1927⟩,⟨Z2976,(R Z7672 u104 104),Z2976,Z2976⟩,Z4016⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4402,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5457 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2302,(R Z6879 u118 118),Z2302,Z2302⟩,(R u127 Z3261 127)⟩,⟨⟨Z364,(R Z4704 u124 124),Z364,Z364⟩,⟨Z1407,Z5791,Z1407,Z1407⟩,⟨(R u113 Z2530 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3542⟩,⟨⟨(R u15 Z622 15),Z4873,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u36 36),(R Z6100 u70 70),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2767,Z7411,Z2767,Z2767⟩,Z3767⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5177 u106 106),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1943,(R Z6652 u104 104),Z1943,Z1943⟩,⟨Z3018,Z7744,Z3018,Z3018⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1282,Z5554,Z1282,Z1282⟩,⟨Z2345,(R (R Z6925 u70 70) u104 104),Z2345,Z2345⟩,Z3317⟩,⟨⟨(R u65 Z446 65),(R Z4770 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1483 94),(R (R Z5821 u106 106) u124 124),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7114,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3613⟩,⟨⟨(R Z694 u30 30),Z4895,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1848 100),Z6264,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2846 127),Z7483,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩,⟨⟨(R u18 Z972 18),(R Z5232 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2024 u104 104),(R Z6728 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3124,(R Z7779 u104 104),Z3124,Z3124⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4548 u124 124),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1318,Z5580,Z1318,Z1318⟩,⟨(R u48 Z2364 48),(R Z6970 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3380⟩,⟨⟨(R u76 Z486 76),Z4812,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1549 94),(R Z5872 u124 124),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2634 113),Z7160,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3645⟩,⟨⟨(R u15 Z738 15),Z5101,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1896,(R Z6424 u104 104),Z1896,Z1896⟩,⟨Z2912,(R Z7621 u118 118),Z2912,Z2912⟩,Z3878⟩,⟨⟨Z1064,(R Z5255 u84 84),Z1064,Z1064⟩,⟨Z2084,(R Z6786 u104 104),Z2084,Z2084⟩,⟨Z3175,(R Z7820 u104 104),Z3175,Z3175⟩,(R Z4244 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R (R Z5262 u84 84) u107 107),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2102,Z6812,Z2102,Z2102⟩,⟨(R Z3201 u30 30),(R (R Z7830 u104 104) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4600 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1327 94),Z5599,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2382,(R Z6978 u70 70),Z2382,Z2382⟩,Z3399⟩,⟨⟨Z502,(R Z4819 u106 106),Z502,Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5956 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,Z7171,Z2656,Z2656⟩,Z3668⟩,⟨⟨(R u79 Z745 79),Z5110,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,Z6456,Z1906,Z1906⟩,⟨(R u113 Z2943 113),Z7648,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2154,(R Z6854 u118 118),Z2154,Z2154⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),Z4646,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,Z5717,Z1390,Z1390⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R Z7014 u70 70) u118 118),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3496⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4848,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6044 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2717 49),Z7356,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3738⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5160,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1932,Z6580,Z1932,Z1932⟩,⟨Z2984,Z7682,Z2984,Z2984⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4420,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,Z5510,Z1236,Z1236⟩,⟨(R Z2319 u47 47),(R Z6891 u70 70),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z379 u24 24),(R Z4751 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u76 Z1432 76),(R Z5797 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2535 113),Z7067,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3560⟩,⟨⟨(R u79 Z648 79),Z4878,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1763 u106 106),Z6136,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2806,Z7431,Z2806,Z2806⟩,Z3799⟩,⟨⟨Z925,(R Z5208 u84 84),Z925,Z925⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z6700,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z3062 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4488 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1290 18),Z5561,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u48 Z2351 48),(R Z6936 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3325⟩,⟨⟨Z455,(R Z4776 u84 84),Z455,Z455⟩,⟨(R u94 Z1529 94),(R Z5835 u124 124),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2575 113),Z7133,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3618⟩,⟨⟨(R u94 Z707 94),(R Z5059 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6286 u118 118),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2859,(R Z7571 u104 104),Z2859,Z2859⟩,Z3860⟩,⟨⟨Z980,(R Z5238 u84 84),Z980,Z980⟩,⟨(R u48 Z2032 48),(R Z6741 u104 104),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 Z3138 63),Z7793,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4212 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4336,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1086 22),(R Z5277 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6821,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u94 Z3213 94),Z7839,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4616 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z5623 u124 124),Z1343,Z1343⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6993 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3451⟩,⟨⟨(R u15 Z531 15),(R Z4824 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5984,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,Z7303,Z2669,Z2669⟩,Z3686⟩,⟨⟨(R u79 Z749 79),Z5116,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,Z6472,Z1919,Z1919⟩,⟨(R u113 Z2953 113),(R Z7653 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,(R (R Z5305 u84 84) u124 124),Z1181,Z1181⟩,⟨(R Z2158 u44 44),(R Z6866 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z340 79),(R Z4664 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,(R Z5725 u106 106),Z1395,Z1395⟩,⟨(R u49 Z2518 49),(R (R Z7019 u70 70) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3515⟩,⟨⟨(R u76 Z608 76),(R Z4853 u107 107),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6068 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z7369,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759⟩,⟨⟨(R u79 Z787 79),(R Z5165 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1936,Z6608,Z1936,Z1936⟩,⟨Z2990,(R Z7687 u118 118),Z2990,Z2990⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4438,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1259 u17 17),(R Z5530 u124 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2330,(R (R Z6899 u70 70) u118 118),Z2330,Z2330⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z415 1),Z4759,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u30 30),(R Z5804 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2540 113),Z7095,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3578⟩,⟨⟨(R u79 Z659 79),(R Z4884 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),Z6156,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2821 63),(R Z7451 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3823⟩,⟨⟨Z960,(R Z5221 u84 84),Z960,Z960⟩,⟨Z1977,(R Z6715 u70 70),Z1977,Z1977⟩,⟨Z3082,Z7758,Z3082,Z3082⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨Z147,(R Z4508 u124 124),Z147,Z147⟩,⟨(R u18 Z1297 18),(R Z5567 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2355,(R Z6940 u70 70),Z2355,Z2355⟩,Z3341⟩,⟨⟨Z478,(R Z4781 u84 84),Z478,Z478⟩,⟨(R u94 Z1536 94),(R (R Z5842 u106 106) u107 107),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2598 49),Z7144,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩,⟨⟨(R Z719 u70 70),(R (R Z5066 u84 84) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1871,Z6312,Z1871,Z1871⟩,⟨(R Z2882 u24 24),(R Z7605 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3866⟩,⟨⟨Z990,(R Z5242 u84 84),Z990,Z990⟩,⟨(R u48 Z2039 48),Z6767,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3153 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4348 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1150 u24 24),(R (R Z5283 u84 84) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2135 u107 107),Z6826,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u94 Z3222 94),(R Z7851 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4624 u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1370,Z5631,Z1370,Z1370⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6999 u70 70) u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3458⟩,⟨⟨(R u79 Z550 79),(R Z4832 u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6004 u104 104),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2673 u36 36),Z7326,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3710⟩,⟨⟨(R u79 Z753 79),Z5129,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,Z6540,Z1924,Z1924⟩,⟨Z2965,(R Z7669 u104 104),Z2965,Z2965⟩,Z4004⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4392,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1228 88),(R Z5424 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6871,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z346 79),(R Z4684 u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R Z5735 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z7026 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3538⟩,⟨⟨(R u76 Z612 76),Z4858,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1712,(R Z6088 u70 70),Z1712,Z1712⟩,⟨Z2755,Z7387,Z2755,Z2755⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1940,(R Z6632 u104 104),Z1940,Z1940⟩,⟨(R (R Z3015 u106 106) u124 124),Z7740,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4462 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1264,Z5539,Z1264,Z1264⟩,⟨Z2342,(R Z6922 u70 70),Z2342,Z2342⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z437 65),Z4765,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1480 94),(R (R Z5817 u106 106) u107 107),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7108,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3594⟩,⟨⟨Z686,(R Z4891 u107 107),Z686,Z686⟩,⟨(R Z1817 u107 107),Z6248,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2837 127),(R (R Z7472 u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩,⟨⟨(R Z966 u84 84),(R Z5227 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2001 u47 47),(R Z6722 u70 70),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3095 u44 44),Z7767,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4522,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1304,(R (R Z5575 u107 107) u124 124),Z1304,Z1304⟩,⟨(R u48 Z2361 48),(R Z6959 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3357⟩,⟨⟨(R Z483 u12 12),Z4804,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u94 Z1545 94),(R (R Z5850 u106 106) u124 124),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2624 113),(R (R Z7156 u104 104) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3641⟩,⟨⟨(R u15 Z731 15),Z5088,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1891,Z6412,Z1891,Z1891⟩,⟨(R u88 Z2892 88),(R Z7617 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3875⟩,⟨⟨(R u22 Z1031 22),(R Z5247 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u48 Z2050 48),(R Z6777 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3164 127),(R Z7813 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4360,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1156 88),(R (R Z5290 u84 84) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2144,Z6842,Z2144,Z2144⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z308 15),Z4638,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z5690 u106 106),Z1382,Z1382⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R Z7007 u70 70) u118 118),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,Z3488⟩,⟨⟨(R u76 Z599 76),Z4840,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6028,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2700,Z7340,Z2700,Z2700⟩,Z3722⟩,⟨⟨(R u15 Z760 15),(R Z5146 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1928,(R Z6564 u118 118),Z1928,Z1928⟩,⟨Z2977,Z7674,Z2977,Z2977⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5473,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2303,Z6880,Z2303,Z2303⟩,(R u127 Z3263 127)⟩,⟨⟨Z366,Z4708,Z366,Z366⟩,⟨Z1409,Z5793,Z1409,Z1409⟩,⟨(R u113 Z2531 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3543⟩,⟨⟨(R u15 Z634 15),(R Z4874 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u36 36),Z6108,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u22 Z2768 22),(R Z7416 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3771⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z5186,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1944,Z6660,Z1944,Z1944⟩,⟨(R u63 Z3024 63),(R Z7746 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4478,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1283,Z5556,Z1283,Z1283⟩,⟨Z2347,(R Z6929 u70 70),Z2347,Z2347⟩,Z3318⟩,⟨⟨(R u65 Z447 65),(R Z4771 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R Z5822 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z7116 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3614⟩,⟨⟨(R Z695 u30 30),Z4897,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6268 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2847 127),(R Z7484 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3848⟩,⟨⟨(R u18 Z973 18),(R (R Z5233 u84 84) u124 124),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2025 u104 104),(R (R Z6729 u70 70) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3127 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4552,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u94 Z1320 94),(R Z5584 u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2365,(R Z6972 u70 70),Z2365,Z2365⟩,Z3392⟩,⟨⟨(R u76 Z488 76),Z4814,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5882,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2635 113),(R Z7161 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5103,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1899,Z6428,Z1899,Z1899⟩,⟨(R u49 Z2920 49),Z7622,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩,⟨⟨Z1065,(R (R Z5256 u84 84) u124 124),Z1065,Z1065⟩,⟨Z2086,Z6789,Z2086,Z2086⟩,⟨Z3177,(R (R Z7821 u104 104) u118 118),Z3177,Z3177⟩,(R (R Z4246 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R Z5265 u84 84),Z1075,Z1075⟩,⟨Z2104,Z6817,Z2104,Z2104⟩,⟨(R Z3203 u30 30),(R Z7831 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z233 65),Z4604,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1333 94),Z5600,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2383,(R Z6979 u70 70),Z2383,Z2383⟩,Z3417⟩,⟨⟨(R Z510 u106 106),(R Z4820 u107 107),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5960,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2662,(R Z7172 u118 118),Z2662,Z2662⟩,Z3680⟩,⟨⟨(R u79 Z746 79),Z5112,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1907,Z6460,Z1907,Z1907⟩,⟨(R u113 Z2946 113),Z7649,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4370,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,(R (R Z5297 u84 84) u106 106),Z1167,Z1167⟩,⟨Z2155,(R Z6861 u118 118),Z2155,Z2155⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z331 79),Z4648,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R Z5718 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z7015 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3498⟩,⟨⟨(R u76 Z605 76),Z4850,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6052 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z7361,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3739⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5162,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1933,(R Z6596 u118 118),Z1933,Z1933⟩,⟨Z2986,Z7684,Z2986,Z2986⟩,Z4032⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4422,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1239,(R Z5514 u106 106),Z1239,Z1239⟩,⟨Z2326,(R (R Z6894 u70 70) u104 104),Z2326,Z2326⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4754,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5799 u106 106),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2536 113),Z7070,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3572⟩,⟨⟨(R u79 Z656 79),Z4880,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z7432 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3800⟩,⟨⟨Z926,(R Z5213 u84 84),Z926,Z926⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6704 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7753 u104 104),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4492 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1291,Z5563,Z1291,Z1291⟩,⟨(R u48 Z2352 48),(R Z6937 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3326⟩,⟨⟨Z459,(R (R Z4777 u84 84) u106 106),Z459,Z459⟩,⟨(R u94 Z1530 94),Z5836,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2594,Z7134,Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u94 Z709 94),(R Z5060 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1860 100),(R Z6288 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2865,Z7572,Z2865,Z2865⟩,Z3861⟩,⟨⟨(R u18 Z984 18),(R Z5239 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2033,Z6742,Z2033,Z2033⟩,⟨(R u63 Z3140 63),(R Z7794 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4218 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4338,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5278 u84 84) u106 106),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6822 u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3215,(R Z7840 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z244 u70 70),Z4618,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1364,(R Z5625 u106 106),Z1364,Z1364⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6994 u70 70) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3452⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4825,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5992,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),Z7304,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3691⟩,⟨⟨(R u79 Z750 79),Z5118,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R Z6488 u118 118),Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z7658 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3994⟩⟩,⟨⟨⟨Z35,Z4380,Z35,Z35⟩,⟨(R u88 Z1216 88),(R (R Z5310 u84 84) u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2159 u44 44),(R (R Z6867 u104 104) u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z4668 u106 106) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1396,(R Z5726 u107 107),Z1396,Z1396⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3528⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4854,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6072 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7380 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3760⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5166 u107 107),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1937,Z6616,Z1937,Z1937⟩,⟨(R (R Z3012 u106 106) u124 124),Z7733,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4446 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1260 u17 17),Z5531,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2331,(R Z6900 u70 70),Z2331,Z2331⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u1 Z424 1),(R Z4761 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1471 u30 30),Z5808,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),(R Z7100 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3579⟩,⟨⟨(R u79 Z660 79),(R Z4886 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),(R Z6164 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2823 63),Z7452,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3826⟩,⟨⟨Z961,(R Z5222 u84 84),Z961,Z961⟩,⟨Z1978,(R Z6716 u70 70),Z1978,Z1978⟩,⟨Z3086,(R Z7764 u118 118),Z3086,Z3086⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4512,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1298,(R Z5569 u106 106),Z1298,Z1298⟩,⟨Z2358,(R Z6942 u70 70),Z2358,Z2358⟩,Z3351⟩,⟨⟨(R Z480 u12 12),(R (R Z4782 u84 84) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u94 Z1538 94),(R Z5844 u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2610 49),Z7146,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3635⟩,⟨⟨(R u15 Z726 15),(R Z5070 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,(R Z6344 u118 118),Z1873,Z1873⟩,⟨(R Z2883 u24 24),(R Z7612 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3868⟩,⟨⟨(R Z995 u24 24),(R Z5244 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2040,(R Z6772 u104 104),Z2040,Z2040⟩,⟨(R u127 Z3154 127),(R Z7802 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4226 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1151 u24 24),(R Z5284 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2141,(R Z6827 u118 118),Z2141,Z2141⟩,⟨(R Z3224 u118 118),(R Z7852 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4626 u107 107),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1371,Z5658,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7000 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3460⟩,⟨⟨(R u79 Z555 79),(R Z4836 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1629 u30 30),Z6008,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u100 Z2679 100),Z7333,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3713⟩,⟨⟨(R u79 Z754 79),(R Z5131 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1925,(R Z6544 u104 104),Z1925,Z1925⟩,⟨Z2966,(R Z7670 u104 104),Z2966,Z2966⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4396 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5429 u124 124),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6873,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3258 127)⟩,⟨⟨Z349,(R Z4692 u107 107),Z349,Z349⟩,⟨Z1403,(R Z5789 u106 106),Z1403,Z1403⟩,⟨(R u113 Z2528 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3539⟩,⟨⟨Z618,Z4868,Z618,Z618⟩,⟨(R Z1733 u36 36),(R Z6092 u70 70),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u22 Z2757 22),Z7392,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,(R Z6640 u104 104),Z1941,Z1941⟩,⟨(R Z3016 u106 106),(R Z7741 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4466,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1265,(R Z5540 u124 124),Z1265,Z1265⟩,⟨Z2343,(R Z6923 u70 70),Z2343,Z2343⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z440 65),(R Z4766 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1481 94),(R Z5818 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2546 49),(R Z7111 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3595⟩,⟨⟨Z689,(R (R Z4892 u107 107) u124 124),Z689,Z689⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6256,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2840 127),Z7475,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3831⟩,⟨⟨(R Z967 u84 84),(R (R Z5228 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2003 u47 47),(R Z6723 u70 70),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3096 u44 44),(R Z7768 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4524,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z1308 18),Z5578,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2362 48),(R (R Z6964 u70 70) u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3359⟩,⟨⟨Z484,Z4805,Z484,Z484⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5851 u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2632 113),(R Z7157 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩,⟨⟨(R u15 Z732 15),Z5093,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1893,Z6416,Z1893,Z1893⟩,⟨(R u88 Z2903 88),Z7619,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3876⟩,⟨⟨(R u22 Z1032 22),(R Z5249 u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2053 u36 36),Z6778,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3165 127),Z7814,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4362 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),(R Z5291 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2145,Z6844,Z2145,Z2145⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z309 15),Z4640,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,(R Z5695 u107 107),Z1387,Z1387⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R Z7009 u70 70) u104 104),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3489⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4842 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6032 u70 70),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2706 49),(R Z7341 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3724⟩,⟨⟨(R u15 Z761 15),Z5157,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,Z6568,Z1929,Z1929⟩,⟨Z2978,Z7675,Z2978,Z2978⟩,Z4020⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4412,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5481 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2316 u47 47),(R Z6881 u118 118),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3264⟩,⟨⟨(R Z374 u24 24),(R Z4724 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1412,(R Z5794 u124 124),Z1412,Z1412⟩,⟨(R u113 Z2532 113),Z7058,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3553⟩,⟨⟨(R u79 Z645 79),Z4875,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1737,Z6120,Z1737,Z1737⟩,⟨(R u22 Z2769 22),Z7424,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3773⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5190 u124 124),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1955,(R Z6668 u118 118),Z1955,Z1955⟩,⟨(R u63 Z3025 63),Z7747,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4480,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1285,(R Z5557 u124 124),Z1285,Z1285⟩,⟨Z2348,(R (R Z6930 u70 70) u118 118),Z2348,Z2348⟩,Z3319⟩,⟨⟨(R u65 Z449 65),(R Z4772 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R Z5825 u107 107),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7117,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3615⟩,⟨⟨(R Z696 u30 30),(R Z4901 u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6272,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2849 127),Z7485,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩,⟨⟨(R u18 Z974 18),(R Z5234 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2027 u104 104),Z6735,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3128 63),(R Z7781 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4592,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1321 94),Z5585,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2366,(R Z6973 u70 70),Z2366,Z2366⟩,Z3393⟩,⟨⟨(R u76 Z496 76),Z4815,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5890,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2636 113),Z7162,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651⟩,⟨⟨(R u79 Z742 79),Z5106,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1900,Z6436,Z1900,Z1900⟩,⟨(R u49 Z2921 49),(R Z7632 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩,⟨⟨(R Z1070 u86 86),(R Z5259 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2087,Z6790,Z2087,Z2087⟩,⟨Z3194,(R Z7822 u104 104),Z3194,Z3194⟩,(R Z4250 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4326,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5266 u84 84) u124 124),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2107,Z6819,Z2107,Z2107⟩,⟨Z3209,(R (R Z7832 u104 104) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z237 65),Z4610,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1338 u82 82),(R Z5606 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2384,(R (R Z6980 u70 70) u118 118),Z2384,Z2384⟩,Z3418⟩,⟨⟨Z512,Z4821,Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5968,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z7295,Z2665,Z2665⟩,Z3682⟩,⟨⟨(R u79 Z747 79),(R Z5113 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6464,Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z7650 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1168,(R (R Z5300 u84 84) u107 107),Z1168,Z1168⟩,⟨Z2156,Z6862,Z2156,Z2156⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z4652 u106 106) u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,Z5722,Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R (R Z7016 u70 70) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4851,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6056 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7363 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3756⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5163 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1934,Z6600,Z1934,Z1934⟩,⟨Z2987,(R Z7685 u118 118),Z2987,Z2987⟩,Z4038⟩⟩,⟨⟨⟨Z88,Z4426,Z88,Z88⟩,⟨Z1247,Z5520,Z1247,Z1247⟩,⟨Z2327,(R Z6895 u70 70),Z2327,Z2327⟩,(R u63 Z3269 63)⟩,⟨⟨Z406,Z4756,Z406,Z406⟩,⟨Z1447,(R (R Z5800 u106 106) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z7075 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3575⟩,⟨⟨(R u79 Z657 79),(R Z4881 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R Z6144 u104 104),Z1782,Z1782⟩,⟨(R u63 Z2815 63),Z7433,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3810⟩,⟨⟨(R Z940 u17 17),(R (R Z5215 u84 84) u106 106),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6712 u118 118),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z3073,Z7755,Z3073,Z3073⟩,Z4158⟩⟩,⟨⟨⟨Z139,Z4496,Z139,Z139⟩,⟨Z1292,(R Z5564 u124 124),Z1292,Z1292⟩,⟨Z2353,(R Z6938 u70 70),Z2353,Z2353⟩,Z3327⟩,⟨⟨Z466,(R (R Z4778 u84 84) u107 107),Z466,Z466⟩,⟨(R u94 Z1532 94),(R Z5837 u124 124),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2596 49),Z7136,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3620⟩,⟨⟨(R u94 Z713 94),(R Z5062 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6292,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2871,(R Z7590 u104 104),Z2871,Z2871⟩,Z3863⟩,⟨⟨(R u18 Z985 18),(R (R Z5240 u84 84) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2034,Z6747,Z2034,Z2034⟩,⟨(R u127 Z3151 127),(R Z7796 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4220 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4342 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5280 u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6823,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u94 Z3216 94),Z7841,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u22 Z261 22),Z4620,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1366,(R Z5626 u107 107),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6995 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3455⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4827,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5996,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R Z7305 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),Z5119,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,Z6492,Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R Z7660 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1217 88),(R Z5311 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2204,(R Z6868 u104 104),Z2204,Z2204⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z343 79),(R Z4672 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1398,(R Z5730 u124 124),Z1398,Z1398⟩,⟨(R u113 Z2525 113),(R (R Z7021 u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3531⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4856,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6076 u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7381 u104 104) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5167,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1938,(R Z6624 u118 118),Z1938,Z1938⟩,⟨(R Z3013 u124 124),(R Z7734 u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4448 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1261 u17 17),Z5533,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2339,(R Z6917 u70 70),Z2339,Z2339⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z426 1),(R Z4762 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1478 94),Z5810,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2543 49),Z7101,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3589⟩,⟨⟨Z669,(R (R Z4887 u106 106) u124 124),Z669,Z669⟩,⟨(R u100 Z1797 100),Z6168,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),(R Z7459 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3827⟩,⟨⟨(R Z964 u84 84),(R Z5224 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1983,(R Z6719 u70 70),Z1983,Z1983⟩,⟨(R Z3092 u44 44),Z7765,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4518,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1302 18),(R (R Z5570 u106 106) u124 124),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u48 Z2359 48),(R Z6943 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3352⟩,⟨⟨(R Z481 u12 12),(R Z4783 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u94 Z1539 94),(R (R Z5845 u106 106) u124 124),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2621 113),Z7151,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨(R u15 Z727 15),(R (R Z5071 u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z6348,Z1885,Z1885⟩,⟨(R Z2884 u24 24),(R Z7615 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3873⟩,⟨⟨Z1023,(R (R Z5245 u84 84) u124 124),Z1023,Z1023⟩,⟨(R u48 Z2044 48),Z6775,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3162 127),Z7804,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R (R Z5285 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z6828,Z2142,Z2142⟩,(R u63 Z3232 63)⟩,⟨⟨Z269,(R Z4628 u107 107),Z269,Z269⟩,⟨Z1375,Z5677,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7002 u70 70) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3463⟩,⟨⟨(R u76 Z594 76),Z4837,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6016,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u100 Z2685 100),(R Z7336 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3718⟩,⟨⟨(R u79 Z755 79),Z5135,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1926,Z6548,Z1926,Z1926⟩,⟨Z2968,(R (R Z7671 u104 104) u118 118),Z2968,Z2968⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4400 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5447 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2300,Z6878,Z2300,Z2300⟩,(R u127 Z3260 127)⟩,⟨⟨Z353,Z4700,Z353,Z353⟩,⟨Z1405,(R Z5790 u107 107),Z1405,Z1405⟩,⟨(R u113 Z2529 113),(R Z7033 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3540⟩,⟨⟨(R u15 Z621 15),(R Z4869 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1734 u36 36),(R (R Z6096 u70 70) u118 118),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u22 Z2763 22),(R Z7395 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3765⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R (R Z5176 u106 106) u124 124),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1942,(R (R Z6648 u104 104) u118 118),Z1942,Z1942⟩,⟨(R (R Z3017 u106 106) u124 124),Z7742,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4470,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R Z5552 u106 106),Z1273,Z1273⟩,⟨Z2344,(R Z6924 u70 70),Z2344,Z2344⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z441 65),Z4767,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1482 94),(R Z5820 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2547 49),Z7112,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3596⟩,⟨⟨Z693,(R Z4893 u107 107),Z693,Z693⟩,⟨(R u100 Z1847 100),Z6260,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2841 127),Z7478,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3832⟩,⟨⟨Z969,(R Z5230 u84 84),Z969,Z969⟩,⟨Z2015,(R (R Z6724 u70 70) u104 104),Z2015,Z2015⟩,⟨(R Z3097 u44 44),Z7775,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4536,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u94 Z1315 94),(R Z5579 u124 124),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u48 Z2363 48),(R (R Z6969 u70 70) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3375⟩,⟨⟨(R Z485 u12 12),(R Z4806 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5852 u106 106) u124 124),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2633 113),Z7159,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩,⟨⟨(R u15 Z735 15),(R Z5095 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1894,Z6420,Z1894,Z1894⟩,⟨(R (R Z2906 u104 104) u118 118),Z7620,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3877⟩,⟨⟨Z1063,(R (R Z5251 u84 84) u106 106),Z1063,Z1063⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z7815 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4364 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2146,Z6847,Z2146,Z2146⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z315 15),(R Z4642 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,Z5699,Z1388,Z1388⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z7012 u70 70),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3493⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4846,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6038 u70 70),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2707 49),Z7342,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3733⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5158 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1930,Z6572,Z1930,Z1930⟩,⟨Z2979,(R Z7676 u118 118),Z2979,Z2979⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4414 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5492 u106 106) u124 124),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2317 u47 47),(R Z6886 u70 70),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z377 u24 24),Z4728,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u76 Z1423 76),Z5795,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2533 113),(R Z7061 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3555⟩,⟨⟨(R u79 Z646 79),(R Z4876 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1750 100),Z6124,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u22 Z2773 22),(R Z7427 u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3793⟩,⟨⟨Z917,Z5191,Z917,Z917⟩,⟨(R (R Z1971 u104 104) u118 118),Z6672,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3037 63),(R Z7748 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4482,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1286,Z5558,Z1286,Z1286⟩,⟨(R u48 Z2349 48),(R Z6933 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3320⟩,⟨⟨(R u65 Z450 65),(R Z4773 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R Z5827 u107 107),Z1499,Z1499⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7129,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3616⟩,⟨⟨(R Z697 u30 30),Z4902,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1854 100),Z6280,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2852 127),(R Z7486 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3858⟩,⟨⟨Z978,(R Z5235 u84 84),Z978,Z978⟩,⟨(R Z2028 u104 104),Z6736,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3136 63),Z7783,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4594 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R Z5586 u124 124),Z1324,Z1324⟩,⟨Z2367,(R Z6974 u70 70),Z2367,Z2367⟩,Z3395⟩,⟨⟨(R u76 Z497 76),Z4817,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5918,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2645,(R Z7168 u118 118),Z2645,Z2645⟩,Z3661⟩,⟨⟨(R u79 Z743 79),Z5107,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1901,(R Z6444 u118 118),Z1901,Z1901⟩,⟨(R u49 Z2932 49),(R Z7645 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨(R Z1071 u86 86),(R Z5260 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2089,(R Z6791 u118 118),Z2089,Z2089⟩,⟨Z3198,(R (R Z7828 u104 104) u118 118),Z3198,Z3198⟩,(R Z4252 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24103 ok24103)
